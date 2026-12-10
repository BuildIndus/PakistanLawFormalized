-- shard-weight: 32539 heavy=true
-- Generated shard pk-acts-11 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: PK-UNDATED-ESTACODE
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

-- PK-UNDATED-ESTACODE: Estacode
def instr_223_sections_0 : List Section :=
  [⟨"ch1", "1.1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch1", "1.2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch2", "1.3", .inForce, []⟩,
   ⟨"ch2", "4.1", .inForce, []⟩,
   ⟨"ch2", "4.2", .inForce, []⟩,
   ⟨"ch2", "4.3", .inForce, []⟩,
   ⟨"ch2", "4.6", .inForce, []⟩,
   ⟨"ch2", "4.9", .inForce, []⟩,
   ⟨"ch2", "4.12", .inForce, []⟩,
   ⟨"ch2", "5.2", .inForce, []⟩,
   ⟨"ch2", "1.1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"ch2", "1.2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch2", "1.3", .inForce, []⟩,
   ⟨"ch2", "1.4", .inForce, []⟩,
   ⟨"ch2", "2.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .omitted⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vi/a", .inForce⟩, ⟨"vi/b", .inForce⟩]⟩,
   ⟨"ch2", "2.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"ch2", "2.3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"ch2", "2.4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"ch2", "2.5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch2", "2.6", .inForce, []⟩,
   ⟨"ch2", "2.7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch2", "2.8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch2", "2.9", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"ch2", "2.10", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩]⟩,
   ⟨"ch2", "2.11", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"ii/d", .inForce⟩, ⟨"ii/d/i", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"03", .inForce⟩, ⟨"03/a", .inForce⟩, ⟨"03/b", .inForce⟩, ⟨"03/b/i", .inForce⟩, ⟨"03/b/ii", .inForce⟩, ⟨"03/b/iii", .inForce⟩, ⟨"03/c", .inForce⟩]⟩,
   ⟨"ch2", "2.12", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"iii/d", .inForce⟩, ⟨"iii/e", .inForce⟩, ⟨"iii/e/i", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"iii/d", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/b", .inForce⟩]⟩,
   ⟨"ch2", "2.13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"ch2", "2.14", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩]⟩,
   ⟨"ch2", "2.15", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch2", "2.16", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩]
def instr_223_sections_1 : List Section :=
  [⟨"ch2", "3.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ia", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/viii/a", .inForce⟩, ⟨"2/viii/b", .inForce⟩, ⟨"2/viii/c", .inForce⟩, ⟨"2/viii/d", .inForce⟩, ⟨"2/viii/e", .inForce⟩, ⟨"2/viii/f", .inForce⟩, ⟨"2/viii/g", .inForce⟩, ⟨"2/viii/h", .inForce⟩, ⟨"2/viii/i", .inForce⟩, ⟨"2/viii/j", .inForce⟩, ⟨"2/viii/k", .inForce⟩, ⟨"2/viii/l", .inForce⟩, ⟨"2/viii/m", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch2", "3.2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩]⟩,
   ⟨"ch2", "4.1", .inForce, []⟩,
   ⟨"ch2", "4.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch2", "4.3", .inForce, []⟩,
   ⟨"ch2", "4.4", .inForce, []⟩,
   ⟨"ch2", "4.5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"ch2", "4.6", .inForce, []⟩,
   ⟨"ch2", "4.7", .inForce, []⟩,
   ⟨"ch2", "4.8", .inForce, []⟩,
   ⟨"ch2", "4.9", .inForce, []⟩,
   ⟨"ch2", "4.10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch2", "4.11", .inForce, []⟩,
   ⟨"ch2", "4.12", .inForce, []⟩,
   ⟨"ch2", "5.1", .inForce, []⟩,
   ⟨"ch2", "5.2", .inForce, []⟩,
   ⟨"ch2", "5.3", .inForce, []⟩,
   ⟨"ch3", "1.4", .inForce, []⟩,
   ⟨"ch3", "2.7", .inForce, []⟩,
   ⟨"ch3", "3.1", .inForce, []⟩,
   ⟨"ch3", "3.2", .inForce, []⟩,
   ⟨"ch3", "4.1", .inForce, []⟩,
   ⟨"ch3", "4.2", .inForce, []⟩,
   ⟨"ch3", "4.3", .inForce, []⟩,
   ⟨"ch3", "4.4", .inForce, []⟩,
   ⟨"ch3", "4.8", .inForce, []⟩,
   ⟨"ch3", "4.10", .inForce, []⟩,
   ⟨"ch3", "5.4", .inForce, []⟩,
   ⟨"ch3", "6.3", .inForce, []⟩,
   ⟨"ch3", "6.5", .inForce, []⟩,
   ⟨"ch3", "7.5", .inForce, []⟩,
   ⟨"ch3", "7.11", .inForce, []⟩,
   ⟨"ch3", "7.12", .inForce, []⟩,
   ⟨"ch3", "7.13", .inForce, []⟩,
   ⟨"ch3", "7.14", .inForce, []⟩,
   ⟨"ch3", "9.3", .inForce, []⟩,
   ⟨"ch3", "9.5", .inForce, []⟩,
   ⟨"ch3", "9.9", .inForce, []⟩,
   ⟨"ch3", "9.10", .inForce, []⟩,
   ⟨"ch3", "9.12", .inForce, []⟩,
   ⟨"ch3", "9.14", .inForce, []⟩,
   ⟨"ch3", "9.16", .inForce, []⟩,
   ⟨"ch3", "9.17", .inForce, []⟩,
   ⟨"ch3", "9.21", .inForce, []⟩,
   ⟨"ch3", "9.22", .inForce, []⟩,
   ⟨"ch3", "9.24", .inForce, []⟩,
   ⟨"ch3", "9.25", .inForce, []⟩,
   ⟨"ch3", "9.27", .inForce, []⟩,
   ⟨"ch3", "9.28", .inForce, []⟩,
   ⟨"ch3", "9.29", .inForce, []⟩,
   ⟨"ch3", "1.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩]⟩,
   ⟨"ch3", "1.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"ch3", "1.3", .inForce, []⟩,
   ⟨"ch3", "1.4", .inForce, []⟩,
   ⟨"ch3", "1.5", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"i/d", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"ch3", "1.6", .inForce, []⟩,
   ⟨"ch3", "2.1", .inForce, []⟩,
   ⟨"ch3", "2.2", .inForce, [⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"ch3", "2.3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"ch3", "2.4", .inForce, []⟩,
   ⟨"ch3", "2.5", .inForce, []⟩,
   ⟨"ch3", "2.6", .inForce, []⟩,
   ⟨"ch3", "2.7", .inForce, []⟩,
   ⟨"ch3", "2.8", .inForce, []⟩,
   ⟨"ch3", "3.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"ch3", "3.2", .inForce, []⟩,
   ⟨"ch3", "4.1", .inForce, []⟩,
   ⟨"ch3", "4.2", .inForce, []⟩,
   ⟨"ch3", "4.3", .inForce, []⟩,
   ⟨"ch3", "4.4", .inForce, [⟨"c", .inForce⟩]⟩,
   ⟨"ch3", "4.5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"ch3", "4.6", .inForce, []⟩,
   ⟨"ch3", "4.7", .inForce, []⟩,
   ⟨"ch3", "4.8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_223_sections_2 : List Section :=
  [⟨"ch3", "4.9", .inForce, []⟩,
   ⟨"ch3", "4.10", .inForce, []⟩,
   ⟨"ch3", "4.11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch3", "4.12", .inForce, []⟩,
   ⟨"ch3", "5.1", .inForce, []⟩,
   ⟨"ch3", "5.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch3", "5.3", .inForce, []⟩,
   ⟨"ch3", "5.4", .inForce, []⟩,
   ⟨"ch3", "5.5", .inForce, []⟩]
def instr_223_sections_3 : List Section :=
  [⟨"ch3", "6.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"2/b/v", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iii/a", .inForce⟩, ⟨"4/iii/b", .inForce⟩, ⟨"4/iii/c", .inForce⟩, ⟨"4/iii/c/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iii/a", .inForce⟩, ⟨"4/iii/b", .inForce⟩, ⟨"4/iii/b/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/ii/a", .inForce⟩, ⟨"4/ii/a", .inForce⟩, ⟨"4/ii/b", .inForce⟩, ⟨"4/ii/c", .inForce⟩, ⟨"4/ii/a", .inForce⟩, ⟨"4/ii/b", .inForce⟩, ⟨"4/ii/c", .inForce⟩, ⟨"4/ii/d", .inForce⟩, ⟨"4/ii/e", .inForce⟩, ⟨"4/ii/f", .inForce⟩, ⟨"4/ii/g", .inForce⟩, ⟨"4/ii/h", .inForce⟩, ⟨"4/ii/i", .inForce⟩, ⟨"4/ii/j", .inForce⟩, ⟨"4/ii/k", .inForce⟩, ⟨"4/ii/l", .inForce⟩, ⟨"4/ii/m", .inForce⟩, ⟨"4/ii/a", .inForce⟩, ⟨"4/ii/b", .inForce⟩]⟩]
def instr_223_sections_4 : List Section :=
  [⟨"ch3", "6.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/iii", .inForce⟩, ⟨"7/iv", .inForce⟩, ⟨"7/v", .inForce⟩, ⟨"7/vi", .inForce⟩, ⟨"7/vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/ii/a", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩]⟩,
   ⟨"ch3", "6.3", .inForce, []⟩,
   ⟨"ch3", "6.4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"iv/a", .inForce⟩, ⟨"iv/b", .inForce⟩, ⟨"iv/c", .inForce⟩, ⟨"iv/d", .inForce⟩, ⟨"iv/e", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vi/a", .inForce⟩, ⟨"vi/b", .inForce⟩, ⟨"vi/c", .inForce⟩, ⟨"vi/d", .inForce⟩, ⟨"vi/e", .inForce⟩, ⟨"vi/f", .inForce⟩, ⟨"vi/g", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"vii/a", .inForce⟩, ⟨"vii/b", .inForce⟩, ⟨"vii/b/i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/writer", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"iv/a", .inForce⟩, ⟨"iv/e", .inForce⟩, ⟨"iv/e/i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩]
def instr_223_sections_5 : List Section :=
  [⟨"ch3", "6.5", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/i", .inForce⟩, ⟨"2/i/ii", .inForce⟩, ⟨"2/i/iii", .inForce⟩, ⟨"2/i/iv", .inForce⟩, ⟨"2/i/vi", .inForce⟩, ⟨"2/i/vii", .inForce⟩, ⟨"2/i/viii", .inForce⟩, ⟨"2/i/ix", .inForce⟩, ⟨"2/i/x", .inForce⟩, ⟨"2/i/xi", .inForce⟩, ⟨"05", .inForce⟩, ⟨"05/a", .inForce⟩, ⟨"05/b", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/d", .inForce⟩, ⟨"05/e", .inForce⟩, ⟨"05/a", .inForce⟩, ⟨"05/b", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/d", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/f", .inForce⟩, ⟨"05/g", .inForce⟩, ⟨"05/h", .inForce⟩, ⟨"05/a", .inForce⟩, ⟨"05/b", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/d", .inForce⟩, ⟨"05/e", .inForce⟩, ⟨"05/a", .inForce⟩, ⟨"05/b", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/d", .inForce⟩, ⟨"05/e", .inForce⟩, ⟨"05/a", .inForce⟩, ⟨"05/b", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/d", .inForce⟩, ⟨"05/e", .inForce⟩, ⟨"05/a", .inForce⟩, ⟨"05/b", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/d", .inForce⟩, ⟨"05/e", .inForce⟩, ⟨"05/f", .inForce⟩, ⟨"05/g", .inForce⟩, ⟨"05/a", .inForce⟩, ⟨"05/b", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/d", .inForce⟩, ⟨"05/e", .inForce⟩, ⟨"05/a", .inForce⟩, ⟨"05/b", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/d", .inForce⟩, ⟨"05/e", .inForce⟩, ⟨"05/a", .inForce⟩, ⟨"05/b", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/d", .inForce⟩, ⟨"05/a", .inForce⟩, ⟨"05/b", .inForce⟩, ⟨"05/c", .inForce⟩, ⟨"05/d", .inForce⟩, ⟨"05/e", .inForce⟩, ⟨"05/e/i", .inForce⟩, ⟨"05/e/ii", .inForce⟩, ⟨"05/e/iii", .inForce⟩, ⟨"05/e/i", .inForce⟩, ⟨"05/e/ii", .inForce⟩, ⟨"05/e/i", .inForce⟩, ⟨"50", .inForce⟩, ⟨"50/ii", .inForce⟩, ⟨"50/iii", .inForce⟩, ⟨"50/iv", .inForce⟩, ⟨"50/i", .inForce⟩, ⟨"50/ii", .inForce⟩, ⟨"50/iii", .inForce⟩, ⟨"50/iv", .inForce⟩, ⟨"50/v", .inForce⟩, ⟨"50/vi", .inForce⟩, ⟨"50/vii", .inForce⟩, ⟨"50/viii", .inForce⟩, ⟨"50/ix", .inForce⟩, ⟨"50/x", .inForce⟩, ⟨"50/xi", .inForce⟩, ⟨"50/xii", .inForce⟩, ⟨"50/xiii", .inForce⟩]⟩,
   ⟨"ch3", "7.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ia", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/ii", .inForce⟩]⟩,
   ⟨"ch3", "7.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"ch3", "7.3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩]
def instr_223_sections_6 : List Section :=
  [⟨"ch3", "7.4", .inForce, []⟩,
   ⟨"ch3", "7.5", .inForce, []⟩,
   ⟨"ch3", "7.6", .inForce, []⟩,
   ⟨"ch3", "7.7", .inForce, []⟩,
   ⟨"ch3", "7.8", .inForce, []⟩,
   ⟨"ch3", "7.9", .inForce, []⟩,
   ⟨"ch3", "7.10", .inForce, []⟩,
   ⟨"ch3", "7.11", .inForce, []⟩,
   ⟨"ch3", "7.12", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch3", "7.13", .inForce, []⟩,
   ⟨"ch3", "7.14", .inForce, []⟩,
   ⟨"ch3", "8.1", .inForce, []⟩,
   ⟨"ch3", "8.2", .inForce, [⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch3", "8.3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"ch3", "9.1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch3", "9.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"ch3", "9.3", .inForce, []⟩,
   ⟨"ch3", "9.4", .inForce, []⟩,
   ⟨"ch3", "9.5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch3", "9.6", .inForce, []⟩,
   ⟨"ch3", "9.7", .inForce, []⟩,
   ⟨"ch3", "9.9", .inForce, []⟩,
   ⟨"ch3", "9.10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"ch3", "9.11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"ch3", "9.12", .inForce, []⟩,
   ⟨"ch3", "9.13", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch3", "9.14", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch3", "9.15", .inForce, []⟩,
   ⟨"ch3", "9.16", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"ch3", "9.17", .inForce, []⟩,
   ⟨"ch3", "9.18", .inForce, []⟩,
   ⟨"ch3", "9.19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"ch3", "9.20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch3", "9.21", .inForce, []⟩,
   ⟨"ch3", "9.22", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"ch3", "9.23", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"ch3", "9.24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"ch3", "9.25", .inForce, []⟩,
   ⟨"ch3", "9.26", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"ch3", "9.27", .inForce, []⟩,
   ⟨"ch3", "9.28", .inForce, []⟩,
   ⟨"ch3", "9.29", .inForce, []⟩,
   ⟨"ch4", "2.6", .inForce, []⟩,
   ⟨"ch4", "4.7", .inForce, []⟩,
   ⟨"ch4", "4.9", .inForce, []⟩,
   ⟨"ch4", "5.3", .inForce, []⟩,
   ⟨"ch4", "5.4", .inForce, []⟩,
   ⟨"ch4", "5.6", .inForce, []⟩,
   ⟨"ch4", "5.7", .inForce, []⟩,
   ⟨"ch4", "5.13", .inForce, []⟩,
   ⟨"ch4", "6.2", .inForce, []⟩,
   ⟨"ch4", "6.6", .inForce, []⟩,
   ⟨"ch4", "9.2", .inForce, []⟩,
   ⟨"ch4", "12.1", .inForce, []⟩,
   ⟨"ch4", "12.8", .inForce, []⟩,
   ⟨"ch4", "13.3", .inForce, []⟩,
   ⟨"ch4", "13.4", .inForce, []⟩,
   ⟨"ch4", "13.8", .inForce, []⟩,
   ⟨"ch4", "13.10", .inForce, []⟩,
   ⟨"ch4", "13.11", .inForce, []⟩,
   ⟨"ch4", "15.1", .inForce, []⟩,
   ⟨"ch4", "15.2", .inForce, []⟩,
   ⟨"ch4", "16.1", .inForce, []⟩,
   ⟨"ch4", "16.3", .inForce, []⟩]
def instr_223_sections_7 : List Section :=
  [⟨"ch4", "1.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch4", "1.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/iii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"ch4", "1.3", .inForce, []⟩,
   ⟨"ch4", "1.4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"ch4", "2.1", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch4", "2.2", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch4", "2.3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"ch4", "2.4", .inForce, []⟩,
   ⟨"ch4", "2.5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"ch4", "2.6", .inForce, []⟩,
   ⟨"ch4", "3.1", .inForce, [⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"ch4", "3.2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩]⟩,
   ⟨"ch4", "3.3", .inForce, []⟩,
   ⟨"ch4", "4.1", .inForce, [⟨"ii", .inForce⟩]⟩,
   ⟨"ch4", "4.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"ch4", "4.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"ch4", "4.4", .inForce, []⟩,
   ⟨"ch4", "4.5", .inForce, [⟨"v", .inForce⟩, ⟨"v/i", .inForce⟩, ⟨"v/ii", .inForce⟩, ⟨"v/iii", .inForce⟩, ⟨"v/iv", .inForce⟩]⟩,
   ⟨"ch4", "4.6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch4", "4.7", .inForce, []⟩,
   ⟨"ch4", "4.8", .inForce, []⟩,
   ⟨"ch4", "4.9", .inForce, []⟩]
def instr_223_sections_8 : List Section :=
  [⟨"ch4", "5.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch4", "5.2", .inForce, []⟩,
   ⟨"ch4", "5.3", .inForce, []⟩,
   ⟨"ch4", "5.4", .inForce, []⟩,
   ⟨"ch4", "5.5", .inForce, []⟩,
   ⟨"ch4", "5.6", .inForce, []⟩,
   ⟨"ch4", "5.7", .inForce, []⟩,
   ⟨"ch4", "5.8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"ch4", "5.9", .inForce, []⟩,
   ⟨"ch4", "5.10", .inForce, []⟩,
   ⟨"ch4", "5.11", .inForce, []⟩,
   ⟨"ch4", "5.12", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch4", "5.13", .inForce, [⟨"c", .inForce⟩]⟩,
   ⟨"ch4", "5.14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"ch4", "5.15", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩]⟩,
   ⟨"ch4", "5.16", .inForce, []⟩,
   ⟨"ch4", "6.1", .inForce, []⟩,
   ⟨"ch4", "6.2", .inForce, []⟩,
   ⟨"ch4", "6.3", .inForce, []⟩,
   ⟨"ch4", "6.4", .inForce, []⟩,
   ⟨"ch4", "6.5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"ch4", "6.6", .inForce, []⟩,
   ⟨"ch4", "7.1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch4", "7.2", .inForce, []⟩,
   ⟨"ch4", "7.3", .inForce, []⟩,
   ⟨"ch4", "7.4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"ch4", "8.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"ch4", "8.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch4", "9.1", .inForce, []⟩,
   ⟨"ch4", "9.2", .inForce, []⟩,
   ⟨"ch4", "9.3", .inForce, []⟩,
   ⟨"ch4", "10.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch4", "10.2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch4", "10.3", .inForce, []⟩,
   ⟨"ch4", "10.4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch4", "11.1", .inForce, []⟩,
   ⟨"ch4", "11.2", .inForce, []⟩,
   ⟨"ch4", "11.3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"c/vi", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"b/vii", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"b/vii", .inForce⟩]⟩,
   ⟨"ch4", "11.4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch4", "12.1", .inForce, []⟩,
   ⟨"ch4", "12.2", .inForce, []⟩,
   ⟨"ch4", "12.3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩]⟩,
   ⟨"ch4", "12.4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"ch4", "12.5", .inForce, []⟩,
   ⟨"ch4", "12.6", .inForce, []⟩,
   ⟨"ch4", "12.7", .inForce, []⟩,
   ⟨"ch4", "12.8", .inForce, []⟩,
   ⟨"ch4", "12.9", .inForce, []⟩,
   ⟨"ch4", "13.1", .inForce, []⟩,
   ⟨"ch4", "13.2", .inForce, [⟨"optional", .inForce⟩, ⟨"optional", .inForce⟩]⟩,
   ⟨"ch4", "13.3", .inForce, []⟩,
   ⟨"ch4", "13.4", .inForce, []⟩,
   ⟨"ch4", "13.5", .inForce, []⟩,
   ⟨"ch4", "13.6", .inForce, [⟨"prov", .inForce⟩, ⟨"optional", .inForce⟩, ⟨"optional", .inForce⟩, ⟨"optional/i", .inForce⟩, ⟨"optional/ii", .inForce⟩]⟩,
   ⟨"ch4", "13.7", .inForce, []⟩,
   ⟨"ch4", "13.8", .inForce, []⟩,
   ⟨"ch4", "13.9", .inForce, []⟩,
   ⟨"ch4", "13.10", .inForce, []⟩,
   ⟨"ch4", "13.11", .inForce, []⟩,
   ⟨"ch4", "13.12", .inForce, []⟩]
def instr_223_sections_9 : List Section :=
  [⟨"ch4", "13.13", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"i/d", .inForce⟩, ⟨"i/e", .inForce⟩, ⟨"i/optional", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩]⟩,
   ⟨"ch4", "13.14", .inForce, []⟩,
   ⟨"ch4", "13.15", .inForce, [⟨"optional", .inForce⟩]⟩,
   ⟨"ch4", "14.1", .inForce, [⟨"s", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"ch4", "14.2", .inForce, []⟩,
   ⟨"ch4", "14.3", .inForce, []⟩,
   ⟨"ch4", "15.1", .inForce, []⟩,
   ⟨"ch4", "15.2", .inForce, []⟩,
   ⟨"ch4", "15.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch4", "16.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch4", "16.2", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/v", .inForce⟩]⟩,
   ⟨"ch4", "16.3", .inForce, []⟩,
   ⟨"ch4", "16.4", .inForce, []⟩,
   ⟨"ch5", "3.2", .inForce, []⟩,
   ⟨"ch5", "4.2", .inForce, []⟩,
   ⟨"ch5", "5.1", .inForce, []⟩,
   ⟨"ch5", "5.3", .inForce, []⟩,
   ⟨"ch5", "5.4", .inForce, []⟩,
   ⟨"ch5", "7.2", .inForce, []⟩,
   ⟨"ch5", "8.1", .inForce, []⟩,
   ⟨"ch5", "8.2", .inForce, []⟩,
   ⟨"ch5", "8.3", .inForce, []⟩,
   ⟨"ch5", "10.4", .inForce, []⟩,
   ⟨"ch5", "11.2", .inForce, []⟩,
   ⟨"ch5", "12.11", .inForce, []⟩,
   ⟨"ch5", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/i/a", .inForce⟩, ⟨"3/i/b", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/ii/a", .inForce⟩, ⟨"3/ii/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/iii/a", .inForce⟩, ⟨"5/iii/b", .inForce⟩, ⟨"5/iii/c", .inForce⟩, ⟨"5/iii/a", .inForce⟩, ⟨"5/iii/b", .inForce⟩, ⟨"5/iii/c", .inForce⟩]⟩,
   ⟨"ch5", "2", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/b/i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩]⟩,
   ⟨"ch5", "3.1", .inForce, []⟩,
   ⟨"ch5", "3.2", .inForce, []⟩,
   ⟨"ch5", "3.3", .inForce, []⟩,
   ⟨"ch5", "3.4", .inForce, []⟩,
   ⟨"ch5", "3.5", .inForce, []⟩,
   ⟨"ch5", "3.6", .inForce, []⟩,
   ⟨"ch5", "3.7", .inForce, []⟩,
   ⟨"ch5", "4.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"v/b", .inForce⟩]⟩,
   ⟨"ch5", "4.2", .inForce, []⟩,
   ⟨"ch5", "5.1", .inForce, []⟩,
   ⟨"ch5", "5.2", .inForce, [⟨"49", .inForce⟩]⟩,
   ⟨"ch5", "5.3", .inForce, []⟩,
   ⟨"ch5", "5.4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch5", "6", .inForce, []⟩,
   ⟨"ch5", "7.1", .inForce, []⟩,
   ⟨"ch5", "7.2", .inForce, []⟩,
   ⟨"ch5", "8.1", .inForce, []⟩,
   ⟨"ch5", "8.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"ch5", "8.3", .inForce, []⟩,
   ⟨"ch5", "9", .inForce, []⟩,
   ⟨"ch5", "10.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch5", "10.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch5", "10.3", .inForce, []⟩,
   ⟨"ch5", "10.4", .inForce, []⟩,
   ⟨"ch5", "10.5", .inForce, []⟩,
   ⟨"ch5", "11.1", .inForce, []⟩,
   ⟨"ch5", "11.2", .inForce, []⟩]
def instr_223_sections_10 : List Section :=
  [⟨"ch5", "11.3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch5", "12.1", .inForce, []⟩,
   ⟨"ch5", "12.2", .inForce, []⟩,
   ⟨"ch5", "12.3", .inForce, []⟩,
   ⟨"ch5", "12.4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch5", "12.5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch5", "12.6", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch5", "12.7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"ch5", "12.8", .inForce, []⟩,
   ⟨"ch5", "12.9", .inForce, []⟩,
   ⟨"ch5", "12.10", .inForce, []⟩,
   ⟨"ch5", "12.11", .inForce, []⟩,
   ⟨"ch5", "13.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"ch5", "13.2", .inForce, [⟨"i", .inForce⟩]⟩,
   ⟨"ch5", "14", .inForce, []⟩,
   ⟨"ch5", "15", .inForce, []⟩,
   ⟨"ch6", "1.1", .inForce, []⟩,
   ⟨"ch6", "1.7", .inForce, []⟩,
   ⟨"ch6", "1.8", .inForce, []⟩,
   ⟨"ch6", "1.9", .inForce, []⟩,
   ⟨"ch6", "1.11", .inForce, []⟩,
   ⟨"ch6", "1.12", .inForce, []⟩,
   ⟨"ch6", "4.3", .inForce, []⟩,
   ⟨"ch6", "6.1", .inForce, []⟩,
   ⟨"ch6", "7.2", .inForce, []⟩,
   ⟨"ch6", "7.10", .inForce, []⟩,
   ⟨"ch6", "7.12", .inForce, []⟩,
   ⟨"ch6", "7.14", .inForce, []⟩,
   ⟨"ch6", "7.15", .inForce, []⟩,
   ⟨"ch6", "8.11", .inForce, []⟩,
   ⟨"ch6", "10.2", .inForce, []⟩,
   ⟨"ch6", "10.4", .inForce, []⟩,
   ⟨"ch6", "10.7", .inForce, []⟩,
   ⟨"ch6", "12.3", .inForce, []⟩,
   ⟨"ch6", "12.4", .inForce, []⟩,
   ⟨"ch6", "12.7", .inForce, []⟩,
   ⟨"ch6", "12.8", .inForce, []⟩,
   ⟨"ch6", "12.9", .inForce, []⟩,
   ⟨"ch6", "15.3", .inForce, []⟩,
   ⟨"ch6", "16.1", .inForce, []⟩,
   ⟨"ch6", "16.2", .inForce, []⟩,
   ⟨"ch6", "18.4", .inForce, []⟩,
   ⟨"ch6", "18.7", .inForce, []⟩,
   ⟨"ch6", "20.1", .inForce, []⟩,
   ⟨"ch6", "21.3", .inForce, []⟩,
   ⟨"ch6", "21.4", .inForce, []⟩,
   ⟨"ch6", "22.1", .inForce, []⟩,
   ⟨"ch6", "1.1", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"ch6", "1.2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"ch6", "1.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"ch6", "1.4", .inForce, []⟩,
   ⟨"ch6", "1.5", .inForce, []⟩,
   ⟨"ch6", "1.6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"ch6", "1.7", .inForce, []⟩,
   ⟨"ch6", "1.8", .inForce, []⟩,
   ⟨"ch6", "1.9", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩]⟩,
   ⟨"ch6", "1.10", .inForce, []⟩,
   ⟨"ch6", "1.11", .inForce, []⟩,
   ⟨"ch6", "1.12", .inForce, []⟩,
   ⟨"ch6", "1.13", .inForce, []⟩,
   ⟨"ch6", "2.1", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"ch6", "2.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch6", "2.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch6", "2.4", .inForce, []⟩,
   ⟨"ch6", "2.5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"iii/d", .inForce⟩, ⟨"iii/e", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"iv/a", .inForce⟩, ⟨"iv/b", .inForce⟩, ⟨"iv/c", .inForce⟩, ⟨"iv/d", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩]⟩,
   ⟨"ch6", "3.1", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"ch6", "3.2", .inForce, []⟩,
   ⟨"ch6", "4.1", .inForce, []⟩,
   ⟨"ch6", "4.2", .inForce, []⟩,
   ⟨"ch6", "4.3", .inForce, []⟩,
   ⟨"ch6", "5.1", .inForce, []⟩,
   ⟨"ch6", "5.2", .inForce, [⟨"21", .inForce⟩]⟩,
   ⟨"ch6", "5.3", .inForce, []⟩,
   ⟨"ch6", "6.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"ch6", "6.2", .inForce, []⟩,
   ⟨"ch6", "7.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"ch6", "7.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"ch6", "7.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"ch6", "7.4", .inForce, []⟩,
   ⟨"ch6", "7.5", .inForce, []⟩,
   ⟨"ch6", "7.6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/i", .inForce⟩, ⟨"14/ii", .inForce⟩, ⟨"14/iii", .inForce⟩, ⟨"14/iv", .inForce⟩, ⟨"14/v", .inForce⟩, ⟨"14/vi", .inForce⟩]⟩,
   ⟨"ch6", "7.7", .inForce, []⟩,
   ⟨"ch6", "7.8", .inForce, []⟩,
   ⟨"ch6", "7.9", .inForce, []⟩]
def instr_223_sections_11 : List Section :=
  [⟨"ch6", "7.10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"ch6", "7.11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"ch6", "7.12", .inForce, []⟩,
   ⟨"ch6", "7.13", .inForce, []⟩,
   ⟨"ch6", "7.14", .inForce, []⟩,
   ⟨"ch6", "7.15", .inForce, []⟩,
   ⟨"ch6", "8.1", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"ch6", "8.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"iii/d", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"v/a", .inForce⟩, ⟨"v/b", .inForce⟩]⟩,
   ⟨"ch6", "8.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"ch6", "8.4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch6", "8.5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"ch6", "8.6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch6", "8.7", .inForce, []⟩,
   ⟨"ch6", "8.8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch6", "8.9", .inForce, []⟩,
   ⟨"ch6", "8.10", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch6", "8.11", .inForce, []⟩,
   ⟨"ch6", "8.12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch6", "9.1", .inForce, []⟩,
   ⟨"ch6", "9.2", .inForce, []⟩,
   ⟨"ch6", "9.3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"ch6", "10.1", .inForce, []⟩,
   ⟨"ch6", "10.2", .inForce, []⟩,
   ⟨"ch6", "10.3", .inForce, []⟩,
   ⟨"ch6", "10.4", .inForce, []⟩,
   ⟨"ch6", "10.5", .inForce, []⟩,
   ⟨"ch6", "10.6", .inForce, []⟩,
   ⟨"ch6", "10.7", .inForce, []⟩,
   ⟨"ch6", "11.1", .inForce, []⟩,
   ⟨"ch6", "11.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"ch6", "11.3", .inForce, []⟩,
   ⟨"ch6", "12.1", .inForce, []⟩,
   ⟨"ch6", "12.2", .inForce, []⟩,
   ⟨"ch6", "12.3", .inForce, []⟩,
   ⟨"ch6", "12.4", .inForce, []⟩,
   ⟨"ch6", "12.5", .inForce, []⟩,
   ⟨"ch6", "12.6", .inForce, []⟩,
   ⟨"ch6", "12.7", .inForce, []⟩,
   ⟨"ch6", "12.8", .inForce, []⟩,
   ⟨"ch6", "12.9", .inForce, []⟩,
   ⟨"ch6", "13", .inForce, []⟩,
   ⟨"ch6", "14.1", .inForce, []⟩,
   ⟨"ch6", "14.2", .inForce, []⟩,
   ⟨"ch6", "15.1", .inForce, []⟩,
   ⟨"ch6", "15.2", .inForce, []⟩,
   ⟨"ch6", "15.3", .inForce, []⟩,
   ⟨"ch6", "16.1", .inForce, []⟩,
   ⟨"ch6", "16.2", .inForce, []⟩,
   ⟨"ch6", "16.3", .inForce, []⟩,
   ⟨"ch6", "16.4", .inForce, []⟩,
   ⟨"ch6", "16.5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"ch6", "17.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch6", "17.2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"ch6", "17.3", .inForce, []⟩,
   ⟨"ch6", "17.4", .inForce, []⟩,
   ⟨"ch6", "17.5", .inForce, []⟩,
   ⟨"ch6", "18.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"ch6", "18.2", .inForce, []⟩,
   ⟨"ch6", "18.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch6", "18.4", .inForce, []⟩,
   ⟨"ch6", "18.5", .inForce, []⟩,
   ⟨"ch6", "18.6", .inForce, []⟩,
   ⟨"ch6", "18.7", .inForce, []⟩,
   ⟨"ch6", "19", .inForce, []⟩,
   ⟨"ch6", "20.1", .inForce, []⟩,
   ⟨"ch6", "20.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"ch6", "20.3", .inForce, []⟩,
   ⟨"ch6", "21.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch6", "21.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"ch6", "21.3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch6", "21.4", .inForce, []⟩,
   ⟨"ch6", "21.5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch6", "21.6", .inForce, []⟩,
   ⟨"ch6", "22.1", .inForce, []⟩,
   ⟨"ch6", "22.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch6", "22.3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch6", "22.4", .inForce, [⟨"a", .inForce⟩, ⟨"a/iii", .inForce⟩]⟩,
   ⟨"ch7", "1.5", .inForce, []⟩,
   ⟨"ch7", "4.1", .inForce, []⟩,
   ⟨"ch7", "6.4", .inForce, []⟩,
   ⟨"ch7", "6.5", .inForce, []⟩,
   ⟨"ch7", "7.1", .inForce, []⟩,
   ⟨"ch7", "7.11", .inForce, []⟩,
   ⟨"ch7", "7.13", .inForce, []⟩,
   ⟨"ch7", "8.2", .inForce, []⟩,
   ⟨"ch7", "8.4", .inForce, []⟩,
   ⟨"ch7", "11.3", .inForce, []⟩,
   ⟨"ch7", "11.4", .inForce, []⟩]
def instr_223_sections_12 : List Section :=
  [⟨"ch7", "1.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"ch7", "1.2", .inForce, []⟩,
   ⟨"ch7", "1.3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/bb", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩]⟩,
   ⟨"ch7", "1.4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch7", "1.5", .inForce, []⟩,
   ⟨"ch7", "1.6", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"ch7", "1.7", .inForce, []⟩,
   ⟨"ch7", "1.8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"ch7", "2.1", .inForce, []⟩,
   ⟨"ch7", "2.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"ch7", "2.3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"ch7", "2.4", .inForce, []⟩,
   ⟨"ch7", "2.5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_223_sections_13 : List Section :=
  [⟨"ch7", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩, ⟨"3/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/e/i", .inForce⟩, ⟨"2/e/ii", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/f/i", .inForce⟩, ⟨"2/f/ii", .inForce⟩, ⟨"2/f/iii", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"ch7", "4.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"ch7", "4.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch7", "5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch7", "6.1", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch7", "6.2", .inForce, []⟩,
   ⟨"ch7", "6.3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"ch7", "6.4", .inForce, []⟩,
   ⟨"ch7", "6.5", .inForce, []⟩,
   ⟨"ch7", "6.6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩]⟩,
   ⟨"ch7", "7.1", .inForce, []⟩,
   ⟨"ch7", "7.2", .inForce, []⟩,
   ⟨"ch7", "7.3", .inForce, []⟩,
   ⟨"ch7", "7.4", .inForce, []⟩,
   ⟨"ch7", "7.5", .inForce, []⟩,
   ⟨"ch7", "7.6", .inForce, []⟩,
   ⟨"ch7", "7.7", .inForce, []⟩,
   ⟨"ch7", "7.8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"ch7", "7.9", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"v/a", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩]
def instr_223_sections_14 : List Section :=
  [⟨"ch7", "7.10", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"iii/d", .inForce⟩, ⟨"iii/e", .inForce⟩, ⟨"iii/f", .inForce⟩, ⟨"iii/g", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"iii/d", .inForce⟩, ⟨"iii/e", .inForce⟩, ⟨"iii/f", .inForce⟩, ⟨"iii/g", .inForce⟩, ⟨"iii/g/i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩]⟩,
   ⟨"ch7", "7.11", .inForce, []⟩,
   ⟨"ch7", "7.12", .inForce, []⟩,
   ⟨"ch7", "7.13", .inForce, []⟩,
   ⟨"ch7", "7.14", .inForce, []⟩,
   ⟨"ch7", "7.15", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch7", "7.16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch7", "7.17", .inForce, []⟩,
   ⟨"ch7", "8.1", .inForce, []⟩,
   ⟨"ch7", "8.2", .inForce, []⟩,
   ⟨"ch7", "8.3", .inForce, []⟩,
   ⟨"ch7", "8.4", .inForce, []⟩,
   ⟨"ch7", "9.1", .inForce, []⟩,
   ⟨"ch7", "9.2", .inForce, [⟨"5", .inForce⟩]⟩,
   ⟨"ch7", "9.3", .inForce, []⟩,
   ⟨"ch7", "9.4", .inForce, []⟩,
   ⟨"ch7", "9.5", .inForce, [⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"ch7", "9.6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩]⟩,
   ⟨"ch7", "9.7", .inForce, []⟩,
   ⟨"ch7", "9.8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch7", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"ch7", "11.1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"ch7", "11.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"ch7", "11.3", .inForce, []⟩,
   ⟨"ch7", "11.4", .inForce, []⟩,
   ⟨"ch7", "12.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩]⟩,
   ⟨"ch7", "12.2", .inForce, []⟩,
   ⟨"ch7", "12.3", .inForce, []⟩,
   ⟨"ch7", "13", .inForce, []⟩,
   ⟨"ch7", "14", .inForce, []⟩,
   ⟨"ch7", "15", .inForce, []⟩,
   ⟨"ch8", "1.2", .inForce, []⟩,
   ⟨"ch8", "1.3", .inForce, []⟩,
   ⟨"ch8", "2.2", .inForce, []⟩,
   ⟨"ch8", "2.5", .inForce, []⟩,
   ⟨"ch8", "4.3", .inForce, []⟩,
   ⟨"ch8", "5.1", .inForce, []⟩,
   ⟨"ch8", "5.3", .inForce, []⟩,
   ⟨"ch8", "7.1", .inForce, []⟩,
   ⟨"ch8", "7.3", .inForce, []⟩,
   ⟨"ch8", "7.5", .inForce, []⟩,
   ⟨"ch8", "7.7", .inForce, []⟩,
   ⟨"ch8", "9.2", .inForce, []⟩,
   ⟨"ch8", "10.2", .inForce, []⟩,
   ⟨"ch8", "11.1", .inForce, []⟩,
   ⟨"ch8", "11.2", .inForce, []⟩,
   ⟨"ch8", "11.3", .inForce, []⟩,
   ⟨"ch8", "12.1", .inForce, []⟩,
   ⟨"ch8", "13.2", .inForce, []⟩,
   ⟨"ch8", "15.1", .inForce, []⟩,
   ⟨"ch8", "15.3", .inForce, []⟩,
   ⟨"ch8", "16.1", .inForce, []⟩,
   ⟨"ch8", "16.2", .inForce, []⟩,
   ⟨"ch8", "17.2", .inForce, []⟩,
   ⟨"ch8", "19.2", .inForce, []⟩,
   ⟨"ch8", "19.3", .inForce, []⟩,
   ⟨"ch8", "19.4", .inForce, []⟩,
   ⟨"ch8", "20.3", .inForce, []⟩,
   ⟨"ch8", "22.1", .inForce, []⟩,
   ⟨"ch8", "24.2", .inForce, []⟩,
   ⟨"ch8", "26.1", .inForce, []⟩,
   ⟨"ch8", "26.3", .inForce, []⟩,
   ⟨"ch8", "26.4", .inForce, []⟩,
   ⟨"ch8", "27.2", .inForce, []⟩,
   ⟨"ch8", "28.5", .inForce, []⟩,
   ⟨"ch8", "28.6", .inForce, []⟩,
   ⟨"ch8", "28.7", .inForce, []⟩,
   ⟨"ch8", "28.9", .inForce, []⟩,
   ⟨"ch8", "29.3", .inForce, []⟩,
   ⟨"ch8", "29.4", .inForce, []⟩,
   ⟨"ch8", "31.2", .inForce, []⟩,
   ⟨"ch8", "32.2", .inForce, []⟩]
def instr_223_sections_15 : List Section :=
  [⟨"ch8", "1.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/d/i", .inForce⟩, ⟨"7/d/ii", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/e/i", .inForce⟩, ⟨"7/e/ii", .inForce⟩, ⟨"7/e/iii", .inForce⟩, ⟨"7/f", .inForce⟩, ⟨"7/f/i", .inForce⟩, ⟨"7/f/ii", .inForce⟩]⟩,
   ⟨"ch8", "1.2", .inForce, []⟩,
   ⟨"ch8", "1.3", .inForce, []⟩,
   ⟨"ch8", "1.4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch8", "1.5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"10", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"ch8", "2.1", .inForce, []⟩,
   ⟨"ch8", "2.2", .inForce, []⟩,
   ⟨"ch8", "2.3", .inForce, []⟩,
   ⟨"ch8", "2.4", .inForce, []⟩,
   ⟨"ch8", "2.5", .inForce, []⟩,
   ⟨"ch8", "3.1", .inForce, []⟩,
   ⟨"ch8", "3.2", .inForce, []⟩,
   ⟨"ch8", "3.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"ch8", "4.1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"ch8", "4.2", .inForce, []⟩,
   ⟨"ch8", "4.3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"ch8", "4.4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"ch8", "5.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"ch8", "5.2", .inForce, [⟨"j", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"ch8", "5.3", .inForce, [⟨"onwards", .inForce⟩]⟩,
   ⟨"ch8", "6.1", .inForce, []⟩,
   ⟨"ch8", "6.2", .inForce, []⟩,
   ⟨"ch8", "6.3", .inForce, []⟩,
   ⟨"ch8", "6.4", .inForce, []⟩,
   ⟨"ch8", "6.5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch8", "7.1", .inForce, []⟩,
   ⟨"ch8", "7.2", .inForce, []⟩,
   ⟨"ch8", "7.3", .inForce, []⟩,
   ⟨"ch8", "7.4", .inForce, []⟩,
   ⟨"ch8", "7.5", .inForce, []⟩,
   ⟨"ch8", "7.6", .inForce, []⟩,
   ⟨"ch8", "7.7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"ch8", "7.8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch8", "8.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"iv/a", .inForce⟩, ⟨"iv/b", .inForce⟩, ⟨"iv/c", .inForce⟩, ⟨"iv/d", .inForce⟩, ⟨"iv/e", .inForce⟩, ⟨"iv/f", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"ch8", "8.2", .inForce, []⟩,
   ⟨"ch8", "8.3", .inForce, []⟩,
   ⟨"ch8", "9.1", .inForce, []⟩,
   ⟨"ch8", "9.2", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"ch8", "10.1", .inForce, []⟩,
   ⟨"ch8", "10.2", .inForce, []⟩,
   ⟨"ch8", "10.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch8", "10.4", .inForce, []⟩,
   ⟨"ch8", "11.1", .inForce, []⟩,
   ⟨"ch8", "11.2", .inForce, []⟩,
   ⟨"ch8", "11.3", .inForce, []⟩,
   ⟨"ch8", "11.4", .inForce, []⟩,
   ⟨"ch8", "11.5", .inForce, []⟩,
   ⟨"ch8", "11.6", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"ch8", "12.1", .inForce, []⟩,
   ⟨"ch8", "12.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩]⟩,
   ⟨"ch8", "12.3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"ch8", "13.1", .inForce, []⟩,
   ⟨"ch8", "13.2", .inForce, []⟩,
   ⟨"ch8", "14", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch8", "15.1", .inForce, []⟩,
   ⟨"ch8", "15.2", .inForce, []⟩,
   ⟨"ch8", "15.3", .inForce, []⟩,
   ⟨"ch8", "15.4", .inForce, []⟩,
   ⟨"ch8", "16.1", .inForce, []⟩,
   ⟨"ch8", "16.2", .inForce, []⟩,
   ⟨"ch8", "17.1", .inForce, []⟩,
   ⟨"ch8", "17.2", .inForce, []⟩,
   ⟨"ch8", "18.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"ch8", "18.2", .inForce, []⟩]
def instr_223_sections_16 : List Section :=
  [⟨"ch8", "19.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"ch8", "19.2", .inForce, []⟩,
   ⟨"ch8", "19.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch8", "19.4", .inForce, []⟩,
   ⟨"ch8", "19.5", .inForce, []⟩,
   ⟨"ch8", "20.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/b/i", .inForce⟩, ⟨"7/b/ii", .inForce⟩, ⟨"8", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch8", "20.2", .inForce, [⟨"i", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch8", "20.3", .inForce, []⟩,
   ⟨"ch8", "21.1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"ch8", "21.2", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"ch8", "22.1", .inForce, []⟩,
   ⟨"ch8", "22.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch8", "22.3", .inForce, [⟨"i", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch8", "24.1", .inForce, []⟩,
   ⟨"ch8", "24.2", .inForce, []⟩,
   ⟨"ch8", "25.1", .inForce, []⟩,
   ⟨"ch8", "25.2", .inForce, []⟩,
   ⟨"ch8", "25.3", .inForce, []⟩,
   ⟨"ch8", "26.1", .inForce, []⟩,
   ⟨"ch8", "26.2", .inForce, []⟩,
   ⟨"ch8", "26.3", .inForce, []⟩,
   ⟨"ch8", "26.4", .inForce, []⟩,
   ⟨"ch8", "27.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch8", "27.2", .inForce, []⟩,
   ⟨"ch8", "27.3", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"ch8", "28.1", .inForce, []⟩,
   ⟨"ch8", "28.2", .inForce, []⟩,
   ⟨"ch8", "28.3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"ch8", "28.4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch8", "28.5", .inForce, []⟩,
   ⟨"ch8", "28.6", .inForce, []⟩,
   ⟨"ch8", "28.7", .inForce, []⟩,
   ⟨"ch8", "28.8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch8", "28.9", .inForce, []⟩,
   ⟨"ch8", "29.1", .inForce, []⟩,
   ⟨"ch8", "29.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"ch8", "29.3", .inForce, []⟩,
   ⟨"ch8", "29.4", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"ch8", "30", .inForce, []⟩,
   ⟨"ch8", "31.1", .inForce, []⟩,
   ⟨"ch8", "31.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"ch8", "32.1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"ch8", "32.2", .inForce, []⟩,
   ⟨"ch8", "32.3", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_223_sections_17 : List Section :=
  [⟨"ch8", "33.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"ch8", "33.2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/iv/a", .inForce⟩, ⟨"1/iv/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iii/a", .inForce⟩, ⟨"3/iii/b", .inForce⟩, ⟨"3/iii/c", .inForce⟩, ⟨"3/iii/d", .inForce⟩]⟩,
   ⟨"ch8", "33.3", .inForce, []⟩]
def instr_223_sections_18 : List Section :=
  [⟨"ch8", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"da", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"m/i", .inForce⟩, ⟨"m/ii", .inForce⟩, ⟨"m/iii", .inForce⟩, ⟨"m/iv", .inForce⟩, ⟨"m/v", .inForce⟩, ⟨"m/va", .inForce⟩, ⟨"m/vi", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/ba", .inForce⟩, ⟨"4/ba/i", .inForce⟩, ⟨"4/ba/ii", .inForce⟩, ⟨"4/ba/iii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/aa", .inForce⟩, ⟨"4/aa/i", .inForce⟩, ⟨"4/aa/ii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/a/iii", .inForce⟩, ⟨"4/a/iv", .inForce⟩, ⟨"4/a/v", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/a/iii", .inForce⟩, ⟨"4/a/iv", .inForce⟩, ⟨"4/a/v", .inForce⟩, ⟨"4/a/vi", .inForce⟩, ⟨"4/a/vii", .inForce⟩, ⟨"4/a/viii", .inForce⟩, ⟨"4/a/ix", .inForce⟩, ⟨"4/a/x", .inForce⟩, ⟨"4/a/xi", .inForce⟩, ⟨"4/a/xii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/b/iv", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/c/i", .inForce⟩, ⟨"4/c/ii", .inForce⟩, ⟨"4/c/iii", .inForce⟩, ⟨"4/c/iv", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/iii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/d/vii", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/cc", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/aa", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"4/bb", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/c/i", .inForce⟩, ⟨"4/c/ii", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"ch8", "35.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch8", "35.2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩]⟩,
   ⟨"ch8", "35.3", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"ch8", "36", .inForce, []⟩,
   ⟨"ch9", "1.3", .inForce, []⟩,
   ⟨"ch9", "1.7", .inForce, []⟩,
   ⟨"ch9", "3.1", .inForce, []⟩,
   ⟨"ch9", "3.3", .inForce, []⟩,
   ⟨"ch9", "3.5", .inForce, []⟩,
   ⟨"ch9", "3.6", .inForce, []⟩,
   ⟨"ch9", "3.7", .inForce, []⟩,
   ⟨"ch9", "4.3", .inForce, []⟩,
   ⟨"ch9", "5.5", .inForce, []⟩,
   ⟨"ch9", "9.5", .inForce, []⟩,
   ⟨"ch9", "10.1", .inForce, []⟩,
   ⟨"ch9", "1.1", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"ch9", "1.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"ch9", "1.3", .inForce, []⟩,
   ⟨"ch9", "1.4", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"ch9", "1.5", .inForce, []⟩]
def instr_223_sections_19 : List Section :=
  [⟨"ch9", "1.6", .inForce, []⟩,
   ⟨"ch9", "1.7", .inForce, []⟩,
   ⟨"ch9", "1.8", .inForce, []⟩,
   ⟨"ch9", "2.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch9", "2.2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"ch9", "2.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch9", "3.1", .inForce, []⟩,
   ⟨"ch9", "3.2", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"ch9", "3.3", .inForce, []⟩,
   ⟨"ch9", "3.4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch9", "3.5", .inForce, []⟩,
   ⟨"ch9", "3.6", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"ch9", "3.7", .inForce, []⟩,
   ⟨"ch9", "3.8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/ii", .inForce⟩]⟩,
   ⟨"ch9", "4.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"iv/a", .inForce⟩, ⟨"iv/b", .inForce⟩, ⟨"iv/c", .inForce⟩, ⟨"iv/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch9", "4.2", .inForce, []⟩,
   ⟨"ch9", "4.3", .inForce, []⟩,
   ⟨"ch9", "4.4", .inForce, []⟩,
   ⟨"ch9", "4.5", .inForce, []⟩,
   ⟨"ch9", "4.6", .inForce, []⟩,
   ⟨"ch9", "4.7", .inForce, []⟩,
   ⟨"ch9", "5.1", .inForce, []⟩,
   ⟨"ch9", "5.2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"ch9", "5.3", .inForce, []⟩,
   ⟨"ch9", "5.4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"ch9", "5.5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch9", "6.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch9", "6.2", .inForce, []⟩,
   ⟨"ch9", "6.3", .inForce, []⟩,
   ⟨"ch9", "6.4", .inForce, [⟨"ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch9", "6.5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"v/a", .inForce⟩, ⟨"v/b", .inForce⟩, ⟨"v/c", .inForce⟩, ⟨"v/d", .inForce⟩]⟩,
   ⟨"ch9", "6.6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"ch9", "6.7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/a", .inForce⟩, ⟨"1/i/b", .inForce⟩, ⟨"1/i/c", .inForce⟩, ⟨"1/i/d", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/i", .inForce⟩]⟩,
   ⟨"ch9", "6.8", .inForce, []⟩,
   ⟨"ch9", "7.1", .inForce, [⟨"b", .inForce⟩, ⟨"a", .inForce⟩]⟩,
   ⟨"ch9", "7.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch9", "7.3", .inForce, []⟩,
   ⟨"ch9", "8.1", .inForce, []⟩,
   ⟨"ch9", "8.2", .inForce, []⟩,
   ⟨"ch9", "8.3", .inForce, []⟩,
   ⟨"ch9", "9.1", .inForce, []⟩,
   ⟨"ch9", "9.2", .inForce, []⟩,
   ⟨"ch9", "9.3", .inForce, []⟩,
   ⟨"ch9", "9.4", .inForce, []⟩,
   ⟨"ch9", "9.5", .inForce, []⟩,
   ⟨"ch9", "10.1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"ch9", "10.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"ch9", "10.3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"ch9", "10.4", .inForce, []⟩,
   ⟨"ch9", "10.5", .inForce, []⟩,
   ⟨"ch9", "10.6", .inForce, []⟩,
   ⟨"ch9", "10.7", .inForce, []⟩,
   ⟨"ch9", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"ch10", "1.3", .inForce, []⟩,
   ⟨"ch10", "2.2", .inForce, []⟩,
   ⟨"ch10", "6.2", .inForce, []⟩,
   ⟨"ch10", "6.3", .inForce, []⟩]
def instr_223_sections_20 : List Section :=
  [⟨"ch10", "1.1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .omitted⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch10", "1.2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"ch10", "1.3", .inForce, []⟩,
   ⟨"ch10", "2.1", .inForce, []⟩,
   ⟨"ch10", "2.2", .inForce, []⟩,
   ⟨"ch10", "2.3", .inForce, []⟩,
   ⟨"ch10", "3", .inForce, []⟩,
   ⟨"ch10", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"ch10", "5.1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/e/i", .inForce⟩, ⟨"2/e/ii", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"ch10", "5.2", .inForce, []⟩,
   ⟨"ch10", "5.3", .inForce, []⟩,
   ⟨"ch10", "5.4", .inForce, []⟩,
   ⟨"ch10", "6.1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"ch10", "6.2", .inForce, []⟩,
   ⟨"ch10", "6.3", .inForce, [⟨"s", .inForce⟩, ⟨"s", .inForce⟩, ⟨"s", .inForce⟩, ⟨"s", .inForce⟩, ⟨"s", .inForce⟩, ⟨"s", .inForce⟩, ⟨"s", .inForce⟩, ⟨"s", .inForce⟩, ⟨"s", .inForce⟩, ⟨"s", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"s", .inForce⟩, ⟨"s", .inForce⟩]⟩]
def instr_223_sections : List Section :=
  instr_223_sections_0 ++ (instr_223_sections_1 ++ (instr_223_sections_2 ++ (instr_223_sections_3 ++ (instr_223_sections_4 ++ (instr_223_sections_5 ++ (instr_223_sections_6 ++ (instr_223_sections_7 ++ (instr_223_sections_8 ++ (instr_223_sections_9 ++ (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20))))))))))))))))))))
def instr_223_defs : List String :=
  []
def instr_223_internalRefs : List InternalRef :=
  []
def instr_223_externalRefs_0 : List (String × String × Nat) :=
  [("ch1:1.1", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.2", "ORD-II-2001", 681), ("ch1:1.2", "ACT-LXXI-1973", 151), ("ch1:1.2", "ACT-LXXI-1973", 151), ("ch2:1.2", "the Constitution", 962), ("ch2:2.4", "ACT-LXXI-1973", 151), ("ch2:2.5", "the Constitution", 962), ("ch2:2.5", "the Constitution", 962), ("ch2:2.7", "Civil Servants Ordinance, 1973", 962), ("ch2:2.9", "Civil Servants Ordinance, 1973", 962), ("ch2:2.11", "ACT-LXXI-1973", 151), ("ch2:2.13", "ACT-LXXI-1973", 151), ("ch2:2.15", "ACT-LXXI-1973", 151), ("ch2:3.1", "ACT-LXXI-1973", 151), ("ch2:3.1", "ACT-LXXI-1973", 151), ("ch2:3.1", "ACT-LXXI-1973", 151), ("ch2:3.2", "Removal from Service (Special Powers) Ordinance, 2000", 962), ("ch2:4.10", "the Constitution", 962), ("ch3:1.5", "ACT-XIX-1974", 369), ("ch3:2.1", "ACT-LXXI-1973", 151), ("ch3:2.3", "ACT-LXXI-1973", 151), ("ch3:2.5", "ORD-XLV-1977", 826), ("ch3:4.4", "ACT-LXXI-1973", 151), ("ch3:4.6", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch3:4.11", "ACT-XXXV-2020", 640), ("ch3:4.11", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch3:4.11", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch3:4.11", "the Constitution", 962), ("ch3:4.11", "the Constitution", 962), ("ch3:4.11", "the Constitution", 962), ("ch3:4.11", "ACT-XLV-1860", 399), ("ch3:4.11", "ACT-XXXIII-2017", 620), ("ch3:4.11", "ORD-XL-1981", 811), ("ch3:4.11", "ORD-XL-1981", 811), ("ch3:4.11", "ORD-XL-1981", 811), ("ch3:4.11", "ORD-XL-1981", 811), ("ch3:4.11", "ORD-XL-1981", 811), ("ch3:6.1", "ORD-XLV-1977", 826), ("ch3:6.1", "ORD-XLV-1977", 826), ("ch3:6.1", "ORD-XLV-1977", 826), ("ch3:6.1", "ACT-II-1951", 33), ("ch3:6.1", "ACT-II-1951", 33), ("ch3:6.1", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch3:6.2", "FPSC Ordinance, 1977", 962), ("ch3:6.2", "Public Service Commission Ordinance, 1977", 962), ("ch3:6.2", "Companies Act 1984", 962), ("ch3:6.2", "the Constitution", 962), ("ch3:6.2", "the Constitution", 962), ("ch3:6.4", "ACT-LXXI-1973", 151), ("ch3:6.4", "Public Service Commission Ordinance, 1977", 962), ("ch3:6.4", "ACT-LXXI-1973", 151), ("ch3:6.5", "ORD-XLV-1977", 826), ("ch3:6.5", "ORD-XLV-1977", 826)]
def instr_223_externalRefs_1 : List (String × String × Nat) :=
  [("ch3:6.5", "ORD-XLV-1977", 826), ("ch3:6.5", "ACT-XLV-1860", 399), ("ch3:6.5", "ORD-XLV-1977", 826), ("ch3:6.5", "ORD-XLV-1977", 826), ("ch3:7.1", "Federal Public Service Commission Act, 1973", 962), ("ch3:7.1", "Laws (Continuance in Force) Order, 1977", 962), ("ch3:7.1", "Federal Public Service Commission (Amendment) Act, 2006", 962), ("ch3:7.1", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch3:7.1", "ORD-XLV-1977", 826), ("ch3:7.1", "ORD-XLV-1977", 826), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2007", 962), ("ch3:7.1", "the Constitution", 962), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2007", 962), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2009", 962), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2009", 962), ("ch3:7.1", "the Constitution", 962), ("ch3:7.2", "Federal Public Service Commission (Composition and Condition of Service) Regulations, 1978", 962), ("ch3:7.2", "ORD-XLV-1977", 826), ("ch3:7.2", "ORD-XLV-1977", 826), ("ch3:7.3", "ORD-XLV-1977", 826), ("ch3:7.3", "ACT-LXXI-1973", 151), ("ch3:7.4", "ORD-XLV-1977", 826), ("ch3:7.4", "ORD-XLV-1977", 826), ("ch3:7.5", "ORD-XLV-1977", 826), ("ch3:8.2", "ACT-LXXI-1973", 151), ("ch3:8.3", "ACT-LXXI-1973", 151), ("ch3:8.3", "ACT-LXXI-1973", 151), ("ch3:8.3", "Service (Special Powers) Ordinance 2000", 962), ("ch3:8.3", "Removal from Service (Special Powers) Ordinance 2000", 962), ("ch3:9.11", "ACT-LXXI-1973", 151), ("ch3:9.11", "ACT-LXXI-1973", 151), ("ch4:1.1", "ACT-LXXI-1973", 151), ("ch4:1.1", "ACT-XXV-1934", 550), ("ch4:1.1", "ACT-VIII-1923", 244), ("ch4:1.1", "the Constitution", 962), ("ch4:1.1", "the Constitution", 962), ("ch4:1.1", "the Constitution", 962), ("ch4:1.1", "ACT-XII-1966", 308), ("ch4:1.1", "ACT-II-1969", 37), ("ch4:1.1", "ACT-LXX-1973", 150), ("ch4:1.1", "Civil Servants Ordinance, 1973", 962), ("ch4:1.2", "ACT-LXXI-1973", 151), ("ch4:1.2", "ACT-LXXI-1973", 151), ("ch4:1.4", "ACT-LXXI-1973", 151), ("ch4:2.1", "ACT-LXXI-1973", 151), ("ch4:2.2", "FPSC Ordinance, 1977", 962), ("ch4:2.2", "ACT-LXXI-1973", 151), ("ch4:2.3", "ACT-LXXI-1973", 151), ("ch4:4.1", "ACT-LXXI-1973", 151), ("ch4:4.1", "ACT-LXXI-1973", 151), ("ch4:5.1", "ACT-LXXI-1973", 151), ("ch4:5.3", "ACT-LXXI-1973", 151), ("ch4:9.1", "ACT-LXXI-1973", 151), ("ch5:1", "ACT-LXXI-1973", 151), ("ch5:4.1", "ACT-LXXI-1973", 151), ("ch5:4.1", "ACT-LXXI-1973", 151), ("ch6:1.10", "ACT-LXXI-1973", 151), ("ch6:2.1", "ACT-LXXI-1973", 151), ("ch6:3.1", "the Constitution", 962), ("ch6:7.1", "the Constitution", 962), ("ch6:8.4", "ACT-LXXI-1973", 151), ("ch6:9.1", "ACT-LXXI-1973", 151), ("ch6:12.3", "ACT-LXXI-1973", 151), ("ch6:12.3", "the Constitution", 962), ("ch6:12.3", "the Constitution", 962), ("ch6:12.3", "the Constitution", 962), ("ch6:12.3", "the Constitution", 962), ("ch6:12.5", "ACT-LXXI-1973", 151), ("ch6:12.5", "ACT-LXXI-1973", 151), ("ch6:12.5", "ACT-LXXI-1973", 151), ("ch6:12.5", "the Constitution", 962)]
def instr_223_externalRefs_2 : List (String × String × Nat) :=
  [("ch6:12.5", "the Constitution", 962), ("ch6:12.5", "the Constitution", 962), ("ch6:12.5", "ACT-LXXI-1973", 151), ("ch6:12.5", "ACT-LXXI-1973", 151), ("ch7:1.1", "ACT-LXXI-1973", 151), ("ch7:1.1", "ACT-LXXI-1973", 151), ("ch7:1.2", "ACT-LXXI-1973", 151), ("ch7:1.2", "ACT-LXXI-1973", 151), ("ch7:1.2", "Civil Servants Ordinance, 1973", 962), ("ch7:1.2", "ACT-LXXI-1973", 151), ("ch7:1.3", "ACT-LXXI-1973", 151), ("ch7:1.6", "ACT-LXXI-1973", 151), ("ch7:1.6", "ACT-LXXI-1973", 151), ("ch7:1.6", "ACT-LXXI-1973", 151), ("ch7:2.3", "ACT-LXXI-1973", 151), ("ch7:2.3", "Removal from Service (Special Powers) Ordinance, 2000", 962), ("ch7:3", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch7:3", "ACT-LXXI-1973", 151), ("ch7:3", "ORD-XVIII-1999", 848), ("ch7:3", "ORD-XVIII-1999", 848), ("ch7:3", "National Reconciliation Ordinance, 2007", 962), ("ch7:3", "ORD-XVIII-1999", 848), ("ch7:6.3", "ACT-LXXI-1973", 151), ("ch7:6.3", "ACT-LXXI-1973", 151), ("ch7:6.3", "ACT-LXXI-1973", 151), ("ch7:6.3", "ACT-LXXI-1973", 151), ("ch7:6.3", "ACT-LXXI-1973", 151), ("ch7:6.3", "ACT-LXXI-1973", 151), ("ch7:7.16", "ACT-LXXI-1973", 151), ("ch7:10", "ORD-XCIX-2002", 781), ("ch7:10", "ORD-XCIX-2002", 781), ("ch7:10", "National School of Public Policy Service Regulations, 2014", 962), ("ch7:12.3", "the Constitution", 962), ("ch7:12.3", "the Constitution", 962), ("ch7:14", "ACT-LXXI-1973", 151), ("ch8:1.1", "the Constitution", 962), ("ch8:1.1", "Government of India Act, 1919", 962), ("ch8:1.1", "Government of India Act, 1935", 962), ("ch8:1.1", "Government of India Act, 1935", 962), ("ch8:1.1", "Government of India Act, 1935", 962), ("ch8:1.1", "Cooperative Societies Act, 1912", 962), ("ch8:1.1", "Cooperative Societies Act, 1912", 962), ("ch8:1.1", "Trade Union Act, 1926", 962), ("ch8:2.4", "the Constitution", 962), ("ch8:4.3", "ACT-VII-1947", 222), ("ch8:6.1", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("ch8:9.2", "ACT-XIX-1923", 358), ("ch8:12.2", "ACT-LIII-1952", 129), ("ch8:12.2", "ACT-LIII-1952", 129), ("ch8:12.2", "ACT-LIII-1952", 129), ("ch8:19.1", "the Constitution", 962), ("ch8:19.5", "Marriages (Prohibition of Wasteful Expenses) Act, 1997", 962), ("ch8:20.1", "ACT-V-1908", 165), ("ch8:20.1", "ACT-XLV-1860", 399), ("ch8:20.1", "ACT-XLV-1860", 399), ("ch8:25.2", "ACT-LXXI-1973", 151), ("ch8:25.2", "ACT-LXXI-1973", 151), ("ch8:28.1", "PO-4-1979", 959), ("ch8:28.7", "the Constitution", 962), ("ch8:29.2", "Sindh Maintenance of Public Safety Act, 1948", 962), ("ch8:31.1", "ACT-XLV-1860", 399), ("ch8:31.1", "ACT-XLV-1860", 399), ("ch8:31.1", "ACT-XLV-1860", 399), ("ch8:31.1", "ACT-XLV-1860", 399), ("ch8:31.1", "ACT-XLV-1860", 399), ("ch8:31.1", "ACT-XLV-1860", 399), ("ch8:31.1", "ACT-V-1898", 164), ("ch8:31.1", "ACT-XLV-1860", 399), ("ch8:31.1", "ACT-V-1898", 164), ("ch8:32.2", "ACT-V-1898", 164), ("ch8:32.2", "ACT-XLV-1860", 399), ("ch8:32.3", "ACT-V-1898", 164), ("ch8:32.3", "ACT-V-1898", 164), ("ch8:32.3", "ACT-V-1898", 164), ("ch8:33.1", "ACT-VIII-1975", 248), ("ch8:33.1", "ACT-V-1898", 164), ("ch8:33.1", "ACT-V-1861", 161), ("ch8:33.1", "ACT-XLV-1860", 399), ("ch8:33.1", "Special Police and Provincial Police (Amalgamation) Order, 1962", 962), ("ch8:33.1", "ACT-V-1861", 161), ("ch8:33.1", "FIA (Amendment) Ordinance 2002", 962)]
def instr_223_externalRefs_3 : List (String × String × Nat) :=
  [("ch8:33.1", "ACT-V-1861", 161), ("ch8:33.1", "Pakistan Special Police Establishment Ordinance, 1948", 962), ("ch8:33.1", "Special Police and Provincial Police (Amalgamation) Order, 1962", 962), ("ch8:33.1", "ACT-XLV-1860", 399), ("ch8:33.1", "ACT-XXXI-1946", 598), ("ch8:33.1", "ACT-II-1947", 32), ("ch8:33.1", "ACT-VII-1947", 222), ("ch8:33.1", "ACT-XXXIX-1950", 631), ("ch8:33.1", "ORD-LVII-1962", 726), ("ch8:33.1", "ORD-XX-1965", 855), ("ch8:33.1", "ACT-IV-1969", 87), ("ch8:33.1", "Foreign Exchange Repatriation Regulation, 1972", 962), ("ch8:33.1", "Foreign Assets (Declaration) Regulation 1972", 962), ("ch8:33.1", "ACT-LXVIII-1973", 148), ("ch8:33.1", "ACT-XIX-1974", 369), ("ch8:33.1", "ACT-XX-1974", 487), ("ch8:33.1", "ACT-XXXI-1976", 603), ("ch8:33.1", "ORD-XVIII-1979", 846), ("ch8:33.1", "Pakistan (Control) Ordinance, 1981", 962), ("ch8:33.1", "ACT-XXVII-1997", 571), ("ch8:33.1", "Prevention & Control of Human Trafficking Ordinance 2002", 962), ("ch8:33.1", "ACT-XVII-1996", 454), ("ch8:33.1", "National Database and Registration Authority Ordinance, 2002", 962), ("ch8:33.1", "Electronic Transmission Ordinance, 2002", 962), ("ch8:33.1", "ORD-XXXIV-1962", 923), ("ch8:33.1", "ACT-IX-1910", 107), ("ch8:34", "Companies Ordinance 1984", 962), ("ch8:34", "ACT-V-1898", 164), ("ch8:34", "National Accountability Bureau (Amendment) Ordinance, 2001", 962), ("ch8:34", "ORD-VII-1970", 764), ("ch8:34", "ACT-XXXIX-1952", 632), ("ch8:34", "National Accountability Bureau (Amendment) Ordinance, 2001", 962), ("ch8:34", "ACT-XLV-1860", 399), ("ch8:34", "ACT-XLV-1860", 399), ("ch8:34", "ACT-XLV-1860", 399), ("ch8:34", "ACT-XLV-1860", 399), ("ch8:34", "ACT-V-1908", 165), ("ch8:34", "ACT-XLV-1860", 399), ("ch8:34", "ACT-XLV-1860", 399), ("ch8:34", "ACT-XLV-1860", 399), ("ch8:34", "Code of Criminal Procedure, 1898", 962), ("ch8:34", "PO-X-1984", 961), ("ch8:34", "ACT-LXXI-1973", 151), ("ch8:34", "ACT-XLV-1860", 399), ("ch8:34", "National Accountability Bureau (Second Amendment) Ordinance, 2000", 962), ("ch8:34", "Ehtesab Act, 1997", 962), ("ch8:34", "Ehtesab Act 1997", 962), ("ch8:34", "Ehtesab act, 1997", 962), ("ch8:34", "ACT-XLV-1860", 399), ("ch8:34", "ACT-XLV-1860", 399), ("ch8:35.1", "ACT-LXXI-1973", 151), ("ch8:35.1", "ACT-LXXI-1973", 151), ("ch8:35.1", "ACT-LXXI-1973", 151), ("ch8:35.2", "ACT-LXXI-1973", 151), ("ch8:35.2", "ACT-LXXI-1973", 151), ("ch8:35.2", "ACT-LXXI-1973", 151), ("ch8:35.2", "Essential Services Maintenance Act 1952", 962), ("ch8:36", "Removal from Service (Special Powers) Ordinance, 2000", 962), ("ch8:36", "Service (Special Powers) Ordinance, 2000", 962), ("ch9:1.1", "ACT-LXXI-1973", 151), ("ch9:1.1", "ACT-LXXI-1973", 151), ("ch9:1.4", "Essential Services (Maintenance) Act, 1952", 962), ("ch9:5.4", "ACT-LXXI-1973", 151), ("ch9:5.4", "ACT-LXXI-1973", 151), ("ch9:6.1", "ACT-XII-1966", 308), ("ch9:6.1", "the Constitution", 962), ("ch9:6.2", "ACT-XII-1966", 308), ("ch9:8.2", "ACT-LXXI-1973", 151), ("ch9:8.2", "ACT-LXXI-1973", 151), ("ch9:10.4", "ACT-LXXI-1973", 151), ("ch9:10.4", "ACT-LXXI-1973", 151), ("ch9:10.7", "ACT-LIII-1952", 129), ("ch10:1.1", "ACT-LXXI-1973", 151), ("ch10:1.1", "ACT-LXXI-1973", 151), ("ch10:1.2", "Removal from Service (Special Powers) Ordinance, 2000", 962), ("ch10:4", "ACT-LXX-1973", 150), ("ch10:4", "ACT-LXXI-1973", 151)]
def instr_223_externalRefs_4 : List (String × String × Nat) :=
  [("ch10:4", "Civil Servants Ordinance, 1973", 962), ("ch10:4", "ACT-V-1908", 165), ("ch10:4", "ACT-IX-1908", 106), ("ch10:4", "ACT-IX-1908", 106), ("ch10:4", "Service Tribunals Ordinance, 1973", 962), ("ch10:5.1", "ACT-LXX-1973", 150), ("ch10:5.1", "ACT-LXX-1973", 150), ("ch10:6.1", "ACT-LXX-1973", 150), ("ch10:6.3", "ACT-XLV-1860", 399), ("ch10:6.3", "(Validation of Rules) Ordinance, 2001", 962), ("ch10:6.3", "ACT-XLV-1860", 399), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "ACT-LXXI-1973", 151), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "(Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "ACT-LXXI-1973", 151), ("ch10:6.3", "(Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "Commission Ordinance, 1977", 962), ("ch10:6.3", "Tribunals Act, 1973", 962)]
def instr_223_externalRefs : List (String × String × Nat) :=
  instr_223_externalRefs_0 ++ (instr_223_externalRefs_1 ++ (instr_223_externalRefs_2 ++ (instr_223_externalRefs_3 ++ (instr_223_externalRefs_4))))
def instr_223_defRefs : List (String × String × Nat) :=
  []
def instr_223 : Instr :=
  { code := "PK-UNDATED-ESTACODE",
    title := "Estacode",
    year := 0,
    sections := instr_223_sections,
    defs := instr_223_defs,
    internalRefs := instr_223_internalRefs,
    externalRefs := instr_223_externalRefs,
    defRefs := instr_223_defRefs }
theorem instr_223_missing_sec : internalMissingSectionFaults instr_223 = [] := by decide +kernel
theorem instr_223_omitted_sec : internalOmittedSectionFaults instr_223 = [] := by decide +kernel
theorem instr_223_missing_sub : internalMissingSubFaults instr_223 = [] := by decide +kernel
theorem instr_223_omitted_sub : internalOmittedSubFaults instr_223 = [] := by decide +kernel
def instr_223_external_expected_0 : List (String × String) :=
  [("ch1:1.1", "the Constitution of the Islamic Republic of Pakistan, 1973"), ("ch1:1.1", "the Constitution"), ("ch1:1.1", "the Constitution"), ("ch1:1.1", "the Constitution"), ("ch1:1.1", "the Constitution"), ("ch1:1.1", "the Constitution"), ("ch1:1.1", "the Constitution"), ("ch2:1.2", "the Constitution"), ("ch2:2.5", "the Constitution"), ("ch2:2.5", "the Constitution"), ("ch2:2.7", "Civil Servants Ordinance, 1973"), ("ch2:2.9", "Civil Servants Ordinance, 1973"), ("ch2:3.2", "Removal from Service (Special Powers) Ordinance, 2000"), ("ch2:4.10", "the Constitution"), ("ch3:4.6", "the Constitution of the Islamic Republic of Pakistan"), ("ch3:4.11", "the Constitution of the Islamic Republic of Pakistan"), ("ch3:4.11", "the Constitution of the Islamic Republic of Pakistan"), ("ch3:4.11", "the Constitution"), ("ch3:4.11", "the Constitution"), ("ch3:4.11", "the Constitution"), ("ch3:6.1", "the Constitution of the Islamic Republic of Pakistan"), ("ch3:6.2", "FPSC Ordinance, 1977"), ("ch3:6.2", "Public Service Commission Ordinance, 1977"), ("ch3:6.2", "Companies Act 1984"), ("ch3:6.2", "the Constitution"), ("ch3:6.2", "the Constitution"), ("ch3:6.4", "Public Service Commission Ordinance, 1977")]
theorem instr_223_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_223_externalRefs_0, []⟩ = instr_223_external_expected_0 := by decide +kernel
def instr_223_external_expected_1 : List (String × String) :=
  [("ch3:7.1", "Federal Public Service Commission Act, 1973"), ("ch3:7.1", "Laws (Continuance in Force) Order, 1977"), ("ch3:7.1", "Federal Public Service Commission (Amendment) Act, 2006"), ("ch3:7.1", "the Constitution of the Islamic Republic of Pakistan"), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2007"), ("ch3:7.1", "the Constitution"), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2007"), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2009"), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2009"), ("ch3:7.1", "the Constitution"), ("ch3:7.2", "Federal Public Service Commission (Composition and Condition of Service) Regulations, 1978"), ("ch3:8.3", "Service (Special Powers) Ordinance 2000"), ("ch3:8.3", "Removal from Service (Special Powers) Ordinance 2000"), ("ch4:1.1", "the Constitution"), ("ch4:1.1", "the Constitution"), ("ch4:1.1", "the Constitution"), ("ch4:1.1", "Civil Servants Ordinance, 1973"), ("ch4:2.2", "FPSC Ordinance, 1977"), ("ch6:3.1", "the Constitution"), ("ch6:7.1", "the Constitution"), ("ch6:12.3", "the Constitution"), ("ch6:12.3", "the Constitution"), ("ch6:12.3", "the Constitution"), ("ch6:12.3", "the Constitution"), ("ch6:12.5", "the Constitution")]
theorem instr_223_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_223_externalRefs_1, []⟩ = instr_223_external_expected_1 := by decide +kernel
def instr_223_external_expected_2 : List (String × String) :=
  [("ch6:12.5", "the Constitution"), ("ch6:12.5", "the Constitution"), ("ch7:1.2", "Civil Servants Ordinance, 1973"), ("ch7:2.3", "Removal from Service (Special Powers) Ordinance, 2000"), ("ch7:3", "the Constitution of the Islamic Republic of Pakistan"), ("ch7:3", "National Reconciliation Ordinance, 2007"), ("ch7:10", "National School of Public Policy Service Regulations, 2014"), ("ch7:12.3", "the Constitution"), ("ch7:12.3", "the Constitution"), ("ch8:1.1", "the Constitution"), ("ch8:1.1", "Government of India Act, 1919"), ("ch8:1.1", "Government of India Act, 1935"), ("ch8:1.1", "Government of India Act, 1935"), ("ch8:1.1", "Government of India Act, 1935"), ("ch8:1.1", "Cooperative Societies Act, 1912"), ("ch8:1.1", "Cooperative Societies Act, 1912"), ("ch8:1.1", "Trade Union Act, 1926"), ("ch8:2.4", "the Constitution"), ("ch8:6.1", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("ch8:19.1", "the Constitution"), ("ch8:19.5", "Marriages (Prohibition of Wasteful Expenses) Act, 1997"), ("ch8:28.7", "the Constitution"), ("ch8:29.2", "Sindh Maintenance of Public Safety Act, 1948"), ("ch8:33.1", "Special Police and Provincial Police (Amalgamation) Order, 1962"), ("ch8:33.1", "FIA (Amendment) Ordinance 2002")]
theorem instr_223_external_2 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_223_externalRefs_2, []⟩ = instr_223_external_expected_2 := by decide +kernel
def instr_223_external_expected_3 : List (String × String) :=
  [("ch8:33.1", "Pakistan Special Police Establishment Ordinance, 1948"), ("ch8:33.1", "Special Police and Provincial Police (Amalgamation) Order, 1962"), ("ch8:33.1", "Foreign Exchange Repatriation Regulation, 1972"), ("ch8:33.1", "Foreign Assets (Declaration) Regulation 1972"), ("ch8:33.1", "Pakistan (Control) Ordinance, 1981"), ("ch8:33.1", "Prevention & Control of Human Trafficking Ordinance 2002"), ("ch8:33.1", "National Database and Registration Authority Ordinance, 2002"), ("ch8:33.1", "Electronic Transmission Ordinance, 2002"), ("ch8:34", "Companies Ordinance 1984"), ("ch8:34", "National Accountability Bureau (Amendment) Ordinance, 2001"), ("ch8:34", "National Accountability Bureau (Amendment) Ordinance, 2001"), ("ch8:34", "Code of Criminal Procedure, 1898"), ("ch8:34", "National Accountability Bureau (Second Amendment) Ordinance, 2000"), ("ch8:34", "Ehtesab Act, 1997"), ("ch8:34", "Ehtesab Act 1997"), ("ch8:34", "Ehtesab act, 1997"), ("ch8:35.2", "Essential Services Maintenance Act 1952"), ("ch8:36", "Removal from Service (Special Powers) Ordinance, 2000"), ("ch8:36", "Service (Special Powers) Ordinance, 2000"), ("ch9:1.4", "Essential Services (Maintenance) Act, 1952"), ("ch9:6.1", "the Constitution"), ("ch10:1.2", "Removal from Service (Special Powers) Ordinance, 2000")]
theorem instr_223_external_3 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_223_externalRefs_3, []⟩ = instr_223_external_expected_3 := by decide +kernel
def instr_223_external_expected_4 : List (String × String) :=
  [("ch10:4", "Civil Servants Ordinance, 1973"), ("ch10:4", "Service Tribunals Ordinance, 1973"), ("ch10:6.3", "(Validation of Rules) Ordinance, 2001"), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000"), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000"), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000"), ("ch10:6.3", "(Special Powers) Ordinance, 2000"), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000"), ("ch10:6.3", "(Special Powers) Ordinance, 2000"), ("ch10:6.3", "Commission Ordinance, 1977"), ("ch10:6.3", "Tribunals Act, 1973")]
theorem instr_223_external_4 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_223_externalRefs_4, []⟩ = instr_223_external_expected_4 := by decide +kernel
theorem instr_223_external : externalFaults statuteIndex statuteIndexTree instr_223 = instr_223_external_expected_0 ++ (instr_223_external_expected_1 ++ (instr_223_external_expected_2 ++ (instr_223_external_expected_3 ++ (instr_223_external_expected_4)))) :=
  ((splitExternal statuteIndex statuteIndexTree instr_223 instr_223_externalRefs_0 (instr_223_externalRefs_1 ++ (instr_223_externalRefs_2 ++ (instr_223_externalRefs_3 ++ (instr_223_externalRefs_4)))) rfl).trans
    (appEq instr_223_external_0 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_223_externalRefs_1 ++ (instr_223_externalRefs_2 ++ (instr_223_externalRefs_3 ++ (instr_223_externalRefs_4))), []⟩) instr_223_externalRefs_1 (instr_223_externalRefs_2 ++ (instr_223_externalRefs_3 ++ (instr_223_externalRefs_4))) rfl).trans
    (appEq instr_223_external_1 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_223_externalRefs_2 ++ (instr_223_externalRefs_3 ++ (instr_223_externalRefs_4)), []⟩) instr_223_externalRefs_2 (instr_223_externalRefs_3 ++ (instr_223_externalRefs_4)) rfl).trans
    (appEq instr_223_external_2 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_223_externalRefs_3 ++ (instr_223_externalRefs_4), []⟩) instr_223_externalRefs_3 (instr_223_externalRefs_4) rfl).trans
    (appEq instr_223_external_3 instr_223_external_4))))))))
theorem instr_223_defrefs : defRefFaults instr_223 = [] := by decide +kernel
theorem instr_223_dup_secs : duplicateSectionKeys instr_223 = ["ch2:1.3", "ch2:4.1", "ch2:4.2", "ch2:4.3", "ch2:4.6", "ch2:4.9", "ch2:4.12", "ch2:5.2", "ch3:1.4", "ch3:2.7", "ch3:3.1", "ch3:3.2", "ch3:4.1", "ch3:4.2", "ch3:4.3", "ch3:4.4", "ch3:4.8", "ch3:4.10", "ch3:5.4", "ch3:6.3", "ch3:6.5", "ch3:7.5", "ch3:7.11", "ch3:7.12", "ch3:7.13", "ch3:7.14", "ch3:9.3", "ch3:9.5", "ch3:9.9", "ch3:9.10", "ch3:9.12", "ch3:9.14", "ch3:9.16", "ch3:9.17", "ch3:9.21", "ch3:9.22", "ch3:9.24", "ch3:9.25", "ch3:9.27", "ch3:9.28", "ch3:9.29", "ch4:2.6", "ch4:4.7", "ch4:4.9", "ch4:5.3", "ch4:5.4", "ch4:5.6", "ch4:5.7", "ch4:5.13", "ch4:6.2", "ch4:6.6", "ch4:9.2", "ch4:12.1", "ch4:12.8", "ch4:13.3", "ch4:13.4", "ch4:13.8", "ch4:13.10", "ch4:13.11", "ch4:15.1", "ch4:15.2", "ch4:16.1", "ch4:16.3", "ch5:3.2", "ch5:4.2", "ch5:5.1", "ch5:5.3", "ch5:5.4", "ch5:7.2", "ch5:8.1", "ch5:8.2", "ch5:8.3", "ch5:10.4", "ch5:11.2", "ch5:12.11", "ch6:1.1", "ch6:1.7", "ch6:1.8", "ch6:1.9", "ch6:1.11", "ch6:1.12", "ch6:4.3", "ch6:6.1", "ch6:7.2", "ch6:7.10", "ch6:7.12", "ch6:7.14", "ch6:7.15", "ch6:8.11", "ch6:10.2", "ch6:10.4", "ch6:10.7", "ch6:12.3", "ch6:12.4", "ch6:12.7", "ch6:12.8", "ch6:12.9", "ch6:15.3", "ch6:16.1", "ch6:16.2", "ch6:18.4", "ch6:18.7", "ch6:20.1", "ch6:21.3", "ch6:21.4", "ch6:22.1", "ch7:1.5", "ch7:4.1", "ch7:6.4", "ch7:6.5", "ch7:7.1", "ch7:7.11", "ch7:7.13", "ch7:8.2", "ch7:8.4", "ch7:11.3", "ch7:11.4", "ch8:1.2", "ch8:1.3", "ch8:2.2", "ch8:2.5", "ch8:4.3", "ch8:5.1", "ch8:5.3", "ch8:7.1", "ch8:7.3", "ch8:7.5", "ch8:7.7", "ch8:9.2", "ch8:10.2", "ch8:11.1", "ch8:11.2", "ch8:11.3", "ch8:12.1", "ch8:13.2", "ch8:15.1", "ch8:15.3", "ch8:16.1", "ch8:16.2", "ch8:17.2", "ch8:19.2", "ch8:19.3", "ch8:19.4", "ch8:20.3", "ch8:22.1", "ch8:24.2", "ch8:26.1", "ch8:26.3", "ch8:26.4", "ch8:27.2", "ch8:28.5", "ch8:28.6", "ch8:28.7", "ch8:28.9", "ch8:29.3", "ch8:29.4", "ch8:31.2", "ch8:32.2", "ch9:1.3", "ch9:1.7", "ch9:3.1", "ch9:3.3", "ch9:3.5", "ch9:3.6", "ch9:3.7", "ch9:4.3", "ch9:5.5", "ch9:9.5", "ch9:10.1", "ch10:1.3", "ch10:2.2", "ch10:6.2", "ch10:6.3"] := by decide +kernel
def instr_223_dup_subs_expected_0 : List (String × String) := [("ch1:1.1", "1"), ("ch1:1.1", "2"), ("ch1:1.1", "1"), ("ch1:1.1", "2"), ("ch1:1.1", "3"), ("ch1:1.1", "1"), ("ch1:1.1", "2"), ("ch1:1.2", "1"), ("ch1:1.2", "2"), ("ch2:1.1", "1"), ("ch2:1.1", "2"), ("ch2:1.2", "1"), ("ch2:1.2", "2"), ("ch2:1.2", "3"), ("ch2:1.2", "1"), ("ch2:1.2", "2"), ("ch2:1.2", "3"), ("ch2:1.2", "1"), ("ch2:1.2", "2"), ("ch2:1.2", "3"), ("ch2:1.2", "1"), ("ch2:1.2", "2"), ("ch2:1.2", "1"), ("ch2:1.2", "2"), ("ch2:1.2", "1"), ("ch2:1.2", "2"), ("ch2:2.4", "2/a"), ("ch2:2.4", "2/b"), ("ch2:2.5", "i"), ("ch2:2.5", "ii"), ("ch2:2.5", "i"), ("ch2:2.5", "ii"), ("ch2:2.9", "2/a"), ("ch2:2.9", "2/b"), ("ch2:2.11", "i"), ("ch2:2.11", "ii"), ("ch2:2.11", "iii"), ("ch2:2.11", "i"), ("ch2:2.11", "ii"), ("ch2:2.11", "ii/b"), ("ch2:2.11", "ii"), ("ch2:2.11", "ii/a"), ("ch2:2.11", "ii/b"), ("ch2:2.11", "ii/a"), ("ch2:2.11", "ii/b"), ("ch2:2.12", "iii/a"), ("ch2:2.12", "iii/b"), ("ch2:2.12", "iii/c"), ("ch2:2.12", "iii/d"), ("ch2:2.12", "iii"), ("ch2:2.12", "iii/a"), ("ch2:2.12", "iii/b"), ("ch2:2.12", "iii/b"), ("ch2:2.13", "1"), ("ch2:2.13", "2"), ("ch2:2.13", "2/a"), ("ch2:2.13", "2/b"), ("ch2:2.13", "2/c"), ("ch2:2.13", "1"), ("ch2:2.13", "2"), ("ch2:2.13", "1"), ("ch2:2.13", "2"), ("ch2:2.13", "1"), ("ch2:2.13", "2"), ("ch2:2.13", "1"), ("ch2:2.13", "2"), ("ch2:2.13", "2/a"), ("ch2:2.13", "2/b"), ("ch2:2.13", "2/c"), ("ch2:2.13", "2/d"), ("ch2:2.13", "2/a"), ("ch2:2.13", "2/b"), ("ch2:2.13", "2/c"), ("ch2:2.15", "i"), ("ch2:2.15", "ii"), ("ch2:2.15", "iii")]
theorem instr_223_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_0, [], [], [], []⟩ = instr_223_dup_subs_expected_0 := by decide +kernel
def instr_223_dup_subs_expected_1 : List (String × String) := [("ch2:3.1", "1"), ("ch2:3.1", "2"), ("ch2:3.1", "1"), ("ch2:3.1", "2"), ("ch2:3.1", "1"), ("ch2:3.1", "2"), ("ch2:3.1", "3"), ("ch2:3.1", "1"), ("ch2:3.1", "2"), ("ch2:3.1", "3"), ("ch2:3.1", "4"), ("ch2:3.1", "5"), ("ch2:3.1", "1"), ("ch2:3.1", "2"), ("ch2:4.10", "1"), ("ch2:4.10", "2"), ("ch2:4.10", "1"), ("ch2:4.10", "2"), ("ch2:4.10", "1"), ("ch2:4.10", "2"), ("ch2:4.10", "3"), ("ch2:4.10", "1"), ("ch2:4.10", "2"), ("ch2:4.10", "1"), ("ch2:4.10", "2"), ("ch3:1.1", "i"), ("ch3:1.1", "ii"), ("ch3:2.2", "ii"), ("ch3:2.2", "iii"), ("ch3:2.2", "iv"), ("ch3:2.2", "v"), ("ch3:2.2", "vi"), ("ch3:2.2", "vii"), ("ch3:2.2", "viii"), ("ch3:2.2", "i"), ("ch3:2.2", "ii"), ("ch3:2.2", "iii"), ("ch3:2.2", "iv"), ("ch3:2.2", "v"), ("ch3:2.2", "vi"), ("ch3:2.2", "i"), ("ch3:2.2", "ii"), ("ch3:2.2", "iii"), ("ch3:2.2", "iv"), ("ch3:2.2", "v"), ("ch3:2.2", "vi"), ("ch3:2.2", "vii"), ("ch3:2.3", "1")]
theorem instr_223_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_1, [], [], [], []⟩ = instr_223_dup_subs_expected_1 := by decide +kernel
def instr_223_dup_subs_expected_2 : List (String × String) := [("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "6"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "6"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "6"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "6"), ("ch3:4.11", "7"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "6"), ("ch3:4.11", "7"), ("ch3:4.11", "8"), ("ch3:4.11", "9"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "4"), ("ch3:4.11", "5"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "3/a"), ("ch3:4.11", "3/b"), ("ch3:4.11", "3/c"), ("ch3:4.11", "3/d"), ("ch3:4.11", "3/e"), ("ch3:4.11", "3/f"), ("ch3:4.11", "4"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "3"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "1"), ("ch3:4.11", "2"), ("ch3:4.11", "1"), ("ch3:4.11", "2")]
theorem instr_223_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_2, [], [], [], []⟩ = instr_223_dup_subs_expected_2 := by decide +kernel
def instr_223_dup_subs_expected_3 : List (String × String) := [("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "2/a"), ("ch3:6.1", "2/b"), ("ch3:6.1", "2/c"), ("ch3:6.1", "2/d"), ("ch3:6.1", "3"), ("ch3:6.1", "4"), ("ch3:6.1", "1"), ("ch3:6.1", "1/a"), ("ch3:6.1", "1/b"), ("ch3:6.1", "1/c"), ("ch3:6.1", "1/d"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "4"), ("ch3:6.1", "5"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "4"), ("ch3:6.1", "5"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "4"), ("ch3:6.1", "5"), ("ch3:6.1", "6"), ("ch3:6.1", "7"), ("ch3:6.1", "8"), ("ch3:6.1", "1"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "4"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "4"), ("ch3:6.1", "5"), ("ch3:6.1", "6"), ("ch3:6.1", "7"), ("ch3:6.1", "8"), ("ch3:6.1", "9"), ("ch3:6.1", "10"), ("ch3:6.1", "11"), ("ch3:6.1", "12"), ("ch3:6.1", "13"), ("ch3:6.1", "14"), ("ch3:6.1", "15"), ("ch3:6.1", "16"), ("ch3:6.1", "17"), ("ch3:6.1", "18"), ("ch3:6.1", "19"), ("ch3:6.1", "20"), ("ch3:6.1", "21"), ("ch3:6.1", "1"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "4"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "4"), ("ch3:6.1", "1"), ("ch3:6.1", "2"), ("ch3:6.1", "3"), ("ch3:6.1", "4"), ("ch3:6.1", "4/ii"), ("ch3:6.1", "4/iii"), ("ch3:6.1", "4/iii/a"), ("ch3:6.1", "4/iii/b"), ("ch3:6.1", "4/ii"), ("ch3:6.1", "4/ii/a"), ("ch3:6.1", "4/ii/a"), ("ch3:6.1", "4/ii/b"), ("ch3:6.1", "4/ii/c"), ("ch3:6.1", "4/ii/a"), ("ch3:6.1", "4/ii/b")]
theorem instr_223_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_3, [], [], [], []⟩ = instr_223_dup_subs_expected_3 := by decide +kernel
def instr_223_dup_subs_expected_4 : List (String × String) := [("ch3:6.2", "1"), ("ch3:6.2", "1"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "4"), ("ch3:6.2", "5"), ("ch3:6.2", "6"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "4"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "4"), ("ch3:6.2", "5"), ("ch3:6.2", "6"), ("ch3:6.2", "7"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "4"), ("ch3:6.2", "5"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "4"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "4"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "4"), ("ch3:6.2", "5"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "1"), ("ch3:6.2", "2"), ("ch3:6.2", "3"), ("ch3:6.2", "3/i"), ("ch3:6.2", "3/ii"), ("ch3:6.2", "3/iii"), ("ch3:6.2", "3/i"), ("ch3:6.2", "3/ii"), ("ch3:6.2", "3/iii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "iv"), ("ch3:6.4", "v"), ("ch3:6.4", "vi"), ("ch3:6.4", "ii"), ("ch3:6.4", "ii/a"), ("ch3:6.4", "ii/b"), ("ch3:6.4", "iii"), ("ch3:6.4", "iv"), ("ch3:6.4", "v"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "iv"), ("ch3:6.4", "v"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "iv"), ("ch3:6.4", "v"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "iv"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "iv"), ("ch3:6.4", "v"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "iv"), ("ch3:6.4", "iv/a"), ("ch3:6.4", "iv/e"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "iv"), ("ch3:6.4", "v"), ("ch3:6.4", "vi"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "iv"), ("ch3:6.4", "v"), ("ch3:6.4", "vi"), ("ch3:6.4", "vi"), ("ch3:6.4", "i"), ("ch3:6.4", "ii"), ("ch3:6.4", "iii"), ("ch3:6.4", "iv"), ("ch3:6.4", "v")]
theorem instr_223_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_4, [], [], [], []⟩ = instr_223_dup_subs_expected_4 := by decide +kernel
def instr_223_dup_subs_expected_5 : List (String × String) := [("ch3:6.5", "1"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "4"), ("ch3:6.5", "5"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "4"), ("ch3:6.5", "5"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "4"), ("ch3:6.5", "5"), ("ch3:6.5", "6"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "1"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "4"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "2"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "3"), ("ch3:6.5", "4"), ("ch3:6.5", "5"), ("ch3:6.5", "1"), ("ch3:6.5", "2"), ("ch3:6.5", "05/a"), ("ch3:6.5", "05/b"), ("ch3:6.5", "05/c"), ("ch3:6.5", "05/d"), ("ch3:6.5", "05/c"), ("ch3:6.5", "05/a"), ("ch3:6.5", "05/b"), ("ch3:6.5", "05/c"), ("ch3:6.5", "05/d"), ("ch3:6.5", "05/e"), ("ch3:6.5", "05/a"), ("ch3:6.5", "05/b"), ("ch3:6.5", "05/c"), ("ch3:6.5", "05/d"), ("ch3:6.5", "05/e"), ("ch3:6.5", "05/a"), ("ch3:6.5", "05/b"), ("ch3:6.5", "05/c"), ("ch3:6.5", "05/d"), ("ch3:6.5", "05/e"), ("ch3:6.5", "05/a"), ("ch3:6.5", "05/b"), ("ch3:6.5", "05/c"), ("ch3:6.5", "05/d"), ("ch3:6.5", "05/e"), ("ch3:6.5", "05/f"), ("ch3:6.5", "05/g"), ("ch3:6.5", "05/a"), ("ch3:6.5", "05/b"), ("ch3:6.5", "05/c"), ("ch3:6.5", "05/d"), ("ch3:6.5", "05/e"), ("ch3:6.5", "05/a"), ("ch3:6.5", "05/b"), ("ch3:6.5", "05/c"), ("ch3:6.5", "05/d"), ("ch3:6.5", "05/e"), ("ch3:6.5", "05/a"), ("ch3:6.5", "05/b"), ("ch3:6.5", "05/c"), ("ch3:6.5", "05/d"), ("ch3:6.5", "05/a"), ("ch3:6.5", "05/b"), ("ch3:6.5", "05/c"), ("ch3:6.5", "05/d"), ("ch3:6.5", "05/e"), ("ch3:6.5", "05/e/i"), ("ch3:6.5", "05/e/ii"), ("ch3:6.5", "05/e/i"), ("ch3:6.5", "50/ii"), ("ch3:6.5", "50/iii"), ("ch3:6.5", "50/iv"), ("ch3:7.1", "1"), ("ch3:7.1", "2"), ("ch3:7.1", "2/a"), ("ch3:7.1", "2/b"), ("ch3:7.1", "1"), ("ch3:7.1", "2"), ("ch3:7.1", "1"), ("ch3:7.1", "2"), ("ch3:7.1", "1"), ("ch3:7.1", "2"), ("ch3:7.1", "3"), ("ch3:7.1", "1"), ("ch3:7.1", "2"), ("ch3:7.1", "2/a"), ("ch3:7.1", "2/b"), ("ch3:7.1", "2/b/ii"), ("ch3:7.2", "1"), ("ch3:7.2", "2"), ("ch3:7.2", "3"), ("ch3:7.2", "1"), ("ch3:7.2", "2"), ("ch3:7.2", "1"), ("ch3:7.3", "a"), ("ch3:7.3", "b"), ("ch3:7.3", "c"), ("ch3:7.3", "d"), ("ch3:7.3", "e")]
theorem instr_223_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_5, [], [], [], []⟩ = instr_223_dup_subs_expected_5 := by decide +kernel
def instr_223_dup_subs_expected_6 : List (String × String) := [("ch3:8.2", "b"), ("ch3:8.2", "a"), ("ch3:8.2", "b"), ("ch3:9.1", "a"), ("ch3:9.1", "b"), ("ch3:9.1", "c"), ("ch3:9.1", "a"), ("ch3:9.1", "b"), ("ch3:9.1", "a"), ("ch3:9.1", "b"), ("ch3:9.1", "a"), ("ch3:9.1", "b"), ("ch3:9.1", "c"), ("ch3:9.1", "a"), ("ch3:9.1", "b"), ("ch3:9.2", "a"), ("ch3:9.2", "b")]
theorem instr_223_dup_subs_6 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_6, [], [], [], []⟩ = instr_223_dup_subs_expected_6 := by decide +kernel
def instr_223_dup_subs_expected_7 : List (String × String) := [("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "2"), ("ch4:1.1", "3"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "3"), ("ch4:1.1", "4"), ("ch4:1.1", "5"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "3"), ("ch4:1.1", "4"), ("ch4:1.1", "1"), ("ch4:1.1", "1/a"), ("ch4:1.1", "1/b"), ("ch4:1.1", "2"), ("ch4:1.1", "2/a"), ("ch4:1.1", "2/b"), ("ch4:1.1", "3"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "1"), ("ch4:1.1", "1/i"), ("ch4:1.1", "2"), ("ch4:1.1", "3"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "3"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "3"), ("ch4:1.1", "1"), ("ch4:1.1", "1/i"), ("ch4:1.1", "1/ii"), ("ch4:1.1", "2"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "3"), ("ch4:1.1", "4"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.1", "1"), ("ch4:1.1", "2"), ("ch4:1.2", "1"), ("ch4:1.2", "2"), ("ch4:1.2", "1"), ("ch4:1.2", "1"), ("ch4:1.2", "2"), ("ch4:1.2", "1"), ("ch4:1.2", "1"), ("ch4:1.2", "2"), ("ch4:1.2", "3"), ("ch4:1.2", "4"), ("ch4:1.2", "7/i"), ("ch4:1.2", "7/ii"), ("ch4:1.2", "1"), ("ch4:1.2", "2"), ("ch4:1.2", "3"), ("ch4:1.2", "1"), ("ch4:1.2", "2"), ("ch4:1.2", "3"), ("ch4:1.2", "4"), ("ch4:1.4", "1"), ("ch4:1.4", "2"), ("ch4:1.4", "3"), ("ch4:1.4", "1"), ("ch4:1.4", "2"), ("ch4:1.4", "1"), ("ch4:1.4", "2"), ("ch4:1.4", "3"), ("ch4:2.2", "i"), ("ch4:2.2", "ii"), ("ch4:2.3", "1/i"), ("ch4:2.3", "1/ii"), ("ch4:2.3", "1/i"), ("ch4:2.3", "1/ii"), ("ch4:2.3", "1/i"), ("ch4:2.3", "1/ii"), ("ch4:2.3", "1/i"), ("ch4:2.3", "1/ii"), ("ch4:2.3", "1"), ("ch4:2.5", "1"), ("ch4:2.5", "2"), ("ch4:2.5", "1"), ("ch4:2.5", "2"), ("ch4:2.5", "3"), ("ch4:4.6", "a"), ("ch4:4.6", "b")]
theorem instr_223_dup_subs_7 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_7, [], [], [], []⟩ = instr_223_dup_subs_expected_7 := by decide +kernel
def instr_223_dup_subs_expected_8 : List (String × String) := [("ch4:5.1", "i"), ("ch4:5.1", "ii"), ("ch4:5.1", "iii"), ("ch4:8.2", "i"), ("ch4:8.2", "ii"), ("ch4:8.2", "iii"), ("ch4:8.2", "iv"), ("ch4:8.2", "v"), ("ch4:8.2", "vi"), ("ch4:8.2", "i"), ("ch4:8.2", "ii"), ("ch4:8.2", "iii"), ("ch4:8.2", "iv"), ("ch4:8.2", "v"), ("ch4:8.2", "vi"), ("ch4:8.2", "vii"), ("ch4:8.2", "viii"), ("ch4:8.2", "i"), ("ch4:8.2", "ii"), ("ch4:8.2", "iii"), ("ch4:8.2", "iv"), ("ch4:8.2", "v"), ("ch4:8.2", "i"), ("ch4:8.2", "ii"), ("ch4:8.2", "iii"), ("ch4:8.2", "iv"), ("ch4:8.2", "i"), ("ch4:8.2", "ii"), ("ch4:8.2", "iii"), ("ch4:10.1", "i"), ("ch4:10.1", "ii"), ("ch4:10.1", "iii"), ("ch4:10.4", "1"), ("ch4:10.4", "2"), ("ch4:11.3", "c/i"), ("ch4:11.3", "c/ii"), ("ch4:11.3", "a"), ("ch4:11.3", "b"), ("ch4:11.3", "b/i"), ("ch4:11.3", "b/ii"), ("ch4:11.3", "b/i"), ("ch4:11.3", "b/ii"), ("ch4:11.3", "b/iii"), ("ch4:11.3", "b/iv"), ("ch4:11.3", "b/v"), ("ch4:11.3", "b/i"), ("ch4:11.3", "b/ii"), ("ch4:11.3", "b/iii"), ("ch4:11.3", "b/iv"), ("ch4:11.3", "b/i"), ("ch4:11.3", "b/ii"), ("ch4:11.3", "b/iii"), ("ch4:11.3", "b/iv"), ("ch4:11.3", "b/v"), ("ch4:11.3", "b/vi"), ("ch4:11.3", "b/vii"), ("ch4:11.4", "1"), ("ch4:11.4", "2"), ("ch4:11.4", "3"), ("ch4:11.4", "4"), ("ch4:11.4", "5"), ("ch4:11.4", "6"), ("ch4:11.4", "1"), ("ch4:11.4", "2"), ("ch4:11.4", "1"), ("ch4:11.4", "2"), ("ch4:12.3", "d"), ("ch4:12.4", "ii"), ("ch4:12.4", "iii"), ("ch4:12.4", "iv"), ("ch4:12.4", "v"), ("ch4:13.2", "optional"), ("ch4:13.6", "optional")]
theorem instr_223_dup_subs_8 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_8, [], [], [], []⟩ = instr_223_dup_subs_expected_8 := by decide +kernel
def instr_223_dup_subs_expected_9 : List (String × String) := [("ch4:13.13", "i/a"), ("ch4:13.13", "i/b"), ("ch4:13.13", "i/c"), ("ch4:16.2", "a"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "2/a"), ("ch5:1", "2/b"), ("ch5:1", "2/c"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "4"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "4"), ("ch5:1", "5"), ("ch5:1", "6"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "4"), ("ch5:1", "5"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "4"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "4"), ("ch5:1", "5"), ("ch5:1", "6"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "4"), ("ch5:1", "5"), ("ch5:1", "6"), ("ch5:1", "7"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "1"), ("ch5:1", "2"), ("ch5:1", "3"), ("ch5:1", "4"), ("ch5:1", "5"), ("ch5:1", "5/iii/a"), ("ch5:1", "5/iii/b"), ("ch5:1", "5/iii/c"), ("ch5:2", "ii"), ("ch5:2", "ii/a"), ("ch5:2", "ii/b"), ("ch5:2", "ii/a"), ("ch5:2", "ii/b"), ("ch5:4.1", "i"), ("ch5:4.1", "ii"), ("ch5:4.1", "iii"), ("ch5:4.1", "iv"), ("ch5:4.1", "v")]
theorem instr_223_dup_subs_9 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_9, [], [], [], []⟩ = instr_223_dup_subs_expected_9 := by decide +kernel
def instr_223_dup_subs_expected_10 : List (String × String) := [("ch6:1.3", "i"), ("ch6:1.3", "ii"), ("ch6:1.3", "iii"), ("ch6:1.3", "iv"), ("ch6:1.3", "v"), ("ch6:1.6", "a"), ("ch6:1.6", "b"), ("ch6:2.2", "i"), ("ch6:2.2", "ii"), ("ch6:2.3", "i"), ("ch6:2.3", "ii"), ("ch6:7.1", "3/a"), ("ch6:7.1", "3/b"), ("ch6:7.1", "1"), ("ch6:7.1", "2"), ("ch6:7.1", "3"), ("ch6:7.1", "1"), ("ch6:7.1", "2"), ("ch6:7.1", "3")]
theorem instr_223_dup_subs_10 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_10, [], [], [], []⟩ = instr_223_dup_subs_expected_10 := by decide +kernel
def instr_223_dup_subs_expected_11 : List (String × String) := [("ch6:8.10", "i"), ("ch6:8.10", "ii"), ("ch6:8.12", "a"), ("ch6:8.12", "b"), ("ch6:8.12", "a"), ("ch6:8.12", "b"), ("ch6:18.1", "5"), ("ch6:22.3", "1"), ("ch6:22.3", "2"), ("ch6:22.3", "1"), ("ch6:22.3", "1/a"), ("ch6:22.3", "1/b"), ("ch6:22.3", "1/c"), ("ch6:22.3", "1/d"), ("ch6:22.3", "1/e"), ("ch6:22.3", "1/f"), ("ch6:22.3", "1"), ("ch6:22.3", "2"), ("ch6:22.3", "1"), ("ch6:22.3", "2"), ("ch6:22.3", "3"), ("ch6:22.3", "1"), ("ch6:22.3", "1"), ("ch6:22.3", "2"), ("ch6:22.3", "3"), ("ch6:22.3", "1"), ("ch6:22.3", "2"), ("ch6:22.3", "3"), ("ch6:22.3", "4"), ("ch6:22.3", "1"), ("ch6:22.3", "2")]
theorem instr_223_dup_subs_11 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_11, [], [], [], []⟩ = instr_223_dup_subs_expected_11 := by decide +kernel
def instr_223_dup_subs_expected_12 : List (String × String) := [("ch7:1.3", "1"), ("ch7:1.3", "2"), ("ch7:1.3", "3"), ("ch7:1.3", "3/a"), ("ch7:1.3", "3/b"), ("ch7:1.3", "3/a"), ("ch7:1.3", "3/b"), ("ch7:1.4", "ii/a"), ("ch7:1.4", "ii/b"), ("ch7:1.4", "ii/c"), ("ch7:2.2", "a"), ("ch7:2.2", "b"), ("ch7:2.2", "c"), ("ch7:2.2", "d"), ("ch7:2.2", "e"), ("ch7:2.2", "f"), ("ch7:2.3", "1"), ("ch7:2.3", "1"), ("ch7:2.3", "2"), ("ch7:2.3", "3")]
theorem instr_223_dup_subs_12 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_12, [], [], [], []⟩ = instr_223_dup_subs_expected_12 := by decide +kernel
def instr_223_dup_subs_expected_13 : List (String × String) := [("ch7:3", "2"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "3"), ("ch7:3", "3/a"), ("ch7:3", "3/b"), ("ch7:3", "3/c"), ("ch7:3", "3/d"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "3"), ("ch7:3", "4"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "2/a"), ("ch7:3", "2/b"), ("ch7:3", "2/c"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "3"), ("ch7:3", "4"), ("ch7:3", "5"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "1"), ("ch7:3", "3"), ("ch7:3", "4"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "3"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "1"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "3"), ("ch7:3", "3/a"), ("ch7:3", "3/b"), ("ch7:3", "1"), ("ch7:3", "1/c"), ("ch7:3", "1/d"), ("ch7:3", "1"), ("ch7:3", "1/e"), ("ch7:3", "1/f"), ("ch7:3", "1"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "2/a"), ("ch7:3", "2/b"), ("ch7:3", "2/c"), ("ch7:3", "2/d"), ("ch7:3", "2/e"), ("ch7:3", "2/f"), ("ch7:3", "2/a"), ("ch7:3", "2/a"), ("ch7:3", "2/a/i"), ("ch7:3", "2/a/ii"), ("ch7:3", "2/a/iii"), ("ch7:3", "2/b"), ("ch7:3", "2/c"), ("ch7:3", "2/d"), ("ch7:3", "2/e"), ("ch7:3", "2/f"), ("ch7:3", "2/a"), ("ch7:3", "2/b"), ("ch7:3", "2/a"), ("ch7:3", "2/b"), ("ch7:3", "1"), ("ch7:3", "1/c"), ("ch7:3", "1"), ("ch7:3", "1/d"), ("ch7:3", "1"), ("ch7:3", "2"), ("ch7:3", "2/i"), ("ch7:3", "3"), ("ch7:3", "4"), ("ch7:3", "5"), ("ch7:3", "5/a"), ("ch7:3", "5/b"), ("ch7:3", "5/c"), ("ch7:3", "5/d"), ("ch7:3", "5/a"), ("ch7:3", "5/b"), ("ch7:3", "5/c"), ("ch7:3", "5/d"), ("ch7:3", "5/e"), ("ch7:3", "5/f"), ("ch7:3", "5/g"), ("ch7:3", "1"), ("ch7:5", "i"), ("ch7:5", "ii"), ("ch7:6.1", "ii"), ("ch7:7.9", "ii"), ("ch7:7.9", "iii"), ("ch7:7.9", "iv"), ("ch7:7.9", "v")]
theorem instr_223_dup_subs_13 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_13, [], [], [], []⟩ = instr_223_dup_subs_expected_13 := by decide +kernel
def instr_223_dup_subs_expected_14 : List (String × String) := [("ch7:7.10", "i"), ("ch7:7.10", "ii"), ("ch7:7.10", "iii"), ("ch7:7.10", "iii/a"), ("ch7:7.10", "iii/b"), ("ch7:7.10", "iii/c"), ("ch7:7.10", "iii/d"), ("ch7:7.10", "iii/e"), ("ch7:7.10", "iii/f"), ("ch7:7.10", "iii/g"), ("ch7:7.10", "ii"), ("ch7:7.10", "iii"), ("ch7:7.10", "iii/a"), ("ch7:7.10", "iii/b"), ("ch7:7.10", "iii/c"), ("ch7:7.16", "a"), ("ch7:7.16", "b"), ("ch7:9.5", "b"), ("ch7:9.5", "a"), ("ch7:9.5", "a"), ("ch7:9.5", "b"), ("ch7:9.5", "c"), ("ch7:9.5", "d"), ("ch7:9.5", "e"), ("ch7:10", "1"), ("ch7:10", "2"), ("ch7:10", "1"), ("ch7:10", "2"), ("ch7:10", "1"), ("ch7:10", "2"), ("ch7:10", "3"), ("ch7:10", "1"), ("ch7:10", "2"), ("ch7:10", "1"), ("ch7:10", "2"), ("ch7:10", "3"), ("ch7:10", "4"), ("ch7:10", "1"), ("ch7:10", "2"), ("ch7:10", "3"), ("ch7:10", "1"), ("ch7:10", "2"), ("ch7:10", "3"), ("ch7:10", "4"), ("ch7:10", "5"), ("ch7:10", "1"), ("ch7:10", "1"), ("ch7:11.2", "i"), ("ch7:11.2", "ii"), ("ch7:11.2", "iii"), ("ch7:11.2", "iv"), ("ch7:11.2", "v")]
theorem instr_223_dup_subs_14 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_14, [], [], [], []⟩ = instr_223_dup_subs_expected_14 := by decide +kernel
def instr_223_dup_subs_expected_15 : List (String × String) := [("ch8:1.1", "1"), ("ch8:1.1", "2"), ("ch8:1.1", "1"), ("ch8:1.1", "2"), ("ch8:1.1", "1"), ("ch8:1.1", "2"), ("ch8:1.1", "3"), ("ch8:1.1", "4"), ("ch8:1.1", "1"), ("ch8:1.1", "2"), ("ch8:1.1", "3"), ("ch8:1.1", "4"), ("ch8:1.1", "1"), ("ch8:1.1", "1/a"), ("ch8:1.1", "1/b"), ("ch8:1.1", "1/c"), ("ch8:1.1", "3"), ("ch8:1.1", "1"), ("ch8:1.1", "2"), ("ch8:1.1", "3"), ("ch8:1.1", "4"), ("ch8:1.1", "1"), ("ch8:1.1", "2"), ("ch8:1.1", "3"), ("ch8:1.1", "1"), ("ch8:1.1", "2"), ("ch8:1.1", "3"), ("ch8:1.1", "1"), ("ch8:1.1", "2"), ("ch8:1.1", "3"), ("ch8:1.1", "4"), ("ch8:1.1", "5"), ("ch8:1.1", "6"), ("ch8:1.1", "7"), ("ch8:1.1", "7/a"), ("ch8:1.1", "7/b"), ("ch8:1.1", "7/c"), ("ch8:1.5", "10"), ("ch8:4.4", "1/a"), ("ch8:4.4", "1/b"), ("ch8:4.4", "1/c"), ("ch8:4.4", "1/a"), ("ch8:4.4", "1/b"), ("ch8:4.4", "1/a"), ("ch8:4.4", "1/b"), ("ch8:4.4", "1/c"), ("ch8:4.4", "1/c"), ("ch8:4.4", "1/c"), ("ch8:4.4", "1/c/i"), ("ch8:4.4", "1/c/ii"), ("ch8:4.4", "1/c")]
theorem instr_223_dup_subs_15 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_15, [], [], [], []⟩ = instr_223_dup_subs_expected_15 := by decide +kernel
def instr_223_dup_subs_expected_16 : List (String × String) := [("ch8:19.1", "1"), ("ch8:19.1", "2"), ("ch8:19.1", "3"), ("ch8:19.1", "3/a"), ("ch8:19.1", "3/b"), ("ch8:19.1", "3/c"), ("ch8:19.1", "3/d"), ("ch8:19.1", "3/a"), ("ch8:19.1", "3/b"), ("ch8:19.1", "3/c"), ("ch8:20.1", "1"), ("ch8:20.1", "2"), ("ch8:20.1", "1"), ("ch8:20.1", "2"), ("ch8:20.1", "2/a"), ("ch8:20.1", "2/b"), ("ch8:20.1", "2/c"), ("ch8:20.1", "2/d"), ("ch8:20.1", "1"), ("ch8:20.1", "2"), ("ch8:20.1", "3"), ("ch8:20.1", "4"), ("ch8:20.1", "1"), ("ch8:20.1", "1/a"), ("ch8:20.1", "1/b"), ("ch8:20.1", "1/c"), ("ch8:20.1", "1/d"), ("ch8:20.1", "2"), ("ch8:20.1", "3"), ("ch8:20.1", "4"), ("ch8:20.1", "1"), ("ch8:20.1", "2"), ("ch8:20.1", "3"), ("ch8:20.1", "4"), ("ch8:20.1", "5"), ("ch8:20.1", "1"), ("ch8:20.1", "2"), ("ch8:20.1", "3"), ("ch8:20.1", "1"), ("ch8:20.1", "1/a"), ("ch8:20.1", "1/b"), ("ch8:20.1", "1/c"), ("ch8:20.1", "2"), ("ch8:20.1", "2/a"), ("ch8:20.1", "2/b"), ("ch8:20.1", "1"), ("ch8:20.1", "2"), ("ch8:20.1", "3"), ("ch8:20.1", "4"), ("ch8:20.1", "4/a"), ("ch8:20.1", "4/b"), ("ch8:20.1", "4/c"), ("ch8:20.1", "2"), ("ch8:20.1", "1"), ("ch8:20.1", "2"), ("ch8:20.1", "3"), ("ch8:20.1", "4"), ("ch8:20.1", "5"), ("ch8:20.1", "6"), ("ch8:20.1", "7"), ("ch8:20.1", "1"), ("ch8:20.1", "1/a"), ("ch8:20.1", "1/b"), ("ch8:20.1", "2"), ("ch8:20.1", "1"), ("ch8:20.1", "2"), ("ch8:20.2", "i"), ("ch8:20.2", "i"), ("ch8:20.2", "ii"), ("ch8:27.1", "i"), ("ch8:27.1", "ii"), ("ch8:27.1", "iii"), ("ch8:28.8", "a"), ("ch8:28.8", "b")]
theorem instr_223_dup_subs_16 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_16, [], [], [], []⟩ = instr_223_dup_subs_expected_16 := by decide +kernel
def instr_223_dup_subs_expected_17 : List (String × String) := [("ch8:33.1", "1"), ("ch8:33.1", "2"), ("ch8:33.1", "1"), ("ch8:33.1", "2"), ("ch8:33.1", "1"), ("ch8:33.1", "2"), ("ch8:33.1", "3"), ("ch8:33.1", "1"), ("ch8:33.1", "2"), ("ch8:33.1", "1"), ("ch8:33.1", "2"), ("ch8:33.1", "2/a"), ("ch8:33.1", "2/b"), ("ch8:33.1", "3"), ("ch8:33.1", "4"), ("ch8:33.1", "5"), ("ch8:33.1", "1")]
theorem instr_223_dup_subs_17 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_17, [], [], [], []⟩ = instr_223_dup_subs_expected_17 := by decide +kernel
def instr_223_dup_subs_expected_18 : List (String × String) := [("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/a"), ("ch8:34", "4/a/i"), ("ch8:34", "4/a/ii"), ("ch8:34", "4/a/iii"), ("ch8:34", "4/a/iv"), ("ch8:34", "4/a/v"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/b/i"), ("ch8:34", "4/b/ii"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/a"), ("ch8:34", "4/a/iii"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/b/i"), ("ch8:34", "4/b/ii"), ("ch8:34", "4/c"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/b/i"), ("ch8:34", "4/b/ii"), ("ch8:34", "4/b/ii"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/e"), ("ch8:34", "4/f"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/e"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/e"), ("ch8:34", "4/f"), ("ch8:34", "4/g"), ("ch8:34", "4/h"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/e"), ("ch8:34", "4/f"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/a"), ("ch8:34", "4/aa"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/e"), ("ch8:34", "4/f"), ("ch8:34", "4/g"), ("ch8:34", "4/h"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/c/i"), ("ch8:34", "4/c/ii"), ("ch8:34", "4/d"), ("ch8:34", "4/e"), ("ch8:34", "4/a"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/e"), ("ch8:34", "4/f"), ("ch8:34", "4/g"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/b/i"), ("ch8:34", "4/b/ii"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "4/c"), ("ch8:34", "4/d"), ("ch8:34", "4/e"), ("ch8:34", "4/a"), ("ch8:34", "4/b"), ("ch8:34", "1"), ("ch8:35.3", "a"), ("ch9:1.1", "1"), ("ch9:1.1", "2")]
theorem instr_223_dup_subs_18 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_18, [], [], [], []⟩ = instr_223_dup_subs_expected_18 := by decide +kernel
def instr_223_dup_subs_expected_19 : List (String × String) := [("ch9:3.8", "1/i"), ("ch9:3.8", "1/ii"), ("ch9:3.8", "1/i"), ("ch9:3.8", "1/ii"), ("ch9:3.8", "1/i"), ("ch9:3.8", "1/ii"), ("ch9:3.8", "1/ii"), ("ch9:5.4", "i"), ("ch9:5.4", "ii"), ("ch9:5.4", "iii"), ("ch9:5.4", "iv"), ("ch9:5.4", "v"), ("ch9:6.1", "1"), ("ch9:6.1", "2"), ("ch9:6.7", "1/i"), ("ch9:6.7", "1/ii"), ("ch9:6.7", "1/i"), ("ch9:11", "1"), ("ch9:11", "2"), ("ch9:11", "1"), ("ch9:11", "2"), ("ch9:11", "2/a"), ("ch9:11", "2/b"), ("ch9:11", "2/c"), ("ch9:11", "2/d"), ("ch9:11", "2/e"), ("ch9:11", "2/f"), ("ch9:11", "1"), ("ch9:11", "1/a"), ("ch9:11", "1/b"), ("ch9:11", "1/c"), ("ch9:11", "1/d"), ("ch9:11", "1/e"), ("ch9:11", "1"), ("ch9:11", "2"), ("ch9:11", "3")]
theorem instr_223_dup_subs_19 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_19, [], [], [], []⟩ = instr_223_dup_subs_expected_19 := by decide +kernel
def instr_223_dup_subs_expected_20 : List (String × String) := [("ch10:1.1", "1"), ("ch10:1.1", "2"), ("ch10:1.1", "1"), ("ch10:1.1", "2"), ("ch10:1.1", "1"), ("ch10:1.1", "2"), ("ch10:1.1", "3"), ("ch10:1.1", "1"), ("ch10:1.1", "1/a"), ("ch10:1.1", "1/b"), ("ch10:1.1", "1/c"), ("ch10:1.1", "2"), ("ch10:1.1", "3"), ("ch10:1.1", "1"), ("ch10:1.1", "1/a"), ("ch10:1.1", "1/b"), ("ch10:1.1", "1/c"), ("ch10:1.1", "1/d"), ("ch10:1.1", "2"), ("ch10:1.1", "1"), ("ch10:1.1", "2"), ("ch10:1.1", "3"), ("ch10:1.1", "4"), ("ch10:1.1", "1"), ("ch10:1.1", "2"), ("ch10:4", "1"), ("ch10:4", "2"), ("ch10:4", "3"), ("ch10:4", "3/a"), ("ch10:4", "3/b"), ("ch10:4", "1"), ("ch10:4", "2"), ("ch10:4", "2/a"), ("ch10:4", "2/b"), ("ch10:4", "2/c"), ("ch10:4", "2"), ("ch10:4", "2/a"), ("ch10:4", "2/b"), ("ch10:4", "1"), ("ch10:4", "2"), ("ch10:4", "3"), ("ch10:4", "1"), ("ch10:4", "2"), ("ch10:4", "2/a"), ("ch10:4", "2/b"), ("ch10:4", "2/c"), ("ch10:4", "3"), ("ch10:4", "1"), ("ch10:4", "2"), ("ch10:4", "1"), ("ch10:4", "2"), ("ch10:4", "2/a"), ("ch10:4", "2/b"), ("ch10:4", "2/c"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "2"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "3"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "3"), ("ch10:5.1", "4"), ("ch10:5.1", "1"), ("ch10:5.1", "1/a"), ("ch10:5.1", "1/b"), ("ch10:5.1", "2"), ("ch10:5.1", "3"), ("ch10:5.1", "4"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "3"), ("ch10:5.1", "4"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "3"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:5.1", "1"), ("ch10:5.1", "2"), ("ch10:6.3", "s"), ("ch10:6.3", "s"), ("ch10:6.3", "s"), ("ch10:6.3", "s"), ("ch10:6.3", "s"), ("ch10:6.3", "s"), ("ch10:6.3", "s"), ("ch10:6.3", "s"), ("ch10:6.3", "s"), ("ch10:6.3", "s"), ("ch10:6.3", "s")]
theorem instr_223_dup_subs_20 : duplicateSubPaths ⟨"", "", 0, instr_223_sections_20, [], [], [], []⟩ = instr_223_dup_subs_expected_20 := by decide +kernel
theorem instr_223_dup_subs : duplicateSubPaths instr_223 = instr_223_dup_subs_expected_0 ++ (instr_223_dup_subs_expected_1 ++ (instr_223_dup_subs_expected_2 ++ (instr_223_dup_subs_expected_3 ++ (instr_223_dup_subs_expected_4 ++ (instr_223_dup_subs_expected_5 ++ (instr_223_dup_subs_expected_6 ++ (instr_223_dup_subs_expected_7 ++ (instr_223_dup_subs_expected_8 ++ (instr_223_dup_subs_expected_9 ++ (instr_223_dup_subs_expected_10 ++ (instr_223_dup_subs_expected_11 ++ (instr_223_dup_subs_expected_12 ++ (instr_223_dup_subs_expected_13 ++ (instr_223_dup_subs_expected_14 ++ (instr_223_dup_subs_expected_15 ++ (instr_223_dup_subs_expected_16 ++ (instr_223_dup_subs_expected_17 ++ (instr_223_dup_subs_expected_18 ++ (instr_223_dup_subs_expected_19 ++ (instr_223_dup_subs_expected_20)))))))))))))))))))) := ((splitDupSub instr_223_sections_0 (instr_223_sections_1 ++ (instr_223_sections_2 ++ (instr_223_sections_3 ++ (instr_223_sections_4 ++ (instr_223_sections_5 ++ (instr_223_sections_6 ++ (instr_223_sections_7 ++ (instr_223_sections_8 ++ (instr_223_sections_9 ++ (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20))))))))))))))))))))).trans (appEq instr_223_dup_subs_0 ((splitDupSub instr_223_sections_1 (instr_223_sections_2 ++ (instr_223_sections_3 ++ (instr_223_sections_4 ++ (instr_223_sections_5 ++ (instr_223_sections_6 ++ (instr_223_sections_7 ++ (instr_223_sections_8 ++ (instr_223_sections_9 ++ (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20)))))))))))))))))))).trans (appEq instr_223_dup_subs_1 ((splitDupSub instr_223_sections_2 (instr_223_sections_3 ++ (instr_223_sections_4 ++ (instr_223_sections_5 ++ (instr_223_sections_6 ++ (instr_223_sections_7 ++ (instr_223_sections_8 ++ (instr_223_sections_9 ++ (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20))))))))))))))))))).trans (appEq instr_223_dup_subs_2 ((splitDupSub instr_223_sections_3 (instr_223_sections_4 ++ (instr_223_sections_5 ++ (instr_223_sections_6 ++ (instr_223_sections_7 ++ (instr_223_sections_8 ++ (instr_223_sections_9 ++ (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20)))))))))))))))))).trans (appEq instr_223_dup_subs_3 ((splitDupSub instr_223_sections_4 (instr_223_sections_5 ++ (instr_223_sections_6 ++ (instr_223_sections_7 ++ (instr_223_sections_8 ++ (instr_223_sections_9 ++ (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20))))))))))))))))).trans (appEq instr_223_dup_subs_4 ((splitDupSub instr_223_sections_5 (instr_223_sections_6 ++ (instr_223_sections_7 ++ (instr_223_sections_8 ++ (instr_223_sections_9 ++ (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20)))))))))))))))).trans (appEq instr_223_dup_subs_5 ((splitDupSub instr_223_sections_6 (instr_223_sections_7 ++ (instr_223_sections_8 ++ (instr_223_sections_9 ++ (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20))))))))))))))).trans (appEq instr_223_dup_subs_6 ((splitDupSub instr_223_sections_7 (instr_223_sections_8 ++ (instr_223_sections_9 ++ (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20)))))))))))))).trans (appEq instr_223_dup_subs_7 ((splitDupSub instr_223_sections_8 (instr_223_sections_9 ++ (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20))))))))))))).trans (appEq instr_223_dup_subs_8 ((splitDupSub instr_223_sections_9 (instr_223_sections_10 ++ (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20)))))))))))).trans (appEq instr_223_dup_subs_9 ((splitDupSub instr_223_sections_10 (instr_223_sections_11 ++ (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20))))))))))).trans (appEq instr_223_dup_subs_10 ((splitDupSub instr_223_sections_11 (instr_223_sections_12 ++ (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20)))))))))).trans (appEq instr_223_dup_subs_11 ((splitDupSub instr_223_sections_12 (instr_223_sections_13 ++ (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20))))))))).trans (appEq instr_223_dup_subs_12 ((splitDupSub instr_223_sections_13 (instr_223_sections_14 ++ (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20)))))))).trans (appEq instr_223_dup_subs_13 ((splitDupSub instr_223_sections_14 (instr_223_sections_15 ++ (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20))))))).trans (appEq instr_223_dup_subs_14 ((splitDupSub instr_223_sections_15 (instr_223_sections_16 ++ (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20)))))).trans (appEq instr_223_dup_subs_15 ((splitDupSub instr_223_sections_16 (instr_223_sections_17 ++ (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20))))).trans (appEq instr_223_dup_subs_16 ((splitDupSub instr_223_sections_17 (instr_223_sections_18 ++ (instr_223_sections_19 ++ (instr_223_sections_20)))).trans (appEq instr_223_dup_subs_17 ((splitDupSub instr_223_sections_18 (instr_223_sections_19 ++ (instr_223_sections_20))).trans (appEq instr_223_dup_subs_18 ((splitDupSub instr_223_sections_19 (instr_223_sections_20)).trans (appEq instr_223_dup_subs_19 instr_223_dup_subs_20))))))))))))))))))))))))))))))))))))))))
theorem instr_223_body_gaps : bodySectionGaps instr_223 = [] := by decide +kernel

end PkLaw.Gen
