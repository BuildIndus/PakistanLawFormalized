-- shard-weight: 56396 heavy=false
-- Generated shard pk-acts-10 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XXXIII-2017, ACT-IX-1910, ORD-XXVIII-1965, ORD-LI-2002, ACT-VI-1879, ORD-XVIII-1979, ACT-I-1974, ACT-XIV-1976, ORD-XXII-1962, ACT-XXIV-1938, ACT-XIX-1951, ACT-V-1991, ORD-I-1943, ORD-I-1969, ORD-XXXIV-1977, ACT-X-1991, ACT-XII-2020, ACT-XLIX-2026, ACT-XXI-2016, ORD-X-1948, ACT-LXXIX-1976, ACT-XXVIII-2024, ACT-XXVI-2018, ORD-XXXV-2000, PO-I-1983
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

-- ACT-XXXIII-2017: Elections Act, 2017
def instr_198_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:aalim'", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"ia", .inForce⟩, ⟨"def:accredited", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:applicable local government law", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Article", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Assembly", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:asset", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:bye-election", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:candidate", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:constituency", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Constitution", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:contesting candidate", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:election agent", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:election expenses", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:electoral area", .inForce⟩, ⟨"xvi/a", .inForce⟩, ⟨"xvi/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"xvi/c", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:election observer", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:election official", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Election Programme", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:electoral roll", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Form", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:government dues and utility expenses", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:loan", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:local government", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:National Database and Registration Authority", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:political party", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:population", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Presiding Officer", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:provisional", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:Registration Officer", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:returned candidate", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:Revising Authority", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"def:section", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"def:tax", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"def:technocrat", .inForce⟩, ⟨"xxxix/a", .inForce⟩, ⟨"xxxix/b", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"def:validly nominated candidate", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"def:voter", .inForce⟩, ⟨"xli/a", .inForce⟩, ⟨"xli/b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩]
def instr_198_sections_1 : List Section :=
  [⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "48A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"9/d/i", .inForce⟩, ⟨"9/d/ii", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "72B", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_198_sections_2 : List Section :=
  [⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/c/i", .inForce⟩, ⟨"4/c/ii", .inForce⟩, ⟨"4/c/iii", .inForce⟩, ⟨"4/c/iv", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/c", .inForce⟩, ⟨"11/d", .inForce⟩, ⟨"11/e", .inForce⟩, ⟨"11/f", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"15/c", .inForce⟩, ⟨"15/d", .inForce⟩, ⟨"15/e", .inForce⟩, ⟨"15/f", .inForce⟩, ⟨"15/g", .inForce⟩, ⟨"15/h", .inForce⟩, ⟨"15/i", .inForce⟩, ⟨"15/j", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"18/prov", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/da", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "104A", .inForce, []⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, []⟩]
def instr_198_sections_3 : List Section :=
  [⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/d/i", .inForce⟩, ⟨"6/d/ii", .inForce⟩, ⟨"6/d/iii", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, []⟩,
   ⟨"body", "118", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, []⟩,
   ⟨"body", "120", .inForce, []⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "126", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, []⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "136", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "149", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, []⟩,
   ⟨"body", "151", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "154", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_198_sections_4 : List Section :=
  [⟨"body", "155", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "157", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "158", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "161", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, []⟩,
   ⟨"body", "164", .inForce, []⟩,
   ⟨"body", "165", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "168", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, []⟩,
   ⟨"body", "170", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"a/vi", .inForce⟩, ⟨"a/vii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "171", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "172", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "173", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "174", .inForce, []⟩,
   ⟨"body", "175", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "176", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "177", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "178", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "179", .inForce, []⟩,
   ⟨"body", "180", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "181", .inForce, []⟩,
   ⟨"body", "182", .inForce, []⟩,
   ⟨"body", "183", .inForce, []⟩,
   ⟨"body", "184", .inForce, [⟨"a", .omitted⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "185", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "186", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "187", .inForce, []⟩,
   ⟨"body", "188", .inForce, []⟩,
   ⟨"body", "189", .inForce, []⟩,
   ⟨"body", "190", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "190A", .inForce, []⟩,
   ⟨"body", "191", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "192", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "193", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "194", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "195", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "196", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "197", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "198", .inForce, []⟩,
   ⟨"body", "199", .inForce, []⟩,
   ⟨"body", "200", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "201", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .inForce⟩, ⟨"1/f/iii", .inForce⟩, ⟨"1/f/iv", .inForce⟩, ⟨"1/f/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_198_sections_5 : List Section :=
  [⟨"body", "202", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "203", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "204", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "205", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "206", .inForce, []⟩,
   ⟨"body", "207", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "208", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "209", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "210", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "211", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "212", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "213", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "214", .inForce, []⟩,
   ⟨"body", "215", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "216", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "217", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩]⟩,
   ⟨"body", "218", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "219", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "220", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "221", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "222", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "223", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "224", .inForce, []⟩,
   ⟨"body", "225", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "226", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "227", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "228", .inForce, []⟩,
   ⟨"body", "229", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "230", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "231", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "232", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "233", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "234", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "235", .inForce, []⟩,
   ⟨"body", "236", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "237", .inForce, []⟩,
   ⟨"body", "238", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "239", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "240", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "241", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"i", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, [⟨"hours", .inForce⟩, ⟨"date", .inForce⟩, ⟨"person", .inForce⟩, ⟨"hours", .inForce⟩, ⟨"date", .inForce⟩, ⟨"place", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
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
def instr_198_sections_6 : List Section :=
  [⟨"sch2", "1", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"sch2", "2", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"e/v", .inForce⟩, ⟨"e/vi", .inForce⟩, ⟨"e/vii", .inForce⟩, ⟨"e/viii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"g", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"k", .inForce⟩, ⟨"k/i", .inForce⟩, ⟨"k/ii", .inForce⟩, ⟨"k/iii", .inForce⟩, ⟨"k/iv", .inForce⟩, ⟨"k/v", .inForce⟩, ⟨"k/vi", .inForce⟩, ⟨"k/vii", .inForce⟩, ⟨"k/viii", .inForce⟩, ⟨"k/ix", .inForce⟩]⟩,
   ⟨"sch3", "partA", .inForce, [⟨"a", .inForce⟩, ⟨"a/b", .inForce⟩, ⟨"a/c", .inForce⟩]⟩,
   ⟨"sch3", "partA/a", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "partB", .inForce, [⟨"a", .inForce⟩, ⟨"a/b", .inForce⟩, ⟨"a/c", .inForce⟩]⟩,
   ⟨"sch3", "partB/a", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "partC", .inForce, []⟩]
def instr_198_sections : List Section :=
  instr_198_sections_0 ++ (instr_198_sections_1 ++ (instr_198_sections_2 ++ (instr_198_sections_3 ++ (instr_198_sections_4 ++ (instr_198_sections_5 ++ (instr_198_sections_6))))))
def instr_198_defs : List String :=
  ["aalim'", "accredited", "applicable local government law", "Article", "Assembly", "asset", "bye-election", "candidate", "Code", "Commission", "Commissioner", "constituency", "Constitution", "contesting candidate", "election agent", "election expenses", "electoral area", "election observer", "election official", "Election Programme", "electoral roll", "Form", "Government", "government dues and utility expenses", "loan", "local government", "Member", "National Database and Registration Authority", "political party", "population", "prescribed", "Presiding Officer", "provisional", "Registration Officer", "returned candidate", "Revising Authority", "Rules", "section", "tax", "technocrat", "validly nominated candidate", "voter"]
def instr_198_internalRefs_0 : List InternalRef :=
  [⟨"body:2", "61", "", 61, 8, "body"⟩, ⟨"body:2", "111", "", 113, 5, "body"⟩, ⟨"body:3", "6", "", 5, 4, "body"⟩, ⟨"body:6", "3", "", 2, 7, "body"⟩, ⟨"body:6", "6", "3", 5, 2, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "98", "", 99, 4, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:13", "90", "", 91, 45, "body"⟩, ⟨"body:13", "90", "18", 91, 43, "body"⟩, ⟨"body:13", "90", "18", 91, 43, "body"⟩, ⟨"body:13", "13", "3", 12, 3, "body"⟩, ⟨"body:13", "13", "3", 12, 3, "body"⟩, ⟨"body:13", "13", "4", 12, 5, "body"⟩, ⟨"body:13", "13", "3", 12, 3, "body"⟩, ⟨"body:14", "16", "", 15, 3, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "3", 14, 2, "body"⟩, ⟨"body:20", "20", "3", 19, 3, "body"⟩, ⟨"body:21", "21", "2", 20, 1, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "2", 20, 1, "body"⟩, ⟨"body:22", "21", "4", 20, 3, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:25", "25", "2", 24, 1, "body"⟩, ⟨"body:26", "27", "", 26, 5, "body"⟩, ⟨"body:27", "27", "2", 26, 1, "body"⟩, ⟨"body:28", "26", "", 25, 8, "body"⟩, ⟨"body:30", "28", "", 27, 0, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:31", "35", "", 34, 0, "body"⟩, ⟨"body:31", "37", "", 36, 10, "body"⟩, ⟨"body:32", "30", "", 29, 2, "body"⟩, ⟨"body:32", "34", "", 33, 2, "body"⟩, ⟨"body:33", "30", "", 29, 2, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:34", "33", "", 32, 2, "body"⟩, ⟨"body:35", "34", "", 33, 2, "body"⟩, ⟨"body:36", "24", "", 23, 4, "body"⟩, ⟨"body:36", "35", "", 34, 0, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩, ⟨"body:37", "39", "", 38, 3, "body"⟩, ⟨"body:39", "38", "", 37, 0, "body"⟩, ⟨"body:39", "38", "", 37, 0, "body"⟩, ⟨"body:40", "39", "", 38, 3, "body"⟩, ⟨"body:40", "40", "1/b", 39, 2, "body"⟩, ⟨"body:40", "40", "1/c", 39, 3, "body"⟩, ⟨"body:41", "79", "", 80, 4, "body"⟩, ⟨"body:44", "34", "", 33, 2, "body"⟩, ⟨"body:44", "37", "", 36, 10, "body"⟩, ⟨"body:44", "40", "", 39, 5, "body"⟩, ⟨"body:44", "43", "", 42, 0, "body"⟩, ⟨"body:47", "47", "1", 46, 0, "body"⟩, ⟨"body:47", "47", "2", 46, 1, "body"⟩, ⟨"body:48", "47", "", 46, 3, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:49", "49", "1", 49, 0, "body"⟩, ⟨"body:52", "50", "", 50, 5, "body"⟩, ⟨"body:52", "51", "", 51, 3, "body"⟩, ⟨"body:55", "54", "6", 54, 5, "body"⟩, ⟨"body:55", "188", "", 190, 0, "body"⟩, ⟨"body:55", "184", "", 186, 3, "body"⟩, ⟨"body:55", "55", "3", 55, 2, "body"⟩, ⟨"body:55", "55", "3", 55, 2, "body"⟩, ⟨"body:57", "57", "3", 57, 11, "body"⟩, ⟨"body:58", "58", "1", 58, 0, "body"⟩, ⟨"body:59", "59", "6", 59, 10, "body"⟩, ⟨"body:61", "61", "2", 61, 4, "body"⟩, ⟨"body:61", "61", "1", 61, 0, "body"⟩, ⟨"body:62", "60", "", 60, 15, "body"⟩, ⟨"body:62", "60", "2", 60, 2, "body"⟩, ⟨"body:62", "60", "", 60, 15, "body"⟩, ⟨"body:62", "61", "", 61, 8, "body"⟩, ⟨"body:62", "62", "1", 62, 0, "body"⟩, ⟨"body:62", "62", "9", 62, 10, "body"⟩, ⟨"body:63", "63", "1", 63, 0, "body"⟩, ⟨"body:63", "63", "2", 63, 2, "body"⟩, ⟨"body:68", "67", "", 67, 8, "body"⟩, ⟨"body:72", "65", "", 65, 4, "body"⟩, ⟨"body:72", "72", "1", 72, 0, "body"⟩, ⟨"body:72", "72", "3", 72, 3, "body"⟩, ⟨"body:73", "61", "", 61, 8, "body"⟩, ⟨"body:73", "73", "1", 74, 0, "body"⟩, ⟨"body:74", "74", "1", 75, 0, "body"⟩, ⟨"body:75", "65", "", 65, 4, "body"⟩, ⟨"body:75", "72", "", 72, 5, "body"⟩, ⟨"body:75", "63", "", 63, 5, "body"⟩, ⟨"body:75", "75", "1", 76, 0, "body"⟩, ⟨"body:75", "75", "2", 76, 2, "body"⟩, ⟨"body:77", "77", "1", 78, 0, "body"⟩, ⟨"body:78", "78", "4", 79, 3, "body"⟩, ⟨"body:80", "71", "", 71, 5, "body"⟩, ⟨"body:81", "93", "", 94, 12, "body"⟩, ⟨"body:81", "94", "", 95, 2, "body"⟩, ⟨"body:81", "103", "", 104, 0, "body"⟩, ⟨"body:83", "83", "1", 84, 0, "body"⟩, ⟨"body:84", "84", "1", 85, 0, "body"⟩, ⟨"body:85", "84", "", 85, 21, "body"⟩, ⟨"body:85", "85", "4", 86, 5, "body"⟩, ⟨"body:86", "90", "", 91, 45, "body"⟩, ⟨"body:87", "87", "1", 88, 0, "body"⟩, ⟨"body:88", "70", "", 70, 1, "body"⟩, ⟨"body:88", "88", "1", 89, 0, "body"⟩, ⟨"body:88", "88", "2", 89, 3, "body"⟩, ⟨"body:88", "88", "3", 89, 4, "body"⟩, ⟨"body:88", "88", "1", 89, 0, "body"⟩, ⟨"body:90", "54", "", 54, 6, "body"⟩, ⟨"body:90", "90", "7", 91, 16, "body"⟩, ⟨"body:90", "90", "8", 91, 17, "body"⟩, ⟨"body:90", "90", "16", 91, 41, "body"⟩, ⟨"body:93", "27", "2", 26, 1, "body"⟩, ⟨"body:93", "27", "3", 26, 2, "body"⟩, ⟨"body:93", "93", "1/a", 94, 1, "body"⟩, ⟨"body:93", "93", "1/c", 94, 3, "body"⟩, ⟨"body:93", "93", "1/d", 94, 4, "body"⟩, ⟨"body:93", "93", "1/b", 94, 2, "body"⟩, ⟨"body:93", "93", "2", 94, 5, "body"⟩, ⟨"body:93", "93", "2", 94, 5, "body"⟩, ⟨"body:93", "93", "3", 94, 8, "body"⟩, ⟨"body:95", "90", "", 91, 45, "body"⟩, ⟨"body:95", "95", "3", 96, 3, "body"⟩, ⟨"body:95", "95", "5", 96, 5, "body"⟩, ⟨"body:95", "95", "6", 96, 9, "body"⟩, ⟨"body:95", "95", "8", 96, 14, "body"⟩, ⟨"body:97", "97", "1", 98, 0, "body"⟩, ⟨"body:98", "134", "", 136, 2, "body"⟩, ⟨"body:98", "98", "1", 99, 0, "body"⟩, ⟨"body:98", "98", "2", 99, 1, "body"⟩, ⟨"body:99", "99", "1", 100, 0, "body"⟩, ⟨"body:99", "99", "1", 100, 0, "body"⟩, ⟨"body:99", "99", "2", 100, 9, "body"⟩, ⟨"body:99", "99", "1", 100, 0, "body"⟩, ⟨"body:99", "99", "4", 100, 11, "body"⟩, ⟨"body:99", "99", "1", 100, 0, "body"⟩, ⟨"body:99", "99", "4", 100, 11, "body"⟩, ⟨"body:100", "99", "", 100, 16, "body"⟩, ⟨"body:101", "101", "1", 102, 0, "body"⟩, ⟨"body:101", "101", "1", 102, 0, "body"⟩, ⟨"body:101", "101", "1", 102, 0, "body"⟩, ⟨"body:102", "57", "", 57, 13, "body"⟩, ⟨"body:102", "102", "1", 103, 0, "body"⟩, ⟨"body:104", "62", "", 62, 20, "body"⟩, ⟨"body:104", "104", "1", 105, 0, "body"⟩, ⟨"body:104", "104", "1", 105, 0, "body"⟩, ⟨"body:104", "104", "2", 105, 2, "body"⟩, ⟨"body:104", "104", "3", 105, 3, "body"⟩, ⟨"body:104", "104", "1", 105, 0, "body"⟩, ⟨"body:107", "107", "1", 109, 0, "body"⟩, ⟨"body:107", "107", "3", 109, 10, "body"⟩, ⟨"body:111", "111", "2", 113, 3, "body"⟩, ⟨"body:111", "111", "1", 113, 0, "body"⟩, ⟨"body:112", "110", "2/a", 112, 2, "body"⟩, ⟨"body:112", "110", "", 112, 13, "body"⟩, ⟨"body:112", "111", "", 113, 5, "body"⟩, ⟨"body:112", "112", "1", 114, 0, "body"⟩, ⟨"body:112", "112", "3", 114, 2, "body"⟩, ⟨"body:112", "112", "8", 114, 18, "body"⟩, ⟨"body:113", "113", "1", 115, 0, "body"⟩, ⟨"body:113", "113", "1", 115, 0, "body"⟩, ⟨"body:115", "115", "3", 117, 3, "body"⟩, ⟨"body:115", "115", "4", 117, 4, "body"⟩, ⟨"body:116", "111", "", 113, 5, "body"⟩, ⟨"body:116", "116", "1", 118, 0, "body"⟩, ⟨"body:118", "115", "", 117, 6, "body"⟩, ⟨"body:118", "118", "1", 120, 0, "body"⟩, ⟨"body:118", "118", "1", 120, 0, "body"⟩, ⟨"body:121", "121", "1", 123, 0, "body"⟩, ⟨"body:121", "121", "2", 123, 1, "body"⟩, ⟨"body:121", "121", "1", 123, 0, "body"⟩, ⟨"body:123", "134", "", 136, 2, "body"⟩, ⟨"body:125", "125", "1", 127, 0, "body"⟩, ⟨"body:125", "125", "5", 127, 4, "body"⟩, ⟨"body:128", "107", "", 109, 12, "body"⟩, ⟨"body:130", "130", "1", 133, 0, "body"⟩, ⟨"body:130", "130", "1", 133, 0, "body"⟩, ⟨"body:130", "130", "1", 133, 0, "body"⟩, ⟨"body:130", "130", "2", 133, 1, "body"⟩, ⟨"body:132", "95", "", 96, 17, "body"⟩, ⟨"body:133", "132", "", 134, 8, "body"⟩, ⟨"body:133", "133", "1", 135, 0, "body"⟩, ⟨"body:135", "134", "", 136, 2, "body"⟩, ⟨"body:135", "135", "1", 137, 0, "body"⟩, ⟨"body:136", "132", "", 134, 8, "body"⟩, ⟨"body:136", "134", "", 136, 2, "body"⟩, ⟨"body:136", "136", "1", 138, 0, "body"⟩, ⟨"body:136", "136", "1", 138, 0, "body"⟩, ⟨"body:136", "136", "4", 138, 3, "body"⟩, ⟨"body:136", "136", "6", 138, 5, "body"⟩, ⟨"body:137", "137", "1", 139, 0, "body"⟩, ⟨"body:138", "137", "", 139, 4, "body"⟩, ⟨"body:139", "143", "", 145, 3, "body"⟩, ⟨"body:142", "140", "", 142, 5, "body"⟩, ⟨"body:142", "142", "1", 144, 0, "body"⟩, ⟨"body:144", "144", "1/b", 146, 2, "body"⟩, ⟨"body:145", "142", "", 144, 7, "body"⟩, ⟨"body:145", "143", "", 145, 3, "body"⟩]
def instr_198_internalRefs_1 : List InternalRef :=
  [⟨"body:145", "144", "", 146, 13, "body"⟩, ⟨"body:145", "145", "1", 147, 0, "body"⟩, ⟨"body:146", "145", "", 147, 8, "body"⟩, ⟨"body:148", "148", "4", 150, 3, "body"⟩, ⟨"body:148", "148", "10", 150, 13, "body"⟩, ⟨"body:153", "142", "", 144, 7, "body"⟩, ⟨"body:153", "153", "1", 155, 0, "body"⟩, ⟨"body:153", "153", "2", 155, 1, "body"⟩, ⟨"body:154", "155", "", 157, 4, "body"⟩, ⟨"body:155", "155", "1", 157, 0, "body"⟩, ⟨"body:155", "155", "2", 157, 1, "body"⟩, ⟨"body:158", "184", "", 186, 3, "body"⟩, ⟨"body:158", "188", "", 190, 0, "body"⟩, ⟨"body:158", "55", "", 55, 14, "body"⟩, ⟨"body:158", "158", "1/a", 160, 1, "body"⟩, ⟨"body:159", "159", "1", 161, 0, "body"⟩, ⟨"body:159", "159", "2", 161, 1, "body"⟩, ⟨"body:159", "159", "1", 161, 0, "body"⟩, ⟨"body:159", "159", "2", 161, 1, "body"⟩, ⟨"body:160", "154", "", 156, 7, "body"⟩, ⟨"body:161", "161", "1", 163, 0, "body"⟩, ⟨"body:162", "162", "1", 164, 0, "body"⟩, ⟨"body:165", "157", "", 159, 3, "body"⟩, ⟨"body:165", "165", "1", 167, 0, "body"⟩, ⟨"body:166", "154", "", 156, 7, "body"⟩, ⟨"body:166", "166", "1", 168, 0, "body"⟩, ⟨"body:167", "132", "", 134, 8, "body"⟩, ⟨"body:170", "170", "a", 172, 0, "body"⟩, ⟨"body:170", "170", "c/i", 172, 10, "body"⟩, ⟨"body:172", "55", "", 55, 14, "body"⟩, ⟨"body:172", "172", "2", 174, 9, "body"⟩, ⟨"body:172", "172", "1", 174, 0, "body"⟩, ⟨"body:175", "180", "", 182, 11, "body"⟩, ⟨"body:175", "181", "", 183, 0, "body"⟩, ⟨"body:175", "182", "", 184, 0, "body"⟩, ⟨"body:175", "134", "", 136, 2, "body"⟩, ⟨"body:175", "175", "j", 177, 9, "body"⟩, ⟨"body:184", "186", "", 188, 4, "body"⟩, ⟨"body:188", "184", "", 186, 3, "body"⟩, ⟨"body:188", "186", "", 188, 4, "body"⟩, ⟨"body:188", "187", "", 189, 0, "body"⟩, ⟨"body:190", "193", "", 196, 2, "body"⟩, ⟨"body:191", "188", "", 190, 0, "body"⟩, ⟨"body:191", "189", "", 191, 0, "body"⟩, ⟨"body:191", "195", "", 198, 4, "body"⟩, ⟨"body:191", "191", "1", 194, 0, "body"⟩, ⟨"body:191", "191", "1", 194, 0, "body"⟩, ⟨"body:191", "191", "1", 194, 0, "body"⟩, ⟨"body:193", "174", "", 176, 0, "body"⟩, ⟨"body:194", "177", "", 179, 5, "body"⟩, ⟨"body:194", "176", "", 178, 6, "body"⟩, ⟨"body:197", "197", "1", 200, 0, "body"⟩, ⟨"body:200", "200", "1", 203, 0, "body"⟩, ⟨"body:202", "201", "", 204, 14, "body"⟩, ⟨"body:202", "209", "", 212, 7, "body"⟩, ⟨"body:202", "210", "", 213, 7, "body"⟩, ⟨"body:202", "202", "1", 205, 0, "body"⟩, ⟨"body:202", "202", "2", 205, 1, "body"⟩, ⟨"body:202", "202", "2", 205, 1, "body"⟩, ⟨"body:202", "202", "2", 205, 1, "body"⟩, ⟨"body:202", "202", "4", 205, 3, "body"⟩, ⟨"body:209", "209", "1", 212, 0, "body"⟩, ⟨"body:209", "209", "1", 212, 0, "body"⟩, ⟨"body:210", "210", "1", 213, 0, "body"⟩, ⟨"body:212", "212", "1", 215, 0, "body"⟩, ⟨"body:212", "212", "1", 215, 0, "body"⟩, ⟨"body:213", "212", "", 215, 7, "body"⟩, ⟨"body:213", "212", "", 215, 7, "body"⟩, ⟨"body:215", "202", "", 205, 7, "body"⟩, ⟨"body:215", "206", "", 209, 0, "body"⟩, ⟨"body:215", "209", "", 212, 7, "body"⟩, ⟨"body:215", "210", "", 213, 7, "body"⟩, ⟨"body:215", "202", "", 205, 7, "body"⟩, ⟨"body:215", "206", "", 209, 0, "body"⟩, ⟨"body:215", "209", "", 212, 7, "body"⟩, ⟨"body:215", "210", "", 213, 7, "body"⟩, ⟨"body:215", "209", "", 212, 7, "body"⟩, ⟨"body:215", "210", "", 213, 7, "body"⟩, ⟨"body:215", "209", "", 212, 7, "body"⟩, ⟨"body:215", "210", "", 213, 7, "body"⟩, ⟨"body:215", "215", "4", 218, 3, "body"⟩, ⟨"body:218", "208", "", 211, 6, "body"⟩, ⟨"body:218", "209", "", 212, 7, "body"⟩, ⟨"body:218", "210", "", 213, 7, "body"⟩, ⟨"body:219", "219", "1", 222, 0, "body"⟩, ⟨"body:219", "219", "4", 222, 3, "body"⟩, ⟨"body:225", "225", "1", 228, 0, "body"⟩, ⟨"body:225", "225", "2", 228, 1, "body"⟩, ⟨"body:233", "233", "1", 236, 0, "body"⟩, ⟨"body:234", "234", "1", 237, 0, "body"⟩, ⟨"body:239", "239", "1", 242, 0, "body"⟩, ⟨"body:240", "240", "1", 243, 0, "body"⟩]
def instr_198_internalRefs : List InternalRef :=
  instr_198_internalRefs_0 ++ (instr_198_internalRefs_1)
def instr_198_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "ACT-V-1898", 164), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "Electoral Rolls Act 1974", 962), ("body:2", "ORD-VIII-2000", 771), ("body:10", "ORD-V-2003", 750), ("body:17", "the Constitution", 962), ("body:25", "ORD-VIII-2000", 771), ("body:25", "ORD-VIII-2000", 771), ("body:37", "ORD-VIII-2000", 771), ("body:48A", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:57", "the Constitution", 962), ("body:58", "the Constitution", 962), ("body:60", "ORD-XIX-1961", 806), ("body:60", "ACT-X-1873", 257), ("body:65", "ORD-XIX-1961", 806), ("body:65", "ACT-X-1873", 257), ("body:72", "ORD-XIX-1961", 806), ("body:72", "ACT-X-1873", 257), ("body:72B", "Elections (Amendment) Ordinance, 2021", 962), ("body:72B", "the Constitution", 962), ("body:94", "ACT-II-1951", 33), ("body:94", "ORD-VIII-2000", 771), ("body:115", "ORD-XIX-1961", 806), ("body:115", "ACT-X-1873", 257), ("body:126", "ACT-V-1908", 165), ("body:141", "ACT-V-1908", 165), ("body:144", "ACT-V-1908", 165), ("body:148", "ACT-V-1908", 165), ("body:148", "PO-X-1984", 961), ("body:148", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:192", "ACT-XLV-1860", 399), ("body:196", "ACT-XLV-1860", 399), ("body:200", "the Constitution", 962), ("body:230", "ACT-VIII-2017", 254), ("body:230", "ACT-XXX-2022", 596), ("body:230", "ORD-LII-2000", 714), ("body:231", "ACT-VII-2023", 236), ("body:231", "ACT-XIX-2017", 374), ("body:232", "the Constitution", 962), ("body:232", "the Constitution", 962), ("body:232", "the Constitution", 962), ("body:241", "Electoral Rolls Act, 1974", 962), ("body:241", "ACT-XXXIV-1974", 623), ("body:241", "Senate (Election) Act, 1975", 962), ("body:241", "Representation of the People Act, 1976", 962), ("body:241", "Election Commission Order, 2002", 962)]
def instr_198_externalRefs_1 : List (String × String × Nat) :=
  [("body:241", "Conduct of General Elections Order, 2002", 962), ("body:241", "Political Parties Order, 2002", 962), ("body:241", "Allocation of Symbols Order, 2002", 962), ("sch1:1", "the Constitution", 962), ("sch1:1", "the Constitution", 962)]
def instr_198_externalRefs : List (String × String × Nat) :=
  instr_198_externalRefs_0 ++ (instr_198_externalRefs_1)
def instr_198_defRefs : List (String × String × Nat) :=
  []
def instr_198 : Instr :=
  { code := "ACT-XXXIII-2017",
    title := "Elections Act, 2017",
    year := 2017,
    sections := instr_198_sections,
    defs := instr_198_defs,
    internalRefs := instr_198_internalRefs,
    externalRefs := instr_198_externalRefs,
    defRefs := instr_198_defRefs }
def instr_198_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_198_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_198_sections, [], instr_198_internalRefs_0, [], []⟩ = instr_198_missing_sec_expected_0 := by decide +kernel
def instr_198_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_198_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_198_sections, [], instr_198_internalRefs_1, [], []⟩ = instr_198_missing_sec_expected_1 := by decide +kernel
theorem instr_198_missing_sec : internalMissingSectionFaults instr_198 = instr_198_missing_sec_expected_0 ++ (instr_198_missing_sec_expected_1) :=
  ((splitMissingSection instr_198 instr_198_sections instr_198_internalRefs_0 (instr_198_internalRefs_1) rfl rfl).trans
    (appEq instr_198_missing_sec_0 instr_198_missing_sec_1))
def instr_198_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_198_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_198_sections, [], instr_198_internalRefs_0, [], []⟩ = instr_198_omitted_sec_expected_0 := by decide +kernel
def instr_198_omitted_sec_expected_1 : List (String × String) :=
  []
theorem instr_198_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_198_sections, [], instr_198_internalRefs_1, [], []⟩ = instr_198_omitted_sec_expected_1 := by decide +kernel
theorem instr_198_omitted_sec : internalOmittedSectionFaults instr_198 = instr_198_omitted_sec_expected_0 ++ (instr_198_omitted_sec_expected_1) :=
  ((splitOmittedSection instr_198 instr_198_sections instr_198_internalRefs_0 (instr_198_internalRefs_1) rfl rfl).trans
    (appEq instr_198_omitted_sec_0 instr_198_omitted_sec_1))
def instr_198_missing_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_198_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_198_sections, [], instr_198_internalRefs_0, [], []⟩ = instr_198_missing_sub_expected_0 := by decide +kernel
def instr_198_missing_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_198_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_198_sections, [], instr_198_internalRefs_1, [], []⟩ = instr_198_missing_sub_expected_1 := by decide +kernel
theorem instr_198_missing_sub : internalMissingSubFaults instr_198 = instr_198_missing_sub_expected_0 ++ (instr_198_missing_sub_expected_1) :=
  ((splitMissingSub instr_198 instr_198_sections instr_198_internalRefs_0 (instr_198_internalRefs_1) rfl rfl).trans
    (appEq instr_198_missing_sub_0 instr_198_missing_sub_1))
def instr_198_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_198_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_198_sections, [], instr_198_internalRefs_0, [], []⟩ = instr_198_omitted_sub_expected_0 := by decide +kernel
def instr_198_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_198_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_198_sections, [], instr_198_internalRefs_1, [], []⟩ = instr_198_omitted_sub_expected_1 := by decide +kernel
theorem instr_198_omitted_sub : internalOmittedSubFaults instr_198 = instr_198_omitted_sub_expected_0 ++ (instr_198_omitted_sub_expected_1) :=
  ((splitOmittedSub instr_198 instr_198_sections instr_198_internalRefs_0 (instr_198_internalRefs_1) rfl rfl).trans
    (appEq instr_198_omitted_sub_0 instr_198_omitted_sub_1))
def instr_198_external_expected_0 : List (String × String) :=
  [("body:2", "the Constitution"), ("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "Electoral Rolls Act 1974"), ("body:17", "the Constitution"), ("body:48A", "the Constitution of the Islamic Republic of Pakistan, 1973"), ("body:57", "the Constitution"), ("body:58", "the Constitution"), ("body:72B", "Elections (Amendment) Ordinance, 2021"), ("body:72B", "the Constitution"), ("body:200", "the Constitution"), ("body:232", "the Constitution"), ("body:232", "the Constitution"), ("body:232", "the Constitution"), ("body:241", "Electoral Rolls Act, 1974"), ("body:241", "Senate (Election) Act, 1975"), ("body:241", "Representation of the People Act, 1976"), ("body:241", "Election Commission Order, 2002")]
theorem instr_198_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_198_externalRefs_0, []⟩ = instr_198_external_expected_0 := by decide +kernel
def instr_198_external_expected_1 : List (String × String) :=
  [("body:241", "Conduct of General Elections Order, 2002"), ("body:241", "Political Parties Order, 2002"), ("body:241", "Allocation of Symbols Order, 2002"), ("sch1:1", "the Constitution"), ("sch1:1", "the Constitution")]
theorem instr_198_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_198_externalRefs_1, []⟩ = instr_198_external_expected_1 := by decide +kernel
theorem instr_198_external : externalFaults statuteIndex statuteIndexTree instr_198 = instr_198_external_expected_0 ++ (instr_198_external_expected_1) :=
  ((splitExternal statuteIndex statuteIndexTree instr_198 instr_198_externalRefs_0 (instr_198_externalRefs_1) rfl).trans
    (appEq instr_198_external_0 instr_198_external_1))
theorem instr_198_defrefs : defRefFaults instr_198 = [] := by decide +kernel
theorem instr_198_dup_secs : duplicateSectionKeys instr_198 = ["body:130", "sch1:1", "sch1:2", "sch1:3", "sch1:5", "sch1:6", "sch1:7"] := by decide +kernel
def instr_198_dup_subs_expected_0 : List (String × String) := []
theorem instr_198_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_198_sections_0, [], [], [], []⟩ = instr_198_dup_subs_expected_0 := by decide +kernel
def instr_198_dup_subs_expected_1 : List (String × String) := []
theorem instr_198_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_198_sections_1, [], [], [], []⟩ = instr_198_dup_subs_expected_1 := by decide +kernel
def instr_198_dup_subs_expected_2 : List (String × String) := []
theorem instr_198_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_198_sections_2, [], [], [], []⟩ = instr_198_dup_subs_expected_2 := by decide +kernel
def instr_198_dup_subs_expected_3 : List (String × String) := []
theorem instr_198_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_198_sections_3, [], [], [], []⟩ = instr_198_dup_subs_expected_3 := by decide +kernel
def instr_198_dup_subs_expected_4 : List (String × String) := []
theorem instr_198_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_198_sections_4, [], [], [], []⟩ = instr_198_dup_subs_expected_4 := by decide +kernel
def instr_198_dup_subs_expected_5 : List (String × String) := [("sch1:7", "hours"), ("sch1:7", "date")]
theorem instr_198_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_198_sections_5, [], [], [], []⟩ = instr_198_dup_subs_expected_5 := by decide +kernel
def instr_198_dup_subs_expected_6 : List (String × String) := []
theorem instr_198_dup_subs_6 : duplicateSubPaths ⟨"", "", 0, instr_198_sections_6, [], [], [], []⟩ = instr_198_dup_subs_expected_6 := by decide +kernel
theorem instr_198_dup_subs : duplicateSubPaths instr_198 = instr_198_dup_subs_expected_0 ++ (instr_198_dup_subs_expected_1 ++ (instr_198_dup_subs_expected_2 ++ (instr_198_dup_subs_expected_3 ++ (instr_198_dup_subs_expected_4 ++ (instr_198_dup_subs_expected_5 ++ (instr_198_dup_subs_expected_6)))))) := ((splitDupSub instr_198_sections_0 (instr_198_sections_1 ++ (instr_198_sections_2 ++ (instr_198_sections_3 ++ (instr_198_sections_4 ++ (instr_198_sections_5 ++ (instr_198_sections_6))))))).trans (appEq instr_198_dup_subs_0 ((splitDupSub instr_198_sections_1 (instr_198_sections_2 ++ (instr_198_sections_3 ++ (instr_198_sections_4 ++ (instr_198_sections_5 ++ (instr_198_sections_6)))))).trans (appEq instr_198_dup_subs_1 ((splitDupSub instr_198_sections_2 (instr_198_sections_3 ++ (instr_198_sections_4 ++ (instr_198_sections_5 ++ (instr_198_sections_6))))).trans (appEq instr_198_dup_subs_2 ((splitDupSub instr_198_sections_3 (instr_198_sections_4 ++ (instr_198_sections_5 ++ (instr_198_sections_6)))).trans (appEq instr_198_dup_subs_3 ((splitDupSub instr_198_sections_4 (instr_198_sections_5 ++ (instr_198_sections_6))).trans (appEq instr_198_dup_subs_4 ((splitDupSub instr_198_sections_5 (instr_198_sections_6)).trans (appEq instr_198_dup_subs_5 instr_198_dup_subs_6))))))))))))
theorem instr_198_body_gaps : bodySectionGaps instr_198 = [131] := by decide +kernel

-- ACT-IX-1910: Electricity Act, 1910
def instr_199_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:aerial line", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:area of supply", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:consumer", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:daily fine", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:distributing main", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:electric supply line", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:energy", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:main", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:public lamp", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:service line", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/m", .inForce⟩, ⟨"def:street", .inForce⟩, ⟨"1/ii/n", .inForce⟩, ⟨"def:works", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19A", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"7/expl", .inForce⟩]⟩,
   ⟨"body", "26A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29A", .inForce, []⟩]
def instr_199_sections_1 : List Section :=
  [⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "39A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "50A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "54A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54B", .inForce, []⟩,
   ⟨"body", "54C", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/e/iv", .inForce⟩, ⟨"1/e/v", .inForce⟩, ⟨"1/e/vi", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/d/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_199_sections : List Section :=
  instr_199_sections_0 ++ (instr_199_sections_1)
def instr_199_defs : List String :=
  ["aerial line", "area of supply", "consumer", "daily fine", "distributing main", "electric supply line", "energy", "licensee", "main", "prescribed", "public lamp", "service line", "street", "works"]
def instr_199_internalRefs : List InternalRef :=
  [⟨"body:3", "10", "b", 9, 1, "body"⟩, ⟨"body:3", "5", "", 4, 10, "body"⟩, ⟨"body:3", "7", "", 6, 12, "body"⟩, ⟨"body:3", "5", "", 4, 10, "body"⟩, ⟨"body:3", "7", "", 6, 12, "body"⟩, ⟨"body:4", "3", "2/f", 2, 14, "body"⟩, ⟨"body:4", "4", "3/b", 3, 10, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "a", 4, 0, "body"⟩, ⟨"body:5", "5", "b", 4, 1, "body"⟩, ⟨"body:5", "5", "b", 4, 1, "body"⟩, ⟨"body:5", "5", "c", 4, 3, "body"⟩, ⟨"body:5", "5", "b", 4, 1, "body"⟩, ⟨"body:5", "5", "d", 4, 4, "body"⟩, ⟨"body:5", "5", "a", 4, 0, "body"⟩, ⟨"body:6", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 2, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "5", "f", 4, 8, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 2, "body"⟩, ⟨"body:10", "5", "", 4, 10, "body"⟩, ⟨"body:10", "7", "", 6, 12, "body"⟩, ⟨"body:10", "8", "", 7, 1, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 6, "body"⟩, ⟨"body:12", "12", "2", 11, 6, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "13", "1/a", 12, 1, "body"⟩, ⟨"body:13", "13", "1/a", 12, 1, "body"⟩, ⟨"body:13", "13", "1/d", 12, 4, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "14", "2/b", 13, 3, "body"⟩, ⟨"body:14", "14", "2/b", 13, 3, "body"⟩, ⟨"body:14", "14", "2/e", 13, 6, "body"⟩, ⟨"body:14", "14", "2/f", 13, 7, "body"⟩, ⟨"body:14", "14", "2/f", 13, 7, "body"⟩, ⟨"body:15", "34", "1", 36, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "2", 15, 5, "body"⟩, ⟨"body:18", "13", "3", 12, 9, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "3", 17, 3, "body"⟩, ⟨"body:19", "12", "3", 11, 8, "body"⟩, ⟨"body:20", "20", "1", 20, 0, "body"⟩, ⟨"body:21", "23", "2", 23, 1, "body"⟩, ⟨"body:21", "26", "7", 26, 10, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "2", 21, 2, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:23", "23", "3/c", 23, 5, "body"⟩, ⟨"body:24", "24", "1", 24, 0, "body"⟩, ⟨"body:26", "26", "1", 26, 0, "body"⟩, ⟨"body:26", "26", "6", 26, 8, "body"⟩, ⟨"body:26", "26", "1", 26, 0, "body"⟩, ⟨"body:26", "26", "1", 26, 0, "body"⟩, ⟨"body:26", "26", "1", 26, 0, "body"⟩, ⟨"body:26", "26", "4", 26, 4, "body"⟩, ⟨"body:26", "26", "5", 26, 6, "body"⟩, ⟨"body:26", "26", "1", 26, 0, "body"⟩, ⟨"body:26A", "23", "", 23, 11, "body"⟩, ⟨"body:28", "28", "1", 29, 0, "body"⟩, ⟨"body:29", "28", "", 29, 2, "body"⟩, ⟨"body:29", "12", "", 11, 12, "body"⟩, ⟨"body:29", "19", "", 18, 2, "body"⟩, ⟨"body:29", "12", "", 11, 12, "body"⟩, ⟨"body:29", "19", "", 18, 2, "body"⟩, ⟨"body:29", "12", "", 11, 12, "body"⟩, ⟨"body:29", "19", "", 18, 2, "body"⟩, ⟨"body:29", "29", "1", 30, 0, "body"⟩, ⟨"body:29", "29", "1", 30, 0, "body"⟩, ⟨"body:29", "29", "3", 30, 2, "body"⟩, ⟨"body:30", "30", "1/b", 32, 2, "body"⟩, ⟨"body:32", "32", "1", 34, 0, "body"⟩, ⟨"body:36A", "37", "", 40, 16, "body"⟩, ⟨"body:37", "37", "2/f", 40, 7, "body"⟩, ⟨"body:37", "37", "2/h", 40, 9, "body"⟩, ⟨"body:38", "37", "", 40, 16, "body"⟩, ⟨"body:39", "39", "1", 42, 0, "body"⟩, ⟨"body:39", "39", "1", 42, 0, "body"⟩, ⟨"body:39A", "39A", "1", 43, 0, "body"⟩, ⟨"body:41", "28", "", 29, 2, "body"⟩, ⟨"body:42", "27", "", 28, 0, "body"⟩, ⟨"body:42", "51", "", 56, 0, "body"⟩, ⟨"body:42", "34", "2", 36, 1, "body"⟩, ⟨"body:43", "30", "", 32, 10, "body"⟩, ⟨"body:44", "26", "", 26, 13, "body"⟩, ⟨"body:44", "44", "a", 48, 0, "body"⟩, ⟨"body:44", "44", "b", 48, 1, "body"⟩, ⟨"body:44", "44", "c", 48, 2, "body"⟩, ⟨"body:47", "39", "", 42, 6, "body"⟩, ⟨"body:47", "46", "", 50, 0, "body"⟩, ⟨"body:47", "13", "", 12, 11, "body"⟩, ⟨"body:47", "14", "", 13, 11, "body"⟩, ⟨"body:47", "15", "", 14, 8, "body"⟩, ⟨"body:47", "17", "", 16, 7, "body"⟩, ⟨"body:47", "32", "", 34, 5, "body"⟩, ⟨"body:48", "39", "", 42, 6, "body"⟩, ⟨"body:48", "47", "", 51, 1, "body"⟩, ⟨"body:49", "39", "", 42, 6, "body"⟩, ⟨"body:49", "40", "", 44, 0, "body"⟩, ⟨"body:49", "44", "", 48, 3, "body"⟩, ⟨"body:49", "45", "", 49, 0, "body"⟩, ⟨"body:49", "46", "", 50, 0, "body"⟩, ⟨"body:51", "12", "", 11, 12, "body"⟩, ⟨"body:51", "16", "", 15, 7, "body"⟩, ⟨"body:51", "18", "", 17, 6, "body"⟩, ⟨"body:51", "19", "", 18, 2, "body"⟩, ⟨"body:54", "4", "2", 3, 7, "body"⟩, ⟨"body:54", "5", "f", 4, 8, "body"⟩, ⟨"body:54", "6", "2", 5, 1, "body"⟩, ⟨"body:54", "14", "2/h", 13, 9, "body"⟩, ⟨"body:54", "16", "2", 15, 5, "body"⟩, ⟨"body:54", "18", "2", 17, 2, "body"⟩, ⟨"body:54", "18", "4", 17, 4, "body"⟩, ⟨"body:54", "26", "4", 26, 4, "body"⟩, ⟨"body:54C", "24", "1", 24, 0, "body"⟩, ⟨"body:54C", "54C", "1", 62, 0, "body"⟩, ⟨"body:55", "13", "", 12, 11, "body"⟩, ⟨"body:55", "18", "", 17, 6, "body"⟩, ⟨"body:55", "34", "2", 36, 1, "body"⟩, ⟨"body:55", "55", "2", 63, 0, "body"⟩, ⟨"sch1:1", "26", "", 26, 13, "body"⟩]
def instr_199_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIII-1885", 320), ("body:29A", "ACT-IX-1890", 104), ("body:30", "ACT-XXV-1934", 550), ("body:30", "ACT-IV-1923", 82), ("body:30", "ACT-IX-1890", 104), ("body:38", "ACT-X-1897", 260), ("body:50A", "ACT-V-1898", 164), ("body:51", "ACT-XIII-1885", 320), ("body:54C", "Electricity (Amendment) Ordinance, 1979", 962), ("body:57", "ACT-I-1894", 5), ("body:57", "ACT-I-1894", 5), ("body:58", "Indian Electricity Act, 1903", 962)]
def instr_199_defRefs : List (String × String × Nat) :=
  []
def instr_199 : Instr :=
  { code := "ACT-IX-1910",
    title := "Electricity Act, 1910",
    year := 1910,
    sections := instr_199_sections,
    defs := instr_199_defs,
    internalRefs := instr_199_internalRefs,
    externalRefs := instr_199_externalRefs,
    defRefs := instr_199_defRefs }
theorem instr_199_missing_sec : internalMissingSectionFaults instr_199 = [] := by decide +kernel
theorem instr_199_omitted_sec : internalOmittedSectionFaults instr_199 = [] := by decide +kernel
theorem instr_199_missing_sub : internalMissingSubFaults instr_199 = [("body:55", "55", "2")] := by decide +kernel
theorem instr_199_omitted_sub : internalOmittedSubFaults instr_199 = [] := by decide +kernel
theorem instr_199_external : externalFaults statuteIndex statuteIndexTree instr_199 = [("body:54C", "Electricity (Amendment) Ordinance, 1979"), ("body:58", "Indian Electricity Act, 1903")] := by decide +kernel
theorem instr_199_defrefs : defRefFaults instr_199 = [] := by decide +kernel
theorem instr_199_dup_secs : duplicateSectionKeys instr_199 = [] := by decide +kernel
def instr_199_dup_subs_expected_0 : List (String × String) := []
theorem instr_199_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_199_sections_0, [], [], [], []⟩ = instr_199_dup_subs_expected_0 := by decide +kernel
def instr_199_dup_subs_expected_1 : List (String × String) := [("sch1:1", "1/a"), ("sch1:1", "1/b"), ("sch1:1", "1/c"), ("sch1:1", "1/a"), ("sch1:1", "1/b"), ("sch1:1", "1"), ("sch1:1", "1/a"), ("sch1:1", "1/b"), ("sch1:1", "1/a"), ("sch1:1", "1/b"), ("sch1:1", "1/c"), ("sch1:1", "1/d"), ("sch1:1", "1/e"), ("sch1:1", "1/a"), ("sch1:1", "1/b"), ("sch1:1", "2"), ("sch1:1", "3"), ("sch1:1", "4"), ("sch1:1", "1"), ("sch1:1", "2"), ("sch1:1", "1"), ("sch1:1", "1/a"), ("sch1:1", "1/b"), ("sch1:1", "1/c"), ("sch1:1", "1/d"), ("sch1:1", "2"), ("sch1:1", "3"), ("sch1:1", "4"), ("sch1:1", "1"), ("sch1:1", "2"), ("sch1:1", "3")]
theorem instr_199_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_199_sections_1, [], [], [], []⟩ = instr_199_dup_subs_expected_1 := by decide +kernel
theorem instr_199_dup_subs : duplicateSubPaths instr_199 = instr_199_dup_subs_expected_0 ++ (instr_199_dup_subs_expected_1) := ((splitDupSub instr_199_sections_0 (instr_199_sections_1)).trans (appEq instr_199_dup_subs_0 instr_199_dup_subs_1))
theorem instr_199_body_gaps : bodySectionGaps instr_199 = [] := by decide +kernel

-- ORD-XXVIII-1965: Electricity Control Ordinance, 1965
def instr_200_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_200_defs : List String :=
  []
def instr_200_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1/a", 1, 1, "body"⟩, ⟨"body:2", "2", "1", 1, 0, "body"⟩, ⟨"body:3", "2", "", 1, 7, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "2", "", 1, 7, "body"⟩]
def instr_200_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-IX-1910", 107)]
def instr_200_defRefs : List (String × String × Nat) :=
  []
def instr_200 : Instr :=
  { code := "ORD-XXVIII-1965",
    title := "Electricity Control Ordinance, 1965",
    year := 1965,
    sections := instr_200_sections,
    defs := instr_200_defs,
    internalRefs := instr_200_internalRefs,
    externalRefs := instr_200_externalRefs,
    defRefs := instr_200_defRefs }
theorem instr_200_missing_sec : internalMissingSectionFaults instr_200 = [] := by decide +kernel
theorem instr_200_omitted_sec : internalOmittedSectionFaults instr_200 = [] := by decide +kernel
theorem instr_200_missing_sub : internalMissingSubFaults instr_200 = [] := by decide +kernel
theorem instr_200_omitted_sub : internalOmittedSubFaults instr_200 = [] := by decide +kernel
theorem instr_200_external : externalFaults statuteIndex statuteIndexTree instr_200 = [] := by decide +kernel
theorem instr_200_defrefs : defRefFaults instr_200 = [] := by decide +kernel
theorem instr_200_dup_secs : duplicateSectionKeys instr_200 = [] := by decide +kernel
theorem instr_200_dup_subs : duplicateSubPaths instr_200 = [] := by decide +kernel
theorem instr_200_body_gaps : bodySectionGaps instr_200 = [] := by decide +kernel

-- ORD-LI-2002: Electronic Transactions Ordinance, 2002
def instr_201_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:accreditation certificate", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Accredited Certification Service Provider", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:addressee", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:advanced electronic signature", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:appropriate authority", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/e/iv", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:authenticity", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:automated", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:certificate", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Certification Council", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:certification practice statement", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:cryptography services", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:electronic", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:electronic document", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:electronic signature", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:information", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:information system", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:integrity", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:intermediary", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:network service provider", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:originator", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:repository", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:security procedure", .inForce⟩, ⟨"1/x/i", .inForce⟩, ⟨"1/x/ii", .inForce⟩, ⟨"1/x/iii", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"def:subscriber", .inForce⟩, ⟨"1/z", .inForce⟩, ⟨"def:transaction", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"def:valid accreditation certificate", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩]
def instr_201_sections_1 : List Section :=
  [⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, [⟨"6", .inForce⟩]⟩]
def instr_201_sections : List Section :=
  instr_201_sections_0 ++ (instr_201_sections_1)
def instr_201_defs : List String :=
  ["accreditation certificate", "Accredited Certification Service Provider", "addressee", "advanced electronic signature", "appropriate authority", "authenticity", "automated", "certificate", "Certification Council", "certification practice statement", "cryptography services", "electronic", "electronic document", "electronic signature", "information", "information system", "integrity", "intermediary", "network service provider", "originator", "person", "prescribed", "repository", "security procedure", "subscriber", "transaction", "valid accreditation certificate"]
def instr_201_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 10, "body"⟩, ⟨"body:2", "23", "", 22, 4, "body"⟩, ⟨"body:5", "5", "1/a", 4, 1, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:15", "15", "4", 14, 7, "body"⟩, ⟨"body:16", "16", "2/i", 15, 14, "body"⟩, ⟨"body:16", "16", "2/ii", 15, 14, "body"⟩, ⟨"body:16", "16", "2/iii", 15, 14, "body"⟩, ⟨"body:17", "24", "", 23, 5, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:31", "31", "2", 30, 6, "body"⟩, ⟨"body:31", "31", "1/a", 30, 1, "body"⟩, ⟨"body:31", "31", "1/b", 30, 2, "body"⟩, ⟨"body:31", "31", "1/c", 30, 3, "body"⟩, ⟨"body:31", "31", "1/d", 30, 4, "body"⟩, ⟨"body:31", "31", "1/e", 30, 5, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:35", "35", "1/a", 34, 1, "body"⟩, ⟨"body:35", "35", "1/b", 34, 2, "body"⟩, ⟨"body:35", "35", "1/c", 34, 3, "body"⟩, ⟨"body:35", "35", "1/d", 34, 4, "body"⟩, ⟨"body:35", "35", "3", 34, 6, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:37", "37", "2", 36, 1, "body"⟩, ⟨"body:41", "41", "2", 40, 1, "body"⟩, ⟨"body:41", "41", "1", 40, 0, "body"⟩, ⟨"body:43", "43", "1", 42, 0, "body"⟩, ⟨"body:44", "44", "2", 43, 1, "body"⟩]
def instr_201_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:10", "ACT-II-1899", 26), ("body:22", "ACT-XVII-1996", 454), ("body:22", "ACT-XVII-1996", 454), ("body:28", "Pakistan Telecommunication (Re- organisation) Act, 1996", 962), ("body:29", "PO-X-1984", 961), ("body:31", "ACT-VII-1882", 215), ("body:31", "ACT-II-1882", 23), ("sch1:1", "PO-X-1984", 961)]
def instr_201_defRefs : List (String × String × Nat) :=
  [("sch1:1", "certificate", 7)]
def instr_201 : Instr :=
  { code := "ORD-LI-2002",
    title := "Electronic Transactions Ordinance, 2002",
    year := 2002,
    sections := instr_201_sections,
    defs := instr_201_defs,
    internalRefs := instr_201_internalRefs,
    externalRefs := instr_201_externalRefs,
    defRefs := instr_201_defRefs }
theorem instr_201_missing_sec : internalMissingSectionFaults instr_201 = [] := by decide +kernel
theorem instr_201_omitted_sec : internalOmittedSectionFaults instr_201 = [] := by decide +kernel
theorem instr_201_missing_sub : internalMissingSubFaults instr_201 = [("body:16", "16", "2/i"), ("body:16", "16", "2/ii"), ("body:16", "16", "2/iii")] := by decide +kernel
theorem instr_201_omitted_sub : internalOmittedSubFaults instr_201 = [] := by decide +kernel
theorem instr_201_external : externalFaults statuteIndex statuteIndexTree instr_201 = [("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973"), ("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973"), ("body:28", "Pakistan Telecommunication (Re- organisation) Act, 1996")] := by decide +kernel
theorem instr_201_defrefs : defRefFaults instr_201 = [] := by decide +kernel
theorem instr_201_dup_secs : duplicateSectionKeys instr_201 = [] := by decide +kernel
def instr_201_dup_subs_expected_0 : List (String × String) := []
theorem instr_201_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_201_sections_0, [], [], [], []⟩ = instr_201_dup_subs_expected_0 := by decide +kernel
def instr_201_dup_subs_expected_1 : List (String × String) := []
theorem instr_201_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_201_sections_1, [], [], [], []⟩ = instr_201_dup_subs_expected_1 := by decide +kernel
theorem instr_201_dup_subs : duplicateSubPaths instr_201 = instr_201_dup_subs_expected_0 ++ (instr_201_dup_subs_expected_1) := ((splitDupSub instr_201_sections_0 (instr_201_sections_1)).trans (appEq instr_201_dup_subs_0 instr_201_dup_subs_1))
theorem instr_201_body_gaps : bodySectionGaps instr_201 = [] := by decide +kernel

-- ACT-VI-1879: Elephants' Preservation Act, 1879
def instr_202_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_202_defs : List String :=
  []
def instr_202_internalRefs : List InternalRef :=
  [⟨"body:7", "3", "", 2, 3, "body"⟩, ⟨"body:8", "3", "a", 2, 0, "body"⟩, ⟨"body:8", "3", "b", 2, 1, "body"⟩]
def instr_202_externalRefs : List (String × String × Nat) :=
  []
def instr_202_defRefs : List (String × String × Nat) :=
  []
def instr_202 : Instr :=
  { code := "ACT-VI-1879",
    title := "Elephants' Preservation Act, 1879",
    year := 1879,
    sections := instr_202_sections,
    defs := instr_202_defs,
    internalRefs := instr_202_internalRefs,
    externalRefs := instr_202_externalRefs,
    defRefs := instr_202_defRefs }
theorem instr_202_missing_sec : internalMissingSectionFaults instr_202 = [] := by decide +kernel
theorem instr_202_omitted_sec : internalOmittedSectionFaults instr_202 = [] := by decide +kernel
theorem instr_202_missing_sub : internalMissingSubFaults instr_202 = [] := by decide +kernel
theorem instr_202_omitted_sub : internalOmittedSubFaults instr_202 = [] := by decide +kernel
theorem instr_202_external : externalFaults statuteIndex statuteIndexTree instr_202 = [] := by decide +kernel
theorem instr_202_defrefs : defRefFaults instr_202 = [] := by decide +kernel
theorem instr_202_dup_secs : duplicateSectionKeys instr_202 = [] := by decide +kernel
theorem instr_202_dup_subs : duplicateSubPaths instr_202 = [] := by decide +kernel
theorem instr_202_body_gaps : bodySectionGaps instr_202 = [] := by decide +kernel

-- ORD-XVIII-1979: Emigration Ordinance, 1979
def instr_203_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Bureau", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:conveyance", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:departure", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:emigrant", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:emigration", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:foreign service agreement", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Overseas Employment Promoter", .inForce⟩, ⟨"1/ja", .inForce⟩, ⟨"def:Overseas Pakistani", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:Protector of Emigrants", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .omitted⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, []⟩,
   ⟨"body", "4B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "24A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"body", "28", .omitted, []⟩]
def instr_203_defs : List String :=
  ["Bureau", "conveyance", "Corporation", "departure", "Director-General", "emigrant", "emigration", "foreign service agreement", "Overseas Employment Promoter", "Overseas Pakistani", "prescribed", "Protector of Emigrants", "rules"]
def instr_203_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:2", "12", "", 13, 6, "body"⟩, ⟨"body:2", "5", "", 6, 2, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4B", "4B", "1", 5, 0, "body"⟩, ⟨"body:12", "12", "1", 13, 0, "body"⟩, ⟨"body:12", "12", "2", 13, 1, "body"⟩, ⟨"body:12", "12", "3", 13, 3, "body"⟩, ⟨"body:14", "12", "", 13, 6, "body"⟩, ⟨"body:14", "12", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "2", 15, 2, "body"⟩, ⟨"body:14", "14", "1", 15, 0, "body"⟩, ⟨"body:16", "14", "1", 15, 0, "body"⟩, ⟨"body:17", "12", "", 13, 6, "body"⟩, ⟨"body:17", "15", "", 16, 0, "body"⟩, ⟨"body:17", "9", "", 10, 0, "body"⟩, ⟨"body:17", "17", "2", 18, 1, "body"⟩, ⟨"body:17", "17", "2", 18, 1, "body"⟩, ⟨"body:21", "17", "1", 18, 0, "body"⟩, ⟨"body:21", "20", "", 21, 0, "body"⟩]
def instr_203_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 399), ("body:5", "ACT-XLV-1860", 399), ("body:11", "ACT-IV-1969", 87), ("body:12", "Emigration Act, 1922", 962), ("body:24", "ACT-V-1898", 164), ("body:24", "ACT-V-1898", 164), ("body:24", "ACT-V-1898", 164), ("body:26", "Emigration Act, 1922", 962), ("body:27", "Merchant Shipping Act, 1923", 962), ("body:27", "ORD-XXXII-1960", 915)]
def instr_203_defRefs : List (String × String × Nat) :=
  []
def instr_203 : Instr :=
  { code := "ORD-XVIII-1979",
    title := "Emigration Ordinance, 1979",
    year := 1979,
    sections := instr_203_sections,
    defs := instr_203_defs,
    internalRefs := instr_203_internalRefs,
    externalRefs := instr_203_externalRefs,
    defRefs := instr_203_defRefs }
theorem instr_203_missing_sec : internalMissingSectionFaults instr_203 = [] := by decide +kernel
theorem instr_203_omitted_sec : internalOmittedSectionFaults instr_203 = [] := by decide +kernel
theorem instr_203_missing_sub : internalMissingSubFaults instr_203 = [] := by decide +kernel
theorem instr_203_omitted_sub : internalOmittedSubFaults instr_203 = [] := by decide +kernel
theorem instr_203_external : externalFaults statuteIndex statuteIndexTree instr_203 = [("body:12", "Emigration Act, 1922"), ("body:26", "Emigration Act, 1922"), ("body:27", "Merchant Shipping Act, 1923")] := by decide +kernel
theorem instr_203_defrefs : defRefFaults instr_203 = [] := by decide +kernel
theorem instr_203_dup_secs : duplicateSectionKeys instr_203 = [] := by decide +kernel
theorem instr_203_dup_subs : duplicateSubPaths instr_203 = [] := by decide +kernel
theorem instr_203_body_gaps : bodySectionGaps instr_203 = [] := by decide +kernel

-- ACT-I-1974: Employees Cost of Living (Relief) Act, 1974
def instr_204_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:cost of living allowance", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:undertaking", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"d/vi", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .omitted, []⟩]
def instr_204_defs : List String :=
  ["cost of living allowance", "employee", "undertaking", "wages"]
def instr_204_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 4, "body"⟩, ⟨"body:3", "3", "3", 2, 7, "body"⟩, ⟨"body:3", "3", "6", 2, 17, "body"⟩, ⟨"body:3", "3", "7", 2, 21, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 4, "body"⟩, ⟨"body:3", "3", "3", 2, 7, "body"⟩, ⟨"body:3", "3", "4", 2, 8, "body"⟩, ⟨"body:3", "3", "5", 2, 12, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 4, "body"⟩, ⟨"body:3", "3", "3", 2, 7, "body"⟩, ⟨"body:3", "3", "4", 2, 8, "body"⟩, ⟨"body:3", "3", "5", 2, 12, "body"⟩, ⟨"body:3", "3", "6", 2, 17, "body"⟩, ⟨"body:3", "3", "6", 2, 17, "body"⟩, ⟨"body:3A", "3", "", 2, 26, "body"⟩, ⟨"body:5", "3", "1", 2, 0, "body"⟩, ⟨"body:8", "3", "1", 2, 0, "body"⟩]
def instr_204_externalRefs : List (String × String × Nat) :=
  [("body:2", "PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969", 947), ("body:2", "West Pakistan Industrial and Commercial Employment (Standing Orders) Ordinance, 1968", 962), ("body:2", "ACT-XXV-1934", 550), ("body:2", "ACT-IV-1923", 82), ("body:2", "ORD-XXVIII-1961", 897), ("body:2", "ACT-LVIII-1973", 137), ("body:3", "Industrial Relations Ordinance, 1969", 962), ("body:3", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1980", 962), ("body:3", "ACT-LVIII-1973", 137), ("body:3", "Industrial Relations Ordinance, 1969", 962), ("body:3", "Employees' Cost of Living (Relief) (Amendment) Ordinance, 1981", 962), ("body:3", "Industrial Relations Ordinance, 1969", 962), ("body:3", "Industrial Relations Ordinance, 1969", 962), ("body:5", "Employees' Cost of Living (Relief) Act, 1973", 962), ("body:5", "Employees Cost of Living (Relief) (Amendment) Act, 1974", 962), ("body:5", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1975", 962), ("body:5", "Employees Cost of Living Allowance (Relief) Act, 1973", 962), ("body:5", "Employees' Cost of Living (Relief) (Amendment) Act, 1974", 962), ("body:5", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1975", 962), ("body:6", "PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969", 947), ("body:6", "ACT-IV-1936", 84), ("body:7", "ACT-VIII-1923", 244), ("body:7", "ACT-IV-1936", 84), ("body:7", "ACT-XII-1968", 309), ("body:7", "Industrial Relations Ordinance, 1969", 962), ("body:8", "Employees' Cost of Living (Relief) Ordinance, 1973", 962), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Act, 1974", 962), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Ordinance, 1975", 962), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Act, 1974", 962)]
def instr_204_defRefs : List (String × String × Nat) :=
  []
def instr_204 : Instr :=
  { code := "ACT-I-1974",
    title := "Employees Cost of Living (Relief) Act, 1974",
    year := 1974,
    sections := instr_204_sections,
    defs := instr_204_defs,
    internalRefs := instr_204_internalRefs,
    externalRefs := instr_204_externalRefs,
    defRefs := instr_204_defRefs }
theorem instr_204_missing_sec : internalMissingSectionFaults instr_204 = [] := by decide +kernel
theorem instr_204_omitted_sec : internalOmittedSectionFaults instr_204 = [] := by decide +kernel
theorem instr_204_missing_sub : internalMissingSubFaults instr_204 = [] := by decide +kernel
theorem instr_204_omitted_sub : internalOmittedSubFaults instr_204 = [] := by decide +kernel
theorem instr_204_external : externalFaults statuteIndex statuteIndexTree instr_204 = [("body:2", "West Pakistan Industrial and Commercial Employment (Standing Orders) Ordinance, 1968"), ("body:3", "Industrial Relations Ordinance, 1969"), ("body:3", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1980"), ("body:3", "Industrial Relations Ordinance, 1969"), ("body:3", "Employees' Cost of Living (Relief) (Amendment) Ordinance, 1981"), ("body:3", "Industrial Relations Ordinance, 1969"), ("body:3", "Industrial Relations Ordinance, 1969"), ("body:5", "Employees' Cost of Living (Relief) Act, 1973"), ("body:5", "Employees Cost of Living (Relief) (Amendment) Act, 1974"), ("body:5", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1975"), ("body:5", "Employees Cost of Living Allowance (Relief) Act, 1973"), ("body:5", "Employees' Cost of Living (Relief) (Amendment) Act, 1974"), ("body:5", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1975"), ("body:7", "Industrial Relations Ordinance, 1969"), ("body:8", "Employees' Cost of Living (Relief) Ordinance, 1973"), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Act, 1974"), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Ordinance, 1975"), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Act, 1974")] := by decide +kernel
theorem instr_204_defrefs : defRefFaults instr_204 = [] := by decide +kernel
theorem instr_204_dup_secs : duplicateSectionKeys instr_204 = [] := by decide +kernel
theorem instr_204_dup_subs : duplicateSubPaths instr_204 = [("body:3", "4"), ("body:3", "4/a"), ("body:3", "4/b"), ("body:3", "5"), ("body:3", "5/a"), ("body:3", "5/b")] := by decide +kernel
theorem instr_204_body_gaps : bodySectionGaps instr_204 = [] := by decide +kernel

-- ACT-XIV-1976: Employees' Old-Age Benefits Act, 1976
def instr_205_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ia", .inForce⟩, ⟨"4/ii", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:benefits", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:contribution", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:employment injury", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"e/v", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:fund", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:industry", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:institution", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:insured person", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:insurable employment", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:invalidity", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/oa", .omitted⟩, ⟨"1/p", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"1/q", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, []⟩,
   ⟨"body", "9B", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12A", .omitted, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/a", .inForce⟩, ⟨"2A/b", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"2C", .inForce⟩, ⟨"2C/a", .inForce⟩, ⟨"2C/b", .inForce⟩, ⟨"2C/c", .inForce⟩, ⟨"2D", .inForce⟩, ⟨"2E", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22B", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"ee", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩]⟩]
def instr_205_sections_1 : List Section :=
  [⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c", .inForce⟩, ⟨"f", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "48", .omitted, []⟩]
def instr_205_sections : List Section :=
  instr_205_sections_0 ++ (instr_205_sections_1)
def instr_205_defs : List String :=
  ["benefits", "Board", "contribution", "employee", "employment injury", "establishment", "fund", "industry", "institution", "insured person", "insurable employment", "invalidity", "member", "prescribed", "regulations", "rules", "wages"]
def instr_205_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 9, "body"⟩, ⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "5", "", 4, 2, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "7", "1/d", 6, 4, "body"⟩, ⟨"body:7", "7", "1/e", 6, 5, "body"⟩, ⟨"body:11", "11", "1", 13, 0, "body"⟩, ⟨"body:11", "11", "2", 13, 1, "body"⟩, ⟨"body:12", "10", "", 12, 0, "body"⟩, ⟨"body:12", "9", "", 9, 3, "body"⟩, ⟨"body:12", "12", "1", 15, 0, "body"⟩, ⟨"body:12", "12", "1/b", 15, 2, "body"⟩, ⟨"body:12", "12", "1", 15, 0, "body"⟩, ⟨"body:12", "12", "1", 15, 0, "body"⟩, ⟨"body:13", "9", "1", 9, 0, "body"⟩, ⟨"body:13", "13", "1", 17, 0, "body"⟩, ⟨"body:14", "11", "2", 13, 1, "body"⟩, ⟨"body:22", "9B", "", 11, 0, "body"⟩, ⟨"body:22", "9", "", 9, 3, "body"⟩, ⟨"body:22", "22", "1/a", 26, 2, "body"⟩, ⟨"body:22", "22", "1/b", 26, 3, "body"⟩, ⟨"body:22", "22", "1/b", 26, 3, "body"⟩, ⟨"body:22", "22", "1", 26, 0, "body"⟩, ⟨"body:22", "22", "2A", 26, 8, "body"⟩, ⟨"body:22", "22", "2D", 26, 16, "body"⟩, ⟨"body:22A", "9B", "", 11, 0, "body"⟩, ⟨"body:22A", "9", "", 9, 3, "body"⟩, ⟨"body:22B", "22B", "3", 28, 3, "body"⟩, ⟨"body:22B", "22B", "3A", 28, 6, "body"⟩, ⟨"body:23", "9B", "", 11, 0, "body"⟩, ⟨"body:23", "9", "", 9, 3, "body"⟩, ⟨"body:23", "22", "1/a", 26, 2, "body"⟩, ⟨"body:23", "23", "1/a", 29, 1, "body"⟩, ⟨"body:23", "23", "1/b", 29, 2, "body"⟩, ⟨"body:33", "33", "e", 39, 4, "body"⟩, ⟨"body:34", "33", "", 39, 7, "body"⟩, ⟨"body:35", "33", "", 39, 7, "body"⟩, ⟨"body:35", "34", "", 40, 1, "body"⟩, ⟨"body:38", "38", "1", 44, 0, "body"⟩, ⟨"body:44", "13", "", 17, 3, "body"⟩]
def instr_205_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VI-1968", 755), ("body:2", "ACT-XXV-1934", 550), ("body:2", "ACT-IV-1923", 82), ("body:2", "ORD-XX-1969", 857), ("body:24", "ORD-X-1965", 776), ("body:28", "ORD-X-1965", 776), ("body:42", "ACT-XLV-1860", 399), ("body:47", "ACT-XXV-1934", 550)]
def instr_205_defRefs : List (String × String × Nat) :=
  []
def instr_205 : Instr :=
  { code := "ACT-XIV-1976",
    title := "Employees' Old-Age Benefits Act, 1976",
    year := 1976,
    sections := instr_205_sections,
    defs := instr_205_defs,
    internalRefs := instr_205_internalRefs,
    externalRefs := instr_205_externalRefs,
    defRefs := instr_205_defRefs }
theorem instr_205_missing_sec : internalMissingSectionFaults instr_205 = [] := by decide +kernel
theorem instr_205_omitted_sec : internalOmittedSectionFaults instr_205 = [] := by decide +kernel
theorem instr_205_missing_sub : internalMissingSubFaults instr_205 = [] := by decide +kernel
theorem instr_205_omitted_sub : internalOmittedSubFaults instr_205 = [] := by decide +kernel
theorem instr_205_external : externalFaults statuteIndex statuteIndexTree instr_205 = [] := by decide +kernel
theorem instr_205_defrefs : defRefFaults instr_205 = [] := by decide +kernel
theorem instr_205_dup_secs : duplicateSectionKeys instr_205 = [] := by decide +kernel
def instr_205_dup_subs_expected_0 : List (String × String) := []
theorem instr_205_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_205_sections_0, [], [], [], []⟩ = instr_205_dup_subs_expected_0 := by decide +kernel
def instr_205_dup_subs_expected_1 : List (String × String) := [("body:47", "c")]
theorem instr_205_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_205_sections_1, [], [], [], []⟩ = instr_205_dup_subs_expected_1 := by decide +kernel
theorem instr_205_dup_subs : duplicateSubPaths instr_205 = instr_205_dup_subs_expected_0 ++ (instr_205_dup_subs_expected_1) := ((splitDupSub instr_205_sections_0 (instr_205_sections_1)).trans (appEq instr_205_dup_subs_0 instr_205_dup_subs_1))
theorem instr_205_body_gaps : bodySectionGaps instr_205 = [] := by decide +kernel

-- ORD-XXII-1962: Employees' Social Insurance Ordinance, 1962
def instr_206_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:appointed day", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:casual employment", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:confinement", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:contribution", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:dependant", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:disablement", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"9/e", .inForce⟩, ⟨"9/f", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:employment injury", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:Institution", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:insurance area", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:insured person", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:Medical Advisory Council", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:rescribed", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:sickness", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"23/a", .inForce⟩, ⟨"23/b", .inForce⟩, ⟨"23/c", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:week", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩]
def instr_206_sections_1 : List Section :=
  [⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩]
def instr_206_sections : List Section :=
  instr_206_sections_0 ++ (instr_206_sections_1)
def instr_206_defs : List String :=
  ["appointed day", "appropriate Government", "casual employment", "confinement", "contribution", "dependant", "Director-General", "disablement", "employee", "employer", "employment injury", "establishment", "Governing Body", "Institution", "insurance area", "insured person", "Medical Advisory Council", "member", "rescribed", "regulations", "rules", "sickness", "wages", "week"]
def instr_206_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 5, "body"⟩, ⟨"body:5", "5", "1/d", 4, 4, "body"⟩, ⟨"body:5", "5", "1/e", 4, 5, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:11", "5", "", 4, 9, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "12", "1/c", 11, 3, "body"⟩, ⟨"body:20", "9", "", 8, 5, "body"⟩, ⟨"body:21", "72", "2", 71, 1, "body"⟩, ⟨"body:23", "22", "", 21, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:39", "37", "", 36, 0, "body"⟩, ⟨"body:45", "46", "", 45, 7, "body"⟩, ⟨"body:45", "46", "", 45, 7, "body"⟩, ⟨"body:46", "46", "1/a", 45, 1, "body"⟩, ⟨"body:46", "46", "1/c", 45, 3, "body"⟩, ⟨"body:52", "36", "", 35, 3, "body"⟩, ⟨"body:52", "37", "", 36, 0, "body"⟩, ⟨"body:52", "40", "", 39, 0, "body"⟩, ⟨"body:57", "18", "", 17, 3, "body"⟩, ⟨"body:58", "56", "", 55, 6, "body"⟩, ⟨"body:59", "56", "", 55, 6, "body"⟩, ⟨"body:59", "60", "", 59, 4, "body"⟩, ⟨"body:59", "18", "", 17, 3, "body"⟩, ⟨"body:61", "56", "", 55, 6, "body"⟩, ⟨"body:72", "21", "4", 20, 8, "body"⟩, ⟨"body:73", "73", "1", 72, 0, "body"⟩, ⟨"body:77", "77", "1", 76, 0, "body"⟩, ⟨"body:79", "24", "", 23, 2, "body"⟩, ⟨"body:79", "71", "", 70, 2, "body"⟩, ⟨"body:80", "46", "2", 45, 6, "body"⟩]
def instr_206_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 550), ("body:63", "ACT-V-1898", 164), ("body:65", "ACT-IX-1908", 106), ("body:65", "ACT-IX-1908", 106), ("body:76", "ACT-XLV-1860", 399), ("body:81", "ACT-VIII-1923", 244), ("body:81", "ACT-XXIV-1938", 533), ("body:81", "ACT-XIX-1941", 363), ("body:81", "ACT-VIII-1923", 244)]
def instr_206_defRefs : List (String × String × Nat) :=
  []
def instr_206 : Instr :=
  { code := "ORD-XXII-1962",
    title := "Employees' Social Insurance Ordinance, 1962",
    year := 1962,
    sections := instr_206_sections,
    defs := instr_206_defs,
    internalRefs := instr_206_internalRefs,
    externalRefs := instr_206_externalRefs,
    defRefs := instr_206_defRefs }
theorem instr_206_missing_sec : internalMissingSectionFaults instr_206 = [] := by decide +kernel
theorem instr_206_omitted_sec : internalOmittedSectionFaults instr_206 = [] := by decide +kernel
theorem instr_206_missing_sub : internalMissingSubFaults instr_206 = [] := by decide +kernel
theorem instr_206_omitted_sub : internalOmittedSubFaults instr_206 = [] := by decide +kernel
theorem instr_206_external : externalFaults statuteIndex statuteIndexTree instr_206 = [] := by decide +kernel
theorem instr_206_defrefs : defRefFaults instr_206 = [] := by decide +kernel
theorem instr_206_dup_secs : duplicateSectionKeys instr_206 = [] := by decide +kernel
def instr_206_dup_subs_expected_0 : List (String × String) := []
theorem instr_206_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_206_sections_0, [], [], [], []⟩ = instr_206_dup_subs_expected_0 := by decide +kernel
def instr_206_dup_subs_expected_1 : List (String × String) := [("body:79", "1"), ("body:79", "2"), ("body:80", "1"), ("body:80", "2")]
theorem instr_206_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_206_sections_1, [], [], [], []⟩ = instr_206_dup_subs_expected_1 := by decide +kernel
theorem instr_206_dup_subs : duplicateSubPaths instr_206 = instr_206_dup_subs_expected_0 ++ (instr_206_dup_subs_expected_1) := ((splitDupSub instr_206_sections_0 (instr_206_sections_1)).trans (appEq instr_206_dup_subs_0 instr_206_dup_subs_1))
theorem instr_206_body_gaps : bodySectionGaps instr_206 = [] := by decide +kernel

-- ACT-XXIV-1938: Employer's Liability Act, 1938
def instr_207_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:workman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:employer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_207_defs : List String :=
  ["workman", "employer"]
def instr_207_internalRefs : List InternalRef :=
  []
def instr_207_externalRefs : List (String × String × Nat) :=
  []
def instr_207_defRefs : List (String × String × Nat) :=
  []
def instr_207 : Instr :=
  { code := "ACT-XXIV-1938",
    title := "Employer's Liability Act, 1938",
    year := 1938,
    sections := instr_207_sections,
    defs := instr_207_defs,
    internalRefs := instr_207_internalRefs,
    externalRefs := instr_207_externalRefs,
    defRefs := instr_207_defRefs }
theorem instr_207_missing_sec : internalMissingSectionFaults instr_207 = [] := by decide +kernel
theorem instr_207_omitted_sec : internalOmittedSectionFaults instr_207 = [] := by decide +kernel
theorem instr_207_missing_sub : internalMissingSubFaults instr_207 = [] := by decide +kernel
theorem instr_207_omitted_sub : internalOmittedSubFaults instr_207 = [] := by decide +kernel
theorem instr_207_external : externalFaults statuteIndex statuteIndexTree instr_207 = [] := by decide +kernel
theorem instr_207_defrefs : defRefFaults instr_207 = [] := by decide +kernel
theorem instr_207_dup_secs : duplicateSectionKeys instr_207 = [] := by decide +kernel
theorem instr_207_dup_subs : duplicateSubPaths instr_207 = [] := by decide +kernel
theorem instr_207_body_gaps : bodySectionGaps instr_207 = [] := by decide +kernel

-- ACT-XIX-1951: Employment (Record of Services) Act, 1951
def instr_208_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"b", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Labour Commissioner", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"ii/d", .inForce⟩, ⟨"ii/e", .inForce⟩, ⟨"ii/f", .inForce⟩, ⟨"ii/g", .inForce⟩, ⟨"ii/h", .inForce⟩]⟩]
def instr_208_defs : List String :=
  ["employee", "employer", "Labour Commissioner", "prescribed"]
def instr_208_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "5", 3, 4, "body"⟩]
def instr_208_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1936", 84)]
def instr_208_defRefs : List (String × String × Nat) :=
  []
def instr_208 : Instr :=
  { code := "ACT-XIX-1951",
    title := "Employment (Record of Services) Act, 1951",
    year := 1951,
    sections := instr_208_sections,
    defs := instr_208_defs,
    internalRefs := instr_208_internalRefs,
    externalRefs := instr_208_externalRefs,
    defRefs := instr_208_defRefs }
theorem instr_208_missing_sec : internalMissingSectionFaults instr_208 = [] := by decide +kernel
theorem instr_208_omitted_sec : internalOmittedSectionFaults instr_208 = [] := by decide +kernel
theorem instr_208_missing_sub : internalMissingSubFaults instr_208 = [] := by decide +kernel
theorem instr_208_omitted_sub : internalOmittedSubFaults instr_208 = [] := by decide +kernel
theorem instr_208_external : externalFaults statuteIndex statuteIndexTree instr_208 = [] := by decide +kernel
theorem instr_208_defrefs : defRefFaults instr_208 = [] := by decide +kernel
theorem instr_208_dup_secs : duplicateSectionKeys instr_208 = [] := by decide +kernel
theorem instr_208_dup_subs : duplicateSubPaths instr_208 = [] := by decide +kernel
theorem instr_208_body_gaps : bodySectionGaps instr_208 = [] := by decide +kernel

-- ACT-V-1991: Employment of Children Act, 1991
def instr_209_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:adolescent", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:day", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:port authority", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:week", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:workshop", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:mine", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/3", .inForce, []⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩,
   ⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partII/6", .inForce, []⟩,
   ⟨"sch1", "partII/7", .inForce, []⟩,
   ⟨"sch1", "partII/8", .inForce, []⟩,
   ⟨"sch1", "partII/9", .inForce, []⟩,
   ⟨"sch1", "partII/10", .inForce, []⟩,
   ⟨"sch1", "partII/11", .inForce, []⟩,
   ⟨"sch1", "partII/12", .inForce, []⟩,
   ⟨"sch1", "partII/13", .inForce, []⟩,
   ⟨"sch1", "partII/14", .inForce, []⟩,
   ⟨"sch1", "partII/15", .inForce, []⟩,
   ⟨"sch1", "partII/16", .inForce, []⟩,
   ⟨"sch1", "partII/17", .inForce, []⟩,
   ⟨"sch1", "partII/18", .inForce, []⟩,
   ⟨"sch1", "partII/19", .inForce, []⟩,
   ⟨"sch1", "partII/20", .inForce, []⟩,
   ⟨"sch1", "partII/21", .inForce, []⟩,
   ⟨"sch1", "partII/22", .inForce, []⟩,
   ⟨"sch1", "partII/23", .inForce, []⟩,
   ⟨"sch1", "partII/24", .inForce, []⟩,
   ⟨"sch1", "partII/25", .inForce, []⟩,
   ⟨"sch1", "partII/26", .inForce, []⟩,
   ⟨"sch1", "partII/27", .inForce, []⟩,
   ⟨"sch1", "partII/28", .inForce, []⟩,
   ⟨"sch1", "partII/29", .inForce, []⟩,
   ⟨"sch1", "partII/30", .inForce, []⟩,
   ⟨"sch1", "partII/31", .inForce, []⟩,
   ⟨"sch1", "partII/32", .inForce, []⟩,
   ⟨"sch1", "partII/33", .inForce, []⟩,
   ⟨"sch1", "partII/34", .inForce, []⟩]
def instr_209_defs : List String :=
  ["adolescent", "appropriate Government", "child", "day", "establishment", "factory", "Inspector", "port authority", "prescribed", "week", "workshop", "mine"]
def instr_209_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 0, "body"⟩, ⟨"body:6", "3", "", 2, 1, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:9", "7", "", 6, 6, "body"⟩, ⟨"body:9", "8", "", 7, 0, "body"⟩, ⟨"body:9", "9", "", 8, 7, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:12", "3", "", 2, 1, "body"⟩, ⟨"body:12", "14", "", 13, 7, "body"⟩, ⟨"body:14", "3", "", 2, 1, "body"⟩, ⟨"body:14", "3", "", 2, 1, "body"⟩, ⟨"body:14", "9", "", 8, 7, "body"⟩, ⟨"body:14", "11", "", 10, 4, "body"⟩, ⟨"body:15", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "14", "2", 13, 1, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:19", "15", "", 14, 5, "body"⟩, ⟨"body:19", "2", "", 1, 27, "body"⟩]
def instr_209_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1923", 82), ("body:15", "ACT-IV-1923", 82), ("body:15", "ACT-XXV-1934", 550), ("body:15", "Shops and Establishments Ordinance 1969", 962), ("body:17", "ACT-XLV-1860", 399), ("body:19", "ACT-IV-1923", 82), ("body:19", "ACT-XXV-1934", 550), ("body:19", "Sindh Children Act, 1955", 962), ("body:19", "Shops and Establishments Ordinance, 1969", 962), ("body:19", "Punjab Children Ordinance, 1983", 962), ("body:21", "Employment of Children Act, 1938", 962)]
def instr_209_defRefs : List (String × String × Nat) :=
  []
def instr_209 : Instr :=
  { code := "ACT-V-1991",
    title := "Employment of Children Act, 1991",
    year := 1991,
    sections := instr_209_sections,
    defs := instr_209_defs,
    internalRefs := instr_209_internalRefs,
    externalRefs := instr_209_externalRefs,
    defRefs := instr_209_defRefs }
theorem instr_209_missing_sec : internalMissingSectionFaults instr_209 = [] := by decide +kernel
theorem instr_209_omitted_sec : internalOmittedSectionFaults instr_209 = [] := by decide +kernel
theorem instr_209_missing_sub : internalMissingSubFaults instr_209 = [] := by decide +kernel
theorem instr_209_omitted_sub : internalOmittedSubFaults instr_209 = [] := by decide +kernel
theorem instr_209_external : externalFaults statuteIndex statuteIndexTree instr_209 = [("body:15", "Shops and Establishments Ordinance 1969"), ("body:19", "Sindh Children Act, 1955"), ("body:19", "Shops and Establishments Ordinance, 1969"), ("body:19", "Punjab Children Ordinance, 1983"), ("body:21", "Employment of Children Act, 1938")] := by decide +kernel
theorem instr_209_defrefs : defRefFaults instr_209 = [] := by decide +kernel
theorem instr_209_dup_secs : duplicateSectionKeys instr_209 = [] := by decide +kernel
theorem instr_209_dup_subs : duplicateSubPaths instr_209 = [] := by decide +kernel
theorem instr_209_body_gaps : bodySectionGaps instr_209 = [] := by decide +kernel

-- ORD-I-1943: Enemy Agents Ordinance, 1943
def instr_210_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:enemy", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:enemy agent", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩]
def instr_210_defs : List String :=
  ["enemy", "enemy agent"]
def instr_210_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 0, "body"⟩, ⟨"body:5", "3", "", 2, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "9", "", 8, 6, "body"⟩, ⟨"body:11", "9", "", 8, 6, "body"⟩, ⟨"body:11", "9", "", 8, 6, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14A", "16", "", 16, 0, "body"⟩, ⟨"body:14A", "16", "", 16, 0, "body"⟩]
def instr_210_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1898", 164), ("body:5", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:7", "ACT-V-1898", 164), ("body:7", "ACT-V-1898", 164), ("body:9", "ACT-V-1898", 164), ("body:12", "Evidence Act, 1872", 962), ("body:13", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:14A", "ACT-V-1898", 164), ("body:15", "ACT-V-1898", 164)]
def instr_210_defRefs : List (String × String × Nat) :=
  []
def instr_210 : Instr :=
  { code := "ORD-I-1943",
    title := "Enemy Agents Ordinance, 1943",
    year := 1943,
    sections := instr_210_sections,
    defs := instr_210_defs,
    internalRefs := instr_210_internalRefs,
    externalRefs := instr_210_externalRefs,
    defRefs := instr_210_defRefs }
theorem instr_210_missing_sec : internalMissingSectionFaults instr_210 = [] := by decide +kernel
theorem instr_210_omitted_sec : internalOmittedSectionFaults instr_210 = [] := by decide +kernel
theorem instr_210_missing_sub : internalMissingSubFaults instr_210 = [] := by decide +kernel
theorem instr_210_omitted_sub : internalOmittedSubFaults instr_210 = [] := by decide +kernel
theorem instr_210_external : externalFaults statuteIndex statuteIndexTree instr_210 = [("body:12", "Evidence Act, 1872")] := by decide +kernel
theorem instr_210_defrefs : defRefFaults instr_210 = [] := by decide +kernel
theorem instr_210_dup_secs : duplicateSectionKeys instr_210 = [] := by decide +kernel
theorem instr_210_dup_subs : duplicateSubPaths instr_210 = [] := by decide +kernel
theorem instr_210_body_gaps : bodySectionGaps instr_210 = [] := by decide +kernel

-- ORD-I-1969: Enemy Property (Continuance of Emergency Provisions) Ordinance, 1969
def instr_211_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "161", .inForce, []⟩,
   ⟨"sch1", "162", .inForce, []⟩,
   ⟨"sch1", "163", .inForce, []⟩,
   ⟨"sch1", "164", .inForce, []⟩,
   ⟨"sch1", "165", .inForce, []⟩,
   ⟨"sch1", "166", .inForce, []⟩,
   ⟨"sch1", "167", .inForce, []⟩,
   ⟨"sch1", "168", .inForce, []⟩,
   ⟨"sch1", "169", .inForce, []⟩,
   ⟨"sch1", "170", .inForce, []⟩,
   ⟨"sch1", "171", .inForce, []⟩,
   ⟨"sch1", "172", .inForce, []⟩,
   ⟨"sch1", "173", .inForce, []⟩,
   ⟨"sch1", "174", .inForce, []⟩,
   ⟨"sch1", "175", .inForce, []⟩,
   ⟨"sch1", "176", .inForce, []⟩,
   ⟨"sch1", "177", .inForce, []⟩,
   ⟨"sch1", "178", .inForce, []⟩,
   ⟨"sch1", "179", .inForce, []⟩,
   ⟨"sch1", "180", .inForce, []⟩,
   ⟨"sch1", "181", .inForce, []⟩,
   ⟨"sch1", "182", .inForce, []⟩,
   ⟨"sch1", "183", .inForce, []⟩,
   ⟨"sch1", "183A", .inForce, []⟩,
   ⟨"sch1", "185", .inForce, []⟩,
   ⟨"sch1", "186", .inForce, []⟩,
   ⟨"sch1", "187", .inForce, []⟩,
   ⟨"sch1", "194", .inForce, []⟩,
   ⟨"sch1", "195", .inForce, []⟩,
   ⟨"sch1", "197", .inForce, []⟩,
   ⟨"sch1", "205", .inForce, []⟩]
def instr_211_defs : List String :=
  []
def instr_211_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 2, "body"⟩, ⟨"body:4", "2", "", 1, 2, "body"⟩, ⟨"body:4", "2", "", 1, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "2", "", 1, 2, "body"⟩, ⟨"body:6", "2", "", 1, 2, "body"⟩, ⟨"body:6", "2", "", 1, 2, "body"⟩]
def instr_211_externalRefs : List (String × String × Nat) :=
  [("body:1", "Defence of Pakistan Ordinance, 1965", 962), ("body:1", "the Constitution", 962), ("body:2", "Defence of Pakistan Ordinance, 1965", 962), ("body:5", "Notwithstanding the Defence of Pakistan Ordinance, 1965", 962), ("body:5", "Evidence Act, 1872", 962)]
def instr_211_defRefs : List (String × String × Nat) :=
  []
def instr_211 : Instr :=
  { code := "ORD-I-1969",
    title := "Enemy Property (Continuance of Emergency Provisions) Ordinance, 1969",
    year := 1969,
    sections := instr_211_sections,
    defs := instr_211_defs,
    internalRefs := instr_211_internalRefs,
    externalRefs := instr_211_externalRefs,
    defRefs := instr_211_defRefs }
theorem instr_211_missing_sec : internalMissingSectionFaults instr_211 = [] := by decide +kernel
theorem instr_211_omitted_sec : internalOmittedSectionFaults instr_211 = [] := by decide +kernel
theorem instr_211_missing_sub : internalMissingSubFaults instr_211 = [] := by decide +kernel
theorem instr_211_omitted_sub : internalOmittedSubFaults instr_211 = [] := by decide +kernel
theorem instr_211_external : externalFaults statuteIndex statuteIndexTree instr_211 = [("body:1", "Defence of Pakistan Ordinance, 1965"), ("body:1", "the Constitution"), ("body:2", "Defence of Pakistan Ordinance, 1965"), ("body:5", "Notwithstanding the Defence of Pakistan Ordinance, 1965"), ("body:5", "Evidence Act, 1872")] := by decide +kernel
theorem instr_211_defrefs : defRefFaults instr_211 = [] := by decide +kernel
theorem instr_211_dup_secs : duplicateSectionKeys instr_211 = [] := by decide +kernel
theorem instr_211_dup_subs : duplicateSubPaths instr_211 = [] := by decide +kernel
theorem instr_211_body_gaps : bodySectionGaps instr_211 = [] := by decide +kernel

-- ORD-XXXIV-1977: Enemy Property (Continuance of Emergency Provisions) Ordinance, 1977
def instr_212_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "164", .inForce, []⟩,
   ⟨"sch1", "165", .inForce, []⟩,
   ⟨"sch1", "166", .inForce, []⟩,
   ⟨"sch1", "167", .inForce, []⟩,
   ⟨"sch1", "168", .inForce, []⟩,
   ⟨"sch1", "169", .inForce, []⟩,
   ⟨"sch1", "170", .inForce, []⟩,
   ⟨"sch1", "171", .inForce, []⟩,
   ⟨"sch1", "172", .inForce, []⟩,
   ⟨"sch1", "173", .inForce, []⟩,
   ⟨"sch1", "174", .inForce, []⟩,
   ⟨"sch1", "175", .inForce, []⟩,
   ⟨"sch1", "176", .inForce, []⟩,
   ⟨"sch1", "177", .inForce, []⟩,
   ⟨"sch1", "178", .inForce, []⟩,
   ⟨"sch1", "179", .inForce, []⟩,
   ⟨"sch1", "180", .inForce, []⟩,
   ⟨"sch1", "181", .inForce, []⟩,
   ⟨"sch1", "182", .inForce, []⟩,
   ⟨"sch1", "183", .inForce, []⟩,
   ⟨"sch1", "184", .inForce, []⟩,
   ⟨"sch1", "185", .inForce, []⟩,
   ⟨"sch1", "186", .inForce, []⟩,
   ⟨"sch1", "187", .inForce, []⟩,
   ⟨"sch1", "189", .inForce, []⟩,
   ⟨"sch1", "190", .inForce, []⟩,
   ⟨"sch1", "191", .inForce, []⟩,
   ⟨"sch1", "198", .inForce, []⟩,
   ⟨"sch1", "199", .inForce, []⟩,
   ⟨"sch1", "201", .inForce, []⟩,
   ⟨"sch1", "209", .inForce, []⟩]
def instr_212_defs : List String :=
  []
def instr_212_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 2, "body"⟩, ⟨"body:4", "2", "", 1, 2, "body"⟩, ⟨"body:4", "2", "", 1, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "2", "", 1, 2, "body"⟩, ⟨"body:6", "2", "", 1, 2, "body"⟩, ⟨"body:6", "2", "", 1, 2, "body"⟩]
def instr_212_externalRefs : List (String × String × Nat) :=
  [("body:2", "Defence of Pakistan Ordinance, 1971", 962), ("body:5", "Defence of Pakistan Ordinance, 1971", 962), ("body:5", "Evidence Act, 1872", 962)]
def instr_212_defRefs : List (String × String × Nat) :=
  []
def instr_212 : Instr :=
  { code := "ORD-XXXIV-1977",
    title := "Enemy Property (Continuance of Emergency Provisions) Ordinance, 1977",
    year := 1977,
    sections := instr_212_sections,
    defs := instr_212_defs,
    internalRefs := instr_212_internalRefs,
    externalRefs := instr_212_externalRefs,
    defRefs := instr_212_defRefs }
theorem instr_212_missing_sec : internalMissingSectionFaults instr_212 = [] := by decide +kernel
theorem instr_212_omitted_sec : internalOmittedSectionFaults instr_212 = [] := by decide +kernel
theorem instr_212_missing_sub : internalMissingSubFaults instr_212 = [] := by decide +kernel
theorem instr_212_omitted_sub : internalOmittedSubFaults instr_212 = [] := by decide +kernel
theorem instr_212_external : externalFaults statuteIndex statuteIndexTree instr_212 = [("body:2", "Defence of Pakistan Ordinance, 1971"), ("body:5", "Defence of Pakistan Ordinance, 1971"), ("body:5", "Evidence Act, 1872")] := by decide +kernel
theorem instr_212_defrefs : defRefFaults instr_212 = [] := by decide +kernel
theorem instr_212_dup_secs : duplicateSectionKeys instr_212 = [] := by decide +kernel
theorem instr_212_dup_subs : duplicateSubPaths instr_212 = [] := by decide +kernel
theorem instr_212_body_gaps : bodySectionGaps instr_212 = [] := by decide +kernel

-- ACT-X-1991: Enforcement of Shari'ah Act, 1991
def instr_213_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Shari'ah", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_213_defs : List String :=
  ["Shari'ah"]
def instr_213_internalRefs : List InternalRef :=
  [⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_213_externalRefs : List (String × String × Nat) :=
  [("body:3", "the Constitution", 962), ("body:4", "the Constitution", 962), ("body:8", "the Constitution", 962), ("body:20", "the Constitution", 962), ("body:21", "the Constitution", 962)]
def instr_213_defRefs : List (String × String × Nat) :=
  []
def instr_213 : Instr :=
  { code := "ACT-X-1991",
    title := "Enforcement of Shari'ah Act, 1991",
    year := 1991,
    sections := instr_213_sections,
    defs := instr_213_defs,
    internalRefs := instr_213_internalRefs,
    externalRefs := instr_213_externalRefs,
    defRefs := instr_213_defRefs }
theorem instr_213_missing_sec : internalMissingSectionFaults instr_213 = [] := by decide +kernel
theorem instr_213_omitted_sec : internalOmittedSectionFaults instr_213 = [] := by decide +kernel
theorem instr_213_missing_sub : internalMissingSubFaults instr_213 = [] := by decide +kernel
theorem instr_213_omitted_sub : internalOmittedSubFaults instr_213 = [] := by decide +kernel
theorem instr_213_external : externalFaults statuteIndex statuteIndexTree instr_213 = [("body:3", "the Constitution"), ("body:4", "the Constitution"), ("body:8", "the Constitution"), ("body:20", "the Constitution"), ("body:21", "the Constitution")] := by decide +kernel
theorem instr_213_defrefs : defRefFaults instr_213 = [] := by decide +kernel
theorem instr_213_dup_secs : duplicateSectionKeys instr_213 = [] := by decide +kernel
theorem instr_213_dup_subs : duplicateSubPaths instr_213 = [] := by decide +kernel
theorem instr_213_body_gaps : bodySectionGaps instr_213 = [] := by decide +kernel

-- ACT-XII-2020: Enforcement of Women's Property Rights Act, 2020
def instr_214_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:complainant", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Ombudsman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_214_defs : List String :=
  ["complainant", "Government", "Ombudsman", "prescribed", "property", "rules"]
def instr_214_internalRefs : List InternalRef :=
  [⟨"body:4", "5", "", 4, 4, "body"⟩, ⟨"body:4", "5", "", 4, 4, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "", 3, 6, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "4", "", 3, 6, "body"⟩, ⟨"body:6", "5", "", 4, 4, "body"⟩, ⟨"body:6", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 3, "body"⟩, ⟨"body:7", "7", "3", 6, 3, "body"⟩, ⟨"body:7", "7", "3", 6, 3, "body"⟩, ⟨"body:7", "7", "2", 6, 2, "body"⟩, ⟨"body:8", "5", "", 4, 4, "body"⟩]
def instr_214_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-2010", 93), ("body:3", "ACT-IV-2010", 93), ("body:6", "ACT-V-1908", 165)]
def instr_214_defRefs : List (String × String × Nat) :=
  []
def instr_214 : Instr :=
  { code := "ACT-XII-2020",
    title := "Enforcement of Women's Property Rights Act, 2020",
    year := 2020,
    sections := instr_214_sections,
    defs := instr_214_defs,
    internalRefs := instr_214_internalRefs,
    externalRefs := instr_214_externalRefs,
    defRefs := instr_214_defRefs }
theorem instr_214_missing_sec : internalMissingSectionFaults instr_214 = [] := by decide +kernel
theorem instr_214_omitted_sec : internalOmittedSectionFaults instr_214 = [] := by decide +kernel
theorem instr_214_missing_sub : internalMissingSubFaults instr_214 = [] := by decide +kernel
theorem instr_214_omitted_sub : internalOmittedSubFaults instr_214 = [] := by decide +kernel
theorem instr_214_external : externalFaults statuteIndex statuteIndexTree instr_214 = [] := by decide +kernel
theorem instr_214_defrefs : defRefFaults instr_214 = [] := by decide +kernel
theorem instr_214_dup_secs : duplicateSectionKeys instr_214 = [] := by decide +kernel
theorem instr_214_dup_subs : duplicateSubPaths instr_214 = [] := by decide +kernel
theorem instr_214_body_gaps : bodySectionGaps instr_214 = [] := by decide +kernel

-- ACT-XLIX-2026: Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026
def instr_215_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:administration", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Convention", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:environmentally sound management", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:guidelines", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:hazardous material", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:national authority", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:new ship", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:recognized organization", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:ship", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:ship owner", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:ship recycler", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:ship recycling", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:ship recycling facility", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩]⟩]
def instr_215_defs : List String :=
  ["administration", "competent authority", "Convention", "division concerned", "environmentally sound management", "guidelines", "hazardous material", "national authority", "new ship", "recognized organization", "ship", "ship owner", "ship recycler", "ship recycling", "ship recycling facility"]
def instr_215_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:8", "8", "3", 7, 8, "body"⟩, ⟨"body:8", "8", "4", 7, 9, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩]
def instr_215_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-V-1898", 164)]
def instr_215_defRefs : List (String × String × Nat) :=
  []
def instr_215 : Instr :=
  { code := "ACT-XLIX-2026",
    title := "Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026",
    year := 2026,
    sections := instr_215_sections,
    defs := instr_215_defs,
    internalRefs := instr_215_internalRefs,
    externalRefs := instr_215_externalRefs,
    defRefs := instr_215_defRefs }
theorem instr_215_missing_sec : internalMissingSectionFaults instr_215 = [] := by decide +kernel
theorem instr_215_omitted_sec : internalOmittedSectionFaults instr_215 = [] := by decide +kernel
theorem instr_215_missing_sub : internalMissingSubFaults instr_215 = [] := by decide +kernel
theorem instr_215_omitted_sub : internalOmittedSubFaults instr_215 = [] := by decide +kernel
theorem instr_215_external : externalFaults statuteIndex statuteIndexTree instr_215 = [] := by decide +kernel
theorem instr_215_defrefs : defRefFaults instr_215 = [] := by decide +kernel
theorem instr_215_dup_secs : duplicateSectionKeys instr_215 = [] := by decide +kernel
theorem instr_215_dup_subs : duplicateSubPaths instr_215 = [] := by decide +kernel
theorem instr_215_body_gaps : bodySectionGaps instr_215 = [] := by decide +kernel

-- ACT-XXI-2016: Equity Participation Fund (Repeal) Act, 2016
def instr_216_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩]⟩]
def instr_216_defs : List String :=
  []
def instr_216_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1", 1, 0, "body"⟩]
def instr_216_externalRefs : List (String × String × Nat) :=
  [("body:2", "Equity Participation Fund Ordinance, 1970", 962)]
def instr_216_defRefs : List (String × String × Nat) :=
  []
def instr_216 : Instr :=
  { code := "ACT-XXI-2016",
    title := "Equity Participation Fund (Repeal) Act, 2016",
    year := 2016,
    sections := instr_216_sections,
    defs := instr_216_defs,
    internalRefs := instr_216_internalRefs,
    externalRefs := instr_216_externalRefs,
    defRefs := instr_216_defRefs }
theorem instr_216_missing_sec : internalMissingSectionFaults instr_216 = [] := by decide +kernel
theorem instr_216_omitted_sec : internalOmittedSectionFaults instr_216 = [] := by decide +kernel
theorem instr_216_missing_sub : internalMissingSubFaults instr_216 = [] := by decide +kernel
theorem instr_216_omitted_sub : internalOmittedSubFaults instr_216 = [] := by decide +kernel
theorem instr_216_external : externalFaults statuteIndex statuteIndexTree instr_216 = [("body:2", "Equity Participation Fund Ordinance, 1970")] := by decide +kernel
theorem instr_216_defrefs : defRefFaults instr_216 = [] := by decide +kernel
theorem instr_216_dup_secs : duplicateSectionKeys instr_216 = [] := by decide +kernel
theorem instr_216_dup_subs : duplicateSubPaths instr_216 = [] := by decide +kernel
theorem instr_216_body_gaps : bodySectionGaps instr_216 = [] := by decide +kernel

-- ORD-X-1948: Essential Personnel (Registration) Ordinance, 1948
def instr_217_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:essential personnel", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Employment Exchanges", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Manager of an Employment Exchange", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "7A", .omitted, []⟩,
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
   ⟨"sch1", "20A", .omitted, []⟩,
   ⟨"sch1", "20B", .omitted, []⟩,
   ⟨"sch1", "20C", .omitted, []⟩,
   ⟨"sch1", "20D", .omitted, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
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
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "35", .inForce, []⟩,
   ⟨"sch1", "36", .inForce, []⟩,
   ⟨"sch1", "37", .inForce, []⟩,
   ⟨"sch1", "38", .inForce, []⟩,
   ⟨"sch1", "39", .inForce, []⟩,
   ⟨"sch1", "40", .inForce, []⟩,
   ⟨"sch1", "41", .inForce, []⟩,
   ⟨"sch1", "42", .inForce, []⟩,
   ⟨"sch1", "43", .inForce, []⟩,
   ⟨"sch1", "44", .inForce, []⟩,
   ⟨"sch1", "45", .inForce, []⟩,
   ⟨"sch1", "46", .inForce, []⟩,
   ⟨"sch1", "47", .inForce, []⟩,
   ⟨"sch1", "48", .inForce, []⟩,
   ⟨"sch1", "49", .inForce, []⟩,
   ⟨"sch1", "50", .inForce, []⟩,
   ⟨"sch1", "51", .inForce, []⟩,
   ⟨"sch1", "52", .inForce, []⟩,
   ⟨"sch1", "53", .inForce, []⟩,
   ⟨"sch1", "54", .inForce, []⟩,
   ⟨"sch1", "55", .inForce, []⟩,
   ⟨"sch1", "56", .inForce, []⟩,
   ⟨"sch1", "57", .inForce, []⟩,
   ⟨"sch1", "58", .inForce, []⟩,
   ⟨"sch1", "59", .inForce, []⟩,
   ⟨"sch1", "60", .inForce, []⟩,
   ⟨"sch1", "61", .inForce, []⟩,
   ⟨"sch1", "62", .inForce, []⟩,
   ⟨"sch1", "63", .inForce, []⟩,
   ⟨"sch1", "64", .inForce, []⟩,
   ⟨"sch1", "65", .inForce, []⟩,
   ⟨"sch1", "66", .inForce, []⟩,
   ⟨"sch1", "67", .inForce, []⟩,
   ⟨"sch1", "68", .inForce, []⟩,
   ⟨"sch1", "68A", .omitted, []⟩,
   ⟨"sch1", "69", .inForce, []⟩,
   ⟨"sch1", "70", .inForce, []⟩,
   ⟨"sch1", "71", .inForce, []⟩,
   ⟨"sch1", "72", .inForce, []⟩,
   ⟨"sch1", "73", .inForce, []⟩,
   ⟨"sch1", "74", .inForce, []⟩,
   ⟨"sch1", "75", .inForce, []⟩,
   ⟨"sch1", "76", .inForce, []⟩,
   ⟨"sch1", "77", .inForce, []⟩,
   ⟨"sch1", "79", .inForce, []⟩,
   ⟨"sch1", "80", .inForce, []⟩,
   ⟨"sch1", "81", .inForce, []⟩,
   ⟨"sch1", "82", .inForce, []⟩,
   ⟨"sch1", "83", .inForce, []⟩,
   ⟨"sch1", "84", .inForce, []⟩,
   ⟨"sch1", "85", .inForce, []⟩,
   ⟨"sch1", "85A", .omitted, []⟩,
   ⟨"sch1", "85B", .omitted, []⟩,
   ⟨"sch1", "85C", .omitted, []⟩,
   ⟨"sch1", "85D", .omitted, []⟩,
   ⟨"sch1", "85E", .omitted, []⟩,
   ⟨"sch1", "86", .inForce, []⟩,
   ⟨"sch1", "87", .inForce, []⟩,
   ⟨"sch1", "88", .inForce, []⟩,
   ⟨"sch1", "89", .inForce, []⟩,
   ⟨"sch1", "90", .inForce, []⟩,
   ⟨"sch1", "91", .inForce, []⟩,
   ⟨"sch1", "93", .inForce, []⟩,
   ⟨"sch1", "94", .inForce, []⟩,
   ⟨"sch1", "95", .inForce, []⟩,
   ⟨"sch1", "96", .inForce, []⟩,
   ⟨"sch1", "98", .inForce, []⟩,
   ⟨"sch1", "99", .inForce, []⟩,
   ⟨"sch1", "100", .inForce, []⟩,
   ⟨"sch1", "101", .inForce, []⟩,
   ⟨"sch1", "102", .inForce, []⟩,
   ⟨"sch1", "103", .inForce, []⟩,
   ⟨"sch1", "104", .inForce, []⟩,
   ⟨"sch1", "105", .inForce, []⟩,
   ⟨"sch1", "106", .inForce, []⟩,
   ⟨"sch1", "108", .inForce, []⟩,
   ⟨"sch1", "109", .inForce, []⟩,
   ⟨"sch1", "110", .inForce, []⟩,
   ⟨"sch1", "111", .inForce, []⟩,
   ⟨"sch1", "112", .inForce, []⟩,
   ⟨"sch1", "113", .inForce, []⟩,
   ⟨"sch1", "114", .inForce, []⟩,
   ⟨"sch1", "115", .inForce, []⟩,
   ⟨"sch1", "116", .inForce, []⟩,
   ⟨"sch1", "117", .inForce, []⟩,
   ⟨"sch1", "118", .inForce, []⟩,
   ⟨"sch1", "119", .inForce, []⟩,
   ⟨"sch1", "120", .inForce, []⟩,
   ⟨"sch1", "121", .inForce, []⟩,
   ⟨"sch1", "122", .inForce, []⟩,
   ⟨"sch1", "123", .inForce, []⟩,
   ⟨"sch1", "124", .inForce, []⟩,
   ⟨"sch1", "125", .inForce, []⟩,
   ⟨"sch1", "126", .inForce, []⟩,
   ⟨"sch1", "127", .inForce, []⟩,
   ⟨"sch1", "128", .inForce, []⟩,
   ⟨"sch1", "129", .inForce, []⟩,
   ⟨"sch1", "130", .inForce, []⟩,
   ⟨"sch1", "131", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "7", .inForce, []⟩,
   ⟨"sch2", "8", .inForce, []⟩,
   ⟨"sch2", "9", .inForce, []⟩,
   ⟨"sch2", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "11", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "13", .inForce, []⟩,
   ⟨"sch2", "14", .inForce, []⟩,
   ⟨"sch2", "15", .inForce, []⟩,
   ⟨"sch5", "2", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩]
def instr_217_defs : List String :=
  ["essential personnel", "Employment Exchanges", "Manager of an Employment Exchange", "Schedule"]
def instr_217_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "3", "1", 2, 0, "body"⟩, ⟨"body:6", "7", "", 6, 1, "body"⟩, ⟨"body:6", "3", "", 2, 4, "body"⟩, ⟨"body:6", "3", "1", 2, 0, "body"⟩]
def instr_217_externalRefs : List (String × String × Nat) :=
  []
def instr_217_defRefs : List (String × String × Nat) :=
  []
def instr_217 : Instr :=
  { code := "ORD-X-1948",
    title := "Essential Personnel (Registration) Ordinance, 1948",
    year := 1948,
    sections := instr_217_sections,
    defs := instr_217_defs,
    internalRefs := instr_217_internalRefs,
    externalRefs := instr_217_externalRefs,
    defRefs := instr_217_defRefs }
theorem instr_217_missing_sec : internalMissingSectionFaults instr_217 = [] := by decide +kernel
theorem instr_217_omitted_sec : internalOmittedSectionFaults instr_217 = [] := by decide +kernel
theorem instr_217_missing_sub : internalMissingSubFaults instr_217 = [] := by decide +kernel
theorem instr_217_omitted_sub : internalOmittedSubFaults instr_217 = [] := by decide +kernel
theorem instr_217_external : externalFaults statuteIndex statuteIndexTree instr_217 = [] := by decide +kernel
theorem instr_217_defrefs : defRefFaults instr_217 = [] := by decide +kernel
theorem instr_217_dup_secs : duplicateSectionKeys instr_217 = ["sch1:24", "sch2:2"] := by decide +kernel
theorem instr_217_dup_subs : duplicateSubPaths instr_217 = [] := by decide +kernel
theorem instr_217_body_gaps : bodySectionGaps instr_217 = [] := by decide +kernel

-- ACT-LXXIX-1976: Esso Undertakings (Vesting) Act, 1976
def instr_218_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:commencing day", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government company'", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Esso", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Esso undertakings", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"d/vi", .inForce⟩, ⟨"d/vii", .inForce⟩, ⟨"d/viii", .inForce⟩, ⟨"d/ix", .inForce⟩, ⟨"d/x", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/e", .inForce⟩, ⟨"def:Pak-Stanvac Petroleum Project", .inForce⟩, ⟨"9/f", .inForce⟩, ⟨"def:Pakistan Refinery", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/k/i", .inForce⟩, ⟨"2/k/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21", .omitted, []⟩]
def instr_218_defs : List String :=
  ["commencing day", "Government company'", "Esso", "Esso undertakings", "Pak-Stanvac Petroleum Project", "Pakistan Refinery"]
def instr_218_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "10", "1", 9, 0, "body"⟩, ⟨"body:5", "4", "2", 3, 1, "body"⟩, ⟨"body:5", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "4", "4", 3, 3, "body"⟩, ⟨"body:5", "4", "5", 3, 4, "body"⟩, ⟨"body:5", "10", "5", 9, 4, "body"⟩, ⟨"body:5", "11", "", 10, 7, "body"⟩, ⟨"body:5", "12", "", 11, 2, "body"⟩, ⟨"body:5", "13", "", 12, 2, "body"⟩, ⟨"body:5", "15", "", 14, 0, "body"⟩, ⟨"body:5", "17", "", 16, 18, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "2", "d/vii", 1, 14, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "4", "4", 3, 3, "body"⟩, ⟨"body:8", "5", "1", 4, 0, "body"⟩, ⟨"body:10", "5", "3", 4, 2, "body"⟩, ⟨"body:10", "5", "3", 4, 2, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "11", "3", 10, 4, "body"⟩, ⟨"body:11", "11", "2/b", 10, 3, "body"⟩, ⟨"body:11", "11", "3", 10, 4, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:17", "2", "d/vii", 1, 14, "body"⟩, ⟨"body:17", "9", "", 8, 0, "body"⟩, ⟨"body:17", "10", "1", 9, 0, "body"⟩, ⟨"body:17", "2", "d/5", 1, 31, "body"⟩, ⟨"body:17", "9", "", 8, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "2/f", 16, 7, "body"⟩, ⟨"body:17", "17", "2/g", 16, 8, "body"⟩, ⟨"body:17", "17", "2/h", 16, 9, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "4", "", 3, 5, "body"⟩, ⟨"body:18", "2", "d", 1, 6, "body"⟩]
def instr_218_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:8", "Marketing of Petroleum Products (Federal Control) Act, 1974", 962), ("body:8", "Marketing of Petroleum Products (Federal Control) Act, 1974", 962), ("body:8", "Companies Act, 1913", 962), ("body:8", "Companies Act, 1913", 962), ("body:16", "ACT-V-1898", 164), ("body:17", "ACT-XX-1975", 488)]
def instr_218_defRefs : List (String × String × Nat) :=
  []
def instr_218 : Instr :=
  { code := "ACT-LXXIX-1976",
    title := "Esso Undertakings (Vesting) Act, 1976",
    year := 1976,
    sections := instr_218_sections,
    defs := instr_218_defs,
    internalRefs := instr_218_internalRefs,
    externalRefs := instr_218_externalRefs,
    defRefs := instr_218_defRefs }
theorem instr_218_missing_sec : internalMissingSectionFaults instr_218 = [] := by decide +kernel
theorem instr_218_omitted_sec : internalOmittedSectionFaults instr_218 = [] := by decide +kernel
theorem instr_218_missing_sub : internalMissingSubFaults instr_218 = [("body:17", "2", "d/5")] := by decide +kernel
theorem instr_218_omitted_sub : internalOmittedSubFaults instr_218 = [] := by decide +kernel
theorem instr_218_external : externalFaults statuteIndex statuteIndexTree instr_218 = [("body:2", "Companies Act, 1913"), ("body:8", "Marketing of Petroleum Products (Federal Control) Act, 1974"), ("body:8", "Marketing of Petroleum Products (Federal Control) Act, 1974"), ("body:8", "Companies Act, 1913"), ("body:8", "Companies Act, 1913")] := by decide +kernel
theorem instr_218_defrefs : defRefFaults instr_218 = [] := by decide +kernel
theorem instr_218_dup_secs : duplicateSectionKeys instr_218 = [] := by decide +kernel
theorem instr_218_dup_subs : duplicateSubPaths instr_218 = [] := by decide +kernel
theorem instr_218_body_gaps : bodySectionGaps instr_218 = [] := by decide +kernel

-- ACT-XXVIII-2024: Establishment of Special Court (Overseas Pakistanis Property) Act, 2024
def instr_219_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:special court", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_219_defs : List String :=
  ["Code", "prescribed", "property", "rules", "special court"]
def instr_219_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "7", "4", 6, 3, "body"⟩, ⟨"body:7", "7", "7", 6, 6, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "6", "1", 5, 0, "body"⟩, ⟨"body:18", "10", "", 9, 6, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩]
def instr_219_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 165), ("body:2", "ACT-XVI-1908", 433), ("body:5", "ACT-V-2019-2", 186), ("body:17", "ACT-XLV-1860", 399), ("body:17", "ACT-XLV-1860", 399), ("body:17", "ACT-V-1898", 164), ("body:17", "ACT-V-1898", 164)]
def instr_219_defRefs : List (String × String × Nat) :=
  []
def instr_219 : Instr :=
  { code := "ACT-XXVIII-2024",
    title := "Establishment of Special Court (Overseas Pakistanis Property) Act, 2024",
    year := 2024,
    sections := instr_219_sections,
    defs := instr_219_defs,
    internalRefs := instr_219_internalRefs,
    externalRefs := instr_219_externalRefs,
    defRefs := instr_219_defRefs }
theorem instr_219_missing_sec : internalMissingSectionFaults instr_219 = [] := by decide +kernel
theorem instr_219_omitted_sec : internalOmittedSectionFaults instr_219 = [] := by decide +kernel
theorem instr_219_missing_sub : internalMissingSubFaults instr_219 = [] := by decide +kernel
theorem instr_219_omitted_sub : internalOmittedSubFaults instr_219 = [] := by decide +kernel
theorem instr_219_external : externalFaults statuteIndex statuteIndexTree instr_219 = [] := by decide +kernel
theorem instr_219_defrefs : defRefFaults instr_219 = [] := by decide +kernel
theorem instr_219_dup_secs : duplicateSectionKeys instr_219 = [] := by decide +kernel
theorem instr_219_dup_subs : duplicateSubPaths instr_219 = [("body:2", "c"), ("body:6", "2/c")] := by decide +kernel
theorem instr_219_body_gaps : bodySectionGaps instr_219 = [] := by decide +kernel

-- ACT-XXVI-2018: Establishment of the Federal Bank for Cooperatives and Regulation of Cooperative Banking (Repeal) Act, 2018 (Act No_XXVI of 2018)
def instr_220_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_220_defs : List String :=
  []
def instr_220_internalRefs : List InternalRef :=
  []
def instr_220_externalRefs : List (String × String × Nat) :=
  [("body:2", "Establishment of the Federal Bank for Cooperatives and Regulation of Cooperative Banking Act, 1977", 962)]
def instr_220_defRefs : List (String × String × Nat) :=
  []
def instr_220 : Instr :=
  { code := "ACT-XXVI-2018",
    title := "Establishment of the Federal Bank for Cooperatives and Regulation of Cooperative Banking (Repeal) Act, 2018 (Act No_XXVI of 2018)",
    year := 2018,
    sections := instr_220_sections,
    defs := instr_220_defs,
    internalRefs := instr_220_internalRefs,
    externalRefs := instr_220_externalRefs,
    defRefs := instr_220_defRefs }
theorem instr_220_missing_sec : internalMissingSectionFaults instr_220 = [] := by decide +kernel
theorem instr_220_omitted_sec : internalOmittedSectionFaults instr_220 = [] := by decide +kernel
theorem instr_220_missing_sub : internalMissingSubFaults instr_220 = [] := by decide +kernel
theorem instr_220_omitted_sub : internalOmittedSubFaults instr_220 = [] := by decide +kernel
theorem instr_220_external : externalFaults statuteIndex statuteIndexTree instr_220 = [("body:2", "Establishment of the Federal Bank for Cooperatives and Regulation of Cooperative Banking Act, 1977")] := by decide +kernel
theorem instr_220_defrefs : defRefFaults instr_220 = [] := by decide +kernel
theorem instr_220_dup_secs : duplicateSectionKeys instr_220 = [] := by decide +kernel
theorem instr_220_dup_subs : duplicateSubPaths instr_220 = [] := by decide +kernel
theorem instr_220_body_gaps : bodySectionGaps instr_220 = [] := by decide +kernel

-- ORD-XXXV-2000: Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000
def instr_221_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Federal Tax Ombudsman", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Inspection Team", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:maladministration", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/i/a", .inForce⟩, ⟨"3/i/b", .inForce⟩, ⟨"3/i/c", .inForce⟩, ⟨"3/i/d", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iii/a", .inForce⟩, ⟨"3/iii/b", .inForce⟩, ⟨"3/iii/c", .inForce⟩, ⟨"3/iii/d", .inForce⟩, ⟨"3/iii/e", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Office", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Relevant Legislation", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"6/iv", .inForce⟩, ⟨"6/v", .inForce⟩, ⟨"6/vi", .inForce⟩, ⟨"6/vii", .inForce⟩, ⟨"6/viii", .inForce⟩, ⟨"6/ix", .inForce⟩, ⟨"6/x", .inForce⟩, ⟨"6/xi", .inForce⟩, ⟨"6/xii", .inForce⟩, ⟨"6/xiii", .inForce⟩, ⟨"6/xiv", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:Revenue Division", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:Staff Member", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:Standing or Advisory Committee", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:Tax Employee", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩]
def instr_221_defs : List String :=
  ["Federal Tax Ombudsman", "Inspection Team", "maladministration", "Office", "prescribed", "Relevant Legislation", "Revenue Division", "Staff Member", "Standing or Advisory Committee", "Tax Employee"]
def instr_221_internalRefs : List InternalRef :=
  [⟨"body:2", "17", "", 16, 3, "body"⟩, ⟨"body:2", "8", "", 7, 0, "body"⟩, ⟨"body:2", "20", "", 19, 2, "body"⟩, ⟨"body:2", "18", "", 17, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:8", "20", "", 19, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:12", "11", "", 10, 5, "body"⟩, ⟨"body:12", "12", "", 11, 3, "body"⟩, ⟨"body:12", "16", "", 15, 8, "body"⟩, ⟨"body:13", "9", "1", 8, 0, "body"⟩, ⟨"body:13", "16", "", 15, 8, "body"⟩, ⟨"body:14", "9", "1", 8, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:21", "14", "1", 13, 0, "body"⟩, ⟨"body:21", "14", "2", 13, 5, "body"⟩, ⟨"body:22", "22", "2", 21, 2, "body"⟩]
def instr_221_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XVI-1931", 435), ("body:2", "ACT-XXX-1939", 587), ("body:2", "Central Excises Act, 1944", 962), ("body:2", "Wealth Tax Act, 1963", 962), ("body:2", "ACT-IV-1969", 87), ("body:2", "ORD-XXXVI-1971", 935), ("body:2", "ACT-XXII-1977", 511), ("body:2", "(viii) the Income Tax Ordinance, 1979", 962), ("body:2", "(Anti-dumping and Countervailing Duties) Ordinance, 1983", 962), ("body:2", "Finance Act, 1989", 962), ("body:2", "ACT-VII-1990", 228), ("body:2", "Finance Act, 1991", 962), ("body:14", "ACT-V-1908", 165), ("body:15", "ACT-V-1898", 164), ("body:37", "PO-I-1983", 960)]
def instr_221_defRefs : List (String × String × Nat) :=
  []
def instr_221 : Instr :=
  { code := "ORD-XXXV-2000",
    title := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000",
    year := 2000,
    sections := instr_221_sections,
    defs := instr_221_defs,
    internalRefs := instr_221_internalRefs,
    externalRefs := instr_221_externalRefs,
    defRefs := instr_221_defRefs }
theorem instr_221_missing_sec : internalMissingSectionFaults instr_221 = [] := by decide +kernel
theorem instr_221_omitted_sec : internalOmittedSectionFaults instr_221 = [] := by decide +kernel
theorem instr_221_missing_sub : internalMissingSubFaults instr_221 = [] := by decide +kernel
theorem instr_221_omitted_sub : internalOmittedSubFaults instr_221 = [] := by decide +kernel
theorem instr_221_external : externalFaults statuteIndex statuteIndexTree instr_221 = [("body:2", "Central Excises Act, 1944"), ("body:2", "Wealth Tax Act, 1963"), ("body:2", "(viii) the Income Tax Ordinance, 1979"), ("body:2", "(Anti-dumping and Countervailing Duties) Ordinance, 1983"), ("body:2", "Finance Act, 1989"), ("body:2", "Finance Act, 1991")] := by decide +kernel
theorem instr_221_defrefs : defRefFaults instr_221 = [] := by decide +kernel
theorem instr_221_dup_secs : duplicateSectionKeys instr_221 = [] := by decide +kernel
theorem instr_221_dup_subs : duplicateSubPaths instr_221 = [("body:22", "1")] := by decide +kernel
theorem instr_221_body_gaps : bodySectionGaps instr_221 = [] := by decide +kernel

-- PO-I-1983: Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983
def instr_222_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Agency", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Maladministration", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/a", .inForce⟩, ⟨"2/i/b", .inForce⟩, ⟨"2/i/c", .inForce⟩, ⟨"2/i/d", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Mohtasib", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Office", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:public servant", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:staff", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/l/i", .inForce⟩, ⟨"1/l/ii", .inForce⟩, ⟨"1/l/iii", .inForce⟩, ⟨"1/l/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩]
def instr_222_defs : List String :=
  ["Agency", "Maladministration", "Mohtasib", "Office", "prescribed", "public servant", "staff"]
def instr_222_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 8, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 8, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:22", "22", "2", 21, 1, "body"⟩]
def instr_222_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:14", "ACT-V-1908", 165), ("body:15", "ACT-V-1898", 164), ("body:27", "ACT-XLV-1860", 399)]
def instr_222_defRefs : List (String × String × Nat) :=
  []
def instr_222 : Instr :=
  { code := "PO-I-1983",
    title := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983",
    year := 1983,
    sections := instr_222_sections,
    defs := instr_222_defs,
    internalRefs := instr_222_internalRefs,
    externalRefs := instr_222_externalRefs,
    defRefs := instr_222_defRefs }
theorem instr_222_missing_sec : internalMissingSectionFaults instr_222 = [] := by decide +kernel
theorem instr_222_omitted_sec : internalOmittedSectionFaults instr_222 = [] := by decide +kernel
theorem instr_222_missing_sub : internalMissingSubFaults instr_222 = [] := by decide +kernel
theorem instr_222_omitted_sub : internalOmittedSubFaults instr_222 = [] := by decide +kernel
theorem instr_222_external : externalFaults statuteIndex statuteIndexTree instr_222 = [] := by decide +kernel
theorem instr_222_defrefs : defRefFaults instr_222 = [] := by decide +kernel
theorem instr_222_dup_secs : duplicateSectionKeys instr_222 = [] := by decide +kernel
theorem instr_222_dup_subs : duplicateSubPaths instr_222 = [] := by decide +kernel
theorem instr_222_body_gaps : bodySectionGaps instr_222 = [] := by decide +kernel

end PkLaw.Gen
