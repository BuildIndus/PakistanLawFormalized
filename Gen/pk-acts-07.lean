-- shard-weight: 46546 heavy=true
-- Generated shard pk-acts-07 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XIX-2017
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

-- ACT-XIX-2017: Companies Act, 2017
def instr_114_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"def:alteration", .inForce⟩, ⟨"1/3", .inForce⟩, ⟨"def:articles", .inForce⟩, ⟨"1/4", .inForce⟩, ⟨"def:associated undertakings", .inForce⟩, ⟨"1/4/a", .inForce⟩, ⟨"1/4/b", .inForce⟩, ⟨"1/4/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/4/c/i", .inForce⟩, ⟨"1/4/c/ii", .inForce⟩, ⟨"1/4/c/iii", .inForce⟩, ⟨"1/4/c/iv", .inForce⟩, ⟨"1/5", .inForce⟩, ⟨"def:nominal capital", .inForce⟩, ⟨"1/6", .inForce⟩, ⟨"def:banking company", .inForce⟩, ⟨"1/7", .inForce⟩, ⟨"def:beneficial ownership of shareholders or officer of a company", .inForce⟩, ⟨"1/7/a", .inForce⟩, ⟨"1/7/b", .inForce⟩, ⟨"1/7/c", .inForce⟩, ⟨"def:son", .inForce⟩, ⟨"def:daughter", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"1/7/d", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/7/a", .inForce⟩, ⟨"1/7/b", .inForce⟩, ⟨"1/8", .inForce⟩, ⟨"1/9", .inForce⟩, ⟨"def:corporation", .inForce⟩, ⟨"1/9/a", .inForce⟩, ⟨"1/9/b", .inForce⟩, ⟨"1/9/c", .inForce⟩, ⟨"1/9/c/i", .inForce⟩, ⟨"1/9/c/ii", .inForce⟩, ⟨"1/10", .inForce⟩, ⟨"def:book or paper", .inForce⟩, ⟨"1/11", .inForce⟩, ⟨"def:books of account", .inForce⟩, ⟨"1/11/a", .inForce⟩, ⟨"1/11/b", .inForce⟩, ⟨"1/11/c", .inForce⟩, ⟨"1/11/d", .inForce⟩, ⟨"1/12", .inForce⟩, ⟨"1/13", .inForce⟩, ⟨"1/14", .inForce⟩, ⟨"1/15", .inForce⟩, ⟨"def:chief financial officer", .inForce⟩, ⟨"1/16", .inForce⟩, ⟨"1/17", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"1/18", .inForce⟩, ⟨"def:company law", .inForce⟩, ⟨"1/19", .inForce⟩, ⟨"def:company limited by guarantee", .inForce⟩, ⟨"1/20", .inForce⟩, ⟨"def:company limited by shares", .inForce⟩, ⟨"1/21", .inForce⟩, ⟨"def:company secretary", .inForce⟩, ⟨"1/22", .inForce⟩, ⟨"1/23", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/24", .inForce⟩, ⟨"def:debenture", .inForce⟩, ⟨"1/25", .inForce⟩, ⟨"def:director", .inForce⟩, ⟨"1/26", .inForce⟩, ⟨"def:document", .inForce⟩, ⟨"1/27", .inForce⟩, ⟨"def:e-service", .inForce⟩, ⟨"1/28", .inForce⟩, ⟨"def:electronic document", .inForce⟩, ⟨"1/29", .inForce⟩, ⟨"def:employees' stock option", .inForce⟩, ⟨"1/30", .inForce⟩, ⟨"def:expert", .inForce⟩, ⟨"1/31", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"1/31/a", .inForce⟩, ⟨"1/31/b", .inForce⟩, ⟨"1/31/c", .inForce⟩, ⟨"1/32", .inForce⟩, ⟨"1/33", .inForce⟩, ⟨"1/33/a", .inForce⟩, ⟨"1/33/b", .inForce⟩, ⟨"1/33/c", .inForce⟩, ⟨"1/33/d", .inForce⟩, ⟨"1/33/e", .inForce⟩, ⟨"1/33/f", .inForce⟩, ⟨"1/33/g", .inForce⟩, ⟨"1/34", .inForce⟩, ⟨"1/35", .inForce⟩, ⟨"def:foreign company", .inForce⟩, ⟨"1/35/a", .inForce⟩, ⟨"1/35/b", .inForce⟩, ⟨"1/36", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/37", .inForce⟩, ⟨"def:holding company", .inForce⟩, ⟨"1/38", .inForce⟩, ⟨"def:listed company", .inForce⟩, ⟨"1/39", .inForce⟩, ⟨"def:listed securities", .inForce⟩, ⟨"1/40", .inForce⟩, ⟨"def:memorandum", .inForce⟩, ⟨"1/41", .inForce⟩, ⟨"1/42", .inForce⟩, ⟨"def:mortgage or charge", .inForce⟩, ⟨"1/43", .inForce⟩, ⟨"def:net worth", .inForce⟩, ⟨"1/44", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"1/45", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"1/46", .inForce⟩, ⟨"def:ordinary resolution", .inForce⟩, ⟨"1/47", .inForce⟩, ⟨"def:postal ballot", .inForce⟩, ⟨"1/48", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/49", .inForce⟩, ⟨"def:private company", .inForce⟩, ⟨"1/49/a", .inForce⟩, ⟨"1/49/b", .inForce⟩, ⟨"1/49/c", .inForce⟩, ⟨"1/50", .inForce⟩, ⟨"def:promoter", .inForce⟩, ⟨"1/50/a", .inForce⟩, ⟨"1/50/b", .inForce⟩, ⟨"1/50/c", .inForce⟩, ⟨"1/50/d", .inForce⟩, ⟨"1/50/d/i", .inForce⟩, ⟨"1/50/d/ii", .inForce⟩, ⟨"1/51", .inForce⟩, ⟨"1/52", .inForce⟩, ⟨"def:public company", .inForce⟩, ⟨"1/53", .inForce⟩, ⟨"def:public interest company", .inForce⟩, ⟨"1/54", .inForce⟩, ⟨"def:public sector company", .inForce⟩, ⟨"1/55", .inForce⟩, ⟨"def:redeemable capital", .inForce⟩, ⟨"1/56", .inForce⟩, ⟨"def:register of companies", .inForce⟩, ⟨"1/57", .inForce⟩, ⟨"def:registrar", .inForce⟩, ⟨"1/58", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/59", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/60", .inForce⟩, ⟨"1/61", .inForce⟩, ⟨"def:securities", .inForce⟩, ⟨"1/62", .inForce⟩, ⟨"def:securities exchange", .inForce⟩, ⟨"1/63", .inForce⟩, ⟨"def:share", .inForce⟩, ⟨"1/64", .inForce⟩, ⟨"def:Shariah compliant company", .inForce⟩, ⟨"1/65", .inForce⟩, ⟨"def:single member company", .inForce⟩, ⟨"1/66", .inForce⟩, ⟨"def:special resolution", .inForce⟩, ⟨"1/67", .inForce⟩, ⟨"def:specified", .inForce⟩, ⟨"1/67A", .inForce⟩, ⟨"def:startup company", .inForce⟩, ⟨"1/67A/a", .inForce⟩, ⟨"1/67A/b", .inForce⟩, ⟨"1/67A/c", .inForce⟩, ⟨"1/67A/d", .inForce⟩, ⟨"1/68", .inForce⟩, ⟨"1/68/a", .inForce⟩, ⟨"1/68/b", .inForce⟩, ⟨"1/68/b/ii", .inForce⟩, ⟨"1/68/b/iii", .inForce⟩, ⟨"1/68/b/iv", .inForce⟩, ⟨"1/69", .inForce⟩, ⟨"def:Table", .inForce⟩, ⟨"1/70", .inForce⟩, ⟨"def:turnover", .inForce⟩, ⟨"1/71", .inForce⟩, ⟨"def:unlimited company", .inForce⟩, ⟨"1/72", .inForce⟩, ⟨"def:valuer", .inForce⟩, ⟨"1/73", .inForce⟩, ⟨"def:voting right", .inForce⟩, ⟨"1/74", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"10/i", .inForce⟩, ⟨"10/ii", .inForce⟩, ⟨"10/iii", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/prov", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_114_sections_1 : List Section :=
  [⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "23", .omitted, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/g/i", .inForce⟩, ⟨"5/g/ii", .inForce⟩, ⟨"5/g/iii", .inForce⟩, ⟨"5/g/iv", .inForce⟩, ⟨"5/g/v", .inForce⟩, ⟨"5/h", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩]
def instr_114_sections_2 : List Section :=
  [⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "60A", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"5/b/iii", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_114_sections_3 : List Section :=
  [⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "83A", .inForce, []⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/c", .inForce⟩, ⟨"11/d", .inForce⟩, ⟨"11/e", .inForce⟩, ⟨"11/f", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "123A", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_114_sections_4 : List Section :=
  [⟨"body", "126", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, []⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, []⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "136", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "139", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, []⟩,
   ⟨"body", "142", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, []⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, []⟩,
   ⟨"body", "149", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "151", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "152", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "153", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"i/iv", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "154", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "155", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, []⟩,
   ⟨"body", "157", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "158", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, []⟩]
def instr_114_sections_5 : List Section :=
  [⟨"body", "161", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "164", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "168", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, []⟩,
   ⟨"body", "170", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "171", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "172", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "173", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "174", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, []⟩,
   ⟨"body", "176", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "177", .inForce, []⟩,
   ⟨"body", "178", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "179", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "180", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "181", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "182", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "183", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/l/i", .inForce⟩, ⟨"2/l/ii", .inForce⟩, ⟨"2/l/iii", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "184", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "185", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "186", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "187", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "188", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "189", .inForce, []⟩,
   ⟨"body", "190", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "191", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "192", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "193", .inForce, []⟩,
   ⟨"body", "194", .inForce, []⟩,
   ⟨"body", "195", .inForce, []⟩,
   ⟨"body", "196", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "197", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "198", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩]
def instr_114_sections_6 : List Section :=
  [⟨"body", "199", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "200", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "201", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "202", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "203", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "204", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "205", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "206", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "207", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "208", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/c/vi", .inForce⟩, ⟨"1/c/vii", .inForce⟩, ⟨"1/c/viii", .inForce⟩, ⟨"1/c/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "209", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "210", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "211", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "212", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "213", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "214", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "215", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "216", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "217", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "218", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "219", .inForce, []⟩,
   ⟨"body", "220", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "221", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "222", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "223", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "224", .inForce, []⟩,
   ⟨"body", "225", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "226", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_114_sections_7 : List Section :=
  [⟨"body", "227", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/l/la", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "228", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "229", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "230", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "231", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "232", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "233", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "234", .omitted, []⟩,
   ⟨"body", "235", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "236", .inForce, [⟨"iv", .inForce⟩]⟩,
   ⟨"body", "237", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "238", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "239", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "240", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "241", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "242", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "243", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "244", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩]⟩,
   ⟨"body", "245", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/b/iv", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "246", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "247", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "248", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "249", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/d/i", .inForce⟩, ⟨"3/d/ii", .inForce⟩, ⟨"3/d/iii", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/e/i", .inForce⟩, ⟨"3/e/ii", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩]⟩,
   ⟨"body", "250", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "251", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "252", .inForce, []⟩,
   ⟨"body", "253", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "254", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/expl", .inForce⟩]⟩]
def instr_114_sections_8 : List Section :=
  [⟨"body", "255", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/expl", .inForce⟩]⟩,
   ⟨"body", "256", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "257", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "258", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "259", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "260", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "261", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "262", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "263", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "264", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/g/i", .inForce⟩, ⟨"1/g/ii", .inForce⟩, ⟨"1/g/iii", .inForce⟩, ⟨"1/g/iv", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "265", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "266", .inForce, []⟩,
   ⟨"body", "267", .inForce, []⟩,
   ⟨"body", "268", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "269", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "270", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "271", .inForce, []⟩,
   ⟨"body", "272", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "273", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "274", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "275", .inForce, []⟩,
   ⟨"body", "276", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "277", .inForce, []⟩,
   ⟨"body", "278", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "279", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "280", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "281", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "282", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "283", .inForce, []⟩,
   ⟨"body", "284", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩]
def instr_114_sections_9 : List Section :=
  [⟨"body", "285", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "286", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "287", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "288", .inForce, []⟩,
   ⟨"body", "289", .inForce, []⟩,
   ⟨"body", "290", .inForce, []⟩,
   ⟨"body", "291", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "292", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"body", "293", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "294", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "295", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "296", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "297", .inForce, []⟩,
   ⟨"body", "298", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "299", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "300", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "301", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩, ⟨"g/v", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "302", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "303", .inForce, []⟩,
   ⟨"body", "304", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "305", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "306", .inForce, []⟩,
   ⟨"body", "307", .inForce, []⟩,
   ⟨"body", "308", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "309", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "310", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "311", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "312", .inForce, []⟩,
   ⟨"body", "313", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "314", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "315", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/prov", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "316", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "317", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "318", .inForce, []⟩,
   ⟨"body", "319", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_114_sections_10 : List Section :=
  [⟨"body", "320", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "321", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "322", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "323", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "324", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "325", .inForce, []⟩,
   ⟨"body", "326", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "327", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "328", .inForce, []⟩,
   ⟨"body", "329", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "330", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "331", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "332", .inForce, []⟩,
   ⟨"body", "333", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "334", .inForce, []⟩,
   ⟨"body", "335", .inForce, []⟩,
   ⟨"body", "336", .inForce, []⟩,
   ⟨"body", "337", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/j/i", .inForce⟩, ⟨"1/j/ii", .inForce⟩, ⟨"1/j/iii", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "338", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "339", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "340", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "341", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "342", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "343", .inForce, []⟩,
   ⟨"body", "344", .inForce, []⟩,
   ⟨"body", "345", .inForce, []⟩,
   ⟨"body", "346", .inForce, []⟩,
   ⟨"body", "347", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "348", .inForce, []⟩,
   ⟨"body", "349", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "350", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "351", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "352", .inForce, []⟩,
   ⟨"body", "353", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "354", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "355", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "356", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "357", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "358", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "359", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "360", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "361", .inForce, []⟩,
   ⟨"body", "362", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "363", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩]
def instr_114_sections_11 : List Section :=
  [⟨"body", "364", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "365", .inForce, []⟩,
   ⟨"body", "366", .inForce, []⟩,
   ⟨"body", "367", .inForce, []⟩,
   ⟨"body", "368", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "369", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "370", .inForce, []⟩,
   ⟨"body", "371", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "372", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "373", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "374", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "375", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "376", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "377", .inForce, []⟩,
   ⟨"body", "378", .inForce, []⟩,
   ⟨"body", "379", .inForce, []⟩,
   ⟨"body", "380", .inForce, []⟩,
   ⟨"body", "381", .inForce, []⟩,
   ⟨"body", "382", .inForce, []⟩,
   ⟨"body", "383", .inForce, []⟩,
   ⟨"body", "384", .inForce, []⟩,
   ⟨"body", "385", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "386", .inForce, []⟩,
   ⟨"body", "387", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "388", .inForce, []⟩,
   ⟨"body", "389", .inForce, []⟩,
   ⟨"body", "390", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/c/i", .inForce⟩, ⟨"6/c/ii", .inForce⟩]⟩,
   ⟨"body", "391", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "392", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "393", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "394", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "395", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "396", .inForce, []⟩,
   ⟨"body", "397", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "398", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "399", .inForce, []⟩,
   ⟨"body", "400", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "401", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "402", .inForce, []⟩,
   ⟨"body", "403", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "404", .inForce, []⟩,
   ⟨"body", "405", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/o/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "406", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "407", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "408", .inForce, []⟩,
   ⟨"body", "409", .inForce, []⟩,
   ⟨"body", "410", .inForce, []⟩,
   ⟨"body", "411", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "412", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "413", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "414", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "415", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_114_sections_12 : List Section :=
  [⟨"body", "416", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "417", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "418", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "419", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "420", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "421", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "422", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "423", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "424", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "425", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "426", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "427", .inForce, []⟩,
   ⟨"body", "428", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/d/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "429", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "430", .inForce, []⟩,
   ⟨"body", "431", .inForce, []⟩,
   ⟨"body", "432", .inForce, []⟩,
   ⟨"body", "433", .inForce, []⟩,
   ⟨"body", "434", .inForce, []⟩,
   ⟨"body", "435", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "436", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "437", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "438", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "439", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "440", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "441", .inForce, []⟩,
   ⟨"body", "442", .inForce, []⟩,
   ⟨"body", "443", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "444", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "445", .inForce, [⟨"a", .inForce⟩, ⟨"def:certified", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:place of business", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:secretary", .inForce⟩]⟩,
   ⟨"body", "446", .inForce, []⟩,
   ⟨"body", "447", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "448", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "449", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "450", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "451", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "452", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "453", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "454", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "455", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "456", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩]⟩]
def instr_114_sections_13 : List Section :=
  [⟨"body", "457", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "458", .inForce, []⟩,
   ⟨"body", "458A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "459", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "460", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "461", .inForce, []⟩,
   ⟨"body", "462", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "463", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "464", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "465", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "466", .inForce, []⟩,
   ⟨"body", "467", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "468", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "469", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "470", .inForce, []⟩,
   ⟨"body", "471", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "472", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "473", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "474", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "475", .inForce, []⟩,
   ⟨"body", "476", .inForce, []⟩,
   ⟨"body", "477", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "478", .inForce, []⟩,
   ⟨"body", "479", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "480", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "481", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "482", .inForce, []⟩,
   ⟨"body", "483", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "484", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "485", .inForce, []⟩,
   ⟨"body", "486", .inForce, []⟩,
   ⟨"body", "487", .inForce, []⟩,
   ⟨"body", "488", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "489", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "490", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "491", .inForce, []⟩,
   ⟨"body", "492", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "493", .inForce, []⟩,
   ⟨"body", "494", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "495", .inForce, []⟩,
   ⟨"body", "496", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/d/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "497", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "498", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "499", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "500", .inForce, []⟩,
   ⟨"body", "501", .inForce, []⟩,
   ⟨"body", "502", .inForce, []⟩,
   ⟨"body", "503", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "504", .inForce, []⟩]
def instr_114_sections_14 : List Section :=
  [⟨"body", "505", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "506", .inForce, []⟩,
   ⟨"body", "507", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "508", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "509", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "510", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "511", .inForce, []⟩,
   ⟨"body", "512", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "513", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "514", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "515", .inForce, []⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"1/1", .inForce⟩, ⟨"1/1/a", .inForce⟩, ⟨"1/1/b", .inForce⟩, ⟨"1/1/c", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/1", .inForce⟩, ⟨"9/1/a", .inForce⟩, ⟨"9/1/b", .inForce⟩, ⟨"9/2", .inForce⟩, ⟨"9/2/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"15/c", .inForce⟩, ⟨"15/d", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"18/a", .inForce⟩, ⟨"18/b", .inForce⟩, ⟨"18/c", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"24/prov", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"27/a", .inForce⟩, ⟨"27/b", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"31/1", .inForce⟩, ⟨"31/2", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩, ⟨"37", .inForce⟩, ⟨"38", .inForce⟩, ⟨"39", .inForce⟩, ⟨"40", .inForce⟩, ⟨"40/prov", .inForce⟩, ⟨"41", .inForce⟩, ⟨"41/1", .inForce⟩, ⟨"41/2", .inForce⟩, ⟨"42", .inForce⟩, ⟨"43", .inForce⟩, ⟨"44", .inForce⟩, ⟨"45", .inForce⟩, ⟨"46", .inForce⟩, ⟨"47", .inForce⟩, ⟨"48", .inForce⟩, ⟨"186", .inForce⟩, ⟨"187", .inForce⟩, ⟨"49", .inForce⟩, ⟨"50", .inForce⟩, ⟨"51", .inForce⟩, ⟨"51/a", .inForce⟩, ⟨"51/b", .inForce⟩, ⟨"51/c", .inForce⟩, ⟨"51/prov", .inForce⟩, ⟨"52", .inForce⟩, ⟨"53", .inForce⟩, ⟨"54", .inForce⟩, ⟨"55", .inForce⟩, ⟨"56", .inForce⟩, ⟨"57", .inForce⟩, ⟨"58", .inForce⟩, ⟨"59", .inForce⟩, ⟨"59/1", .inForce⟩, ⟨"59/2", .inForce⟩, ⟨"60", .inForce⟩, ⟨"61", .inForce⟩, ⟨"62", .inForce⟩, ⟨"63", .inForce⟩, ⟨"64", .inForce⟩, ⟨"65", .inForce⟩, ⟨"66", .inForce⟩, ⟨"67", .inForce⟩, ⟨"68", .inForce⟩, ⟨"69", .inForce⟩, ⟨"70", .inForce⟩, ⟨"71", .inForce⟩, ⟨"72", .inForce⟩, ⟨"73", .inForce⟩, ⟨"73/1", .inForce⟩, ⟨"73/2", .inForce⟩, ⟨"74", .inForce⟩, ⟨"75", .inForce⟩, ⟨"75/1", .inForce⟩, ⟨"75/2", .inForce⟩, ⟨"75/3", .inForce⟩, ⟨"76", .inForce⟩, ⟨"77", .inForce⟩, ⟨"220", .inForce⟩, ⟨"78", .inForce⟩, ⟨"79", .inForce⟩, ⟨"80", .inForce⟩, ⟨"81", .inForce⟩, ⟨"82", .inForce⟩, ⟨"83", .inForce⟩, ⟨"84", .inForce⟩, ⟨"249", .inForce⟩, ⟨"85", .inForce⟩, ⟨"85/1", .inForce⟩, ⟨"85/2", .inForce⟩, ⟨"86", .inForce⟩, ⟨"87", .inForce⟩, ⟨"88", .inForce⟩, ⟨"88/a", .inForce⟩, ⟨"89", .inForce⟩, ⟨"89/1", .inForce⟩, ⟨"89/2", .inForce⟩, ⟨"89/3", .inForce⟩, ⟨"90", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partI/5", .inForce, []⟩,
   ⟨"sch1", "partI/6", .inForce, []⟩,
   ⟨"sch1", "partI/7", .inForce, []⟩,
   ⟨"sch1", "partI/8", .inForce, []⟩,
   ⟨"sch1", "partI/9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/10", .inForce, []⟩,
   ⟨"sch1", "partI/11", .inForce, []⟩,
   ⟨"sch1", "partI/12", .inForce, []⟩,
   ⟨"sch1", "partI/13", .inForce, []⟩,
   ⟨"sch1", "partI/14", .inForce, []⟩,
   ⟨"sch1", "partI/15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "partI/16", .inForce, []⟩,
   ⟨"sch1", "partI/17", .inForce, []⟩,
   ⟨"sch1", "partI/18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partI/19", .inForce, []⟩,
   ⟨"sch1", "partI/20", .inForce, []⟩,
   ⟨"sch1", "partI/21", .inForce, []⟩,
   ⟨"sch1", "partI/22", .inForce, []⟩,
   ⟨"sch1", "partI/23", .inForce, []⟩,
   ⟨"sch1", "partI/24", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/25", .inForce, []⟩,
   ⟨"sch1", "partI/26", .inForce, []⟩,
   ⟨"sch1", "partI/27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partI/28", .inForce, []⟩,
   ⟨"sch1", "partI/29", .inForce, []⟩,
   ⟨"sch1", "partI/30", .inForce, []⟩,
   ⟨"sch1", "partI/31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/32", .inForce, []⟩,
   ⟨"sch1", "partI/33", .inForce, []⟩,
   ⟨"sch1", "partI/34", .inForce, []⟩,
   ⟨"sch1", "partI/35", .inForce, []⟩,
   ⟨"sch1", "partI/36", .inForce, []⟩,
   ⟨"sch1", "partI/37", .inForce, []⟩]
def instr_114_sections_15 : List Section :=
  [⟨"sch1", "partI/38", .inForce, []⟩,
   ⟨"sch1", "partI/39", .inForce, []⟩,
   ⟨"sch1", "partI/40", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/42", .inForce, []⟩,
   ⟨"sch1", "partI/43", .inForce, []⟩,
   ⟨"sch1", "partI/44", .inForce, []⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/3", .inForce, []⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partI/45", .inForce, []⟩,
   ⟨"sch1", "partI/46", .inForce, []⟩,
   ⟨"sch1", "partI/47", .inForce, []⟩,
   ⟨"sch1", "partI/48", .inForce, []⟩,
   ⟨"sch1", "partI/186", .inForce, []⟩,
   ⟨"sch1", "partI/187", .inForce, []⟩,
   ⟨"sch1", "partI/49", .inForce, []⟩,
   ⟨"sch1", "partI/50", .inForce, []⟩,
   ⟨"sch1", "partI/51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/52", .inForce, []⟩,
   ⟨"sch1", "partI/53", .inForce, []⟩,
   ⟨"sch1", "partI/54", .inForce, []⟩,
   ⟨"sch1", "partI/55", .inForce, []⟩,
   ⟨"sch1", "partI/56", .inForce, []⟩,
   ⟨"sch1", "partI/57", .inForce, []⟩,
   ⟨"sch1", "partI/58", .inForce, []⟩,
   ⟨"sch1", "partI/59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/60", .inForce, []⟩,
   ⟨"sch1", "partI/61", .inForce, []⟩,
   ⟨"sch1", "partI/62", .inForce, []⟩,
   ⟨"sch1", "partI/63", .inForce, []⟩,
   ⟨"sch1", "partI/64", .inForce, []⟩,
   ⟨"sch1", "partI/65", .inForce, []⟩,
   ⟨"sch1", "partI/66", .inForce, []⟩,
   ⟨"sch1", "partI/67", .inForce, []⟩,
   ⟨"sch1", "partI/68", .inForce, []⟩,
   ⟨"sch1", "partI/69", .inForce, []⟩,
   ⟨"sch1", "partI/70", .inForce, []⟩,
   ⟨"sch1", "partI/71", .inForce, []⟩,
   ⟨"sch1", "partI/72", .inForce, []⟩,
   ⟨"sch1", "partI/73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/74", .inForce, []⟩,
   ⟨"sch1", "partI/75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partI/76", .inForce, []⟩,
   ⟨"sch1", "partI/77", .inForce, []⟩,
   ⟨"sch1", "partI/220", .inForce, []⟩,
   ⟨"sch1", "partI/78", .inForce, []⟩,
   ⟨"sch1", "partI/79", .inForce, []⟩,
   ⟨"sch1", "partI/80", .inForce, []⟩,
   ⟨"sch1", "partI/81", .inForce, []⟩,
   ⟨"sch1", "partI/82", .inForce, []⟩,
   ⟨"sch1", "partI/83", .inForce, []⟩,
   ⟨"sch1", "partI/84", .inForce, []⟩,
   ⟨"sch1", "partI/249", .inForce, []⟩,
   ⟨"sch1", "partI/85", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/86", .inForce, []⟩,
   ⟨"sch1", "partI/87", .inForce, []⟩,
   ⟨"sch1", "partI/88", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch1", "partI/89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partI/90", .inForce, []⟩]
def instr_114_sections_16 : List Section :=
  [⟨"sch1", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"17/a", .inForce⟩, ⟨"17/b", .inForce⟩, ⟨"17/c", .inForce⟩, ⟨"17/prov", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/iv/a", .inForce⟩, ⟨"3/iv/b", .inForce⟩, ⟨"3/iv/c", .inForce⟩, ⟨"1/1", .inForce⟩, ⟨"1/1/a", .inForce⟩, ⟨"1/1/b", .inForce⟩, ⟨"1/1/c", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"8/1", .inForce⟩, ⟨"8/2", .inForce⟩, ⟨"9/1", .inForce⟩, ⟨"9/2", .inForce⟩, ⟨"9/3", .inForce⟩, ⟨"10/1", .inForce⟩, ⟨"10/2", .inForce⟩, ⟨"10/3", .inForce⟩, ⟨"11/1", .inForce⟩, ⟨"11/2", .inForce⟩, ⟨"11/3", .inForce⟩, ⟨"11/4", .inForce⟩, ⟨"17/1", .inForce⟩, ⟨"17/2", .inForce⟩, ⟨"18/1", .inForce⟩, ⟨"18/2", .inForce⟩, ⟨"19/prov", .inForce⟩, ⟨"22/i", .inForce⟩, ⟨"22/i/a", .inForce⟩, ⟨"22/i/b", .inForce⟩, ⟨"22/i/c", .inForce⟩, ⟨"22/i/d", .inForce⟩, ⟨"22/ii", .inForce⟩, ⟨"23/1", .inForce⟩, ⟨"23/2", .inForce⟩, ⟨"24/1", .inForce⟩, ⟨"24/2", .inForce⟩, ⟨"26", .inForce⟩, ⟨"26/1", .inForce⟩, ⟨"26/2", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"29/a", .inForce⟩, ⟨"29/b", .inForce⟩, ⟨"29/c", .inForce⟩, ⟨"29/prov", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"10/d", .inForce⟩, ⟨"10/e", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩, ⟨"18/a", .inForce⟩, ⟨"18/b", .inForce⟩, ⟨"32", .inForce⟩, ⟨"32/i", .inForce⟩, ⟨"32/i/a", .inForce⟩, ⟨"32/i/b", .inForce⟩, ⟨"32/i/c", .inForce⟩, ⟨"32/i/d", .inForce⟩, ⟨"32/ii", .inForce⟩, ⟨"33", .inForce⟩, ⟨"33/a", .inForce⟩, ⟨"33/b", .inForce⟩, ⟨"33/c", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩, ⟨"36/a", .inForce⟩, ⟨"36/b", .inForce⟩, ⟨"36/c", .inForce⟩, ⟨"36/d", .inForce⟩, ⟨"36/e", .inForce⟩, ⟨"36/f", .inForce⟩, ⟨"36/g", .inForce⟩, ⟨"36/h", .inForce⟩, ⟨"36/i", .inForce⟩, ⟨"37", .inForce⟩, ⟨"38", .inForce⟩, ⟨"39", .inForce⟩, ⟨"40", .inForce⟩, ⟨"40/a", .inForce⟩, ⟨"40/b", .inForce⟩, ⟨"40/c", .inForce⟩, ⟨"40/prov", .inForce⟩, ⟨"41", .inForce⟩, ⟨"42", .inForce⟩, ⟨"43", .inForce⟩, ⟨"44", .inForce⟩, ⟨"45", .inForce⟩, ⟨"45/a", .inForce⟩, ⟨"45/b", .inForce⟩, ⟨"45/c", .inForce⟩, ⟨"45/prov", .inForce⟩, ⟨"46", .inForce⟩, ⟨"47", .inForce⟩, ⟨"48", .inForce⟩, ⟨"49", .inForce⟩, ⟨"50", .inForce⟩, ⟨"51", .inForce⟩, ⟨"52", .inForce⟩, ⟨"53", .inForce⟩, ⟨"54", .inForce⟩, ⟨"55", .inForce⟩, ⟨"56", .inForce⟩, ⟨"57", .inForce⟩, ⟨"58", .inForce⟩, ⟨"59", .inForce⟩, ⟨"60", .inForce⟩, ⟨"61", .inForce⟩, ⟨"62", .inForce⟩, ⟨"63", .inForce⟩, ⟨"64", .inForce⟩, ⟨"65", .inForce⟩, ⟨"65/i", .inForce⟩, ⟨"65/ii", .inForce⟩, ⟨"65/iii", .inForce⟩, ⟨"65/iv", .inForce⟩, ⟨"65/v", .inForce⟩, ⟨"65/vi", .inForce⟩, ⟨"65/vii", .inForce⟩, ⟨"65/viii", .inForce⟩, ⟨"65/prov", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch1", "partII/4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partII/6", .inForce, []⟩,
   ⟨"sch1", "partII/7", .inForce, []⟩,
   ⟨"sch1", "partII/8", .inForce, []⟩,
   ⟨"sch1", "partII/9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partII/10", .inForce, []⟩,
   ⟨"sch1", "partII/11", .inForce, []⟩,
   ⟨"sch1", "partII/12", .inForce, []⟩,
   ⟨"sch1", "partII/13", .inForce, []⟩,
   ⟨"sch1", "partII/14", .inForce, []⟩,
   ⟨"sch1", "partII/15", .inForce, []⟩,
   ⟨"sch1", "partII/16", .inForce, []⟩,
   ⟨"sch1", "partII/17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partII/18", .inForce, []⟩,
   ⟨"sch1", "partII/19", .inForce, []⟩,
   ⟨"sch1", "partII/20", .inForce, []⟩,
   ⟨"sch1", "partII/21", .inForce, []⟩,
   ⟨"sch1", "partII/22", .inForce, []⟩,
   ⟨"sch1", "partII/23", .inForce, []⟩,
   ⟨"sch1", "partII/24", .inForce, []⟩,
   ⟨"sch1", "partII/25", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"iv/a", .inForce⟩, ⟨"iv/b", .inForce⟩, ⟨"iv/c", .inForce⟩]⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩,
   ⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"iv/a", .inForce⟩, ⟨"iv/b", .inForce⟩, ⟨"iv/c", .inForce⟩]⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩]
def instr_114_sections_17 : List Section :=
  [⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩,
   ⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partII/6", .inForce, []⟩,
   ⟨"sch1", "partII/7", .inForce, []⟩,
   ⟨"sch1", "partII/8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partII/10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partII/11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partII/12", .inForce, []⟩,
   ⟨"sch1", "partII/13", .inForce, []⟩,
   ⟨"sch1", "partII/14", .inForce, []⟩,
   ⟨"sch1", "partII/15", .inForce, []⟩,
   ⟨"sch1", "partII/16", .inForce, []⟩,
   ⟨"sch1", "partII/17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partII/20", .inForce, []⟩,
   ⟨"sch1", "partII/21", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩,
   ⟨"sch1", "partII/22", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"i/d", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "partII/22", .inForce, []⟩,
   ⟨"sch1", "partII/23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/25", .inForce, []⟩,
   ⟨"sch1", "partII/26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/27", .inForce, []⟩,
   ⟨"sch1", "partII/28", .inForce, []⟩,
   ⟨"sch1", "partII/28", .inForce, []⟩,
   ⟨"sch1", "partII/29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partII/30", .inForce, []⟩,
   ⟨"sch1", "partII/31", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩,
   ⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partII/6", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"iv/a", .inForce⟩, ⟨"iv/b", .inForce⟩, ⟨"iv/c", .inForce⟩]⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩,
   ⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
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
   ⟨"sch1", "partII/17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩]⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩,
   ⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partII/6", .inForce, []⟩,
   ⟨"sch1", "partII/7", .inForce, []⟩,
   ⟨"sch1", "partII/8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partII/9", .inForce, []⟩,
   ⟨"sch1", "partII/10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "partII/11", .inForce, []⟩,
   ⟨"sch1", "partII/12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partII/13", .inForce, []⟩,
   ⟨"sch1", "partII/14", .inForce, []⟩,
   ⟨"sch1", "partII/15", .inForce, []⟩,
   ⟨"sch1", "partII/16", .inForce, []⟩,
   ⟨"sch1", "partII/17", .inForce, []⟩,
   ⟨"sch1", "partII/18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partII/19", .inForce, []⟩,
   ⟨"sch1", "partII/20", .inForce, []⟩,
   ⟨"sch1", "partII/21", .inForce, []⟩,
   ⟨"sch1", "partII/22", .inForce, []⟩,
   ⟨"sch1", "partII/23", .inForce, []⟩,
   ⟨"sch1", "partII/24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/25", .inForce, []⟩,
   ⟨"sch1", "partII/26", .inForce, []⟩,
   ⟨"sch1", "partII/27", .inForce, []⟩,
   ⟨"sch1", "partII/28", .inForce, []⟩,
   ⟨"sch1", "partII/29", .inForce, []⟩,
   ⟨"sch1", "partII/30", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩,
   ⟨"sch1", "partII/31", .inForce, []⟩,
   ⟨"sch1", "partII/32", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"i/d", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "partII/33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partII/34", .inForce, []⟩,
   ⟨"sch1", "partII/35", .inForce, []⟩,
   ⟨"sch1", "partII/36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"sch1", "partII/37", .inForce, []⟩,
   ⟨"sch1", "partII/38", .inForce, []⟩,
   ⟨"sch1", "partII/39", .inForce, []⟩,
   ⟨"sch1", "partII/40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partII/41", .inForce, []⟩]
def instr_114_sections_18 : List Section :=
  [⟨"sch1", "partII/42", .inForce, []⟩,
   ⟨"sch1", "partII/43", .inForce, []⟩,
   ⟨"sch1", "partII/44", .inForce, []⟩,
   ⟨"sch1", "partII/45", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partII/46", .inForce, []⟩,
   ⟨"sch1", "partII/47", .inForce, []⟩,
   ⟨"sch1", "partII/48", .inForce, []⟩,
   ⟨"sch1", "partII/49", .inForce, []⟩,
   ⟨"sch1", "partII/50", .inForce, []⟩,
   ⟨"sch1", "partII/51", .inForce, []⟩,
   ⟨"sch1", "partII/52", .inForce, []⟩,
   ⟨"sch1", "partII/53", .inForce, []⟩,
   ⟨"sch1", "partII/54", .inForce, []⟩,
   ⟨"sch1", "partII/55", .inForce, []⟩,
   ⟨"sch1", "partII/56", .inForce, []⟩,
   ⟨"sch1", "partII/57", .inForce, []⟩,
   ⟨"sch1", "partII/58", .inForce, []⟩,
   ⟨"sch1", "partII/59", .inForce, []⟩,
   ⟨"sch1", "partII/60", .inForce, []⟩,
   ⟨"sch1", "partII/61", .inForce, []⟩,
   ⟨"sch1", "partII/62", .inForce, []⟩,
   ⟨"sch1", "partII/63", .inForce, []⟩,
   ⟨"sch1", "partII/64", .inForce, []⟩,
   ⟨"sch1", "partII/65", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "7", .inForce, []⟩,
   ⟨"sch2", "8", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "9", .inForce, []⟩,
   ⟨"sch2", "10", .inForce, []⟩,
   ⟨"sch2", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "7", .inForce, [⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"sch2", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩, ⟨"7/g", .inForce⟩]⟩,
   ⟨"sch2", "13", .inForce, []⟩,
   ⟨"sch2", "14", .inForce, []⟩,
   ⟨"sch2", "15", .inForce, []⟩,
   ⟨"sch2", "16", .inForce, []⟩,
   ⟨"sch2", "17", .inForce, []⟩,
   ⟨"sch2", "18", .inForce, []⟩,
   ⟨"sch2", "19", .inForce, []⟩,
   ⟨"sch2", "20", .inForce, []⟩,
   ⟨"sch2", "21", .inForce, []⟩,
   ⟨"sch2", "22", .inForce, []⟩,
   ⟨"sch2", "23", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch2", "24", .inForce, []⟩,
   ⟨"sch2", "25", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩]⟩,
   ⟨"sch2", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"ii/d", .inForce⟩, ⟨"ii/e", .inForce⟩, ⟨"ii/f", .inForce⟩, ⟨"ii/g", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩, ⟨"iva", .inForce⟩]⟩,
   ⟨"sch3", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch4", "partI", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/iii", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/ii", .inForce⟩, ⟨"8/iii", .inForce⟩, ⟨"8/iv", .inForce⟩, ⟨"8/v", .inForce⟩, ⟨"8/vi", .inForce⟩, ⟨"8/vii", .inForce⟩, ⟨"8/viii", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"9/iii", .inForce⟩, ⟨"9/iv", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/i", .inForce⟩, ⟨"10/ii", .inForce⟩, ⟨"10/iii", .inForce⟩, ⟨"10/iv", .inForce⟩, ⟨"10/v", .inForce⟩, ⟨"10/vi", .inForce⟩, ⟨"10/vii", .inForce⟩, ⟨"10/viii", .inForce⟩, ⟨"10/ix", .inForce⟩]⟩,
   ⟨"sch4", "partI/i", .inForce, []⟩,
   ⟨"sch4", "partI/ii", .inForce, []⟩,
   ⟨"sch4", "partI/iii", .inForce, []⟩,
   ⟨"sch4", "partI/iv", .inForce, []⟩,
   ⟨"sch4", "partI/v", .inForce, []⟩,
   ⟨"sch4", "partI/1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch4", "partI/2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch4", "partI/3", .inForce, []⟩,
   ⟨"sch4", "partI/4", .inForce, []⟩,
   ⟨"sch4", "partI/5", .inForce, []⟩,
   ⟨"sch4", "partI/6", .inForce, []⟩,
   ⟨"sch4", "partI/7", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch4", "partI/8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"sch4", "partI/9", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩]
def instr_114_sections_19 : List Section :=
  [⟨"sch4", "partI/10", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"sch4", "partII", .inForce, [⟨"11", .inForce⟩, ⟨"11/i", .inForce⟩, ⟨"11/ii", .inForce⟩, ⟨"11/iii", .inForce⟩, ⟨"11/iv", .inForce⟩, ⟨"11/v", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/i", .inForce⟩, ⟨"15/ii", .inForce⟩, ⟨"15/iii", .inForce⟩, ⟨"15/iv", .inForce⟩, ⟨"15/v", .inForce⟩, ⟨"15/vi", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"17/i", .inForce⟩, ⟨"17/ii", .inForce⟩, ⟨"17/iii", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"19/i", .inForce⟩, ⟨"19/ii", .inForce⟩, ⟨"19/iii", .inForce⟩, ⟨"19/iv", .inForce⟩, ⟨"19/v", .inForce⟩, ⟨"19/vi", .inForce⟩, ⟨"20", .inForce⟩, ⟨"20/i", .inForce⟩, ⟨"20/ii", .inForce⟩, ⟨"20/iii", .inForce⟩, ⟨"20/iv", .inForce⟩, ⟨"20/v", .inForce⟩, ⟨"20/vi", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"24/i", .inForce⟩, ⟨"24/ii", .inForce⟩, ⟨"24/iii", .inForce⟩, ⟨"24/iv", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"27/i", .inForce⟩, ⟨"27/ii", .inForce⟩, ⟨"27/iii", .inForce⟩, ⟨"27/iv", .inForce⟩, ⟨"27/v", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"29/i", .inForce⟩, ⟨"29/ii", .inForce⟩, ⟨"29/iii", .inForce⟩, ⟨"30", .inForce⟩]⟩,
   ⟨"sch4", "partII/11", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch4", "partII/12", .inForce, []⟩,
   ⟨"sch4", "partII/13", .inForce, []⟩,
   ⟨"sch4", "partII/14", .inForce, []⟩,
   ⟨"sch4", "partII/15", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch4", "partII/16", .inForce, []⟩,
   ⟨"sch4", "partII/17", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch4", "partII/18", .inForce, []⟩,
   ⟨"sch4", "partII/19", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch4", "partII/20", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch4", "partII/21", .inForce, []⟩,
   ⟨"sch4", "partII/22", .inForce, []⟩,
   ⟨"sch4", "partII/23", .inForce, []⟩,
   ⟨"sch4", "partII/24", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"sch4", "partII/25", .inForce, []⟩,
   ⟨"sch4", "partII/26", .inForce, []⟩,
   ⟨"sch4", "partII/27", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch4", "partII/28", .inForce, []⟩,
   ⟨"sch4", "partII/29", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch4", "partII/30", .inForce, []⟩,
   ⟨"sch4", "partIII", .inForce, [⟨"31", .inForce⟩, ⟨"31/i", .inForce⟩, ⟨"31/ii", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"35/i", .inForce⟩, ⟨"35/ii", .inForce⟩, ⟨"35/iii", .inForce⟩, ⟨"35/iv", .inForce⟩, ⟨"35/v", .inForce⟩, ⟨"35/vi", .inForce⟩, ⟨"36", .inForce⟩, ⟨"36/i", .inForce⟩, ⟨"36/ii", .inForce⟩]⟩,
   ⟨"sch4", "partIII/31", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch4", "partIII/32", .inForce, []⟩,
   ⟨"sch4", "partIII/33", .inForce, []⟩,
   ⟨"sch4", "partIII/34", .inForce, []⟩,
   ⟨"sch4", "partIII/35", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch4", "partIII/36", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch5", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch5", "partI/1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"sch5", "partI/2", .inForce, []⟩,
   ⟨"sch5", "partI/3", .inForce, []⟩,
   ⟨"sch5", "partI/4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch5", "partI/5", .inForce, []⟩,
   ⟨"sch5", "partII", .inForce, [⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"6/iv", .inForce⟩, ⟨"6/v", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/i", .inForce⟩, ⟨"10/ii", .inForce⟩, ⟨"10/iii", .inForce⟩, ⟨"10/iv", .inForce⟩, ⟨"10/v", .inForce⟩, ⟨"10/vi", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/i", .inForce⟩, ⟨"12/ii", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/i", .inForce⟩, ⟨"14/ii", .inForce⟩, ⟨"14/iii", .inForce⟩, ⟨"14/iv", .inForce⟩, ⟨"14/v", .inForce⟩, ⟨"14/vi", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/i", .inForce⟩, ⟨"15/ii", .inForce⟩, ⟨"15/iii", .inForce⟩, ⟨"15/iv", .inForce⟩, ⟨"15/v", .inForce⟩, ⟨"15/vi", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"18/i", .inForce⟩, ⟨"18/ii", .inForce⟩, ⟨"18/iii", .inForce⟩, ⟨"18/iv", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"21/i", .inForce⟩, ⟨"21/ii", .inForce⟩, ⟨"21/iii", .inForce⟩, ⟨"21/iv", .inForce⟩, ⟨"21/v", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"23/i", .inForce⟩, ⟨"23/ii", .inForce⟩, ⟨"23/iii", .inForce⟩, ⟨"24", .inForce⟩]⟩,
   ⟨"sch5", "partII/6", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch5", "partII/7", .inForce, []⟩]
def instr_114_sections_20 : List Section :=
  [⟨"sch5", "partII/8", .inForce, []⟩,
   ⟨"sch5", "partII/9", .inForce, []⟩,
   ⟨"sch5", "partII/10", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch5", "partII/11", .inForce, []⟩,
   ⟨"sch5", "partII/12", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch5", "partII/13", .inForce, []⟩,
   ⟨"sch5", "partII/14", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch5", "partII/15", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch5", "partII/16", .inForce, []⟩,
   ⟨"sch5", "partII/17", .inForce, []⟩,
   ⟨"sch5", "partII/18", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"sch5", "partII/19", .inForce, []⟩,
   ⟨"sch5", "partII/20", .inForce, []⟩,
   ⟨"sch5", "partII/21", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch5", "partII/22", .inForce, []⟩,
   ⟨"sch5", "partII/23", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch5", "partII/24", .inForce, []⟩,
   ⟨"sch5", "partIII", .inForce, [⟨"25", .inForce⟩, ⟨"25/i", .inForce⟩, ⟨"25/ii", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"29/i", .inForce⟩, ⟨"29/ii", .inForce⟩, ⟨"29/iii", .inForce⟩, ⟨"29/iv", .inForce⟩, ⟨"29/v", .inForce⟩, ⟨"29/vi", .inForce⟩, ⟨"29/vii", .inForce⟩, ⟨"30", .inForce⟩, ⟨"30/i", .inForce⟩, ⟨"30/ii", .inForce⟩]⟩,
   ⟨"sch5", "partIII/25", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch5", "partIII/26", .inForce, []⟩,
   ⟨"sch5", "partIII/27", .inForce, []⟩,
   ⟨"sch5", "partIII/28", .inForce, []⟩,
   ⟨"sch5", "partIII/29", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"sch5", "partIII/30", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch8", "1", .inForce, []⟩,
   ⟨"sch8", "2", .inForce, []⟩,
   ⟨"sch8", "3", .inForce, []⟩,
   ⟨"sch8", "4", .inForce, []⟩,
   ⟨"sch8", "5", .inForce, []⟩,
   ⟨"sch8", "6", .inForce, []⟩,
   ⟨"sch8", "7", .inForce, []⟩,
   ⟨"sch8", "8", .inForce, []⟩,
   ⟨"sch8", "9", .inForce, []⟩,
   ⟨"sch8", "10", .inForce, []⟩]
def instr_114_sections : List Section :=
  instr_114_sections_0 ++ (instr_114_sections_1 ++ (instr_114_sections_2 ++ (instr_114_sections_3 ++ (instr_114_sections_4 ++ (instr_114_sections_5 ++ (instr_114_sections_6 ++ (instr_114_sections_7 ++ (instr_114_sections_8 ++ (instr_114_sections_9 ++ (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20))))))))))))))))))))
def instr_114_defs : List String :=
  ["alteration", "articles", "associated undertakings", "nominal capital", "banking company", "beneficial ownership of shareholders or officer of a company", "son", "daughter", "minor", "corporation", "book or paper", "books of account", "chief financial officer", "company", "company law", "company limited by guarantee", "company limited by shares", "company secretary", "Court", "debenture", "director", "document", "e-service", "electronic document", "employees' stock option", "expert", "financial institution", "foreign company", "Government", "holding company", "listed company", "listed securities", "memorandum", "mortgage or charge", "net worth", "notification", "officer", "ordinary resolution", "postal ballot", "prescribed", "private company", "promoter", "public company", "public interest company", "public sector company", "redeemable capital", "register of companies", "registrar", "regulations", "rules", "securities", "securities exchange", "share", "Shariah compliant company", "single member company", "special resolution", "specified", "startup company", "Table", "turnover", "unlimited company", "valuer", "voting right", "certified", "place of business", "secretary"]
def instr_114_internalRefs_0 : List InternalRef :=
  [⟨"body:1", "456", "", 458, 16, "body"⟩, ⟨"body:2", "216", "", 218, 4, "body"⟩, ⟨"body:2", "42", "", 41, 25, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "423", "", 425, 8, "body"⟩, ⟨"body:5", "423", "", 425, 8, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "3", 5, 10, "body"⟩, ⟨"body:6", "6", "4", 5, 12, "body"⟩, ⟨"body:6", "6", "7", 5, 15, "body"⟩, ⟨"body:6", "6", "11", 5, 24, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:10", "10", "4", 9, 15, "body"⟩, ⟨"body:10", "10", "4", 9, 15, "body"⟩, ⟨"body:10", "10", "4", 9, 15, "body"⟩, ⟨"body:10", "10", "6", 9, 17, "body"⟩, ⟨"body:11", "10", "", 9, 19, "body"⟩, ⟨"body:11", "13", "", 12, 3, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 4, "body"⟩, ⟨"body:12", "46", "", 45, 9, "body"⟩, ⟨"body:12", "49", "", 48, 8, "body"⟩, ⟨"body:13", "22", "", 21, 4, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "47", "", 46, 8, "body"⟩, ⟨"body:16", "16", "2", 15, 5, "body"⟩, ⟨"body:16", "16", "5", 15, 8, "body"⟩, ⟨"body:16", "16", "5", 15, 8, "body"⟩, ⟨"body:16", "16", "9", 15, 17, "body"⟩, ⟨"body:19", "19", "2", 18, 7, "body"⟩, ⟨"body:20", "19", "", 18, 12, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "2", 20, 1, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:34", "32", "", 31, 13, "body"⟩, ⟨"body:34", "33", "", 32, 0, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:42", "42", "1/b", 41, 2, "body"⟩, ⟨"body:43", "42", "", 41, 25, "body"⟩, ⟨"body:43", "42", "", 41, 25, "body"⟩, ⟨"body:43", "291", "", 293, 24, "body"⟩, ⟨"body:43", "42", "", 41, 25, "body"⟩, ⟨"body:43", "43", "3", 42, 6, "body"⟩, ⟨"body:43", "43", "1", 42, 0, "body"⟩, ⟨"body:43", "43", "2", 42, 5, "body"⟩, ⟨"body:44", "42", "", 41, 25, "body"⟩, ⟨"body:44", "42", "", 41, 25, "body"⟩, ⟨"body:44", "43", "", 42, 11, "body"⟩, ⟨"body:45", "45", "2", 44, 1, "body"⟩, ⟨"body:46", "2", "1", 1, 0, "body"⟩, ⟨"body:46", "46", "1", 45, 0, "body"⟩, ⟨"body:46", "46", "2", 45, 2, "body"⟩, ⟨"body:46", "46", "2", 45, 2, "body"⟩, ⟨"body:47", "47", "1", 46, 0, "body"⟩, ⟨"body:47", "47", "2", 46, 1, "body"⟩, ⟨"body:47", "47", "2", 46, 1, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:48", "48", "2", 47, 1, "body"⟩, ⟨"body:49", "49", "1", 48, 0, "body"⟩, ⟨"body:49", "49", "2", 48, 1, "body"⟩, ⟨"body:49", "49", "2", 48, 1, "body"⟩, ⟨"body:50", "46", "", 45, 9, "body"⟩, ⟨"body:50", "49", "", 48, 8, "body"⟩, ⟨"body:50", "46", "", 45, 9, "body"⟩, ⟨"body:50", "49", "", 48, 8, "body"⟩, ⟨"body:52", "2", "1", 1, 0, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:59", "38", "", 37, 3, "body"⟩, ⟨"body:59", "59", "1", 58, 0, "body"⟩, ⟨"body:59", "59", "2", 58, 1, "body"⟩, ⟨"body:64", "64", "1", 64, 0, "body"⟩, ⟨"body:65", "65", "1/a", 65, 1, "body"⟩, ⟨"body:65", "65", "1/b", 65, 2, "body"⟩, ⟨"body:65", "65", "1", 65, 0, "body"⟩, ⟨"body:65", "65", "2", 65, 5, "body"⟩, ⟨"body:65", "65", "4", 65, 8, "body"⟩, ⟨"body:65", "65", "4", 65, 8, "body"⟩, ⟨"body:65", "65", "7", 65, 17, "body"⟩, ⟨"body:65", "65", "6", 65, 14, "body"⟩, ⟨"body:66", "66", "1", 66, 0, "body"⟩, ⟨"body:67", "67", "1", 67, 0, "body"⟩, ⟨"body:67", "67", "2", 67, 1, "body"⟩, ⟨"body:68", "68", "1", 68, 0, "body"⟩, ⟨"body:69", "69", "2", 69, 1, "body"⟩, ⟨"body:69", "69", "2", 69, 1, "body"⟩, ⟨"body:69", "69", "3", 69, 2, "body"⟩, ⟨"body:70", "70", "1", 70, 0, "body"⟩, ⟨"body:70", "70", "1", 70, 0, "body"⟩, ⟨"body:74", "124", "", 126, 10, "body"⟩, ⟨"body:74", "74", "1", 74, 0, "body"⟩, ⟨"body:76", "75", "", 75, 1, "body"⟩, ⟨"body:77", "75", "", 75, 1, "body"⟩, ⟨"body:80", "75", "", 75, 1, "body"⟩, ⟨"body:80", "79", "", 79, 4, "body"⟩, ⟨"body:80", "80", "2", 80, 1, "body"⟩, ⟨"body:82", "82", "1/e/i", 82, 8, "body"⟩, ⟨"body:82", "82", "1/e/ii", 82, 9, "body"⟩, ⟨"body:83", "83", "1/a/ii", 83, 3, "body"⟩, ⟨"body:83", "83", "1/a/ii", 83, 3, "body"⟩, ⟨"body:83", "83", "2", 83, 9, "body"⟩, ⟨"body:83", "83", "4", 83, 12, "body"⟩, ⟨"body:83", "83", "6", 83, 14, "body"⟩, ⟨"body:83A", "83", "", 83, 18, "body"⟩, ⟨"body:84", "84", "2", 85, 3, "body"⟩, ⟨"body:85", "85", "1", 86, 0, "body"⟩, ⟨"body:85", "85", "1", 86, 0, "body"⟩, ⟨"body:86", "86", "2", 87, 0, "body"⟩, ⟨"body:88", "89", "", 90, 2, "body"⟩, ⟨"body:93", "93", "1", 94, 0, "body"⟩, ⟨"body:100", "100", "1", 101, 0, "body"⟩, ⟨"body:100", "100", "1", 101, 0, "body"⟩, ⟨"body:100", "100", "3", 101, 16, "body"⟩, ⟨"body:100", "100", "5", 101, 18, "body"⟩, ⟨"body:101", "100", "", 101, 21, "body"⟩, ⟨"body:104", "100", "", 101, 21, "body"⟩, ⟨"body:105", "100", "", 101, 21, "body"⟩, ⟨"body:108", "100", "", 101, 21, "body"⟩, ⟨"body:108", "101", "", 102, 5, "body"⟩, ⟨"body:109", "102", "", 103, 2, "body"⟩, ⟨"body:109", "102", "", 103, 2, "body"⟩, ⟨"body:109", "109", "1", 110, 0, "body"⟩, ⟨"body:109", "109", "1", 110, 0, "body"⟩, ⟨"body:112", "112", "1", 113, 0, "body"⟩, ⟨"body:113", "113", "1", 114, 0, "body"⟩, ⟨"body:113", "113", "2", 114, 1, "body"⟩, ⟨"body:114", "114", "1", 115, 0, "body"⟩, ⟨"body:114", "114", "2", 115, 1, "body"⟩, ⟨"body:114", "114", "3", 115, 2, "body"⟩, ⟨"body:117", "117", "1", 118, 0, "body"⟩, ⟨"body:117", "117", "2/c", 118, 5, "body"⟩, ⟨"body:117", "117", "1", 118, 0, "body"⟩, ⟨"body:117", "117", "1", 118, 0, "body"⟩, ⟨"body:124", "119", "", 120, 4, "body"⟩, ⟨"body:124", "120", "", 121, 4, "body"⟩, ⟨"body:124", "122", "", 123, 4, "body"⟩, ⟨"body:124", "123", "", 124, 4, "body"⟩, ⟨"body:124", "124", "1", 126, 0, "body"⟩, ⟨"body:124", "124", "3", 126, 2, "body"⟩, ⟨"body:125", "125", "1", 127, 0, "body"⟩, ⟨"body:125", "125", "1", 127, 0, "body"⟩, ⟨"body:126", "127", "", 129, 0, "body"⟩, ⟨"body:126", "482", "", 485, 0, "body"⟩, ⟨"body:126", "126", "1", 128, 0, "body"⟩, ⟨"body:126", "126", "3", 128, 4, "body"⟩, ⟨"body:129", "119", "", 120, 4, "body"⟩, ⟨"body:129", "122", "", 123, 4, "body"⟩, ⟨"body:130", "130", "1", 132, 0, "body"⟩, ⟨"body:130", "130", "2", 132, 1, "body"⟩, ⟨"body:130", "130", "1", 132, 0, "body"⟩, ⟨"body:130", "130", "2", 132, 1, "body"⟩, ⟨"body:133", "132", "", 134, 10, "body"⟩, ⟨"body:133", "131", "", 133, 21, "body"⟩, ⟨"body:133", "55", "", 54, 4, "body"⟩, ⟨"body:133", "133", "5", 135, 6, "body"⟩, ⟨"body:133", "133", "5", 135, 6, "body"⟩, ⟨"body:134", "55", "", 54, 4, "body"⟩, ⟨"body:134", "134", "1", 136, 0, "body"⟩, ⟨"body:137", "143", "", 145, 2, "body"⟩, ⟨"body:137", "137", "1", 139, 0, "body"⟩, ⟨"body:137", "137", "5", 139, 11, "body"⟩, ⟨"body:142", "151", "", 153, 7, "body"⟩, ⟨"body:147", "131", "", 133, 21, "body"⟩, ⟨"body:147", "132", "", 134, 10, "body"⟩, ⟨"body:147", "133", "", 135, 14, "body"⟩, ⟨"body:147", "147", "1", 149, 0, "body"⟩, ⟨"body:148", "147", "", 149, 3, "body"⟩, ⟨"body:149", "134", "2", 136, 7, "body"⟩, ⟨"body:149", "149", "1", 151, 0, "body"⟩, ⟨"body:149", "149", "1", 151, 0, "body"⟩, ⟨"body:151", "151", "1", 153, 0, "body"⟩, ⟨"body:152", "152", "1", 154, 0, "body"⟩, ⟨"body:152", "152", "2", 154, 1, "body"⟩, ⟨"body:153", "212", "", 214, 1, "body"⟩, ⟨"body:157", "197", "", 199, 10, "body"⟩, ⟨"body:158", "161", "", 163, 3, "body"⟩, ⟨"body:158", "158", "2", 160, 3, "body"⟩, ⟨"body:158", "158", "3", 160, 5, "body"⟩, ⟨"body:159", "154", "", 156, 7, "body"⟩, ⟨"body:159", "159", "1", 161, 0, "body"⟩, ⟨"body:159", "159", "3", 161, 4, "body"⟩, ⟨"body:159", "159", "1", 161, 0, "body"⟩, ⟨"body:161", "159", "", 161, 12, "body"⟩, ⟨"body:161", "162", "", 164, 3, "body"⟩, ⟨"body:161", "162", "", 164, 3, "body"⟩, ⟨"body:162", "159", "", 161, 12, "body"⟩, ⟨"body:162", "162", "1", 164, 0, "body"⟩, ⟨"body:163", "157", "", 159, 2, "body"⟩, ⟨"body:163", "161", "", 163, 3, "body"⟩, ⟨"body:163", "162", "", 164, 3, "body"⟩, ⟨"body:163", "159", "", 161, 12, "body"⟩, ⟨"body:163", "159", "5", 161, 7, "body"⟩, ⟨"body:163", "157", "", 159, 2, "body"⟩, ⟨"body:163", "161", "", 163, 3, "body"⟩, ⟨"body:163", "162", "", 164, 3, "body"⟩, ⟨"body:163", "159", "5", 161, 7, "body"⟩]
def instr_114_internalRefs_1 : List InternalRef :=
  [⟨"body:165", "158", "", 160, 10, "body"⟩, ⟨"body:165", "159", "", 161, 12, "body"⟩, ⟨"body:165", "161", "", 163, 3, "body"⟩, ⟨"body:165", "162", "", 164, 3, "body"⟩, ⟨"body:165", "163", "", 165, 3, "body"⟩, ⟨"body:165", "159", "5", 161, 7, "body"⟩, ⟨"body:165", "165", "1", 167, 0, "body"⟩, ⟨"body:166", "42", "", 41, 25, "body"⟩, ⟨"body:166", "164", "", 166, 2, "body"⟩, ⟨"body:166", "165", "", 167, 6, "body"⟩, ⟨"body:166", "159", "", 161, 12, "body"⟩, ⟨"body:166", "166", "2/a", 168, 4, "body"⟩, ⟨"body:166", "166", "2/b", 168, 5, "body"⟩, ⟨"body:166", "166", "2/c", 168, 6, "body"⟩, ⟨"body:166", "166", "1", 168, 0, "body"⟩, ⟨"body:166", "166", "1", 168, 0, "body"⟩, ⟨"body:167", "167", "1", 169, 0, "body"⟩, ⟨"body:169", "154", "", 156, 7, "body"⟩, ⟨"body:169", "168", "", 170, 1, "body"⟩, ⟨"body:171", "153", "", 155, 16, "body"⟩, ⟨"body:171", "182", "", 184, 9, "body"⟩, ⟨"body:173", "172", "", 174, 21, "body"⟩, ⟨"body:173", "173", "1/a", 175, 1, "body"⟩, ⟨"body:174", "174", "1", 176, 0, "body"⟩, ⟨"body:174", "174", "2", 176, 1, "body"⟩, ⟨"body:176", "176", "3", 178, 3, "body"⟩, ⟨"body:178", "178", "1", 180, 0, "body"⟩, ⟨"body:179", "179", "1", 181, 0, "body"⟩, ⟨"body:180", "493", "", 496, 0, "body"⟩, ⟨"body:182", "182", "1", 184, 0, "body"⟩, ⟨"body:182", "182", "1", 184, 0, "body"⟩, ⟨"body:182", "182", "1", 184, 0, "body"⟩, ⟨"body:183", "182", "1", 184, 0, "body"⟩, ⟨"body:183", "183", "3", 185, 20, "body"⟩, ⟨"body:183", "183", "3", 185, 20, "body"⟩, ⟨"body:184", "184", "1", 186, 0, "body"⟩, ⟨"body:186", "187", "", 189, 5, "body"⟩, ⟨"body:186", "197", "", 199, 10, "body"⟩, ⟨"body:187", "159", "", 161, 12, "body"⟩, ⟨"body:187", "186", "", 188, 4, "body"⟩, ⟨"body:187", "186", "", 188, 4, "body"⟩, ⟨"body:187", "187", "1", 189, 0, "body"⟩, ⟨"body:188", "186", "", 188, 4, "body"⟩, ⟨"body:188", "187", "", 189, 5, "body"⟩, ⟨"body:188", "188", "2", 190, 1, "body"⟩, ⟨"body:189", "153", "", 155, 16, "body"⟩, ⟨"body:189", "171", "", 173, 7, "body"⟩, ⟨"body:189", "172", "", 174, 21, "body"⟩, ⟨"body:192", "223", "", 225, 12, "body"⟩, ⟨"body:193", "186", "", 188, 4, "body"⟩, ⟨"body:193", "192", "", 194, 5, "body"⟩, ⟨"body:197", "482", "", 485, 0, "body"⟩, ⟨"body:197", "197", "1", 199, 0, "body"⟩, ⟨"body:197", "197", "1", 199, 0, "body"⟩, ⟨"body:197", "197", "1", 199, 0, "body"⟩, ⟨"body:197", "197", "1", 199, 0, "body"⟩, ⟨"body:197", "197", "3", 199, 2, "body"⟩, ⟨"body:197", "197", "6", 199, 6, "body"⟩, ⟨"body:197", "197", "8", 199, 8, "body"⟩, ⟨"body:198", "197", "", 199, 10, "body"⟩, ⟨"body:199", "199", "1", 201, 0, "body"⟩, ⟨"body:200", "200", "1", 202, 0, "body"⟩, ⟨"body:200", "200", "2", 202, 2, "body"⟩, ⟨"body:200", "200", "3", 202, 3, "body"⟩, ⟨"body:200", "200", "4", 202, 4, "body"⟩, ⟨"body:200", "200", "5", 202, 5, "body"⟩, ⟨"body:200", "200", "6", 202, 6, "body"⟩, ⟨"body:200", "200", "1", 202, 0, "body"⟩, ⟨"body:200", "200", "4", 202, 4, "body"⟩, ⟨"body:200", "200", "5", 202, 5, "body"⟩, ⟨"body:200", "200", "6", 202, 6, "body"⟩, ⟨"body:201", "201", "1", 203, 0, "body"⟩, ⟨"body:205", "205", "1", 207, 0, "body"⟩, ⟨"body:205", "205", "1", 207, 0, "body"⟩, ⟨"body:205", "205", "2", 207, 6, "body"⟩, ⟨"body:205", "205", "1", 207, 0, "body"⟩, ⟨"body:205", "205", "2", 207, 6, "body"⟩, ⟨"body:206", "205", "", 207, 13, "body"⟩, ⟨"body:207", "207", "1", 209, 0, "body"⟩, ⟨"body:207", "207", "3/b", 209, 5, "body"⟩, ⟨"body:208", "208", "1/c/vi", 210, 19, "body"⟩, ⟨"body:208", "208", "1/c/vii", 210, 20, "body"⟩, ⟨"body:208", "208", "1", 210, 0, "body"⟩, ⟨"body:208", "208", "1", 210, 0, "body"⟩, ⟨"body:208", "208", "4", 210, 25, "body"⟩, ⟨"body:209", "209", "1", 211, 0, "body"⟩, ⟨"body:209", "209", "1", 211, 0, "body"⟩, ⟨"body:209", "209", "1", 211, 0, "body"⟩, ⟨"body:210", "210", "1", 212, 0, "body"⟩, ⟨"body:211", "211", "1", 213, 0, "body"⟩, ⟨"body:212", "205", "", 207, 13, "body"⟩, ⟨"body:212", "206", "1", 208, 0, "body"⟩, ⟨"body:212", "207", "", 209, 8, "body"⟩, ⟨"body:212", "208", "", 210, 30, "body"⟩, ⟨"body:213", "213", "2", 215, 1, "body"⟩, ⟨"body:217", "84", "", 85, 7, "body"⟩, ⟨"body:218", "218", "2", 220, 1, "body"⟩, ⟨"body:219", "217", "", 219, 3, "body"⟩, ⟨"body:219", "218", "", 220, 11, "body"⟩, ⟨"body:220", "220", "1", 222, 0, "body"⟩, ⟨"body:220", "220", "1", 222, 0, "body"⟩, ⟨"body:220", "220", "3", 222, 3, "body"⟩, ⟨"body:220", "220", "5", 222, 5, "body"⟩, ⟨"body:221", "221", "1", 223, 0, "body"⟩, ⟨"body:222", "221", "", 223, 9, "body"⟩, ⟨"body:223", "220", "6", 222, 6, "body"⟩, ⟨"body:223", "223", "2", 225, 1, "body"⟩, ⟨"body:223", "223", "6", 225, 7, "body"⟩, ⟨"body:223", "223", "5", 225, 5, "body"⟩, ⟨"body:225", "220", "6", 222, 6, "body"⟩, ⟨"body:226", "228", "", 230, 9, "body"⟩, ⟨"body:226", "227", "", 229, 27, "body"⟩, ⟨"body:226", "227", "2", 229, 1, "body"⟩, ⟨"body:227", "240", "", 242, 3, "body"⟩, ⟨"body:227", "227", "1", 229, 0, "body"⟩, ⟨"body:228", "246", "", 248, 17, "body"⟩, ⟨"body:228", "248", "", 250, 9, "body"⟩, ⟨"body:228", "249", "", 251, 22, "body"⟩, ⟨"body:228", "232", "", 234, 4, "body"⟩, ⟨"body:228", "223", "", 225, 12, "body"⟩, ⟨"body:228", "233", "", 235, 6, "body"⟩, ⟨"body:228", "234", "", 236, 0, "body"⟩, ⟨"body:228", "235", "", 237, 2, "body"⟩, ⟨"body:228", "236", "", 238, 1, "body"⟩, ⟨"body:229", "229", "1", 231, 0, "body"⟩, ⟨"body:229", "229", "2", 231, 1, "body"⟩, ⟨"body:230", "256", "", 258, 8, "body"⟩, ⟨"body:231", "228", "8", 230, 8, "body"⟩, ⟨"body:233", "223", "5", 225, 5, "body"⟩, ⟨"body:233", "226", "", 228, 6, "body"⟩, ⟨"body:233", "232", "", 234, 4, "body"⟩, ⟨"body:233", "251", "", 253, 3, "body"⟩, ⟨"body:237", "223", "", 225, 12, "body"⟩, ⟨"body:237", "232", "", 234, 4, "body"⟩, ⟨"body:237", "237", "1", 239, 0, "body"⟩, ⟨"body:243", "242", "", 244, 1, "body"⟩, ⟨"body:243", "242", "", 244, 1, "body"⟩, ⟨"body:243", "243", "2", 245, 2, "body"⟩, ⟨"body:243", "243", "2", 245, 2, "body"⟩, ⟨"body:244", "245", "", 247, 18, "body"⟩, ⟨"body:244", "244", "1/a", 246, 4, "body"⟩, ⟨"body:244", "244", "1/b", 246, 5, "body"⟩, ⟨"body:244", "244", "3", 246, 11, "body"⟩, ⟨"body:244", "244", "4", 246, 12, "body"⟩, ⟨"body:244", "244", "3", 246, 11, "body"⟩, ⟨"body:245", "341", "", 343, 1, "body"⟩, ⟨"body:245", "372", "4", 374, 8, "body"⟩, ⟨"body:245", "245", "3/a", 247, 9, "body"⟩, ⟨"body:245", "245", "3", 247, 8, "body"⟩, ⟨"body:246", "246", "3", 248, 2, "body"⟩, ⟨"body:247", "247", "1/a", 249, 1, "body"⟩, ⟨"body:247", "247", "1/a", 249, 1, "body"⟩, ⟨"body:247", "247", "1/b", 249, 2, "body"⟩, ⟨"body:247", "247", "1", 249, 0, "body"⟩, ⟨"body:247", "247", "3/d", 249, 9, "body"⟩, ⟨"body:247", "247", "3", 249, 5, "body"⟩, ⟨"body:248", "252", "", 254, 0, "body"⟩, ⟨"body:249", "227", "4", 229, 22, "body"⟩, ⟨"body:249", "249", "2", 251, 1, "body"⟩, ⟨"body:249", "249", "3", 251, 4, "body"⟩, ⟨"body:250", "220", "1", 222, 0, "body"⟩, ⟨"body:250", "250", "1", 252, 0, "body"⟩, ⟨"body:252", "246", "", 248, 17, "body"⟩, ⟨"body:252", "247", "", 249, 25, "body"⟩, ⟨"body:252", "248", "", 250, 9, "body"⟩, ⟨"body:252", "250", "", 252, 2, "body"⟩, ⟨"body:253", "131", "", 133, 21, "body"⟩, ⟨"body:253", "249", "", 251, 22, "body"⟩, ⟨"body:253", "251", "", 253, 3, "body"⟩, ⟨"body:253", "253", "1", 255, 0, "body"⟩, ⟨"body:254", "254", "1", 256, 0, "body"⟩, ⟨"body:254", "254", "1", 256, 0, "body"⟩, ⟨"body:254", "254", "2", 256, 3, "body"⟩, ⟨"body:254", "254", "1", 256, 0, "body"⟩, ⟨"body:254", "254", "2", 256, 3, "body"⟩, ⟨"body:254", "254", "3", 256, 5, "body"⟩, ⟨"body:254", "254", "1", 256, 0, "body"⟩, ⟨"body:254", "254", "3", 256, 5, "body"⟩]
def instr_114_internalRefs_2 : List InternalRef :=
  [⟨"body:254", "254", "4", 256, 6, "body"⟩, ⟨"body:255", "255", "1", 257, 0, "body"⟩, ⟨"body:255", "255", "1", 257, 0, "body"⟩, ⟨"body:255", "255", "1", 257, 0, "body"⟩, ⟨"body:255", "255", "4", 257, 6, "body"⟩, ⟨"body:255", "255", "3", 257, 4, "body"⟩, ⟨"body:255", "255", "1", 257, 0, "body"⟩, ⟨"body:255", "255", "5", 257, 7, "body"⟩, ⟨"body:255", "255", "1", 257, 0, "body"⟩, ⟨"body:255", "255", "5", 257, 7, "body"⟩, ⟨"body:255", "255", "8", 257, 11, "body"⟩, ⟨"body:255", "255", "8", 257, 11, "body"⟩, ⟨"body:256", "221", "5", 223, 7, "body"⟩, ⟨"body:256", "254", "6", 256, 10, "body"⟩, ⟨"body:256", "256", "1", 258, 0, "body"⟩, ⟨"body:256", "256", "1/a", 258, 1, "body"⟩, ⟨"body:256", "256", "1/b", 258, 2, "body"⟩, ⟨"body:257", "256", "", 258, 8, "body"⟩, ⟨"body:257", "257", "1/b", 259, 4, "body"⟩, ⟨"body:257", "257", "1", 259, 0, "body"⟩, ⟨"body:258", "256", "", 258, 8, "body"⟩, ⟨"body:258", "257", "", 259, 14, "body"⟩, ⟨"body:258", "483", "", 486, 6, "body"⟩, ⟨"body:258", "258", "1", 260, 0, "body"⟩, ⟨"body:258", "258", "1", 260, 0, "body"⟩, ⟨"body:260", "256", "", 258, 8, "body"⟩, ⟨"body:260", "257", "", 259, 14, "body"⟩, ⟨"body:260", "258", "", 260, 10, "body"⟩, ⟨"body:261", "261", "1", 263, 0, "body"⟩, ⟨"body:262", "256", "1/a", 258, 1, "body"⟩, ⟨"body:262", "256", "1/b", 258, 2, "body"⟩, ⟨"body:262", "257", "", 259, 14, "body"⟩, ⟨"body:263", "262", "", 264, 10, "body"⟩, ⟨"body:263", "256", "", 258, 8, "body"⟩, ⟨"body:263", "257", "", 259, 14, "body"⟩, ⟨"body:263", "258", "", 260, 10, "body"⟩, ⟨"body:263", "261", "3", 263, 2, "body"⟩, ⟨"body:264", "262", "", 264, 10, "body"⟩, ⟨"body:264", "264", "1", 266, 0, "body"⟩, ⟨"body:265", "264", "", 266, 15, "body"⟩, ⟨"body:265", "161", "", 163, 3, "body"⟩, ⟨"body:266", "264", "", 266, 15, "body"⟩, ⟨"body:267", "264", "", 266, 15, "body"⟩, ⟨"body:268", "262", "", 264, 10, "body"⟩, ⟨"body:268", "257", "1/b/i", 259, 5, "body"⟩, ⟨"body:268", "257", "1/b/ii", 259, 6, "body"⟩, ⟨"body:268", "257", "1/b/iii", 259, 7, "body"⟩, ⟨"body:268", "257", "1/b/iv", 259, 8, "body"⟩, ⟨"body:268", "257", "1/b/vii", 259, 11, "body"⟩, ⟨"body:268", "286", "", 288, 7, "body"⟩, ⟨"body:269", "262", "1", 264, 0, "body"⟩, ⟨"body:269", "260", "", 262, 1, "body"⟩, ⟨"body:269", "269", "1", 271, 0, "body"⟩, ⟨"body:270", "256", "", 258, 8, "body"⟩, ⟨"body:270", "257", "", 259, 14, "body"⟩, ⟨"body:270", "258", "", 260, 10, "body"⟩, ⟨"body:270", "263", "", 265, 2, "body"⟩, ⟨"body:270", "269", "", 271, 4, "body"⟩, ⟨"body:270", "256", "1/c", 258, 3, "body"⟩, ⟨"body:270", "257", "", 259, 14, "body"⟩, ⟨"body:270", "258", "", 260, 10, "body"⟩, ⟨"body:270", "256", "", 258, 8, "body"⟩, ⟨"body:270", "486", "", 489, 0, "body"⟩, ⟨"body:270", "269", "", 271, 4, "body"⟩, ⟨"body:270", "270", "1/a", 272, 1, "body"⟩, ⟨"body:270", "270", "1/b", 272, 2, "body"⟩, ⟨"body:270", "270", "1/a", 272, 1, "body"⟩, ⟨"body:270", "270", "1/a", 272, 1, "body"⟩, ⟨"body:270", "270", "1/b", 272, 2, "body"⟩, ⟨"body:270", "270", "1/c", 272, 3, "body"⟩, ⟨"body:271", "256", "", 258, 8, "body"⟩, ⟨"body:271", "257", "", 259, 14, "body"⟩, ⟨"body:271", "258", "", 260, 10, "body"⟩, ⟨"body:272", "272", "2", 274, 2, "body"⟩, ⟨"body:272", "272", "2", 274, 2, "body"⟩, ⟨"body:272", "272", "1", 274, 0, "body"⟩, ⟨"body:272", "272", "3", 274, 9, "body"⟩, ⟨"body:272", "272", "4", 274, 12, "body"⟩, ⟨"body:272", "272", "1", 274, 0, "body"⟩, ⟨"body:272", "272", "3", 274, 9, "body"⟩, ⟨"body:272", "272", "4", 274, 12, "body"⟩, ⟨"body:272", "272", "5", 274, 13, "body"⟩, ⟨"body:272", "272", "1", 274, 0, "body"⟩, ⟨"body:272", "272", "2/d", 274, 6, "body"⟩, ⟨"body:272", "272", "2/e", 274, 7, "body"⟩, ⟨"body:272", "272", "5", 274, 13, "body"⟩, ⟨"body:272", "272", "1", 274, 0, "body"⟩, ⟨"body:272", "272", "2", 274, 2, "body"⟩, ⟨"body:272", "272", "3", 274, 9, "body"⟩, ⟨"body:272", "272", "4", 274, 12, "body"⟩, ⟨"body:272", "272", "2", 274, 2, "body"⟩, ⟨"body:272", "272", "3", 274, 9, "body"⟩, ⟨"body:272", "272", "2", 274, 2, "body"⟩, ⟨"body:273", "256", "", 258, 8, "body"⟩, ⟨"body:273", "263", "", 265, 2, "body"⟩, ⟨"body:274", "221", "", 223, 9, "body"⟩, ⟨"body:274", "254", "", 256, 12, "body"⟩, ⟨"body:274", "255", "", 257, 14, "body"⟩, ⟨"body:274", "256", "", 258, 8, "body"⟩, ⟨"body:274", "257", "", 259, 14, "body"⟩, ⟨"body:274", "260", "", 262, 1, "body"⟩, ⟨"body:275", "254", "", 256, 12, "body"⟩, ⟨"body:275", "274", "", 276, 3, "body"⟩, ⟨"body:276", "276", "2", 278, 1, "body"⟩, ⟨"body:279", "279", "1", 281, 0, "body"⟩, ⟨"body:279", "279", "2", 281, 1, "body"⟩, ⟨"body:279", "279", "2", 281, 1, "body"⟩, ⟨"body:279", "279", "4", 281, 4, "body"⟩, ⟨"body:280", "279", "", 281, 8, "body"⟩, ⟨"body:280", "279", "", 281, 8, "body"⟩, ⟨"body:281", "279", "", 281, 8, "body"⟩, ⟨"body:282", "279", "", 281, 8, "body"⟩, ⟨"body:282", "282", "1", 284, 0, "body"⟩, ⟨"body:283", "279", "", 281, 8, "body"⟩, ⟨"body:283", "282", "", 284, 28, "body"⟩, ⟨"body:284", "279", "", 281, 8, "body"⟩, ⟨"body:284", "282", "", 284, 28, "body"⟩, ⟨"body:284", "279", "", 281, 8, "body"⟩, ⟨"body:284", "282", "", 284, 28, "body"⟩, ⟨"body:285", "279", "", 281, 8, "body"⟩, ⟨"body:285", "285", "", 287, 21, "body"⟩, ⟨"body:285", "279", "", 281, 8, "body"⟩, ⟨"body:285", "283", "", 285, 0, "body"⟩, ⟨"body:285", "285", "", 287, 21, "body"⟩, ⟨"body:285", "285", "2/b", 287, 6, "body"⟩, ⟨"body:285", "285", "1", 287, 0, "body"⟩, ⟨"body:285", "285", "5/a", 287, 13, "body"⟩, ⟨"body:285", "285", "5/c", 287, 15, "body"⟩, ⟨"body:287", "286", "", 288, 7, "body"⟩, ⟨"body:288", "286", "", 288, 7, "body"⟩, ⟨"body:289", "286", "", 288, 7, "body"⟩, ⟨"body:290", "286", "", 288, 7, "body"⟩, ⟨"body:290", "395", "", 397, 2, "body"⟩, ⟨"body:290", "400", "", 402, 5, "body"⟩, ⟨"body:291", "291", "1/c", 293, 3, "body"⟩, ⟨"body:291", "291", "3", 293, 13, "body"⟩, ⟨"body:291", "291", "4", 293, 14, "body"⟩, ⟨"body:291", "291", "8", 293, 18, "body"⟩, ⟨"body:291", "291", "1", 293, 0, "body"⟩, ⟨"body:291", "291", "10", 293, 20, "body"⟩, ⟨"body:291", "291", "4", 293, 14, "body"⟩, ⟨"body:292", "89", "", 90, 2, "body"⟩]
def instr_114_internalRefs_3 : List InternalRef :=
  [⟨"body:292", "279", "", 281, 8, "body"⟩, ⟨"body:292", "282", "", 284, 28, "body"⟩, ⟨"body:292", "285", "", 287, 21, "body"⟩, ⟨"body:292", "292", "1", 294, 0, "body"⟩, ⟨"body:292", "292", "10", 294, 17, "body"⟩, ⟨"body:293", "293", "1", 295, 0, "body"⟩, ⟨"body:294", "295", "", 297, 3, "body"⟩, ⟨"body:294", "294", "2", 296, 8, "body"⟩, ⟨"body:301", "42", "", 41, 25, "body"⟩, ⟨"body:301", "43", "", 42, 11, "body"⟩, ⟨"body:301", "42", "", 41, 25, "body"⟩, ⟨"body:302", "302", "1/a", 304, 1, "body"⟩, ⟨"body:305", "304", "", 306, 8, "body"⟩, ⟨"body:305", "305", "1", 307, 0, "body"⟩, ⟨"body:308", "304", "", 306, 8, "body"⟩, ⟨"body:308", "308", "1/c", 310, 3, "body"⟩, ⟨"body:313", "313", "1", 315, 0, "body"⟩, ⟨"body:313", "313", "1", 315, 0, "body"⟩, ⟨"body:314", "314", "1", 316, 0, "body"⟩, ⟨"body:315", "308", "1/c", 310, 3, "body"⟩, ⟨"body:315", "315", "1", 317, 0, "body"⟩, ⟨"body:315", "315", "1", 317, 0, "body"⟩, ⟨"body:315", "315", "1", 317, 0, "body"⟩, ⟨"body:315", "315", "1", 317, 0, "body"⟩, ⟨"body:317", "317", "2", 319, 1, "body"⟩, ⟨"body:319", "322", "", 324, 7, "body"⟩, ⟨"body:320", "320", "6", 322, 16, "body"⟩, ⟨"body:321", "320", "", 322, 21, "body"⟩, ⟨"body:322", "257", "", 259, 14, "body"⟩, ⟨"body:322", "391", "", 393, 2, "body"⟩, ⟨"body:322", "392", "", 394, 15, "body"⟩, ⟨"body:324", "324", "1", 326, 0, "body"⟩, ⟨"body:324", "324", "2", 326, 1, "body"⟩, ⟨"body:324", "324", "3", 326, 2, "body"⟩, ⟨"body:326", "326", "1", 328, 0, "body"⟩, ⟨"body:326", "326", "1", 328, 0, "body"⟩, ⟨"body:326", "326", "5", 328, 4, "body"⟩, ⟨"body:326", "326", "6", 328, 5, "body"⟩, ⟨"body:327", "327", "10", 329, 12, "body"⟩, ⟨"body:337", "337", "1", 339, 0, "body"⟩, ⟨"body:337", "337", "1", 339, 0, "body"⟩, ⟨"body:339", "223", "", 225, 12, "body"⟩, ⟨"body:339", "339", "1/b", 341, 2, "body"⟩, ⟨"body:339", "339", "1/d", 341, 4, "body"⟩, ⟨"body:339", "339", "1", 341, 0, "body"⟩, ⟨"body:341", "42", "", 41, 25, "body"⟩, ⟨"body:341", "42", "", 41, 25, "body"⟩, ⟨"body:341", "42", "", 41, 25, "body"⟩, ⟨"body:341", "245", "", 247, 18, "body"⟩, ⟨"body:347", "347", "a", 349, 0, "body"⟩, ⟨"body:347", "347", "b", 349, 1, "body"⟩, ⟨"body:352", "351", "", 353, 7, "body"⟩, ⟨"body:353", "351", "", 353, 7, "body"⟩, ⟨"body:353", "363", "", 365, 7, "body"⟩, ⟨"body:353", "353", "3", 355, 2, "body"⟩, ⟨"body:357", "351", "", 353, 7, "body"⟩, ⟨"body:357", "357", "1", 359, 0, "body"⟩, ⟨"body:358", "132", "", 134, 10, "body"⟩, ⟨"body:358", "358", "1/b", 360, 2, "body"⟩, ⟨"body:359", "350", "", 352, 3, "body"⟩, ⟨"body:359", "359", "4", 361, 5, "body"⟩, ⟨"body:359", "359", "4", 361, 5, "body"⟩, ⟨"body:359", "359", "4", 361, 5, "body"⟩, ⟨"body:359", "359", "5", 361, 6, "body"⟩, ⟨"body:360", "357", "", 359, 7, "body"⟩, ⟨"body:360", "368", "", 370, 6, "body"⟩, ⟨"body:360", "369", "", 371, 12, "body"⟩, ⟨"body:360", "358", "", 360, 6, "body"⟩, ⟨"body:360", "359", "", 361, 11, "body"⟩, ⟨"body:360", "368", "", 370, 6, "body"⟩, ⟨"body:360", "362", "", 364, 9, "body"⟩, ⟨"body:361", "355", "", 357, 2, "body"⟩, ⟨"body:361", "369", "", 371, 12, "body"⟩, ⟨"body:363", "357", "", 359, 7, "body"⟩, ⟨"body:363", "362", "", 364, 9, "body"⟩, ⟨"body:363", "362", "", 364, 9, "body"⟩, ⟨"body:364", "317", "2", 319, 1, "body"⟩, ⟨"body:364", "364", "1", 366, 0, "body"⟩, ⟨"body:366", "354", "", 356, 4, "body"⟩, ⟨"body:367", "356", "", 358, 12, "body"⟩, ⟨"body:368", "132", "", 134, 10, "body"⟩, ⟨"body:368", "368", "1/a", 370, 1, "body"⟩, ⟨"body:368", "368", "1/b", 370, 2, "body"⟩, ⟨"body:369", "132", "", 134, 10, "body"⟩, ⟨"body:369", "350", "", 352, 3, "body"⟩, ⟨"body:369", "369", "1/a", 371, 1, "body"⟩, ⟨"body:369", "369", "4", 371, 6, "body"⟩, ⟨"body:369", "369", "4", 371, 6, "body"⟩, ⟨"body:369", "369", "4", 371, 6, "body"⟩, ⟨"body:369", "369", "5", 371, 7, "body"⟩, ⟨"body:371", "320", "", 322, 21, "body"⟩, ⟨"body:371", "321", "", 323, 16, "body"⟩, ⟨"body:371", "321", "", 323, 16, "body"⟩, ⟨"body:372", "337", "1", 339, 0, "body"⟩, ⟨"body:372", "42", "", 41, 25, "body"⟩, ⟨"body:372", "42", "", 41, 25, "body"⟩, ⟨"body:372", "42", "", 41, 25, "body"⟩, ⟨"body:372", "245", "", 247, 18, "body"⟩, ⟨"body:372", "337", "", 339, 17, "body"⟩, ⟨"body:372", "372", "1/a", 374, 1, "body"⟩, ⟨"body:372", "372", "1/a", 374, 1, "body"⟩, ⟨"body:373", "315", "", 317, 16, "body"⟩, ⟨"body:373", "337", "1", 339, 0, "body"⟩, ⟨"body:373", "364", "", 366, 5, "body"⟩, ⟨"body:373", "373", "1", 375, 0, "body"⟩, ⟨"body:373", "373", "2", 375, 1, "body"⟩, ⟨"body:374", "374", "1", 376, 0, "body"⟩, ⟨"body:375", "356", "", 358, 12, "body"⟩, ⟨"body:376", "376", "3", 378, 4, "body"⟩, ⟨"body:376", "376", "2", 378, 3, "body"⟩, ⟨"body:385", "327", "", 329, 14, "body"⟩, ⟨"body:385", "385", "1", 387, 0, "body"⟩, ⟨"body:390", "390", "1/d", 392, 4, "body"⟩, ⟨"body:394", "393", "", 395, 2, "body"⟩, ⟨"body:394", "394", "3", 396, 2, "body"⟩, ⟨"body:397", "397", "2", 399, 3, "body"⟩, ⟨"body:397", "397", "1", 399, 0, "body"⟩, ⟨"body:398", "398", "1", 400, 0, "body"⟩, ⟨"body:398", "398", "1", 400, 0, "body"⟩, ⟨"body:399", "397", "", 399, 5, "body"⟩, ⟨"body:399", "398", "", 400, 6, "body"⟩, ⟨"body:399", "397", "", 399, 5, "body"⟩]
def instr_114_internalRefs_4 : List InternalRef :=
  [⟨"body:399", "398", "", 400, 6, "body"⟩, ⟨"body:400", "482", "", 485, 0, "body"⟩, ⟨"body:400", "400", "1", 402, 0, "body"⟩, ⟨"body:400", "400", "1", 402, 0, "body"⟩, ⟨"body:401", "401", "1", 403, 0, "body"⟩, ⟨"body:403", "256", "1/c", 258, 3, "body"⟩, ⟨"body:403", "259", "", 261, 6, "body"⟩, ⟨"body:403", "273", "", 275, 2, "body"⟩, ⟨"body:403", "477", "", 480, 7, "body"⟩, ⟨"body:403", "486", "", 489, 0, "body"⟩, ⟨"body:403", "403", "1", 405, 0, "body"⟩, ⟨"body:403", "403", "2", 405, 1, "body"⟩, ⟨"body:403", "403", "2", 405, 1, "body"⟩, ⟨"body:403", "403", "1", 405, 0, "body"⟩, ⟨"body:403", "403", "2", 405, 1, "body"⟩, ⟨"body:403", "403", "7", 405, 7, "body"⟩, ⟨"body:405", "482", "", 485, 0, "body"⟩, ⟨"body:405", "405", "1/b", 407, 2, "body"⟩, ⟨"body:405", "405", "1/c", 407, 3, "body"⟩, ⟨"body:405", "405", "1/d", 407, 4, "body"⟩, ⟨"body:405", "405", "1/f", 407, 6, "body"⟩, ⟨"body:405", "405", "1/n", 407, 14, "body"⟩, ⟨"body:405", "405", "1/o", 407, 15, "body"⟩, ⟨"body:405", "405", "1/a", 407, 1, "body"⟩, ⟨"body:405", "405", "1/h", 407, 8, "body"⟩, ⟨"body:405", "405", "1/i", 407, 9, "body"⟩, ⟨"body:405", "405", "1/j", 407, 10, "body"⟩, ⟨"body:405", "405", "1/o", 407, 15, "body"⟩, ⟨"body:406", "406", "1", 408, 0, "body"⟩, ⟨"body:411", "411", "1", 413, 0, "body"⟩, ⟨"body:412", "412", "1", 414, 0, "body"⟩, ⟨"body:413", "413", "3", 415, 5, "body"⟩, ⟨"body:417", "244", "", 246, 23, "body"⟩, ⟨"body:417", "244", "", 246, 23, "body"⟩, ⟨"body:417", "415", "1", 417, 0, "body"⟩, ⟨"body:417", "244", "", 246, 23, "body"⟩, ⟨"body:417", "244", "", 246, 23, "body"⟩, ⟨"body:417", "244", "", 246, 23, "body"⟩, ⟨"body:417", "417", "1", 419, 0, "body"⟩, ⟨"body:417", "417", "1", 419, 0, "body"⟩, ⟨"body:417", "417", "1", 419, 0, "body"⟩, ⟨"body:418", "220", "", 222, 10, "body"⟩, ⟨"body:418", "338", "", 340, 3, "body"⟩, ⟨"body:423", "279", "", 281, 8, "body"⟩, ⟨"body:425", "425", "6", 427, 6, "body"⟩, ⟨"body:426", "425", "3", 427, 2, "body"⟩, ⟨"body:435", "435", "1/c", 437, 3, "body"⟩, ⟨"body:435", "435", "2/b", 437, 12, "body"⟩, ⟨"body:435", "435", "1", 437, 0, "body"⟩, ⟨"body:436", "435", "", 437, 18, "body"⟩, ⟨"body:436", "435", "", 437, 18, "body"⟩, ⟨"body:436", "435", "", 437, 18, "body"⟩, ⟨"body:436", "435", "", 437, 18, "body"⟩, ⟨"body:437", "437", "1/b", 439, 2, "body"⟩, ⟨"body:437", "437", "1", 439, 0, "body"⟩, ⟨"body:439", "439", "1", 441, 0, "body"⟩, ⟨"body:441", "435", "", 437, 18, "body"⟩, ⟨"body:441", "436", "", 438, 6, "body"⟩, ⟨"body:441", "435", "", 437, 18, "body"⟩, ⟨"body:441", "436", "", 438, 6, "body"⟩, ⟨"body:442", "10", "", 9, 19, "body"⟩, ⟨"body:442", "13", "", 12, 3, "body"⟩, ⟨"body:443", "443", "1", 445, 0, "body"⟩, ⟨"body:444", "439", "", 441, 2, "body"⟩, ⟨"body:444", "439", "", 441, 2, "body"⟩, ⟨"body:448", "100", "", 101, 21, "body"⟩, ⟨"body:448", "112", "", 113, 6, "body"⟩, ⟨"body:448", "100", "1", 101, 0, "body"⟩, ⟨"body:448", "100", "4", 101, 17, "body"⟩, ⟨"body:449", "113", "", 114, 4, "body"⟩, ⟨"body:449", "114", "", 115, 4, "body"⟩, ⟨"body:449", "220", "", 222, 10, "body"⟩, ⟨"body:451", "3", "", 2, 3, "body"⟩, ⟨"body:451", "451", "1", 453, 0, "body"⟩, ⟨"body:451", "451", "2", 453, 1, "body"⟩, ⟨"body:451", "451", "1", 453, 0, "body"⟩, ⟨"body:451", "451", "3", 453, 2, "body"⟩, ⟨"body:452", "452", "1", 454, 0, "body"⟩, ⟨"body:452", "452", "2", 454, 2, "body"⟩, ⟨"body:452", "452", "1", 454, 0, "body"⟩, ⟨"body:452", "452", "3", 454, 3, "body"⟩, ⟨"body:452", "452", "5", 454, 5, "body"⟩, ⟨"body:452", "452", "7", 454, 7, "body"⟩, ⟨"body:454", "459", "", 462, 1, "body"⟩, ⟨"body:454", "454", "1", 456, 0, "body"⟩, ⟨"body:454", "454", "1", 456, 0, "body"⟩, ⟨"body:455", "455", "1", 457, 0, "body"⟩, ⟨"body:458", "454", "", 456, 5, "body"⟩, ⟨"body:458", "456", "", 458, 16, "body"⟩, ⟨"body:458", "457", "", 459, 22, "body"⟩, ⟨"body:460", "460", "1", 463, 0, "body"⟩, ⟨"body:460", "460", "4", 463, 6, "body"⟩, ⟨"body:464", "464", "4", 467, 7, "body"⟩, ⟨"body:464", "464", "5", 467, 10, "body"⟩, ⟨"body:464", "464", "4", 467, 7, "body"⟩, ⟨"body:467", "126", "", 128, 6, "body"⟩, ⟨"body:468", "479", "", 482, 10, "body"⟩, ⟨"body:468", "468", "1", 471, 0, "body"⟩, ⟨"body:468", "468", "1", 471, 0, "body"⟩, ⟨"body:469", "150", "", 152, 4, "body"⟩, ⟨"body:473", "473", "1", 476, 0, "body"⟩, ⟨"body:477", "477", "1", 480, 0, "body"⟩, ⟨"body:479", "479", "2", 482, 1, "body"⟩]
def instr_114_internalRefs_5 : List InternalRef :=
  [⟨"body:480", "480", "a", 483, 0, "body"⟩, ⟨"body:481", "480", "", 483, 2, "body"⟩, ⟨"body:484", "484", "1", 487, 0, "body"⟩, ⟨"body:484", "484", "2", 487, 1, "body"⟩, ⟨"body:488", "477", "", 480, 7, "body"⟩, ⟨"body:488", "488", "3", 491, 2, "body"⟩, ⟨"body:488", "488", "4", 491, 3, "body"⟩, ⟨"body:488", "488", "3", 491, 2, "body"⟩, ⟨"body:488", "488", "7", 491, 7, "body"⟩, ⟨"body:490", "490", "1", 493, 0, "body"⟩, ⟨"body:492", "492", "1", 495, 0, "body"⟩, ⟨"body:492", "492", "2", 495, 1, "body"⟩, ⟨"body:497", "497", "1", 500, 0, "body"⟩, ⟨"body:499", "499", "1", 502, 0, "body"⟩, ⟨"body:505", "130", "", 132, 10, "body"⟩, ⟨"body:505", "132", "", 134, 10, "body"⟩, ⟨"body:505", "220", "", 222, 10, "body"⟩, ⟨"body:505", "239", "", 241, 2, "body"⟩, ⟨"body:505", "247", "", 249, 25, "body"⟩, ⟨"body:505", "267", "", 269, 0, "body"⟩, ⟨"body:505", "270", "", 272, 11, "body"⟩, ⟨"body:505", "271", "", 273, 0, "body"⟩, ⟨"body:508", "508", "1", 511, 0, "body"⟩, ⟨"body:512", "512", "1", 515, 0, "body"⟩, ⟨"sch1:partI/2", "19", "", 18, 12, "body"⟩, ⟨"sch1:partI/6", "86", "", 87, 6, "body"⟩, ⟨"sch1:partI/18", "85", "", 86, 10, "body"⟩, ⟨"sch1:partI/20", "131", "", 133, 21, "body"⟩, ⟨"sch1:partI/21", "132", "", 134, 10, "body"⟩, ⟨"sch1:partI/22", "131", "", 133, 21, "body"⟩, ⟨"sch1:partI/22", "132", "", 134, 10, "body"⟩, ⟨"sch1:partI/26", "134", "2", 136, 7, "body"⟩, ⟨"sch1:partI/32", "143", "", 145, 2, "body"⟩, ⟨"sch1:partI/33", "144", "", 146, 0, "body"⟩, ⟨"sch1:partI/33", "145", "", 147, 4, "body"⟩, ⟨"sch1:partI/36", "134", "2", 136, 7, "body"⟩, ⟨"sch1:partI/37", "159", "", 161, 12, "body"⟩, ⟨"sch1:partI/37", "134", "", 136, 25, "body"⟩, ⟨"sch1:partI/40", "138", "", 140, 2, "body"⟩, ⟨"sch1:partI/44", "154", "", 156, 7, "body"⟩, ⟨"sch1:partI/46", "153", "", 155, 16, "body"⟩, ⟨"sch1:partI/63", "159", "", 161, 12, "body"⟩, ⟨"sch1:partI/65", "154", "", 156, 7, "body"⟩, ⟨"sch1:partI/65", "159", "", 161, 12, "body"⟩, ⟨"sch1:partI/65", "161", "", 163, 3, "body"⟩, ⟨"sch1:partI/65", "162", "", 164, 3, "body"⟩, ⟨"sch1:partI/65", "167", "", 169, 2, "body"⟩, ⟨"sch1:partI/80", "223", "", 225, 12, "body"⟩, ⟨"sch1:partI/80", "226", "", 228, 6, "body"⟩, ⟨"sch1:partI/81", "132", "", 134, 10, "body"⟩, ⟨"sch1:partI/81", "223", "", 225, 12, "body"⟩, ⟨"sch1:partI/83", "220", "", 222, 10, "body"⟩, ⟨"sch1:partI/83", "227", "", 229, 27, "body"⟩, ⟨"sch1:partI/84", "246", "", 248, 17, "body"⟩, ⟨"sch1:partI/90", "492", "", 495, 9, "body"⟩, ⟨"sch1:partII/5", "85", "", 86, 10, "body"⟩, ⟨"sch1:partII/10", "47", "", 46, 8, "body"⟩, ⟨"sch1:partII/12", "153", "", 155, 16, "body"⟩, ⟨"sch1:partII/15", "186", "", 188, 4, "body"⟩, ⟨"sch1:partII/15", "187", "", 189, 5, "body"⟩, ⟨"sch1:partII/21", "220", "", 222, 10, "body"⟩, ⟨"sch1:partII/22", "246", "", 248, 17, "body"⟩, ⟨"sch1:partII/22", "249", "", 251, 22, "body"⟩, ⟨"sch1:partII/25", "487", "", 490, 0, "body"⟩, ⟨"sch1:partII/7", "134", "2", 136, 7, "body"⟩, ⟨"sch1:partII/21", "154", "", 156, 7, "body"⟩, ⟨"sch1:partII/22", "159", "1", 161, 0, "body"⟩, ⟨"sch1:partII/31", "41", "", 40, 4, "body"⟩, ⟨"sch1:partII/2", "42", "", 41, 25, "body"⟩, ⟨"sch1:partII/2", "42", "", 41, 25, "body"⟩, ⟨"sch1:partII/13", "132", "", 134, 10, "body"⟩, ⟨"sch1:partII/30", "154", "", 156, 7, "body"⟩, ⟨"sch1:partII/31", "154", "", 156, 7, "body"⟩, ⟨"sch1:partII/32", "159", "1", 161, 0, "body"⟩, ⟨"sch1:partII/61", "492", "", 495, 9, "body"⟩, ⟨"sch2:3", "1", "", 0, 3, "body"⟩, ⟨"sch2:3", "2", "", 1, 194, "body"⟩, ⟨"sch3:2", "42", "", 41, 25, "body"⟩, ⟨"sch6:1", "496", "", 499, 11, "body"⟩, ⟨"sch8:1", "73", "5", 73, 7, "body"⟩, ⟨"sch8:2", "95", "", 96, 0, "body"⟩, ⟨"sch8:3", "177", "", 179, 0, "body"⟩, ⟨"sch8:4", "243", "2", 245, 2, "body"⟩, ⟨"sch8:5", "351", "4", 353, 6, "body"⟩, ⟨"sch8:6", "404", "", 406, 0, "body"⟩, ⟨"sch8:7", "418", "5", 420, 4, "body"⟩, ⟨"sch8:8", "460", "4", 463, 6, "body"⟩, ⟨"sch8:9", "497", "2", 500, 1, "body"⟩, ⟨"sch8:10", "499", "2", 502, 1, "body"⟩]
def instr_114_internalRefs : List InternalRef :=
  instr_114_internalRefs_0 ++ (instr_114_internalRefs_1 ++ (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)))))
def instr_114_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 638), ("body:2", "ORD-LVII-1962", 726), ("body:2", "ACT-III-2015", 69), ("body:2", "ORD-X-1961", 775), ("body:2", "ACT-XLII-1997", 389), ("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 2016", 962), ("body:2", "ACT-XIV-1966", 342), ("body:2", "ORD-XXXI-1980", 911), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-XXXIII-1956", 617), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-III-2015", 69), ("body:2", "ACT-XLII-1997", 389), ("body:2", "ACT-XIX-1997", 371), ("body:5", "ACT-V-1908", 165), ("body:5", "Companies Ordinance, 1984", 962), ("body:6", "ACT-V-1908", 165), ("body:6", "ACT-V-1908", 165), ("body:7", "ACT-XLII-1997", 389), ("body:30", "ORD-LVII-1962", 726), ("body:60A", "ORD-VII-1965", 763), ("body:65", "ACT-IV-1882", 76), ("body:153", "ORD-XLIX-2001", 824), ("body:231", "ORD-XXXI-1980", 911), ("body:245", "ACT-III-2015", 69), ("body:245", "ACT-II-1882", 23), ("body:249", "ORD-XVIII-1980", 847), ("body:250", "ORD-X-1961", 775), ("body:250", "ACT-XIV-1966", 342), ("body:255", "ACT-V-1898", 164), ("body:255", "ACT-V-1898", 164), ("body:255", "ACT-XLII-1997", 389), ("body:258", "ACT-XLII-1997", 389), ("body:258", "ACT-V-1898", 164), ("body:258", "Act or Securities and Exchange Commission of Pakistan Act, 1997", 962), ("body:258", "ACT-V-1898", 164), ("body:258", "ACT-XLII-1997", 389), ("body:258", "PO-X-1984", 961), ("body:259", "ACT-XLII-1997", 389), ("body:259", "ACT-V-1908", 165), ("body:259", "ACT-XLV-1860", 399), ("body:259", "ACT-XLV-1860", 399), ("body:259", "ACT-V-1908", 165), ("body:259", "ACT-XLV-1860", 399), ("body:278", "ACT-X-1940", 265), ("body:278", "ACT-X-1940", 265), ("body:282", "ACT-II-1899", 26), ("body:320", "ACT-V-1898", 164), ("body:320", "ACT-XLV-1860", 399), ("body:326", "ACT-V-1908", 165), ("body:356", "ACT-X-1940", 265), ("body:390", "ACT-VIII-1923", 244), ("body:403", "PO-X-1984", 961), ("body:409", "ACT-V-1908", 165), ("body:411", "ACT-V-1908", 165), ("body:415", "ACT-XLV-1860", 399), ("body:435", "Companies Ordinance, 1984", 962), ("body:452", "ACT-II-1951", 33), ("body:453", "ACT-VII-2010", 231), ("body:453", "ACT-VII-2010", 231), ("body:471", "ORD-LI-2002", 712), ("body:476", "ACT-V-1898", 164), ("body:476", "ACT-XLII-1997", 389), ("body:477", "ACT-XLII-1997", 389), ("body:477", "ACT-V-1898", 164), ("body:481", "ACT-XLII-1997", 389), ("body:482", "ACT-V-1898", 164), ("body:482", "ACT-XLII-1997", 389), ("body:483", "ACT-V-1908", 165), ("body:483", "ACT-XLV-1860", 399), ("body:483", "ACT-XLV-1860", 399), ("body:483", "ACT-V-1898", 164), ("body:484", "ACT-V-1908", 165), ("body:485", "ACT-XLII-1997", 389), ("body:486", "ACT-XLII-1997", 389), ("body:487", "ACT-V-1898", 164), ("body:488", "ACT-V-1898", 164), ("body:488", "ACT-XLV-1860", 399), ("body:488", "ACT-XLV-1860", 399), ("body:488", "ACT-V-1898", 164), ("body:489", "ACT-XLII-1997", 389), ("body:490", "ACT-XLII-1997", 389), ("body:496", "ACT-V-1898", 164), ("body:496", "ACT-XLV-1860", 399), ("body:505", "Insurance Ordinance, 2000", 962), ("body:505", "ORD-LVII-1962", 726), ("body:505", "ORD-XXXI-1980", 911), ("body:509", "Companies Ordinance, 1984", 962), ("body:509", "ACT-X-1897", 260), ("body:509", "Companies Ordinance, 1984", 962)]
def instr_114_externalRefs_1 : List (String × String × Nat) :=
  [("body:513", "Companies Ordinance, 1984", 962), ("body:513", "Companies Ordinance, 1984", 962), ("sch1:partII/2", "Companies Act, 2016", 962), ("sch1:partII/17", "Income Tax Act, 2001", 962), ("sch1:partII/63", "ORD-XLIX-2001", 824), ("sch1:partII/65", "Real Estate Investment Trust Regulations, 2008", 962), ("sch3:1", "ORD-LVII-1962", 726), ("sch3:1", "ORD-LV-2001", 723)]
def instr_114_externalRefs : List (String × String × Nat) :=
  instr_114_externalRefs_0 ++ (instr_114_externalRefs_1)
def instr_114_defRefs : List (String × String × Nat) :=
  [("body:228", "company", 13), ("body:228", "holding company", 29), ("body:261", "officer", 36), ("body:445", "director", 20)]
def instr_114 : Instr :=
  { code := "ACT-XIX-2017",
    title := "Companies Act, 2017",
    year := 2017,
    sections := instr_114_sections,
    defs := instr_114_defs,
    internalRefs := instr_114_internalRefs,
    externalRefs := instr_114_externalRefs,
    defRefs := instr_114_defRefs }
def instr_114_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_114_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_0, [], []⟩ = instr_114_missing_sec_expected_0 := by decide +kernel
def instr_114_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_114_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1, [], []⟩ = instr_114_missing_sec_expected_1 := by decide +kernel
def instr_114_missing_sec_expected_2 : List (String × String) :=
  []
theorem instr_114_missing_sec_2 : internalMissingSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_2, [], []⟩ = instr_114_missing_sec_expected_2 := by decide +kernel
def instr_114_missing_sec_expected_3 : List (String × String) :=
  []
theorem instr_114_missing_sec_3 : internalMissingSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_3, [], []⟩ = instr_114_missing_sec_expected_3 := by decide +kernel
def instr_114_missing_sec_expected_4 : List (String × String) :=
  []
theorem instr_114_missing_sec_4 : internalMissingSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_4, [], []⟩ = instr_114_missing_sec_expected_4 := by decide +kernel
def instr_114_missing_sec_expected_5 : List (String × String) :=
  []
theorem instr_114_missing_sec_5 : internalMissingSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_5, [], []⟩ = instr_114_missing_sec_expected_5 := by decide +kernel
theorem instr_114_missing_sec : internalMissingSectionFaults instr_114 = instr_114_missing_sec_expected_0 ++ (instr_114_missing_sec_expected_1 ++ (instr_114_missing_sec_expected_2 ++ (instr_114_missing_sec_expected_3 ++ (instr_114_missing_sec_expected_4 ++ (instr_114_missing_sec_expected_5))))) :=
  ((splitMissingSection instr_114 instr_114_sections instr_114_internalRefs_0 (instr_114_internalRefs_1 ++ (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))))) rfl rfl).trans
    (appEq instr_114_missing_sec_0 ((splitMissingSection (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1 ++ (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)))), [], []⟩) instr_114_sections instr_114_internalRefs_1 (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)))) rfl rfl).trans
    (appEq instr_114_missing_sec_1 ((splitMissingSection (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))), [], []⟩) instr_114_sections instr_114_internalRefs_2 (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))) rfl rfl).trans
    (appEq instr_114_missing_sec_2 ((splitMissingSection (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)), [], []⟩) instr_114_sections instr_114_internalRefs_3 (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)) rfl rfl).trans
    (appEq instr_114_missing_sec_3 ((splitMissingSection (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_4 ++ (instr_114_internalRefs_5), [], []⟩) instr_114_sections instr_114_internalRefs_4 (instr_114_internalRefs_5) rfl rfl).trans
    (appEq instr_114_missing_sec_4 instr_114_missing_sec_5))))))))))
def instr_114_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_114_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_0, [], []⟩ = instr_114_omitted_sec_expected_0 := by decide +kernel
def instr_114_omitted_sec_expected_1 : List (String × String) :=
  [("body:228", "234")]
theorem instr_114_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1, [], []⟩ = instr_114_omitted_sec_expected_1 := by decide +kernel
def instr_114_omitted_sec_expected_2 : List (String × String) :=
  []
theorem instr_114_omitted_sec_2 : internalOmittedSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_2, [], []⟩ = instr_114_omitted_sec_expected_2 := by decide +kernel
def instr_114_omitted_sec_expected_3 : List (String × String) :=
  []
theorem instr_114_omitted_sec_3 : internalOmittedSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_3, [], []⟩ = instr_114_omitted_sec_expected_3 := by decide +kernel
def instr_114_omitted_sec_expected_4 : List (String × String) :=
  []
theorem instr_114_omitted_sec_4 : internalOmittedSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_4, [], []⟩ = instr_114_omitted_sec_expected_4 := by decide +kernel
def instr_114_omitted_sec_expected_5 : List (String × String) :=
  []
theorem instr_114_omitted_sec_5 : internalOmittedSectionFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_5, [], []⟩ = instr_114_omitted_sec_expected_5 := by decide +kernel
theorem instr_114_omitted_sec : internalOmittedSectionFaults instr_114 = instr_114_omitted_sec_expected_0 ++ (instr_114_omitted_sec_expected_1 ++ (instr_114_omitted_sec_expected_2 ++ (instr_114_omitted_sec_expected_3 ++ (instr_114_omitted_sec_expected_4 ++ (instr_114_omitted_sec_expected_5))))) :=
  ((splitOmittedSection instr_114 instr_114_sections instr_114_internalRefs_0 (instr_114_internalRefs_1 ++ (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))))) rfl rfl).trans
    (appEq instr_114_omitted_sec_0 ((splitOmittedSection (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1 ++ (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)))), [], []⟩) instr_114_sections instr_114_internalRefs_1 (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)))) rfl rfl).trans
    (appEq instr_114_omitted_sec_1 ((splitOmittedSection (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))), [], []⟩) instr_114_sections instr_114_internalRefs_2 (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))) rfl rfl).trans
    (appEq instr_114_omitted_sec_2 ((splitOmittedSection (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)), [], []⟩) instr_114_sections instr_114_internalRefs_3 (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)) rfl rfl).trans
    (appEq instr_114_omitted_sec_3 ((splitOmittedSection (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_4 ++ (instr_114_internalRefs_5), [], []⟩) instr_114_sections instr_114_internalRefs_4 (instr_114_internalRefs_5) rfl rfl).trans
    (appEq instr_114_omitted_sec_4 instr_114_omitted_sec_5))))))))))
def instr_114_missing_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_114_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_0, [], []⟩ = instr_114_missing_sub_expected_0 := by decide +kernel
def instr_114_missing_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_114_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1, [], []⟩ = instr_114_missing_sub_expected_1 := by decide +kernel
def instr_114_missing_sub_expected_2 : List (String × String × String) :=
  []
theorem instr_114_missing_sub_2 : internalMissingSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_2, [], []⟩ = instr_114_missing_sub_expected_2 := by decide +kernel
def instr_114_missing_sub_expected_3 : List (String × String × String) :=
  []
theorem instr_114_missing_sub_3 : internalMissingSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_3, [], []⟩ = instr_114_missing_sub_expected_3 := by decide +kernel
def instr_114_missing_sub_expected_4 : List (String × String × String) :=
  []
theorem instr_114_missing_sub_4 : internalMissingSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_4, [], []⟩ = instr_114_missing_sub_expected_4 := by decide +kernel
def instr_114_missing_sub_expected_5 : List (String × String × String) :=
  []
theorem instr_114_missing_sub_5 : internalMissingSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_5, [], []⟩ = instr_114_missing_sub_expected_5 := by decide +kernel
theorem instr_114_missing_sub : internalMissingSubFaults instr_114 = instr_114_missing_sub_expected_0 ++ (instr_114_missing_sub_expected_1 ++ (instr_114_missing_sub_expected_2 ++ (instr_114_missing_sub_expected_3 ++ (instr_114_missing_sub_expected_4 ++ (instr_114_missing_sub_expected_5))))) :=
  ((splitMissingSub instr_114 instr_114_sections instr_114_internalRefs_0 (instr_114_internalRefs_1 ++ (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))))) rfl rfl).trans
    (appEq instr_114_missing_sub_0 ((splitMissingSub (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1 ++ (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)))), [], []⟩) instr_114_sections instr_114_internalRefs_1 (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)))) rfl rfl).trans
    (appEq instr_114_missing_sub_1 ((splitMissingSub (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))), [], []⟩) instr_114_sections instr_114_internalRefs_2 (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))) rfl rfl).trans
    (appEq instr_114_missing_sub_2 ((splitMissingSub (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)), [], []⟩) instr_114_sections instr_114_internalRefs_3 (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)) rfl rfl).trans
    (appEq instr_114_missing_sub_3 ((splitMissingSub (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_4 ++ (instr_114_internalRefs_5), [], []⟩) instr_114_sections instr_114_internalRefs_4 (instr_114_internalRefs_5) rfl rfl).trans
    (appEq instr_114_missing_sub_4 instr_114_missing_sub_5))))))))))
def instr_114_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_114_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_0, [], []⟩ = instr_114_omitted_sub_expected_0 := by decide +kernel
def instr_114_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_114_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1, [], []⟩ = instr_114_omitted_sub_expected_1 := by decide +kernel
def instr_114_omitted_sub_expected_2 : List (String × String × String) :=
  []
theorem instr_114_omitted_sub_2 : internalOmittedSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_2, [], []⟩ = instr_114_omitted_sub_expected_2 := by decide +kernel
def instr_114_omitted_sub_expected_3 : List (String × String × String) :=
  []
theorem instr_114_omitted_sub_3 : internalOmittedSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_3, [], []⟩ = instr_114_omitted_sub_expected_3 := by decide +kernel
def instr_114_omitted_sub_expected_4 : List (String × String × String) :=
  []
theorem instr_114_omitted_sub_4 : internalOmittedSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_4, [], []⟩ = instr_114_omitted_sub_expected_4 := by decide +kernel
def instr_114_omitted_sub_expected_5 : List (String × String × String) :=
  []
theorem instr_114_omitted_sub_5 : internalOmittedSubFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_5, [], []⟩ = instr_114_omitted_sub_expected_5 := by decide +kernel
theorem instr_114_omitted_sub : internalOmittedSubFaults instr_114 = instr_114_omitted_sub_expected_0 ++ (instr_114_omitted_sub_expected_1 ++ (instr_114_omitted_sub_expected_2 ++ (instr_114_omitted_sub_expected_3 ++ (instr_114_omitted_sub_expected_4 ++ (instr_114_omitted_sub_expected_5))))) :=
  ((splitOmittedSub instr_114 instr_114_sections instr_114_internalRefs_0 (instr_114_internalRefs_1 ++ (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))))) rfl rfl).trans
    (appEq instr_114_omitted_sub_0 ((splitOmittedSub (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1 ++ (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)))), [], []⟩) instr_114_sections instr_114_internalRefs_1 (instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)))) rfl rfl).trans
    (appEq instr_114_omitted_sub_1 ((splitOmittedSub (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_2 ++ (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))), [], []⟩) instr_114_sections instr_114_internalRefs_2 (instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5))) rfl rfl).trans
    (appEq instr_114_omitted_sub_2 ((splitOmittedSub (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_3 ++ (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)), [], []⟩) instr_114_sections instr_114_internalRefs_3 (instr_114_internalRefs_4 ++ (instr_114_internalRefs_5)) rfl rfl).trans
    (appEq instr_114_omitted_sub_3 ((splitOmittedSub (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_4 ++ (instr_114_internalRefs_5), [], []⟩) instr_114_sections instr_114_internalRefs_4 (instr_114_internalRefs_5) rfl rfl).trans
    (appEq instr_114_omitted_sub_4 instr_114_omitted_sub_5))))))))))
def instr_114_external_expected_0 : List (String × String) :=
  [("body:2", "Companies Act, 1913"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 2016"), ("body:5", "Companies Ordinance, 1984"), ("body:258", "Act or Securities and Exchange Commission of Pakistan Act, 1997"), ("body:435", "Companies Ordinance, 1984"), ("body:505", "Insurance Ordinance, 2000"), ("body:509", "Companies Ordinance, 1984"), ("body:509", "Companies Ordinance, 1984")]
theorem instr_114_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_114_externalRefs_0, []⟩ = instr_114_external_expected_0 := by decide +kernel
def instr_114_external_expected_1 : List (String × String) :=
  [("body:513", "Companies Ordinance, 1984"), ("body:513", "Companies Ordinance, 1984"), ("sch1:partII/2", "Companies Act, 2016"), ("sch1:partII/17", "Income Tax Act, 2001"), ("sch1:partII/65", "Real Estate Investment Trust Regulations, 2008")]
theorem instr_114_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_114_externalRefs_1, []⟩ = instr_114_external_expected_1 := by decide +kernel
theorem instr_114_external : externalFaults statuteIndex statuteIndexTree instr_114 = instr_114_external_expected_0 ++ (instr_114_external_expected_1) :=
  ((splitExternal statuteIndex statuteIndexTree instr_114 instr_114_externalRefs_0 (instr_114_externalRefs_1) rfl).trans
    (appEq instr_114_external_0 instr_114_external_1))
theorem instr_114_defrefs : defRefFaults instr_114 = [] := by decide +kernel
theorem instr_114_dup_secs : duplicateSectionKeys instr_114 = ["sch1:partI/1", "sch1:partI/2", "sch1:partI/3", "sch1:partI/4", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/4", "sch1:partII/5", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/4", "sch1:partII/5", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/4", "sch1:partII/5", "sch1:partII/6", "sch1:partII/7", "sch1:partII/8", "sch1:partII/9", "sch1:partII/10", "sch1:partII/11", "sch1:partII/12", "sch1:partII/13", "sch1:partII/14", "sch1:partII/15", "sch1:partII/16", "sch1:partII/17", "sch1:partII/18", "sch1:partII/19", "sch1:partII/20", "sch1:partII/21", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/4", "sch1:partII/22", "sch1:partII/22", "sch1:partII/23", "sch1:partII/24", "sch1:partII/25", "sch1:partII/28", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/4", "sch1:partII/5", "sch1:partII/6", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/4", "sch1:partII/5", "sch1:partII/1", "sch1:partII/2", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/4", "sch1:partII/5", "sch1:partII/6", "sch1:partII/7", "sch1:partII/8", "sch1:partII/9", "sch1:partII/10", "sch1:partII/11", "sch1:partII/12", "sch1:partII/13", "sch1:partII/14", "sch1:partII/15", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/4", "sch1:partII/5", "sch1:partII/6", "sch1:partII/7", "sch1:partII/8", "sch1:partII/9", "sch1:partII/10", "sch1:partII/11", "sch1:partII/12", "sch1:partII/13", "sch1:partII/14", "sch1:partII/15", "sch1:partII/16", "sch1:partII/17", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/4", "sch1:partII/5", "sch1:partII/6", "sch1:partII/7", "sch1:partII/8", "sch1:partII/9", "sch1:partII/10", "sch1:partII/11", "sch1:partII/12", "sch1:partII/13", "sch1:partII/14", "sch1:partII/15", "sch1:partII/16", "sch1:partII/17", "sch1:partII/18", "sch1:partII/19", "sch1:partII/20", "sch1:partII/21", "sch1:partII/22", "sch1:partII/23", "sch1:partII/24", "sch1:partII/25", "sch1:partII/26", "sch1:partII/27", "sch1:partII/28", "sch1:partII/29", "sch1:partII/30", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3", "sch1:partII/4", "sch1:partII/31", "sch2:3", "sch2:1", "sch2:2", "sch2:3", "sch2:6", "sch2:7", "sch2:1", "sch2:2", "sch2:3", "sch2:4", "sch2:5", "sch3:3", "sch3:1", "sch3:2", "sch3:3"] := by decide +kernel
def instr_114_dup_subs_expected_0 : List (String × String) := [("body:2", "1/7/a"), ("body:2", "1/7/b")]
theorem instr_114_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_0, [], [], [], []⟩ = instr_114_dup_subs_expected_0 := by decide +kernel
def instr_114_dup_subs_expected_1 : List (String × String) := []
theorem instr_114_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_1, [], [], [], []⟩ = instr_114_dup_subs_expected_1 := by decide +kernel
def instr_114_dup_subs_expected_2 : List (String × String) := []
theorem instr_114_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_2, [], [], [], []⟩ = instr_114_dup_subs_expected_2 := by decide +kernel
def instr_114_dup_subs_expected_3 : List (String × String) := [("body:88", "3/a"), ("body:88", "3/b")]
theorem instr_114_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_3, [], [], [], []⟩ = instr_114_dup_subs_expected_3 := by decide +kernel
def instr_114_dup_subs_expected_4 : List (String × String) := []
theorem instr_114_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_4, [], [], [], []⟩ = instr_114_dup_subs_expected_4 := by decide +kernel
def instr_114_dup_subs_expected_5 : List (String × String) := []
theorem instr_114_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_5, [], [], [], []⟩ = instr_114_dup_subs_expected_5 := by decide +kernel
def instr_114_dup_subs_expected_6 : List (String × String) := [("body:200", "6"), ("body:208", "1/a"), ("body:208", "1/b"), ("body:208", "1/c")]
theorem instr_114_dup_subs_6 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_6, [], [], [], []⟩ = instr_114_dup_subs_expected_6 := by decide +kernel
def instr_114_dup_subs_expected_7 : List (String × String) := []
theorem instr_114_dup_subs_7 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_7, [], [], [], []⟩ = instr_114_dup_subs_expected_7 := by decide +kernel
def instr_114_dup_subs_expected_8 : List (String × String) := []
theorem instr_114_dup_subs_8 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_8, [], [], [], []⟩ = instr_114_dup_subs_expected_8 := by decide +kernel
def instr_114_dup_subs_expected_9 : List (String × String) := [("body:301", "a"), ("body:301", "b"), ("body:301", "c")]
theorem instr_114_dup_subs_9 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_9, [], [], [], []⟩ = instr_114_dup_subs_expected_9 := by decide +kernel
def instr_114_dup_subs_expected_10 : List (String × String) := []
theorem instr_114_dup_subs_10 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_10, [], [], [], []⟩ = instr_114_dup_subs_expected_10 := by decide +kernel
def instr_114_dup_subs_expected_11 : List (String × String) := [("body:405", "1/o")]
theorem instr_114_dup_subs_11 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_11, [], [], [], []⟩ = instr_114_dup_subs_expected_11 := by decide +kernel
def instr_114_dup_subs_expected_12 : List (String × String) := []
theorem instr_114_dup_subs_12 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_12, [], [], [], []⟩ = instr_114_dup_subs_expected_12 := by decide +kernel
def instr_114_dup_subs_expected_13 : List (String × String) := []
theorem instr_114_dup_subs_13 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_13, [], [], [], []⟩ = instr_114_dup_subs_expected_13 := by decide +kernel
def instr_114_dup_subs_expected_14 : List (String × String) := []
theorem instr_114_dup_subs_14 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_14, [], [], [], []⟩ = instr_114_dup_subs_expected_14 := by decide +kernel
def instr_114_dup_subs_expected_15 : List (String × String) := []
theorem instr_114_dup_subs_15 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_15, [], [], [], []⟩ = instr_114_dup_subs_expected_15 := by decide +kernel
def instr_114_dup_subs_expected_16 : List (String × String) := []
theorem instr_114_dup_subs_16 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_16, [], [], [], []⟩ = instr_114_dup_subs_expected_16 := by decide +kernel
def instr_114_dup_subs_expected_17 : List (String × String) := []
theorem instr_114_dup_subs_17 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_17, [], [], [], []⟩ = instr_114_dup_subs_expected_17 := by decide +kernel
def instr_114_dup_subs_expected_18 : List (String × String) := [("sch3:3", "i"), ("sch3:3", "ii"), ("sch3:3", "iii")]
theorem instr_114_dup_subs_18 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_18, [], [], [], []⟩ = instr_114_dup_subs_expected_18 := by decide +kernel
def instr_114_dup_subs_expected_19 : List (String × String) := [("sch4:partIII/35", "v")]
theorem instr_114_dup_subs_19 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_19, [], [], [], []⟩ = instr_114_dup_subs_expected_19 := by decide +kernel
def instr_114_dup_subs_expected_20 : List (String × String) := []
theorem instr_114_dup_subs_20 : duplicateSubPaths ⟨"", "", 0, instr_114_sections_20, [], [], [], []⟩ = instr_114_dup_subs_expected_20 := by decide +kernel
theorem instr_114_dup_subs : duplicateSubPaths instr_114 = instr_114_dup_subs_expected_0 ++ (instr_114_dup_subs_expected_1 ++ (instr_114_dup_subs_expected_2 ++ (instr_114_dup_subs_expected_3 ++ (instr_114_dup_subs_expected_4 ++ (instr_114_dup_subs_expected_5 ++ (instr_114_dup_subs_expected_6 ++ (instr_114_dup_subs_expected_7 ++ (instr_114_dup_subs_expected_8 ++ (instr_114_dup_subs_expected_9 ++ (instr_114_dup_subs_expected_10 ++ (instr_114_dup_subs_expected_11 ++ (instr_114_dup_subs_expected_12 ++ (instr_114_dup_subs_expected_13 ++ (instr_114_dup_subs_expected_14 ++ (instr_114_dup_subs_expected_15 ++ (instr_114_dup_subs_expected_16 ++ (instr_114_dup_subs_expected_17 ++ (instr_114_dup_subs_expected_18 ++ (instr_114_dup_subs_expected_19 ++ (instr_114_dup_subs_expected_20)))))))))))))))))))) := ((splitDupSub instr_114_sections_0 (instr_114_sections_1 ++ (instr_114_sections_2 ++ (instr_114_sections_3 ++ (instr_114_sections_4 ++ (instr_114_sections_5 ++ (instr_114_sections_6 ++ (instr_114_sections_7 ++ (instr_114_sections_8 ++ (instr_114_sections_9 ++ (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20))))))))))))))))))))).trans (appEq instr_114_dup_subs_0 ((splitDupSub instr_114_sections_1 (instr_114_sections_2 ++ (instr_114_sections_3 ++ (instr_114_sections_4 ++ (instr_114_sections_5 ++ (instr_114_sections_6 ++ (instr_114_sections_7 ++ (instr_114_sections_8 ++ (instr_114_sections_9 ++ (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20)))))))))))))))))))).trans (appEq instr_114_dup_subs_1 ((splitDupSub instr_114_sections_2 (instr_114_sections_3 ++ (instr_114_sections_4 ++ (instr_114_sections_5 ++ (instr_114_sections_6 ++ (instr_114_sections_7 ++ (instr_114_sections_8 ++ (instr_114_sections_9 ++ (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20))))))))))))))))))).trans (appEq instr_114_dup_subs_2 ((splitDupSub instr_114_sections_3 (instr_114_sections_4 ++ (instr_114_sections_5 ++ (instr_114_sections_6 ++ (instr_114_sections_7 ++ (instr_114_sections_8 ++ (instr_114_sections_9 ++ (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20)))))))))))))))))).trans (appEq instr_114_dup_subs_3 ((splitDupSub instr_114_sections_4 (instr_114_sections_5 ++ (instr_114_sections_6 ++ (instr_114_sections_7 ++ (instr_114_sections_8 ++ (instr_114_sections_9 ++ (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20))))))))))))))))).trans (appEq instr_114_dup_subs_4 ((splitDupSub instr_114_sections_5 (instr_114_sections_6 ++ (instr_114_sections_7 ++ (instr_114_sections_8 ++ (instr_114_sections_9 ++ (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20)))))))))))))))).trans (appEq instr_114_dup_subs_5 ((splitDupSub instr_114_sections_6 (instr_114_sections_7 ++ (instr_114_sections_8 ++ (instr_114_sections_9 ++ (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20))))))))))))))).trans (appEq instr_114_dup_subs_6 ((splitDupSub instr_114_sections_7 (instr_114_sections_8 ++ (instr_114_sections_9 ++ (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20)))))))))))))).trans (appEq instr_114_dup_subs_7 ((splitDupSub instr_114_sections_8 (instr_114_sections_9 ++ (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20))))))))))))).trans (appEq instr_114_dup_subs_8 ((splitDupSub instr_114_sections_9 (instr_114_sections_10 ++ (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20)))))))))))).trans (appEq instr_114_dup_subs_9 ((splitDupSub instr_114_sections_10 (instr_114_sections_11 ++ (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20))))))))))).trans (appEq instr_114_dup_subs_10 ((splitDupSub instr_114_sections_11 (instr_114_sections_12 ++ (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20)))))))))).trans (appEq instr_114_dup_subs_11 ((splitDupSub instr_114_sections_12 (instr_114_sections_13 ++ (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20))))))))).trans (appEq instr_114_dup_subs_12 ((splitDupSub instr_114_sections_13 (instr_114_sections_14 ++ (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20)))))))).trans (appEq instr_114_dup_subs_13 ((splitDupSub instr_114_sections_14 (instr_114_sections_15 ++ (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20))))))).trans (appEq instr_114_dup_subs_14 ((splitDupSub instr_114_sections_15 (instr_114_sections_16 ++ (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20)))))).trans (appEq instr_114_dup_subs_15 ((splitDupSub instr_114_sections_16 (instr_114_sections_17 ++ (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20))))).trans (appEq instr_114_dup_subs_16 ((splitDupSub instr_114_sections_17 (instr_114_sections_18 ++ (instr_114_sections_19 ++ (instr_114_sections_20)))).trans (appEq instr_114_dup_subs_17 ((splitDupSub instr_114_sections_18 (instr_114_sections_19 ++ (instr_114_sections_20))).trans (appEq instr_114_dup_subs_18 ((splitDupSub instr_114_sections_19 (instr_114_sections_20)).trans (appEq instr_114_dup_subs_19 instr_114_dup_subs_20))))))))))))))))))))))))))))))))))))))))
theorem instr_114_body_gaps : bodySectionGaps instr_114 = [] := by decide +kernel

end PkLaw.Gen
