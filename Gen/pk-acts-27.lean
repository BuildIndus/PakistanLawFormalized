-- shard-weight: 79780 heavy=false
-- Generated shard pk-acts-27 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ORD-XIX-1965, ACT-XXXII-1974, ACT-XVI-1931, ACT-XII-1850, ACT-XVIII-1944, ACT-V-2019-2, ACT-III-1867, ORD-XXI-1944, ACT-XXXVI-2017, ORD-XLVI-1960, ORD-IX-1958, ORD-XV-1958, ACT-VIII-2017, ORD-XXII-2002, ACT-XIII-2016, ACT-LIV-1973, ACT-IV-1872, PO-X-1984, ACT-XXVIII-1973, ORD-XXVII-1971, ORD-XCII-2002, ORD-XIX-1944, ACT-XXV-1941, ACT-XII-1947, ACT-IX-1890, PO-33-1962, ACT-XVII-2011, ACT-XIX-1853, ACT-VIII-1897, ORD-LVI-2001, ORD-XLV-2000, ORD-XLIX-2000, ACT-XVI-1908, ACT-XVI-1939, ACT-XL-1997, ACT-XXIV-1948, ACT-I-1880, ACT-ILL-2010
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

-- ORD-XIX-1965: Provincial Motor Vehicles Ordinance, 1965
def instr_739_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:ambulance", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:axle weight", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:certificate of registration", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:contract carriage", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:delivery van", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:driver", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:emergency vehicle", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:fares", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:goods vehicle", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:heavy transport vehicle", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:intersection", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:invalid carriage", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:licensing authority", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:light transport vehicle", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:locomotive", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:motor cab", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:motor car", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:motor cycle", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:motor vehicle", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"24/a", .inForce⟩, ⟨"24/b", .inForce⟩, ⟨"24/c", .inForce⟩, ⟨"24/c/i", .inForce⟩, ⟨"24/c/ii", .inForce⟩, ⟨"24/c/iii", .inForce⟩, ⟨"24/c/iv", .inForce⟩, ⟨"24/c/v", .inForce⟩, ⟨"24/prov", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:permit", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:private carrier", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:public carrier", .inForce⟩, ⟨"29", .inForce⟩, ⟨"def:public highway", .inForce⟩, ⟨"30", .inForce⟩, ⟨"def:public place", .inForce⟩, ⟨"31", .inForce⟩, ⟨"def:public service vehicle", .inForce⟩, ⟨"32", .inForce⟩, ⟨"def:registered axle weight", .inForce⟩, ⟨"33", .inForce⟩, ⟨"def:registered laden weight", .inForce⟩, ⟨"34", .inForce⟩, ⟨"def:registering authority", .inForce⟩, ⟨"35", .inForce⟩, ⟨"def:school bus", .inForce⟩, ⟨"36", .inForce⟩, ⟨"def:semi-trailer", .inForce⟩, ⟨"37", .inForce⟩, ⟨"def:stage carriage", .inForce⟩, ⟨"38", .inForce⟩, ⟨"39", .inForce⟩, ⟨"def:tractor", .inForce⟩, ⟨"40", .inForce⟩, ⟨"def:traffic signs", .inForce⟩, ⟨"41", .inForce⟩, ⟨"def:trailer", .inForce⟩, ⟨"42", .inForce⟩, ⟨"def:transport vehicle", .inForce⟩, ⟨"43", .inForce⟩, ⟨"def:unladen weight", .inForce⟩, ⟨"44", .inForce⟩, ⟨"def:weight", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_739_sections_1 : List Section :=
  [⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32A", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/ee", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/ii/a", .inForce⟩, ⟨"6/ii/b", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"6/iv", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47A", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/c/vi", .inForce⟩, ⟨"1/c/vii", .inForce⟩, ⟨"1/c/viii", .inForce⟩, ⟨"1/c/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩]
def instr_739_sections_2 : List Section :=
  [⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩, ⟨"6", .omitted⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "65", .omitted, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "67A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "67C", .inForce, []⟩,
   ⟨"body", "67D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "67E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67F", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67G", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"2/xxxii", .inForce⟩, ⟨"2/xxxiii", .inForce⟩, ⟨"2/xxxiv", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/iii", .inForce⟩, ⟨"7/iv", .inForce⟩, ⟨"7A", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "89A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, []⟩]
def instr_739_sections_3 : List Section :=
  [⟨"body", "94", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "101A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "111A", .inForce, []⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "112AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "116A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "sectionI", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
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
   ⟨"sch2", "sectionI/k", .inForce, []⟩,
   ⟨"sch2", "sectionII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/3", .inForce, []⟩,
   ⟨"sch2", "sectionII/4", .inForce, []⟩,
   ⟨"sch2", "sectionII/4A", .inForce, []⟩,
   ⟨"sch2", "sectionII/5", .inForce, []⟩,
   ⟨"sch2", "sectionII/6", .inForce, []⟩,
   ⟨"sch2", "sectionII/7", .inForce, []⟩,
   ⟨"sch2", "sectionIII", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"sch2", "sectionIII/a", .inForce, []⟩,
   ⟨"sch2", "sectionIII/b", .inForce, []⟩,
   ⟨"sch2", "sectionIII/c", .inForce, []⟩,
   ⟨"sch2", "sectionIII/d", .inForce, []⟩,
   ⟨"sch2", "sectionIII/e", .inForce, []⟩,
   ⟨"sch2", "sectionIII/f", .inForce, []⟩,
   ⟨"sch2", "sectionIII/g", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, []⟩,
   ⟨"sch3", "7", .inForce, []⟩,
   ⟨"sch3", "8", .inForce, []⟩,
   ⟨"sch7", "1", .inForce, []⟩,
   ⟨"sch7", "2", .inForce, []⟩,
   ⟨"sch7", "3", .inForce, []⟩,
   ⟨"sch7", "4", .inForce, []⟩,
   ⟨"sch7", "5", .inForce, []⟩,
   ⟨"sch7", "6", .inForce, []⟩,
   ⟨"sch7", "7", .inForce, []⟩,
   ⟨"sch7", "8", .inForce, []⟩,
   ⟨"sch7", "9", .inForce, []⟩,
   ⟨"sch7", "10", .inForce, []⟩,
   ⟨"sch7", "11", .inForce, []⟩,
   ⟨"sch7", "12", .inForce, []⟩,
   ⟨"sch7", "13", .inForce, []⟩,
   ⟨"sch7", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch7", "15", .inForce, []⟩,
   ⟨"sch7", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch7", "17", .inForce, []⟩,
   ⟨"sch7", "18", .inForce, []⟩,
   ⟨"sch7", "19", .inForce, []⟩,
   ⟨"sch7", "20", .inForce, [⟨"expl", .inForce⟩]⟩,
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
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch3", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩]
def instr_739_sections_4 : List Section :=
  [⟨"sch3", "partI/6", .inForce, []⟩,
   ⟨"sch3", "partI/7", .inForce, []⟩,
   ⟨"sch3", "partI/8", .inForce, []⟩,
   ⟨"sch3", "partI/9", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/6", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/6", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/6", .inForce, []⟩,
   ⟨"sch3", "partI/7", .inForce, []⟩,
   ⟨"sch3", "partI/8", .inForce, []⟩,
   ⟨"sch3", "partI/9", .inForce, []⟩,
   ⟨"sch3", "partI/10", .inForce, []⟩,
   ⟨"sch3", "partI/11", .inForce, []⟩,
   ⟨"sch3", "partI/12", .inForce, []⟩,
   ⟨"sch3", "partI/13", .inForce, []⟩,
   ⟨"sch3", "partII", .inForce, []⟩,
   ⟨"sch3", "partIII", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch3", "partIII/a", .inForce, []⟩,
   ⟨"sch3", "partIII/b", .inForce, []⟩,
   ⟨"sch3", "partIII/c", .inForce, []⟩,
   ⟨"sch3", "partIII/d", .inForce, []⟩,
   ⟨"sch3", "partIII/e", .inForce, []⟩,
   ⟨"sch4", "partA", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch4", "partA/2", .inForce, []⟩,
   ⟨"sch4", "partA/3", .inForce, []⟩,
   ⟨"sch4", "partA/4", .inForce, []⟩,
   ⟨"sch4", "partB", .inForce, []⟩,
   ⟨"sch4", "partC", .inForce, []⟩,
   ⟨"sch5", "partA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"sch5", "partA/1", .inForce, []⟩,
   ⟨"sch5", "partA/2", .inForce, []⟩,
   ⟨"sch5", "partA/3", .inForce, []⟩,
   ⟨"sch5", "partA/4", .inForce, []⟩,
   ⟨"sch5", "partA/5", .inForce, []⟩,
   ⟨"sch5", "partA/6", .inForce, []⟩,
   ⟨"sch5", "partA/7", .inForce, []⟩,
   ⟨"sch5", "partA/8", .inForce, []⟩,
   ⟨"sch5", "partA/9", .inForce, []⟩,
   ⟨"sch5", "partB", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/g", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"sch5", "partB/1", .inForce, []⟩,
   ⟨"sch5", "partB/2", .inForce, []⟩,
   ⟨"sch5", "partB/3", .inForce, []⟩,
   ⟨"sch5", "partB/4", .inForce, []⟩,
   ⟨"sch5", "partB/5", .inForce, []⟩,
   ⟨"sch5", "partB/6", .inForce, []⟩,
   ⟨"sch5", "partB/7", .inForce, []⟩,
   ⟨"sch5", "partB/8", .inForce, []⟩,
   ⟨"sch5", "partB/9", .inForce, []⟩,
   ⟨"sch5", "partB/10", .inForce, [⟨"g", .inForce⟩]⟩,
   ⟨"sch5", "partB/11", .inForce, []⟩,
   ⟨"sch5", "partB/12", .inForce, []⟩,
   ⟨"sch5", "partB/13", .inForce, []⟩,
   ⟨"sch5", "partB/14", .inForce, []⟩,
   ⟨"sch8", "1", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch8", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch8", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch8", "4", .inForce, []⟩,
   ⟨"sch9", "partI", .inForce, [⟨"131", .inForce⟩]⟩,
   ⟨"sch9", "partI/131", .inForce, []⟩,
   ⟨"sch10", "1", .inForce, []⟩,
   ⟨"sch10", "2", .inForce, []⟩,
   ⟨"sch10", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch10", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch10", "5", .inForce, []⟩,
   ⟨"sch10", "6", .inForce, []⟩,
   ⟨"sch10", "7", .inForce, []⟩,
   ⟨"sch10", "8", .inForce, []⟩,
   ⟨"sch10", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"sch11", "1", .inForce, []⟩,
   ⟨"sch11", "2", .inForce, []⟩,
   ⟨"sch11", "3", .inForce, []⟩,
   ⟨"sch11", "4", .inForce, []⟩,
   ⟨"sch11", "5", .inForce, []⟩]
def instr_739_sections_5 : List Section :=
  [⟨"sch12", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩, ⟨"37", .inForce⟩, ⟨"38", .inForce⟩, ⟨"39", .inForce⟩, ⟨"40", .inForce⟩, ⟨"41", .inForce⟩, ⟨"42", .inForce⟩, ⟨"43", .inForce⟩, ⟨"44", .inForce⟩, ⟨"45", .inForce⟩, ⟨"46", .inForce⟩, ⟨"47", .inForce⟩, ⟨"48", .inForce⟩, ⟨"49", .inForce⟩, ⟨"50", .inForce⟩, ⟨"51", .inForce⟩, ⟨"52", .inForce⟩, ⟨"53", .inForce⟩, ⟨"54", .inForce⟩, ⟨"55", .inForce⟩, ⟨"56", .inForce⟩, ⟨"57", .inForce⟩, ⟨"58", .inForce⟩, ⟨"59", .inForce⟩, ⟨"60", .inForce⟩, ⟨"61", .inForce⟩, ⟨"62", .inForce⟩, ⟨"63", .inForce⟩, ⟨"64", .inForce⟩, ⟨"65", .inForce⟩, ⟨"66", .inForce⟩, ⟨"67", .inForce⟩, ⟨"68", .inForce⟩, ⟨"69", .inForce⟩, ⟨"70", .inForce⟩, ⟨"71", .inForce⟩]⟩,
   ⟨"sch12", "partI/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch12", "partI/1", .inForce, []⟩,
   ⟨"sch12", "partI/2", .inForce, []⟩,
   ⟨"sch12", "partI/3", .inForce, []⟩,
   ⟨"sch12", "partI/4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch12", "partI/5", .inForce, []⟩,
   ⟨"sch12", "partI/6", .inForce, []⟩,
   ⟨"sch12", "partI/7", .inForce, []⟩,
   ⟨"sch12", "partI/8", .inForce, []⟩,
   ⟨"sch12", "partI/9", .inForce, []⟩,
   ⟨"sch12", "partI/10", .inForce, []⟩,
   ⟨"sch12", "partI/11", .inForce, []⟩,
   ⟨"sch12", "partI/12", .inForce, []⟩,
   ⟨"sch12", "partI/13", .inForce, []⟩,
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
   ⟨"sch12", "partI/43", .inForce, []⟩,
   ⟨"sch12", "partI/44", .inForce, []⟩,
   ⟨"sch12", "partI/45", .inForce, []⟩,
   ⟨"sch12", "partI/46", .inForce, []⟩,
   ⟨"sch12", "partI/47", .inForce, []⟩,
   ⟨"sch12", "partI/48", .inForce, []⟩,
   ⟨"sch12", "partI/49", .inForce, []⟩,
   ⟨"sch12", "partI/50", .inForce, []⟩,
   ⟨"sch12", "partI/51", .inForce, []⟩,
   ⟨"sch12", "partI/52", .inForce, []⟩,
   ⟨"sch12", "partI/53", .inForce, []⟩,
   ⟨"sch12", "partI/54", .inForce, []⟩,
   ⟨"sch12", "partI/55", .inForce, []⟩,
   ⟨"sch12", "partI/56", .inForce, []⟩,
   ⟨"sch12", "partI/57", .inForce, []⟩,
   ⟨"sch12", "partI/58", .inForce, []⟩,
   ⟨"sch12", "partI/59", .inForce, []⟩,
   ⟨"sch12", "partI/60", .inForce, []⟩,
   ⟨"sch12", "partI/61", .inForce, []⟩,
   ⟨"sch12", "partI/62", .inForce, []⟩,
   ⟨"sch12", "partI/63", .inForce, []⟩,
   ⟨"sch12", "partI/64", .inForce, []⟩,
   ⟨"sch12", "partI/65", .inForce, []⟩,
   ⟨"sch12", "partI/66", .inForce, []⟩,
   ⟨"sch12", "partI/67", .inForce, []⟩,
   ⟨"sch12", "partI/68", .inForce, []⟩,
   ⟨"sch12", "partI/69", .inForce, []⟩,
   ⟨"sch12", "partI/70", .inForce, []⟩,
   ⟨"sch12", "partI/71", .inForce, []⟩,
   ⟨"sch14", "1", .inForce, []⟩,
   ⟨"sch14", "125", .inForce, []⟩,
   ⟨"sch14", "2", .inForce, []⟩,
   ⟨"sch14", "3", .inForce, []⟩,
   ⟨"sch14", "4", .inForce, []⟩,
   ⟨"sch14", "5", .inForce, []⟩,
   ⟨"sch14", "6", .inForce, []⟩,
   ⟨"sch14", "7", .inForce, []⟩,
   ⟨"sch14", "8", .inForce, []⟩]
def instr_739_sections : List Section :=
  instr_739_sections_0 ++ (instr_739_sections_1 ++ (instr_739_sections_2 ++ (instr_739_sections_3 ++ (instr_739_sections_4 ++ (instr_739_sections_5)))))
def instr_739_defs : List String :=
  ["ambulance", "axle weight", "Corporation", "certificate of registration", "contract carriage", "delivery van", "driver", "emergency vehicle", "fares", "goods", "goods vehicle", "Government", "heavy transport vehicle", "intersection", "invalid carriage", "licence", "licensing authority", "light transport vehicle", "locomotive", "motor cab", "motor car", "motor cycle", "motor vehicle", "owner", "permit", "prescribed", "private carrier", "public carrier", "public highway", "public place", "public service vehicle", "registered axle weight", "registered laden weight", "registering authority", "school bus", "semi-trailer", "stage carriage", "tractor", "traffic signs", "trailer", "transport vehicle", "unladen weight", "weight"]
def instr_739_internalRefs_0 : List InternalRef :=
  [⟨"body:2", "70", "", 79, 19, "body"⟩, ⟨"body:2", "44", "2", 45, 2, "body"⟩, ⟨"body:4", "4", "2/a", 3, 6, "body"⟩, ⟨"body:4", "4", "2/a", 3, 6, "body"⟩, ⟨"body:4", "4", "2/a", 3, 6, "body"⟩, ⟨"body:4", "4", "2/b", 3, 7, "body"⟩, ⟨"body:5", "3", "", 2, 3, "body"⟩, ⟨"body:5", "4", "", 3, 10, "body"⟩, ⟨"body:7", "4", "", 3, 10, "body"⟩, ⟨"body:7", "4", "", 3, 10, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩, ⟨"body:8", "15", "", 15, 4, "body"⟩, ⟨"body:8", "7", "4", 6, 3, "body"⟩, ⟨"body:9", "8", "", 8, 13, "body"⟩, ⟨"body:9", "7", "", 6, 19, "body"⟩, ⟨"body:12", "7", "", 6, 19, "body"⟩, ⟨"body:12", "7", "5", 6, 4, "body"⟩, ⟨"body:13", "11", "", 11, 0, "body"⟩, ⟨"body:13", "12", "", 12, 8, "body"⟩, ⟨"body:14", "14", "3", 14, 2, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:16", "18", "1", 18, 0, "body"⟩, ⟨"body:16", "16", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 17, 0, "body"⟩, ⟨"body:17", "17", "1", 17, 0, "body"⟩, ⟨"body:17", "17", "1", 17, 0, "body"⟩, ⟨"body:18", "98", "", 108, 4, "body"⟩, ⟨"body:18", "99", "", 109, 2, "body"⟩, ⟨"body:18", "100", "", 110, 0, "body"⟩, ⟨"body:18", "92", "1/c", 102, 3, "body"⟩, ⟨"body:18", "94", "", 104, 4, "body"⟩, ⟨"body:18", "101", "", 111, 0, "body"⟩, ⟨"body:18", "103", "", 114, 0, "body"⟩, ⟨"body:18", "106", "", 117, 3, "body"⟩, ⟨"body:18", "101", "", 111, 0, "body"⟩, ⟨"body:18", "18", "4/a", 18, 5, "body"⟩, ⟨"body:18", "18", "4/b", 18, 6, "body"⟩, ⟨"body:18", "18", "4/c", 18, 7, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:19", "18", "", 18, 11, "body"⟩, ⟨"body:20", "19", "3", 19, 2, "body"⟩, ⟨"body:21", "97", "", 107, 0, "body"⟩, ⟨"body:22", "7", "3", 6, 2, "body"⟩, ⟨"body:22", "13", "1", 13, 0, "body"⟩, ⟨"body:23", "24", "", 24, 2, "body"⟩, ⟨"body:23", "26", "", 26, 2, "body"⟩, ⟨"body:23", "40", "", 41, 5, "body"⟩, ⟨"body:23", "41", "", 42, 2, "body"⟩, ⟨"body:24", "26", "", 26, 2, "body"⟩, ⟨"body:24", "40", "", 41, 5, "body"⟩, ⟨"body:24", "41", "", 42, 2, "body"⟩, ⟨"body:24", "43", "", 44, 16, "body"⟩, ⟨"body:26", "24", "", 24, 2, "body"⟩, ⟨"body:29", "30", "", 30, 3, "body"⟩, ⟨"body:29", "29", "1", 29, 0, "body"⟩, ⟨"body:30", "29", "1", 29, 0, "body"⟩, ⟨"body:30", "25", "", 25, 6, "body"⟩, ⟨"body:30", "43", "", 44, 16, "body"⟩, ⟨"body:30", "30", "1", 30, 0, "body"⟩, ⟨"body:31", "31", "1", 31, 0, "body"⟩, ⟨"body:34", "44", "", 45, 16, "body"⟩, ⟨"body:34", "34", "1", 35, 0, "body"⟩, ⟨"body:34", "34", "1", 35, 0, "body"⟩, ⟨"body:34", "34", "4", 35, 12, "body"⟩, ⟨"body:34", "34", "4", 35, 12, "body"⟩, ⟨"body:35", "31", "", 31, 3, "body"⟩, ⟨"body:35", "32", "", 32, 2, "body"⟩, ⟨"body:35", "33", "", 34, 3, "body"⟩, ⟨"body:35", "34", "", 35, 15, "body"⟩, ⟨"body:35", "35", "6", 36, 5, "body"⟩, ⟨"body:36", "28", "", 28, 8, "body"⟩, ⟨"body:36", "39", "1", 40, 0, "body"⟩, ⟨"body:36", "34", "", 35, 15, "body"⟩, ⟨"body:36", "35", "", 36, 7, "body"⟩, ⟨"body:36", "39", "3", 40, 4, "body"⟩, ⟨"body:37", "37", "1", 38, 0, "body"⟩, ⟨"body:39", "40", "", 41, 5, "body"⟩, ⟨"body:39", "23", "", 23, 3, "body"⟩, ⟨"body:39", "60", "1/a", 62, 1, "body"⟩, ⟨"body:39", "39", "3", 40, 4, "body"⟩, ⟨"body:40", "24", "", 24, 2, "body"⟩, ⟨"body:40", "40", "1", 41, 0, "body"⟩, ⟨"body:40", "40", "1", 41, 0, "body"⟩, ⟨"body:40", "40", "1", 41, 0, "body"⟩, ⟨"body:43", "38", "", 39, 4, "body"⟩, ⟨"body:43", "39", "", 40, 5, "body"⟩, ⟨"body:44", "69", "", 78, 36, "body"⟩, ⟨"body:44", "44", "1", 45, 0, "body"⟩, ⟨"body:44", "44", "3", 45, 6, "body"⟩, ⟨"body:44", "44", "1", 45, 0, "body"⟩, ⟨"body:45", "70", "", 79, 19, "body"⟩, ⟨"body:45", "45", "1", 46, 0, "body"⟩, ⟨"body:46", "69", "", 78, 36, "body"⟩, ⟨"body:46", "46", "6", 47, 9, "body"⟩, ⟨"body:46", "46", "2", 47, 4, "body"⟩, ⟨"body:46", "46", "2", 47, 4, "body"⟩, ⟨"body:47", "47", "1", 48, 0, "body"⟩, ⟨"body:49", "48", "", 50, 7, "body"⟩, ⟨"body:49", "67", "", 69, 5, "body"⟩, ⟨"body:53", "52", "", 54, 0, "body"⟩, ⟨"body:53", "69", "", 78, 36, "body"⟩, ⟨"body:53", "51", "", 53, 5, "body"⟩, ⟨"body:55", "54", "", 56, 4, "body"⟩, ⟨"body:55", "65", "", 67, 0, "body"⟩, ⟨"body:57", "56", "", 58, 0, "body"⟩, ⟨"body:57", "65", "", 67, 0, "body"⟩, ⟨"body:60", "64", "", 66, 2, "body"⟩, ⟨"body:60", "60", "1", 62, 0, "body"⟩, ⟨"body:61", "62", "", 64, 11, "body"⟩, ⟨"body:61", "45", "", 46, 12, "body"⟩, ⟨"body:61", "76", "", 85, 7, "body"⟩, ⟨"body:62", "61", "3", 63, 2, "body"⟩, ⟨"body:64", "64", "1", 66, 0, "body"⟩, ⟨"body:66", "45", "2", 46, 8, "body"⟩, ⟨"body:67", "67", "1", 69, 0, "body"⟩, ⟨"body:67A", "67", "", 69, 5, "body"⟩, ⟨"body:67B", "67", "", 69, 5, "body"⟩, ⟨"body:67B", "67B", "1", 71, 0, "body"⟩, ⟨"body:67C", "67B", "", 71, 7, "body"⟩, ⟨"body:67C", "67", "", 69, 5, "body"⟩, ⟨"body:67D", "67C", "", 72, 0, "body"⟩, ⟨"body:67E", "67E", "2", 74, 1, "body"⟩, ⟨"body:67E", "67E", "1", 74, 0, "body"⟩, ⟨"body:67F", "49", "", 51, 5, "body"⟩, ⟨"body:67F", "49", "", 51, 5, "body"⟩, ⟨"body:67F", "49", "", 51, 5, "body"⟩, ⟨"body:67F", "49", "", 51, 5, "body"⟩, ⟨"body:67F", "67F", "1/b", 75, 3, "body"⟩, ⟨"body:67F", "67F", "1/a", 75, 1, "body"⟩, ⟨"body:70", "70", "1", 79, 0, "body"⟩, ⟨"body:70", "70", "1", 79, 0, "body"⟩, ⟨"body:70", "70", "1", 79, 0, "body"⟩, ⟨"body:72", "72", "3", 81, 2, "body"⟩, ⟨"body:75", "79", "", 88, 5, "body"⟩, ⟨"body:75", "40", "", 41, 5, "body"⟩, ⟨"body:76", "76", "2", 85, 1, "body"⟩, ⟨"body:76", "76", "3", 85, 2, "body"⟩, ⟨"body:77", "76", "", 85, 7, "body"⟩, ⟨"body:77", "76", "", 85, 7, "body"⟩, ⟨"body:78", "79", "", 88, 5, "body"⟩, ⟨"body:79", "79", "1", 88, 0, "body"⟩, ⟨"body:82", "79", "1", 88, 0, "body"⟩, ⟨"body:90", "39", "", 40, 5, "body"⟩, ⟨"body:90", "44", "", 45, 16, "body"⟩, ⟨"body:90", "39", "", 40, 5, "body"⟩, ⟨"body:91", "91", "1", 101, 0, "body"⟩, ⟨"body:91", "91", "1", 101, 0, "body"⟩, ⟨"body:92", "99", "", 109, 2, "body"⟩, ⟨"body:97", "10", "2", 10, 1, "body"⟩, ⟨"body:98", "75", "", 84, 4, "body"⟩, ⟨"body:98", "75", "", 84, 4, "body"⟩, ⟨"body:98", "75", "", 84, 4, "body"⟩, ⟨"body:98", "98", "1", 108, 0, "body"⟩, ⟨"body:98", "98", "2", 108, 1, "body"⟩, ⟨"body:99", "99", "1", 109, 0, "body"⟩, ⟨"body:101A", "101A", "1", 112, 0, "body"⟩, ⟨"body:102", "99", "", 109, 2, "body"⟩, ⟨"body:102", "100", "", 110, 0, "body"⟩, ⟨"body:102", "101", "", 111, 0, "body"⟩, ⟨"body:106", "44", "1", 45, 0, "body"⟩, ⟨"body:107", "78", "", 87, 1, "body"⟩, ⟨"body:108", "92", "1/c", 102, 3, "body"⟩, ⟨"body:108", "94", "", 104, 4, "body"⟩, ⟨"body:111A", "74", "", 83, 17, "body"⟩, ⟨"body:112AA", "112AA", "1", 125, 0, "body"⟩, ⟨"body:113", "99", "", 109, 2, "body"⟩, ⟨"body:113", "100", "", 110, 0, "body"⟩, ⟨"body:113", "110", "", 121, 0, "body"⟩, ⟨"body:113", "100", "", 110, 0, "body"⟩, ⟨"body:114", "114", "3", 127, 2, "body"⟩, ⟨"body:114", "114", "2", 127, 1, "body"⟩, ⟨"body:115", "23", "1", 23, 0, "body"⟩, ⟨"body:115", "44", "1", 45, 0, "body"⟩, ⟨"body:116", "116", "1", 129, 0, "body"⟩, ⟨"body:116", "116", "2", 129, 3, "body"⟩, ⟨"body:116A", "116A", "1", 130, 0, "body"⟩, ⟨"body:116A", "116A", "2", 130, 1, "body"⟩, ⟨"body:116A", "116A", "3", 130, 5, "body"⟩, ⟨"body:117", "99", "", 109, 2, "body"⟩, ⟨"body:121", "36", "1", 37, 0, "body"⟩, ⟨"body:121", "66", "", 68, 14, "body"⟩, ⟨"sch5:partA/1", "19", "", 19, 4, "body"⟩, ⟨"sch5:partA/2", "92", "", 102, 6, "body"⟩, ⟨"sch5:partA/3", "97", "", 107, 0, "body"⟩, ⟨"sch5:partA/4", "99", "", 109, 2, "body"⟩, ⟨"sch5:partA/5", "100", "", 110, 0, "body"⟩, ⟨"sch5:partA/6", "99", "", 109, 2, "body"⟩, ⟨"sch5:partA/6", "100", "", 110, 0, "body"⟩, ⟨"sch5:partA/7", "103", "", 114, 0, "body"⟩, ⟨"sch5:partB/1", "3", "", 2, 3, "body"⟩, ⟨"sch5:partB/2", "6", "", 5, 0, "body"⟩, ⟨"sch5:partB/3", "98", "", 108, 4, "body"⟩, ⟨"sch5:partB/4", "101", "", 111, 0, "body"⟩, ⟨"sch5:partB/5", "98", "", 108, 4, "body"⟩, ⟨"sch5:partB/5", "101", "", 111, 0, "body"⟩, ⟨"sch5:partB/6", "90", "", 100, 4, "body"⟩, ⟨"sch5:partB/7", "92", "", 102, 6, "body"⟩, ⟨"sch5:partB/8", "23", "", 23, 3, "body"⟩, ⟨"sch5:partB/9", "39", "", 40, 5, "body"⟩]
def instr_739_internalRefs_1 : List InternalRef :=
  [⟨"sch5:partB/10", "74", "2/g", 83, 8, "body"⟩, ⟨"sch5:partB/11", "107", "", 118, 0, "body"⟩, ⟨"sch5:partB/12", "77", "", 86, 0, "body"⟩, ⟨"sch5:partB/13", "104", "", 115, 0, "body"⟩, ⟨"sch5:partB/14", "44", "", 45, 16, "body"⟩, ⟨"sch12:partI/71", "50", "", 52, 13, "body"⟩, ⟨"sch12:partI/71", "53", "", 55, 17, "body"⟩, ⟨"sch12:partI/71", "67", "", 69, 5, "body"⟩]
def instr_739_internalRefs : List InternalRef :=
  instr_739_internalRefs_0 ++ (instr_739_internalRefs_1)
def instr_739_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "ACT-XXI-1860", 494), ("body:24", "ACT-IV-1939", 85), ("body:25", "Provincial Motor Vehicle (Amendment) Ordinance 1981", 962), ("body:34", "ACT-XXXII-1958", 609), ("body:45", "West Pakistan General Clauses Act, 1956", 962), ("body:67", "ACT-IV-1939", 85), ("body:67D", "ACT-V-1898", 164), ("body:70", "ACT-XLV-1860", 399), ("body:70", "ACT-XLV-1860", 399), ("body:75", "ACT-V-1938", 170), ("body:114", "Pakistan Penal Code", 962), ("body:120", "ACT-XLV-1860", 399), ("sch14:1", "ACT-IV-1939", 85), ("sch14:5", "Province (Amendment) Act, 1953", 962)]
def instr_739_defRefs : List (String × String × Nat) :=
  []
def instr_739 : Instr :=
  { code := "ORD-XIX-1965",
    title := "Provincial Motor Vehicles Ordinance, 1965",
    year := 1965,
    sections := instr_739_sections,
    defs := instr_739_defs,
    internalRefs := instr_739_internalRefs,
    externalRefs := instr_739_externalRefs,
    defRefs := instr_739_defRefs }
def instr_739_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_739_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_739_sections, [], instr_739_internalRefs_0, [], []⟩ = instr_739_missing_sec_expected_0 := by decide +kernel
def instr_739_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_739_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_739_sections, [], instr_739_internalRefs_1, [], []⟩ = instr_739_missing_sec_expected_1 := by decide +kernel
theorem instr_739_missing_sec : internalMissingSectionFaults instr_739 = instr_739_missing_sec_expected_0 ++ (instr_739_missing_sec_expected_1) :=
  ((splitMissingSection instr_739 instr_739_sections instr_739_internalRefs_0 (instr_739_internalRefs_1) rfl rfl).trans
    (appEq instr_739_missing_sec_0 instr_739_missing_sec_1))
def instr_739_omitted_sec_expected_0 : List (String × String) :=
  [("body:55", "65"), ("body:57", "65")]
theorem instr_739_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_739_sections, [], instr_739_internalRefs_0, [], []⟩ = instr_739_omitted_sec_expected_0 := by decide +kernel
def instr_739_omitted_sec_expected_1 : List (String × String) :=
  []
theorem instr_739_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_739_sections, [], instr_739_internalRefs_1, [], []⟩ = instr_739_omitted_sec_expected_1 := by decide +kernel
theorem instr_739_omitted_sec : internalOmittedSectionFaults instr_739 = instr_739_omitted_sec_expected_0 ++ (instr_739_omitted_sec_expected_1) :=
  ((splitOmittedSection instr_739 instr_739_sections instr_739_internalRefs_0 (instr_739_internalRefs_1) rfl rfl).trans
    (appEq instr_739_omitted_sec_0 instr_739_omitted_sec_1))
def instr_739_missing_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_739_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_739_sections, [], instr_739_internalRefs_0, [], []⟩ = instr_739_missing_sub_expected_0 := by decide +kernel
def instr_739_missing_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_739_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_739_sections, [], instr_739_internalRefs_1, [], []⟩ = instr_739_missing_sub_expected_1 := by decide +kernel
theorem instr_739_missing_sub : internalMissingSubFaults instr_739 = instr_739_missing_sub_expected_0 ++ (instr_739_missing_sub_expected_1) :=
  ((splitMissingSub instr_739 instr_739_sections instr_739_internalRefs_0 (instr_739_internalRefs_1) rfl rfl).trans
    (appEq instr_739_missing_sub_0 instr_739_missing_sub_1))
def instr_739_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_739_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_739_sections, [], instr_739_internalRefs_0, [], []⟩ = instr_739_omitted_sub_expected_0 := by decide +kernel
def instr_739_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_739_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_739_sections, [], instr_739_internalRefs_1, [], []⟩ = instr_739_omitted_sub_expected_1 := by decide +kernel
theorem instr_739_omitted_sub : internalOmittedSubFaults instr_739 = instr_739_omitted_sub_expected_0 ++ (instr_739_omitted_sub_expected_1) :=
  ((splitOmittedSub instr_739 instr_739_sections instr_739_internalRefs_0 (instr_739_internalRefs_1) rfl rfl).trans
    (appEq instr_739_omitted_sub_0 instr_739_omitted_sub_1))
theorem instr_739_external : externalFaults statuteIndex statuteIndexTree instr_739 = [("body:2", "Companies Act, 1913"), ("body:25", "Provincial Motor Vehicle (Amendment) Ordinance 1981"), ("body:45", "West Pakistan General Clauses Act, 1956"), ("body:114", "Pakistan Penal Code"), ("sch14:5", "Province (Amendment) Act, 1953")] := by decide +kernel
theorem instr_739_defrefs : defRefFaults instr_739 = [] := by decide +kernel
theorem instr_739_dup_secs : duplicateSectionKeys instr_739 = ["sch2:1", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/4", "sch3:partI/5", "sch3:partI/6", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/4", "sch3:partI/5", "sch3:partI/1", "sch3:partI/2", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/4", "sch3:partI/5", "sch3:partI/1", "sch3:partI/2", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/4", "sch3:partI/5", "sch3:partI/6", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/4", "sch3:partI/5", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/4", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/4", "sch3:partI/1", "sch3:partI/2", "sch3:partI/3", "sch3:partI/4", "sch3:partI/5", "sch3:partI/6", "sch3:partI/7", "sch3:partI/8", "sch3:partI/9", "sch8:1", "sch8:2", "sch8:3", "sch8:4", "sch12:partI/1"] := by decide +kernel
def instr_739_dup_subs_expected_0 : List (String × String) := []
theorem instr_739_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_739_sections_0, [], [], [], []⟩ = instr_739_dup_subs_expected_0 := by decide +kernel
def instr_739_dup_subs_expected_1 : List (String × String) := [("body:45", "1/b/i"), ("body:45", "1/b/ii")]
theorem instr_739_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_739_sections_1, [], [], [], []⟩ = instr_739_dup_subs_expected_1 := by decide +kernel
def instr_739_dup_subs_expected_2 : List (String × String) := []
theorem instr_739_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_739_sections_2, [], [], [], []⟩ = instr_739_dup_subs_expected_2 := by decide +kernel
def instr_739_dup_subs_expected_3 : List (String × String) := [("body:117", "a"), ("body:117", "b")]
theorem instr_739_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_739_sections_3, [], [], [], []⟩ = instr_739_dup_subs_expected_3 := by decide +kernel
def instr_739_dup_subs_expected_4 : List (String × String) := []
theorem instr_739_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_739_sections_4, [], [], [], []⟩ = instr_739_dup_subs_expected_4 := by decide +kernel
def instr_739_dup_subs_expected_5 : List (String × String) := []
theorem instr_739_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_739_sections_5, [], [], [], []⟩ = instr_739_dup_subs_expected_5 := by decide +kernel
theorem instr_739_dup_subs : duplicateSubPaths instr_739 = instr_739_dup_subs_expected_0 ++ (instr_739_dup_subs_expected_1 ++ (instr_739_dup_subs_expected_2 ++ (instr_739_dup_subs_expected_3 ++ (instr_739_dup_subs_expected_4 ++ (instr_739_dup_subs_expected_5))))) := ((splitDupSub instr_739_sections_0 (instr_739_sections_1 ++ (instr_739_sections_2 ++ (instr_739_sections_3 ++ (instr_739_sections_4 ++ (instr_739_sections_5)))))).trans (appEq instr_739_dup_subs_0 ((splitDupSub instr_739_sections_1 (instr_739_sections_2 ++ (instr_739_sections_3 ++ (instr_739_sections_4 ++ (instr_739_sections_5))))).trans (appEq instr_739_dup_subs_1 ((splitDupSub instr_739_sections_2 (instr_739_sections_3 ++ (instr_739_sections_4 ++ (instr_739_sections_5)))).trans (appEq instr_739_dup_subs_2 ((splitDupSub instr_739_sections_3 (instr_739_sections_4 ++ (instr_739_sections_5))).trans (appEq instr_739_dup_subs_3 ((splitDupSub instr_739_sections_4 (instr_739_sections_5)).trans (appEq instr_739_dup_subs_4 instr_739_dup_subs_5))))))))))
theorem instr_739_body_gaps : bodySectionGaps instr_739 = [] := by decide +kernel

-- ACT-XXXII-1974: Provincial Service Tribunals (Extension of Provisions of the Constitution) Act, 1974
def instr_740_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_740_defs : List String :=
  []
def instr_740_internalRefs : List InternalRef :=
  []
def instr_740_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_740_defRefs : List (String × String × Nat) :=
  []
def instr_740 : Instr :=
  { code := "ACT-XXXII-1974",
    title := "Provincial Service Tribunals (Extension of Provisions of the Constitution) Act, 1974",
    year := 1974,
    sections := instr_740_sections,
    defs := instr_740_defs,
    internalRefs := instr_740_internalRefs,
    externalRefs := instr_740_externalRefs,
    defRefs := instr_740_defRefs }
theorem instr_740_missing_sec : internalMissingSectionFaults instr_740 = [] := by decide +kernel
theorem instr_740_omitted_sec : internalOmittedSectionFaults instr_740 = [] := by decide +kernel
theorem instr_740_missing_sub : internalMissingSubFaults instr_740 = [] := by decide +kernel
theorem instr_740_omitted_sub : internalOmittedSubFaults instr_740 = [] := by decide +kernel
theorem instr_740_external : externalFaults statuteIndex statuteIndexTree instr_740 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_740_defrefs : defRefFaults instr_740 = [] := by decide +kernel
theorem instr_740_dup_secs : duplicateSectionKeys instr_740 = [] := by decide +kernel
theorem instr_740_dup_subs : duplicateSubPaths instr_740 = [] := by decide +kernel
theorem instr_740_body_gaps : bodySectionGaps instr_740 = [] := by decide +kernel

-- ACT-XVI-1931: Provisional Collection of Taxes Act, 1931
def instr_741_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"def:declared provision", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "6", .repealed, []⟩]
def instr_741_defs : List String :=
  ["declared provision"]
def instr_741_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "2/a", 3, 2, "body"⟩, ⟨"body:4", "4", "2/b", 3, 3, "body"⟩, ⟨"body:5", "4", "2/b", 3, 3, "body"⟩, ⟨"body:5", "4", "2/c", 3, 4, "body"⟩]
def instr_741_externalRefs : List (String × String × Nat) :=
  []
def instr_741_defRefs : List (String × String × Nat) :=
  []
def instr_741 : Instr :=
  { code := "ACT-XVI-1931",
    title := "Provisional Collection of Taxes Act, 1931",
    year := 1931,
    sections := instr_741_sections,
    defs := instr_741_defs,
    internalRefs := instr_741_internalRefs,
    externalRefs := instr_741_externalRefs,
    defRefs := instr_741_defRefs }
theorem instr_741_missing_sec : internalMissingSectionFaults instr_741 = [] := by decide +kernel
theorem instr_741_omitted_sec : internalOmittedSectionFaults instr_741 = [] := by decide +kernel
theorem instr_741_missing_sub : internalMissingSubFaults instr_741 = [] := by decide +kernel
theorem instr_741_omitted_sub : internalOmittedSubFaults instr_741 = [] := by decide +kernel
theorem instr_741_external : externalFaults statuteIndex statuteIndexTree instr_741 = [] := by decide +kernel
theorem instr_741_defrefs : defRefFaults instr_741 = [] := by decide +kernel
theorem instr_741_dup_secs : duplicateSectionKeys instr_741 = [] := by decide +kernel
theorem instr_741_dup_subs : duplicateSubPaths instr_741 = [] := by decide +kernel
theorem instr_741_body_gaps : bodySectionGaps instr_741 = [] := by decide +kernel

-- ACT-XII-1850: Public Accountants´ Default Act, 1850
def instr_742_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .repealed, []⟩]
def instr_742_defs : List String :=
  []
def instr_742_internalRefs : List InternalRef :=
  [⟨"body:3", "1", "", 0, 0, "body"⟩, ⟨"body:3", "2", "", 1, 0, "body"⟩, ⟨"body:3", "4", "", 3, 0, "body"⟩, ⟨"body:3", "5", "", 4, 0, "body"⟩]
def instr_742_externalRefs : List (String × String × Nat) :=
  []
def instr_742_defRefs : List (String × String × Nat) :=
  []
def instr_742 : Instr :=
  { code := "ACT-XII-1850",
    title := "Public Accountants´ Default Act, 1850",
    year := 1850,
    sections := instr_742_sections,
    defs := instr_742_defs,
    internalRefs := instr_742_internalRefs,
    externalRefs := instr_742_externalRefs,
    defRefs := instr_742_defRefs }
theorem instr_742_missing_sec : internalMissingSectionFaults instr_742 = [] := by decide +kernel
theorem instr_742_omitted_sec : internalOmittedSectionFaults instr_742 = [] := by decide +kernel
theorem instr_742_missing_sub : internalMissingSubFaults instr_742 = [] := by decide +kernel
theorem instr_742_omitted_sub : internalOmittedSubFaults instr_742 = [] := by decide +kernel
theorem instr_742_external : externalFaults statuteIndex statuteIndexTree instr_742 = [] := by decide +kernel
theorem instr_742_defrefs : defRefFaults instr_742 = [] := by decide +kernel
theorem instr_742_dup_secs : duplicateSectionKeys instr_742 = [] := by decide +kernel
theorem instr_742_dup_subs : duplicateSubPaths instr_742 = [] := by decide +kernel
theorem instr_742_body_gaps : bodySectionGaps instr_742 = [] := by decide +kernel

-- ACT-XVIII-1944: Public Debt, Act, 1944
def instr_743_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:the Bank", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Government security", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:promissory note", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .omitted⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩]
def instr_743_defs : List String :=
  ["the Bank", "Government security", "prescribed", "promissory note"]
def instr_743_internalRefs : List InternalRef :=
  [⟨"body:3", "5", "", 4, 4, "body"⟩, ⟨"body:5", "3", "", 2, 4, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "9", "", 8, 0, "body"⟩, ⟨"body:9", "7", "", 6, 1, "body"⟩, ⟨"body:11", "2", "2/a/iv", 1, 9, "body"⟩, ⟨"body:11", "2", "2/a/iv", 1, 9, "body"⟩, ⟨"body:11", "19", "", 18, 0, "body"⟩, ⟨"body:12", "12", "3", 11, 2, "body"⟩, ⟨"body:15", "11", "", 10, 4, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:28", "7", "", 6, 1, "body"⟩]
def instr_743_externalRefs : List (String × String × Nat) :=
  [("body:3", "Public Debt Federal Government (Amendment) Ordinance, 1961", 962), ("body:4", "ACT-XXVI-1881", 561), ("body:7", "ACT-XXXIX-1925", 630), ("body:8", "ACT-IX-1872", 102), ("body:8", "Companies Act, 1913", 962), ("body:8", "ACT-II-1912", 28), ("body:26", "Evidence Act, 1872", 962), ("body:26", "ACT-V-1908", 165), ("body:29", "ACT-X-1920", 263)]
def instr_743_defRefs : List (String × String × Nat) :=
  []
def instr_743 : Instr :=
  { code := "ACT-XVIII-1944",
    title := "Public Debt, Act, 1944",
    year := 1944,
    sections := instr_743_sections,
    defs := instr_743_defs,
    internalRefs := instr_743_internalRefs,
    externalRefs := instr_743_externalRefs,
    defRefs := instr_743_defRefs }
theorem instr_743_missing_sec : internalMissingSectionFaults instr_743 = [] := by decide +kernel
theorem instr_743_omitted_sec : internalOmittedSectionFaults instr_743 = [] := by decide +kernel
theorem instr_743_missing_sub : internalMissingSubFaults instr_743 = [] := by decide +kernel
theorem instr_743_omitted_sub : internalOmittedSubFaults instr_743 = [] := by decide +kernel
theorem instr_743_external : externalFaults statuteIndex statuteIndexTree instr_743 = [("body:3", "Public Debt Federal Government (Amendment) Ordinance, 1961"), ("body:8", "Companies Act, 1913"), ("body:26", "Evidence Act, 1872")] := by decide +kernel
theorem instr_743_defrefs : defRefFaults instr_743 = [] := by decide +kernel
theorem instr_743_dup_secs : duplicateSectionKeys instr_743 = [] := by decide +kernel
theorem instr_743_dup_subs : duplicateSubPaths instr_743 = [] := by decide +kernel
theorem instr_743_body_gaps : bodySectionGaps instr_743 = [] := by decide +kernel

-- ACT-V-2019-2: Public Finance Management Act, 2019
def instr_744_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appropriation", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Auditor-General", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:authorization of expenditure", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:bank", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:commitment", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:constitution", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Controller General of Accounts", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:contingent liability", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Federal Consolidated Fund", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:financial propriety", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:financial year", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:medium-term", .inForce⟩, ⟨"ma", .inForce⟩, ⟨"def:non-tax revenue", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:outcomes", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:outputs", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:principal accounting officer", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"def:secretary", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Public Account", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:public moneys", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:public servant", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:re-appropriation", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"ua", .inForce⟩, ⟨"def:revenue collection office", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:supplementary grant", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:technical supplementary grant", .inForce⟩, ⟨"w/i", .inForce⟩, ⟨"w/ii", .inForce⟩, ⟨"w/iii", .inForce⟩, ⟨"w/iv", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:tax expenditure", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:treasury single account", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:voted expenditure", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "40A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "40C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩]
def instr_744_sections_1 : List Section :=
  [⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩]
def instr_744_sections : List Section :=
  instr_744_sections_0 ++ (instr_744_sections_1)
def instr_744_defs : List String :=
  ["appropriation", "Auditor-General", "authorization of expenditure", "bank", "commitment", "constitution", "Controller General of Accounts", "contingent liability", "Federal Consolidated Fund", "financial propriety", "financial year", "Government", "medium-term", "non-tax revenue", "outcomes", "outputs", "prescribed", "principal accounting officer", "secretary", "Public Account", "public moneys", "public servant", "re-appropriation", "revenue collection office", "supplementary grant", "technical supplementary grant", "tax expenditure", "treasury single account", "voted expenditure"]
def instr_744_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "3", "", 2, 4, "body"⟩, ⟨"body:16", "14", "", 13, 2, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:29", "29", "2", 28, 2, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"body:38", "38", "2", 37, 1, "body"⟩, ⟨"body:38", "38", "3", 37, 2, "body"⟩, ⟨"body:40B", "36", "", 35, 7, "body"⟩, ⟨"body:40B", "40B", "2/a", 41, 2, "body"⟩, ⟨"body:40B", "40B", "2/b", 41, 3, "body"⟩, ⟨"body:40B", "40B", "2/c", 41, 5, "body"⟩, ⟨"body:40B", "40B", "2/d", 41, 6, "body"⟩, ⟨"body:40C", "40B", "", 41, 9, "body"⟩, ⟨"body:40D", "40B", "", 41, 9, "body"⟩, ⟨"body:40D", "40D", "1", 43, 0, "body"⟩, ⟨"body:40E", "40B", "", 41, 9, "body"⟩, ⟨"body:40E", "40D", "", 43, 2, "body"⟩]
def instr_744_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "ACT-XXXIII-1956", 617), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "ORD-XXIV-2001", 878), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "ACT-XLV-1860", 399), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:4", "the Constitution", 962), ("body:8", "the Constitution", 962), ("body:10", "the Constitution", 962), ("body:21", "the Constitution", 962), ("body:23", "the Constitution", 962), ("body:25", "the Constitution", 962), ("body:31", "ACT-XXXIII-1956", 617), ("body:33", "ORD-XXIV-2001", 878), ("body:40C", "the Constitution", 962), ("body:40E", "ORD-XLIX-2001", 824)]
def instr_744_defRefs : List (String × String × Nat) :=
  []
def instr_744 : Instr :=
  { code := "ACT-V-2019-2",
    title := "Public Finance Management Act, 2019",
    year := 2019,
    sections := instr_744_sections,
    defs := instr_744_defs,
    internalRefs := instr_744_internalRefs,
    externalRefs := instr_744_externalRefs,
    defRefs := instr_744_defRefs }
theorem instr_744_missing_sec : internalMissingSectionFaults instr_744 = [] := by decide +kernel
theorem instr_744_omitted_sec : internalOmittedSectionFaults instr_744 = [] := by decide +kernel
theorem instr_744_missing_sub : internalMissingSubFaults instr_744 = [] := by decide +kernel
theorem instr_744_omitted_sub : internalOmittedSubFaults instr_744 = [] := by decide +kernel
theorem instr_744_external : externalFaults statuteIndex statuteIndexTree instr_744 = [("body:2", "the Constitution"), ("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:4", "the Constitution"), ("body:8", "the Constitution"), ("body:10", "the Constitution"), ("body:21", "the Constitution"), ("body:23", "the Constitution"), ("body:25", "the Constitution"), ("body:40C", "the Constitution")] := by decide +kernel
theorem instr_744_defrefs : defRefFaults instr_744 = [] := by decide +kernel
theorem instr_744_dup_secs : duplicateSectionKeys instr_744 = [] := by decide +kernel
def instr_744_dup_subs_expected_0 : List (String × String) := []
theorem instr_744_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_744_sections_0, [], [], [], []⟩ = instr_744_dup_subs_expected_0 := by decide +kernel
def instr_744_dup_subs_expected_1 : List (String × String) := []
theorem instr_744_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_744_sections_1, [], [], [], []⟩ = instr_744_dup_subs_expected_1 := by decide +kernel
theorem instr_744_dup_subs : duplicateSubPaths instr_744 = instr_744_dup_subs_expected_0 ++ (instr_744_dup_subs_expected_1) := ((splitDupSub instr_744_sections_0 (instr_744_sections_1)).trans (appEq instr_744_dup_subs_0 instr_744_dup_subs_1))
theorem instr_744_body_gaps : bodySectionGaps instr_744 = [] := by decide +kernel

-- ACT-III-1867: Public Gambling Act, 1867
def instr_745_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .repealed, []⟩]
def instr_745_defs : List String :=
  []
def instr_745_internalRefs : List InternalRef :=
  [⟨"body:2", "13", "", 12, 0, "body"⟩, ⟨"body:2", "17", "", 16, 0, "body"⟩, ⟨"body:15", "3", "", 2, 0, "body"⟩, ⟨"body:15", "4", "", 3, 0, "body"⟩, ⟨"body:16", "3", "", 2, 0, "body"⟩, ⟨"body:16", "4", "", 3, 0, "body"⟩]
def instr_745_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 399), ("body:4", "ACT-XLV-1860", 399), ("body:10", "ACT-XLV-1860", 399), ("body:14", "ACT-V-1898", 164), ("body:17", "ACT-V-1898", 164)]
def instr_745_defRefs : List (String × String × Nat) :=
  []
def instr_745 : Instr :=
  { code := "ACT-III-1867",
    title := "Public Gambling Act, 1867",
    year := 1867,
    sections := instr_745_sections,
    defs := instr_745_defs,
    internalRefs := instr_745_internalRefs,
    externalRefs := instr_745_externalRefs,
    defRefs := instr_745_defRefs }
theorem instr_745_missing_sec : internalMissingSectionFaults instr_745 = [] := by decide +kernel
theorem instr_745_omitted_sec : internalOmittedSectionFaults instr_745 = [] := by decide +kernel
theorem instr_745_missing_sub : internalMissingSubFaults instr_745 = [] := by decide +kernel
theorem instr_745_omitted_sub : internalOmittedSubFaults instr_745 = [] := by decide +kernel
theorem instr_745_external : externalFaults statuteIndex statuteIndexTree instr_745 = [] := by decide +kernel
theorem instr_745_defrefs : defRefFaults instr_745 = [] := by decide +kernel
theorem instr_745_dup_secs : duplicateSectionKeys instr_745 = [] := by decide +kernel
theorem instr_745_dup_subs : duplicateSubPaths instr_745 = [] := by decide +kernel
theorem instr_745_body_gaps : bodySectionGaps instr_745 = [] := by decide +kernel

-- ORD-XXI-1944: Public Health (Emergency Provision) Ordinance, 1944
def instr_746_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:local area", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:medical establishment", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:public health establishment", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:purpose of this Ordinance", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_746_defs : List String :=
  ["appropriate Government", "local area", "medical establishment", "public health establishment", "purpose of this Ordinance"]
def instr_746_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 2, "body"⟩, ⟨"body:2", "10", "", 9, 3, "body"⟩, ⟨"body:2", "14", "", 13, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:9", "10", "", 9, 3, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2/a", 8, 2, "body"⟩, ⟨"body:9", "9", "2/a", 8, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "11", "1/a", 10, 1, "body"⟩, ⟨"body:12", "5", "2/d", 4, 5, "body"⟩, ⟨"body:12", "6", "", 5, 0, "body"⟩, ⟨"body:12", "9", "2/b", 8, 3, "body"⟩]
def instr_746_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-X-1897", 260), ("body:12", "ACT-XLV-1860", 399)]
def instr_746_defRefs : List (String × String × Nat) :=
  []
def instr_746 : Instr :=
  { code := "ORD-XXI-1944",
    title := "Public Health (Emergency Provision) Ordinance, 1944",
    year := 1944,
    sections := instr_746_sections,
    defs := instr_746_defs,
    internalRefs := instr_746_internalRefs,
    externalRefs := instr_746_externalRefs,
    defRefs := instr_746_defRefs }
theorem instr_746_missing_sec : internalMissingSectionFaults instr_746 = [] := by decide +kernel
theorem instr_746_omitted_sec : internalOmittedSectionFaults instr_746 = [] := by decide +kernel
theorem instr_746_missing_sub : internalMissingSubFaults instr_746 = [] := by decide +kernel
theorem instr_746_omitted_sub : internalOmittedSubFaults instr_746 = [] := by decide +kernel
theorem instr_746_external : externalFaults statuteIndex statuteIndexTree instr_746 = [] := by decide +kernel
theorem instr_746_defrefs : defRefFaults instr_746 = [] := by decide +kernel
theorem instr_746_dup_secs : duplicateSectionKeys instr_746 = [] := by decide +kernel
theorem instr_746_dup_subs : duplicateSubPaths instr_746 = [] := by decide +kernel
theorem instr_746_body_gaps : bodySectionGaps instr_746 = [] := by decide +kernel

-- ACT-XXXVI-2017: Public Interest Disclosures Act, 2017
def instr_747_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Competent Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:complainant", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:disclosure", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Head of Organization", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Organization", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"e/v", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_747_defs : List String :=
  ["Competent Authority", "complainant", "disclosure", "Government", "Head of Organization", "Organization", "person", "prescribed"]
def instr_747_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:10", "10", "3", 9, 11, "body"⟩, ⟨"body:10", "10", "2", 9, 10, "body"⟩, ⟨"body:10", "10", "2", 9, 10, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "3", "", 2, 6, "body"⟩, ⟨"body:22", "6", "", 5, 14, "body"⟩, ⟨"body:22", "21", "1", 20, 0, "body"⟩]
def instr_747_externalRefs : List (String × String × Nat) :=
  [("body:2", "National Accountability Bureau Ordinance, 1999", 962), ("body:2", "the Constitution", 962), ("body:2", "ACT-XLV-1860", 399), ("body:7", "ACT-V-1908", 165), ("body:7", "ACT-V-1898", 164), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:19", "ACT-V-1898", 164)]
def instr_747_defRefs : List (String × String × Nat) :=
  []
def instr_747 : Instr :=
  { code := "ACT-XXXVI-2017",
    title := "Public Interest Disclosures Act, 2017",
    year := 2017,
    sections := instr_747_sections,
    defs := instr_747_defs,
    internalRefs := instr_747_internalRefs,
    externalRefs := instr_747_externalRefs,
    defRefs := instr_747_defRefs }
theorem instr_747_missing_sec : internalMissingSectionFaults instr_747 = [] := by decide +kernel
theorem instr_747_omitted_sec : internalOmittedSectionFaults instr_747 = [] := by decide +kernel
theorem instr_747_missing_sub : internalMissingSubFaults instr_747 = [] := by decide +kernel
theorem instr_747_omitted_sub : internalOmittedSubFaults instr_747 = [] := by decide +kernel
theorem instr_747_external : externalFaults statuteIndex statuteIndexTree instr_747 = [("body:2", "National Accountability Bureau Ordinance, 1999"), ("body:2", "the Constitution")] := by decide +kernel
theorem instr_747_defrefs : defRefFaults instr_747 = [] := by decide +kernel
theorem instr_747_dup_secs : duplicateSectionKeys instr_747 = [] := by decide +kernel
theorem instr_747_dup_subs : duplicateSubPaths instr_747 = [("body:2", "c")] := by decide +kernel
theorem instr_747_body_gaps : bodySectionGaps instr_747 = [] := by decide +kernel

-- ORD-XLVI-1960: Public Investments (Financial Safeguards) Ordinance, 1960
def instr_748_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:appropriate Government", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "9A", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_748_defs : List String :=
  ["appropriate Government"]
def instr_748_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1/a", 2, 1, "body"⟩, ⟨"body:4", "3", "", 2, 5, "body"⟩, ⟨"body:5", "3", "", 2, 5, "body"⟩, ⟨"body:5", "4", "", 3, 0, "body"⟩, ⟨"body:8", "6", "", 5, 0, "body"⟩, ⟨"body:10", "9A", "", 9, 0, "body"⟩]
def instr_748_externalRefs : List (String × String × Nat) :=
  [("body:4", "Companies Ordinance, 1984", 962), ("body:9A", "ORD-LII-2000", 714)]
def instr_748_defRefs : List (String × String × Nat) :=
  []
def instr_748 : Instr :=
  { code := "ORD-XLVI-1960",
    title := "Public Investments (Financial Safeguards) Ordinance, 1960",
    year := 1960,
    sections := instr_748_sections,
    defs := instr_748_defs,
    internalRefs := instr_748_internalRefs,
    externalRefs := instr_748_externalRefs,
    defRefs := instr_748_defRefs }
theorem instr_748_missing_sec : internalMissingSectionFaults instr_748 = [] := by decide +kernel
theorem instr_748_omitted_sec : internalOmittedSectionFaults instr_748 = [] := by decide +kernel
theorem instr_748_missing_sub : internalMissingSubFaults instr_748 = [] := by decide +kernel
theorem instr_748_omitted_sub : internalOmittedSubFaults instr_748 = [] := by decide +kernel
theorem instr_748_external : externalFaults statuteIndex statuteIndexTree instr_748 = [("body:4", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_748_defrefs : defRefFaults instr_748 = [] := by decide +kernel
theorem instr_748_dup_secs : duplicateSectionKeys instr_748 = [] := by decide +kernel
theorem instr_748_dup_subs : duplicateSubPaths instr_748 = [] := by decide +kernel
theorem instr_748_body_gaps : bodySectionGaps instr_748 = [] := by decide +kernel

-- ORD-IX-1958: Public Order (Meetings) Ordinance, 1958
def instr_749_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:meeting", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:public meeting", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:public place", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_749_defs : List String :=
  ["meeting", "public meeting", "public place"]
def instr_749_internalRefs : List InternalRef :=
  []
def instr_749_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:6", "ACT-V-1898", 164)]
def instr_749_defRefs : List (String × String × Nat) :=
  []
def instr_749 : Instr :=
  { code := "ORD-IX-1958",
    title := "Public Order (Meetings) Ordinance, 1958",
    year := 1958,
    sections := instr_749_sections,
    defs := instr_749_defs,
    internalRefs := instr_749_internalRefs,
    externalRefs := instr_749_externalRefs,
    defRefs := instr_749_defRefs }
theorem instr_749_missing_sec : internalMissingSectionFaults instr_749 = [] := by decide +kernel
theorem instr_749_omitted_sec : internalOmittedSectionFaults instr_749 = [] := by decide +kernel
theorem instr_749_missing_sub : internalMissingSubFaults instr_749 = [] := by decide +kernel
theorem instr_749_omitted_sub : internalOmittedSubFaults instr_749 = [] := by decide +kernel
theorem instr_749_external : externalFaults statuteIndex statuteIndexTree instr_749 = [] := by decide +kernel
theorem instr_749_defrefs : defRefFaults instr_749 = [] := by decide +kernel
theorem instr_749_dup_secs : duplicateSectionKeys instr_749 = [] := by decide +kernel
theorem instr_749_dup_subs : duplicateSubPaths instr_749 = [] := by decide +kernel
theorem instr_749_body_gaps : bodySectionGaps instr_749 = [] := by decide +kernel

-- ORD-XV-1958: Public Order (Political Uniforms) Ordinance, 1958
def instr_750_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_750_defs : List String :=
  []
def instr_750_internalRefs : List InternalRef :=
  []
def instr_750_externalRefs : List (String × String × Nat) :=
  []
def instr_750_defRefs : List (String × String × Nat) :=
  []
def instr_750 : Instr :=
  { code := "ORD-XV-1958",
    title := "Public Order (Political Uniforms) Ordinance, 1958",
    year := 1958,
    sections := instr_750_sections,
    defs := instr_750_defs,
    internalRefs := instr_750_internalRefs,
    externalRefs := instr_750_externalRefs,
    defRefs := instr_750_defRefs }
theorem instr_750_missing_sec : internalMissingSectionFaults instr_750 = [] := by decide +kernel
theorem instr_750_omitted_sec : internalOmittedSectionFaults instr_750 = [] := by decide +kernel
theorem instr_750_missing_sub : internalMissingSubFaults instr_750 = [] := by decide +kernel
theorem instr_750_omitted_sub : internalOmittedSubFaults instr_750 = [] := by decide +kernel
theorem instr_750_external : externalFaults statuteIndex statuteIndexTree instr_750 = [] := by decide +kernel
theorem instr_750_defrefs : defRefFaults instr_750 = [] := by decide +kernel
theorem instr_750_dup_secs : duplicateSectionKeys instr_750 = [] := by decide +kernel
theorem instr_750_dup_subs : duplicateSubPaths instr_750 = [] := by decide +kernel
theorem instr_750_body_gaps : bodySectionGaps instr_750 = [] := by decide +kernel

-- ACT-VIII-2017: Public Private Partnership Authority Act, 2017.
def instr_751_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:P3A", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:CDWP", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:IPDF", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:dispute", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:ECNEC", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:implementing agency", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:lender", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:P3A fund", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:P3WP", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:private party", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:project", .inForce⟩, ⟨"o", .inForce⟩, ⟨"o/i", .inForce⟩, ⟨"o/ii", .inForce⟩, ⟨"o/iii", .inForce⟩, ⟨"p", .inForce⟩, ⟨"p/i", .inForce⟩, ⟨"p/ii", .inForce⟩, ⟨"p/iii", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:project development facility", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:project proposal", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:project support", .inForce⟩, ⟨"s/i", .inForce⟩, ⟨"s/ii", .inForce⟩, ⟨"s/iii", .inForce⟩, ⟨"s/iv", .inForce⟩, ⟨"s/v", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:public private partnership", .inForce⟩, ⟨"t/i", .inForce⟩, ⟨"t/ii", .inForce⟩, ⟨"t/iii", .inForce⟩, ⟨"t/iv", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:public private partnership agreement", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:qualified project", .inForce⟩, ⟨"v/i", .inForce⟩, ⟨"v/ii", .inForce⟩, ⟨"v/iii", .inForce⟩, ⟨"v/iv", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:request for proposal", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:risk management unit", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:users", .inForce⟩, ⟨"z", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "13A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .omitted⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "25A", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩]
def instr_751_defs : List String :=
  ["P3A", "Board", "CDWP", "IPDF", "dispute", "ECNEC", "implementing agency", "lender", "P3A fund", "P3WP", "person", "prescribed", "private party", "project", "project development facility", "project proposal", "project support", "public private partnership", "public private partnership agreement", "qualified project", "request for proposal", "risk management unit", "users"]
def instr_751_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 8, "body"⟩, ⟨"body:2", "6", "", 5, 1, "body"⟩, ⟨"body:2", "10", "", 11, 10, "body"⟩, ⟨"body:2", "13A", "", 16, 7, "body"⟩, ⟨"body:2", "12", "", 13, 3, "body"⟩, ⟨"body:2", "12A", "", 14, 3, "body"⟩, ⟨"body:2", "11", "", 12, 3, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:8", "8", "1", 8, 0, "body"⟩, ⟨"body:13", "13", "1", 15, 0, "body"⟩, ⟨"body:14", "12A", "2", 14, 1, "body"⟩, ⟨"body:14", "14", "1", 17, 0, "body"⟩]
def instr_751_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 374), ("body:5", "ACT-LXXI-1973", 151), ("body:5", "ACT-XLV-1860", 399), ("body:9", "ACT-XIX-2017", 374), ("body:9A", "the Constitution", 962), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2022", 962), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2021", 962), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2021", 962), ("body:23", "ACT-XVII-1967", 452), ("body:29", "Public Procurement Regulatory Authority Act, 2002", 962), ("body:30", "Public Private Partnership Authority (Amendment) Act, 2021", 962), ("body:31", "ORD-XXII-2002", 873)]
def instr_751_defRefs : List (String × String × Nat) :=
  []
def instr_751 : Instr :=
  { code := "ACT-VIII-2017",
    title := "Public Private Partnership Authority Act, 2017.",
    year := 2017,
    sections := instr_751_sections,
    defs := instr_751_defs,
    internalRefs := instr_751_internalRefs,
    externalRefs := instr_751_externalRefs,
    defRefs := instr_751_defRefs }
theorem instr_751_missing_sec : internalMissingSectionFaults instr_751 = [] := by decide +kernel
theorem instr_751_omitted_sec : internalOmittedSectionFaults instr_751 = [] := by decide +kernel
theorem instr_751_missing_sub : internalMissingSubFaults instr_751 = [] := by decide +kernel
theorem instr_751_omitted_sub : internalOmittedSubFaults instr_751 = [] := by decide +kernel
theorem instr_751_external : externalFaults statuteIndex statuteIndexTree instr_751 = [("body:9A", "the Constitution"), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2022"), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2021"), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2021"), ("body:29", "Public Procurement Regulatory Authority Act, 2002"), ("body:30", "Public Private Partnership Authority (Amendment) Act, 2021")] := by decide +kernel
theorem instr_751_defrefs : defRefFaults instr_751 = [] := by decide +kernel
theorem instr_751_dup_secs : duplicateSectionKeys instr_751 = ["body:7"] := by decide +kernel
theorem instr_751_dup_subs : duplicateSubPaths instr_751 = [("body:2", "a"), ("body:2", "b"), ("body:2", "c")] := by decide +kernel
theorem instr_751_body_gaps : bodySectionGaps instr_751 = [] := by decide +kernel

-- ORD-XXII-2002: Public Procurement Regulatory Authority Ordinance (PPRA), 2002
def instr_752_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"def:disposal", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:misprocurement", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:procuring agency", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"ja", .inForce⟩, ⟨"def:public asset", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Public Fund", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:public procurement", .inForce⟩, ⟨"l/i", .inForce⟩, ⟨"l/ii", .inForce⟩, ⟨"l/iii", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:service", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:works", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "21A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩]
def instr_752_defs : List String :=
  ["Authority", "Board", "Chairperson", "disposal", "Fund", "goods", "Managing Director", "member", "misprocurement", "prescribed", "procuring agency", "public asset", "Public Fund", "public procurement", "regulations", "rules", "service", "works"]
def instr_752_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "6", "", 5, 9, "body"⟩, ⟨"body:2", "9", "", 8, 7, "body"⟩, ⟨"body:2", "8", "", 6, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:20", "21", "", 21, 0, "body"⟩]
def instr_752_externalRefs : List (String × String × Nat) :=
  [("body:19", "ACT-XLV-1860", 399), ("body:21A", "ORD-LII-2000", 714)]
def instr_752_defRefs : List (String × String × Nat) :=
  []
def instr_752 : Instr :=
  { code := "ORD-XXII-2002",
    title := "Public Procurement Regulatory Authority Ordinance (PPRA), 2002",
    year := 2002,
    sections := instr_752_sections,
    defs := instr_752_defs,
    internalRefs := instr_752_internalRefs,
    externalRefs := instr_752_externalRefs,
    defRefs := instr_752_defRefs }
theorem instr_752_missing_sec : internalMissingSectionFaults instr_752 = [] := by decide +kernel
theorem instr_752_omitted_sec : internalOmittedSectionFaults instr_752 = [] := by decide +kernel
theorem instr_752_missing_sub : internalMissingSubFaults instr_752 = [] := by decide +kernel
theorem instr_752_omitted_sub : internalOmittedSubFaults instr_752 = [] := by decide +kernel
theorem instr_752_external : externalFaults statuteIndex statuteIndexTree instr_752 = [] := by decide +kernel
theorem instr_752_defrefs : defRefFaults instr_752 = [] := by decide +kernel
theorem instr_752_dup_secs : duplicateSectionKeys instr_752 = [] := by decide +kernel
theorem instr_752_dup_subs : duplicateSubPaths instr_752 = [("body:6", "1"), ("body:6", "2"), ("body:7", "1"), ("body:7", "2"), ("body:7", "3"), ("body:7", "4"), ("body:7", "5"), ("body:7", "6")] := by decide +kernel
theorem instr_752_body_gaps : bodySectionGaps instr_752 = [] := by decide +kernel

-- ACT-XIII-2016: Publication of Laws of Pakistan Act, 2016
def instr_753_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:administrative department", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:administrative division", .inForce⟩, ⟨"ab", .inForce⟩, ⟨"def:bookseller", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Cell", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .inForce⟩, ⟨"def:law of Pakistan", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"da", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"db", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:public sector organization", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:publisher", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:reviewer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .omitted, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .omitted⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "26A", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩]
def instr_753_defs : List String :=
  ["administrative department", "administrative division", "bookseller", "Cell", "Chairperson", "law of Pakistan", "member", "prescribed", "public sector organization", "publisher", "reviewer"]
def instr_753_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 0, "body"⟩, ⟨"body:7", "19", "", 18, 2, "body"⟩, ⟨"body:11", "23", "", 22, 0, "body"⟩, ⟨"body:11", "23", "", 22, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:19", "15", "", 14, 9, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:21", "19", "", 18, 2, "body"⟩, ⟨"body:21", "20", "", 19, 5, "body"⟩, ⟨"body:22", "20", "", 19, 5, "body"⟩, ⟨"body:22", "20", "", 19, 5, "body"⟩, ⟨"body:23", "19", "", 18, 2, "body"⟩]
def instr_753_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "ACT-XLV-1860", 399), ("body:6", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:22", "ACT-V-1898", 164)]
def instr_753_defRefs : List (String × String × Nat) :=
  []
def instr_753 : Instr :=
  { code := "ACT-XIII-2016",
    title := "Publication of Laws of Pakistan Act, 2016",
    year := 2016,
    sections := instr_753_sections,
    defs := instr_753_defs,
    internalRefs := instr_753_internalRefs,
    externalRefs := instr_753_externalRefs,
    defRefs := instr_753_defRefs }
theorem instr_753_missing_sec : internalMissingSectionFaults instr_753 = [] := by decide +kernel
theorem instr_753_omitted_sec : internalOmittedSectionFaults instr_753 = [] := by decide +kernel
theorem instr_753_missing_sub : internalMissingSubFaults instr_753 = [] := by decide +kernel
theorem instr_753_omitted_sub : internalOmittedSubFaults instr_753 = [] := by decide +kernel
theorem instr_753_external : externalFaults statuteIndex statuteIndexTree instr_753 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:6", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_753_defrefs : defRefFaults instr_753 = [] := by decide +kernel
theorem instr_753_dup_secs : duplicateSectionKeys instr_753 = [] := by decide +kernel
theorem instr_753_dup_subs : duplicateSubPaths instr_753 = [] := by decide +kernel
theorem instr_753_body_gaps : bodySectionGaps instr_753 = [] := by decide +kernel

-- ACT-LIV-1973: Publication of the Holy Quran (Elimination of Printing Errors) Act, 1973
def instr_754_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Ayah", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:damaged or Shaheed copy of the Holy Quran", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:disposal", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Holy Quran", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Quran Board", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:record of the Holy Qur'an", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:recording company", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:standard copy", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "5B", .inForce, []⟩,
   ⟨"body", "5C", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩]
def instr_754_defs : List String :=
  ["Ayah", "Committee", "damaged or Shaheed copy of the Holy Quran", "disposal", "Holy Quran", "prescribed", "Quran Board", "record of the Holy Qur'an", "recording company", "standard copy"]
def instr_754_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 5, "body"⟩, ⟨"body:2", "4", "", 3, 5, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:5A", "6", "", 8, 2, "body"⟩, ⟨"body:5B", "6", "", 8, 2, "body"⟩, ⟨"body:6", "5", "3", 4, 2, "body"⟩, ⟨"body:6", "6", "1", 8, 0, "body"⟩, ⟨"body:7", "6", "1", 8, 0, "body"⟩]
def instr_754_externalRefs : List (String × String × Nat) :=
  []
def instr_754_defRefs : List (String × String × Nat) :=
  []
def instr_754 : Instr :=
  { code := "ACT-LIV-1973",
    title := "Publication of the Holy Quran (Elimination of Printing Errors) Act, 1973",
    year := 1973,
    sections := instr_754_sections,
    defs := instr_754_defs,
    internalRefs := instr_754_internalRefs,
    externalRefs := instr_754_externalRefs,
    defRefs := instr_754_defRefs }
theorem instr_754_missing_sec : internalMissingSectionFaults instr_754 = [] := by decide +kernel
theorem instr_754_omitted_sec : internalOmittedSectionFaults instr_754 = [] := by decide +kernel
theorem instr_754_missing_sub : internalMissingSubFaults instr_754 = [] := by decide +kernel
theorem instr_754_omitted_sub : internalOmittedSubFaults instr_754 = [] := by decide +kernel
theorem instr_754_external : externalFaults statuteIndex statuteIndexTree instr_754 = [] := by decide +kernel
theorem instr_754_defrefs : defRefFaults instr_754 = [] := by decide +kernel
theorem instr_754_dup_secs : duplicateSectionKeys instr_754 = [] := by decide +kernel
theorem instr_754_dup_subs : duplicateSubPaths instr_754 = [] := by decide +kernel
theorem instr_754_body_gaps : bodySectionGaps instr_754 = [] := by decide +kernel

-- ACT-IV-1872: Punjab Laws Act, 1872
def instr_755_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .repealed, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .repealed, []⟩,
   ⟨"body", "9", .repealed, []⟩,
   ⟨"body", "10", .repealed, []⟩,
   ⟨"body", "11", .repealed, []⟩,
   ⟨"body", "12", .repealed, []⟩,
   ⟨"body", "13", .repealed, []⟩,
   ⟨"body", "14", .repealed, []⟩,
   ⟨"body", "15", .repealed, []⟩,
   ⟨"body", "16", .repealed, []⟩,
   ⟨"body", "17", .repealed, []⟩,
   ⟨"body", "18", .repealed, []⟩,
   ⟨"body", "19", .repealed, []⟩,
   ⟨"body", "20", .repealed, []⟩,
   ⟨"body", "21", .repealed, []⟩,
   ⟨"body", "22", .repealed, []⟩,
   ⟨"body", "23", .repealed, []⟩,
   ⟨"body", "24", .repealed, []⟩,
   ⟨"body", "25", .repealed, []⟩,
   ⟨"body", "26", .repealed, []⟩,
   ⟨"body", "27", .repealed, []⟩,
   ⟨"body", "28", .repealed, []⟩,
   ⟨"body", "29", .repealed, []⟩,
   ⟨"body", "30", .repealed, []⟩,
   ⟨"body", "31", .repealed, []⟩,
   ⟨"body", "32", .repealed, []⟩,
   ⟨"body", "33", .repealed, []⟩,
   ⟨"body", "34", .repealed, []⟩,
   ⟨"body", "35", .repealed, []⟩,
   ⟨"body", "36", .repealed, []⟩,
   ⟨"body", "37", .repealed, []⟩,
   ⟨"body", "38", .repealed, []⟩,
   ⟨"body", "39", .omitted, []⟩,
   ⟨"body", "39A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "39B", .inForce, []⟩,
   ⟨"body", "39C", .inForce, []⟩,
   ⟨"body", "39D", .inForce, []⟩,
   ⟨"body", "39E", .inForce, []⟩,
   ⟨"body", "39F", .inForce, []⟩,
   ⟨"body", "39G", .repealed, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .omitted, []⟩,
   ⟨"body", "45", .omitted, []⟩,
   ⟨"body", "46", .omitted, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .repealed, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "50A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "50B", .inForce, []⟩,
   ⟨"body", "51", .omitted, []⟩,
   ⟨"body", "52", .inForce, []⟩]
def instr_755_defs : List String :=
  []
def instr_755_internalRefs : List InternalRef :=
  [⟨"body:2", "1", "", 0, 0, "body"⟩, ⟨"body:39A", "39A", "g", 39, 6, "body"⟩, ⟨"body:39A", "39A", "h", 39, 7, "body"⟩, ⟨"body:39A", "39A", "g", 39, 6, "body"⟩, ⟨"body:39A", "39A", "j", 39, 9, "body"⟩, ⟨"body:39C", "39A", "", 39, 12, "body"⟩, ⟨"body:39D", "39C", "", 41, 0, "body"⟩, ⟨"body:50", "43", "", 49, 0, "body"⟩, ⟨"body:50", "47", "", 53, 0, "body"⟩, ⟨"body:50", "48", "", 54, 0, "body"⟩]
def instr_755_externalRefs : List (String × String × Nat) :=
  [("body:52", "Northern India Takkavi Act, 1879", 962)]
def instr_755_defRefs : List (String × String × Nat) :=
  []
def instr_755 : Instr :=
  { code := "ACT-IV-1872",
    title := "Punjab Laws Act, 1872",
    year := 1872,
    sections := instr_755_sections,
    defs := instr_755_defs,
    internalRefs := instr_755_internalRefs,
    externalRefs := instr_755_externalRefs,
    defRefs := instr_755_defRefs }
theorem instr_755_missing_sec : internalMissingSectionFaults instr_755 = [] := by decide +kernel
theorem instr_755_omitted_sec : internalOmittedSectionFaults instr_755 = [] := by decide +kernel
theorem instr_755_missing_sub : internalMissingSubFaults instr_755 = [] := by decide +kernel
theorem instr_755_omitted_sub : internalOmittedSubFaults instr_755 = [] := by decide +kernel
theorem instr_755_external : externalFaults statuteIndex statuteIndexTree instr_755 = [("body:52", "Northern India Takkavi Act, 1879")] := by decide +kernel
theorem instr_755_defrefs : defRefFaults instr_755 = [] := by decide +kernel
theorem instr_755_dup_secs : duplicateSectionKeys instr_755 = [] := by decide +kernel
theorem instr_755_dup_subs : duplicateSubPaths instr_755 = [] := by decide +kernel
theorem instr_755_body_gaps : bodySectionGaps instr_755 = [] := by decide +kernel

-- PO-X-1984: Qanun-e-Shahadat Order, 1984 (QSO)
def instr_756_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:document", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:evidence", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:fact", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:facts in issue", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/f", .inForce⟩, ⟨"8/g", .inForce⟩, ⟨"8/h", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/j", .inForce⟩, ⟨"8/k", .inForce⟩, ⟨"8/l", .inForce⟩, ⟨"8/m", .inForce⟩, ⟨"8/n", .inForce⟩]⟩,
   ⟨"body", "46A", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"expl", .inForce⟩]⟩]
def instr_756_sections_1 : List Section :=
  [⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "78A", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, []⟩,
   ⟨"body", "124", .inForce, []⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, []⟩,
   ⟨"body", "127", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, []⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, []⟩,
   ⟨"body", "135", .inForce, []⟩,
   ⟨"body", "136", .inForce, []⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, []⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, []⟩,
   ⟨"body", "146", .inForce, []⟩,
   ⟨"body", "147", .inForce, []⟩,
   ⟨"body", "148", .inForce, []⟩,
   ⟨"body", "149", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, []⟩,
   ⟨"body", "151", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, []⟩,
   ⟨"body", "154", .inForce, []⟩,
   ⟨"body", "155", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, []⟩,
   ⟨"body", "157", .inForce, []⟩,
   ⟨"body", "158", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, []⟩,
   ⟨"body", "160", .inForce, []⟩]
def instr_756_sections_2 : List Section :=
  [⟨"body", "161", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, []⟩,
   ⟨"body", "163", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "164", .inForce, []⟩,
   ⟨"body", "165", .inForce, []⟩,
   ⟨"body", "166", .inForce, []⟩]
def instr_756_sections : List Section :=
  instr_756_sections_0 ++ (instr_756_sections_1 ++ (instr_756_sections_2))
def instr_756_defs : List String :=
  ["Court", "document", "evidence", "fact", "facts in issue"]
def instr_756_internalRefs : List InternalRef :=
  [⟨"body:112", "112", "1", 113, 0, "body"⟩, ⟨"body:128", "128", "1", 129, 0, "body"⟩]
def instr_756_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LI-2002", 712), ("body:2", "ORD-LI-2002", 712), ("body:39", "ACT-V-1898", 164), ("body:64", "ACT-IV-1869", 74), ("body:64", "ACT-XLV-1860", 399), ("body:64", "ACT-XLV-1860", 399), ("body:79", "ACT-XVI-1908", 433), ("body:85", "ORD-LI-2002", 712), ("body:96", "ACT-X-1897", 260), ("body:110", "ACT-XXXIX-1925", 630), ("body:121", "ACT-XLV-1860", 399), ("body:121", "ACT-XLV-1860", 399), ("body:158", "ACT-XLV-1860", 399), ("body:166", "Evidence Act, 1872", 962)]
def instr_756_defRefs : List (String × String × Nat) :=
  []
def instr_756 : Instr :=
  { code := "PO-X-1984",
    title := "Qanun-e-Shahadat Order, 1984 (QSO)",
    year := 1984,
    sections := instr_756_sections,
    defs := instr_756_defs,
    internalRefs := instr_756_internalRefs,
    externalRefs := instr_756_externalRefs,
    defRefs := instr_756_defRefs }
theorem instr_756_missing_sec : internalMissingSectionFaults instr_756 = [] := by decide +kernel
theorem instr_756_omitted_sec : internalOmittedSectionFaults instr_756 = [] := by decide +kernel
theorem instr_756_missing_sub : internalMissingSubFaults instr_756 = [] := by decide +kernel
theorem instr_756_omitted_sub : internalOmittedSubFaults instr_756 = [] := by decide +kernel
theorem instr_756_external : externalFaults statuteIndex statuteIndexTree instr_756 = [("body:166", "Evidence Act, 1872")] := by decide +kernel
theorem instr_756_defrefs : defRefFaults instr_756 = [] := by decide +kernel
theorem instr_756_dup_secs : duplicateSectionKeys instr_756 = [] := by decide +kernel
def instr_756_dup_subs_expected_0 : List (String × String) := [("body:2", "1/a"), ("body:2", "1/b"), ("body:2", "1/c"), ("body:2", "1/d"), ("body:2", "1/e"), ("body:43", "a"), ("body:43", "b")]
theorem instr_756_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_756_sections_0, [], [], [], []⟩ = instr_756_dup_subs_expected_0 := by decide +kernel
def instr_756_dup_subs_expected_1 : List (String × String) := []
theorem instr_756_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_756_sections_1, [], [], [], []⟩ = instr_756_dup_subs_expected_1 := by decide +kernel
def instr_756_dup_subs_expected_2 : List (String × String) := []
theorem instr_756_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_756_sections_2, [], [], [], []⟩ = instr_756_dup_subs_expected_2 := by decide +kernel
theorem instr_756_dup_subs : duplicateSubPaths instr_756 = instr_756_dup_subs_expected_0 ++ (instr_756_dup_subs_expected_1 ++ (instr_756_dup_subs_expected_2)) := ((splitDupSub instr_756_sections_0 (instr_756_sections_1 ++ (instr_756_sections_2))).trans (appEq instr_756_dup_subs_0 ((splitDupSub instr_756_sections_1 (instr_756_sections_2)).trans (appEq instr_756_dup_subs_1 instr_756_dup_subs_2))))
theorem instr_756_body_gaps : bodySectionGaps instr_756 = [] := by decide +kernel

-- ACT-XXVIII-1973: Quaid-e-Azam University Act, 1973
def instr_757_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:educational institution", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Registered graduate", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Teaching Department", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:University Teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"ff", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/vii", .inForce⟩, ⟨"4/viii", .inForce⟩, ⟨"4/ix", .inForce⟩]⟩,
   ⟨"body", "13A", .omitted, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩]⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/viiia", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_757_sections_1 : List Section :=
  [⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, []⟩,
   ⟨"body", "30B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30C", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30D", .inForce, []⟩,
   ⟨"body", "30E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30F", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30G", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "36A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .omitted, []⟩,
   ⟨"body", "43", .omitted, []⟩,
   ⟨"body", "43A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "44A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "45", .omitted, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i/a", .inForce⟩, ⟨"2/i/b", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/v/a", .inForce⟩, ⟨"2/v/b", .inForce⟩, ⟨"2/v/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_757_sections_2 : List Section :=
  [⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩]
def instr_757_sections : List Section :=
  instr_757_sections_0 ++ (instr_757_sections_1 ++ (instr_757_sections_2))
def instr_757_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chancellor", "College", "constituent college", "Dean", "Director", "educational institution", "Faculty", "Government", "Institute", "prescribed", "Principal", "Pro-Chancellor", "Vice-Chancellor", "Registered graduate", "Rules", "Syndicate", "Teachers", "Teaching Department", "University", "University Teacher"]
def instr_757_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 18, 9, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "3", 9, 6, "body"⟩, ⟨"body:22", "28", "2", 28, 18, "body"⟩, ⟨"body:27", "27", "1/a", 27, 1, "body"⟩, ⟨"body:27", "27", "1/b", 27, 2, "body"⟩, ⟨"body:27", "27", "1/a", 27, 1, "body"⟩, ⟨"body:27", "27", "1/b", 27, 2, "body"⟩, ⟨"body:28", "6", "1", 5, 0, "body"⟩, ⟨"body:30E", "30B", "1", 32, 0, "body"⟩, ⟨"body:41", "27", "", 27, 15, "body"⟩]
def instr_757_externalRefs : List (String × String × Nat) :=
  [("body:3", "University of Islamabad (Amendment) Act, 1976", 962), ("body:22", "ACT-II-1882", 23), ("body:35", "ACT-XIX-1925", 359)]
def instr_757_defRefs : List (String × String × Nat) :=
  []
def instr_757 : Instr :=
  { code := "ACT-XXVIII-1973",
    title := "Quaid-e-Azam University Act, 1973",
    year := 1973,
    sections := instr_757_sections,
    defs := instr_757_defs,
    internalRefs := instr_757_internalRefs,
    externalRefs := instr_757_externalRefs,
    defRefs := instr_757_defRefs }
theorem instr_757_missing_sec : internalMissingSectionFaults instr_757 = [] := by decide +kernel
theorem instr_757_omitted_sec : internalOmittedSectionFaults instr_757 = [] := by decide +kernel
theorem instr_757_missing_sub : internalMissingSubFaults instr_757 = [] := by decide +kernel
theorem instr_757_omitted_sub : internalOmittedSubFaults instr_757 = [] := by decide +kernel
theorem instr_757_external : externalFaults statuteIndex statuteIndexTree instr_757 = [("body:3", "University of Islamabad (Amendment) Act, 1976")] := by decide +kernel
theorem instr_757_defrefs : defRefFaults instr_757 = [] := by decide +kernel
theorem instr_757_dup_secs : duplicateSectionKeys instr_757 = [] := by decide +kernel
def instr_757_dup_subs_expected_0 : List (String × String) := []
theorem instr_757_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_757_sections_0, [], [], [], []⟩ = instr_757_dup_subs_expected_0 := by decide +kernel
def instr_757_dup_subs_expected_1 : List (String × String) := [("sch1:6", "1"), ("sch1:6", "2"), ("sch1:6", "3"), ("sch1:6", "4"), ("sch1:6", "5")]
theorem instr_757_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_757_sections_1, [], [], [], []⟩ = instr_757_dup_subs_expected_1 := by decide +kernel
def instr_757_dup_subs_expected_2 : List (String × String) := []
theorem instr_757_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_757_sections_2, [], [], [], []⟩ = instr_757_dup_subs_expected_2 := by decide +kernel
theorem instr_757_dup_subs : duplicateSubPaths instr_757 = instr_757_dup_subs_expected_0 ++ (instr_757_dup_subs_expected_1 ++ (instr_757_dup_subs_expected_2)) := ((splitDupSub instr_757_sections_0 (instr_757_sections_1 ++ (instr_757_sections_2))).trans (appEq instr_757_dup_subs_0 ((splitDupSub instr_757_sections_1 (instr_757_sections_2)).trans (appEq instr_757_dup_subs_1 instr_757_dup_subs_2))))
theorem instr_757_body_gaps : bodySectionGaps instr_757 = [] := by decide +kernel

-- ORD-XXVII-1971: Quaid-e-Azam's Mazar (Protection and Maintenance) Ordinance, 1971
def instr_758_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Peripheral Area", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Quaid-i-Azam's Mazar", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_758_defs : List String :=
  ["Peripheral Area", "Quaid-i-Azam's Mazar"]
def instr_758_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "b", 1, 2, "body"⟩]
def instr_758_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164)]
def instr_758_defRefs : List (String × String × Nat) :=
  []
def instr_758 : Instr :=
  { code := "ORD-XXVII-1971",
    title := "Quaid-e-Azam's Mazar (Protection and Maintenance) Ordinance, 1971",
    year := 1971,
    sections := instr_758_sections,
    defs := instr_758_defs,
    internalRefs := instr_758_internalRefs,
    externalRefs := instr_758_externalRefs,
    defRefs := instr_758_defRefs }
theorem instr_758_missing_sec : internalMissingSectionFaults instr_758 = [] := by decide +kernel
theorem instr_758_omitted_sec : internalOmittedSectionFaults instr_758 = [] := by decide +kernel
theorem instr_758_missing_sub : internalMissingSubFaults instr_758 = [] := by decide +kernel
theorem instr_758_omitted_sub : internalOmittedSubFaults instr_758 = [] := by decide +kernel
theorem instr_758_external : externalFaults statuteIndex statuteIndexTree instr_758 = [] := by decide +kernel
theorem instr_758_defrefs : defRefFaults instr_758 = [] := by decide +kernel
theorem instr_758_dup_secs : duplicateSectionKeys instr_758 = [] := by decide +kernel
theorem instr_758_dup_subs : duplicateSubPaths instr_758 = [] := by decide +kernel
theorem instr_758_body_gaps : bodySectionGaps instr_758 = [] := by decide +kernel

-- ORD-XCII-2002: Railway Regulatory Authority Ordinance, 2002
def instr_759_sections_0 : List Section :=
  [⟨"body", "26", .inForce, []⟩,
   ⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:accident", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:decision", .inForce⟩, ⟨"def:decide", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:emergency", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:integrated license", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:license", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:licensed section", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:license fee", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:policy guidelines", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:railway employee", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:railway infrastructure", .inForce⟩, ⟨"t/i", .inForce⟩, ⟨"t/ii", .inForce⟩, ⟨"t/iii", .inForce⟩, ⟨"t/iv", .inForce⟩, ⟨"t/v", .inForce⟩, ⟨"t/vi", .inForce⟩, ⟨"t/vii", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:railway infrastructure fund", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:railway services", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:railway network", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:rate", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:regulated activity", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"za", .inForce⟩, ⟨"def:rolling stock", .inForce⟩, ⟨"zb", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"zc", .inForce⟩, ⟨"def:terminal", .inForce⟩, ⟨"zd", .inForce⟩, ⟨"def:track access agreement", .inForce⟩, ⟨"ze", .inForce⟩, ⟨"def:track access charge", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩, ⟨"2/z", .inForce⟩, ⟨"2/za", .inForce⟩, ⟨"2/zb", .inForce⟩, ⟨"2/zc", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/l/i", .inForce⟩, ⟨"1/l/ii", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_759_sections_1 : List Section :=
  [⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"sch2", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"1/1", .inForce⟩, ⟨"1/1/a", .inForce⟩, ⟨"1/1/b", .inForce⟩, ⟨"1/1/c", .inForce⟩, ⟨"1/1/d", .inForce⟩, ⟨"1/1/e", .inForce⟩, ⟨"1/1/f", .inForce⟩, ⟨"1/1/g", .inForce⟩, ⟨"1/1/h", .inForce⟩, ⟨"1/1/i", .inForce⟩, ⟨"1/1/j", .inForce⟩, ⟨"1/1/k", .inForce⟩, ⟨"1/1/l", .inForce⟩, ⟨"1/1/m", .inForce⟩, ⟨"1/1/m/i", .inForce⟩, ⟨"1/1/m/ii", .inForce⟩, ⟨"1/1/m/iii", .inForce⟩, ⟨"1/1/m/iv", .inForce⟩, ⟨"1/1/m/v", .inForce⟩, ⟨"1/1/n", .inForce⟩, ⟨"1/1/o", .inForce⟩, ⟨"1/1/p", .inForce⟩, ⟨"1/1/q", .inForce⟩, ⟨"1/1/r", .inForce⟩, ⟨"1/1/s", .inForce⟩, ⟨"1/1/t", .inForce⟩, ⟨"1/1/u", .inForce⟩, ⟨"1/1/v", .inForce⟩, ⟨"1/1/w", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/1", .inForce⟩, ⟨"5/1/a", .inForce⟩, ⟨"5/1/a/i", .inForce⟩, ⟨"5/1/a/ii", .inForce⟩, ⟨"5/1/f", .inForce⟩, ⟨"5/1/b", .inForce⟩, ⟨"5/2", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/b/i", .inForce⟩, ⟨"6/b/ii", .inForce⟩, ⟨"6/b/iv", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"13/d", .inForce⟩, ⟨"13/e", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/a", .inForce⟩, ⟨"14/b", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"19/a", .inForce⟩, ⟨"19/e", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩]⟩,
   ⟨"sch2", "partI/1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/m/i", .inForce⟩, ⟨"1/m/ii", .inForce⟩, ⟨"1/m/iii", .inForce⟩, ⟨"1/m/iv", .inForce⟩, ⟨"1/m/v", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partI/3", .inForce, []⟩,
   ⟨"sch2", "partI/4", .inForce, []⟩,
   ⟨"sch2", "partI/5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partI/6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iv", .inForce⟩]⟩,
   ⟨"sch2", "partI/7", .inForce, []⟩,
   ⟨"sch2", "partI/8", .inForce, []⟩,
   ⟨"sch2", "partI/9", .inForce, []⟩,
   ⟨"sch2", "partI/10", .inForce, []⟩,
   ⟨"sch2", "partI/11", .inForce, []⟩,
   ⟨"sch2", "partI/12", .inForce, []⟩,
   ⟨"sch2", "partI/13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch2", "partI/14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "partI/15", .inForce, []⟩,
   ⟨"sch2", "partI/16", .inForce, []⟩,
   ⟨"sch2", "partI/17", .inForce, []⟩,
   ⟨"sch2", "partI/18", .inForce, []⟩,
   ⟨"sch2", "partI/19", .inForce, [⟨"a", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch2", "partI/20", .inForce, []⟩,
   ⟨"sch2", "partI/21", .inForce, []⟩,
   ⟨"sch2", "partI/22", .inForce, []⟩,
   ⟨"sch2", "partI/23", .inForce, []⟩,
   ⟨"sch2", "partI/24", .inForce, []⟩,
   ⟨"sch2", "partII", .inForce, [⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2/ja", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch2", "partII/2", .inForce, []⟩,
   ⟨"sch2", "partII/1", .inForce, []⟩,
   ⟨"sch2", "partII/2", .inForce, [⟨"ja", .inForce⟩]⟩,
   ⟨"sch2", "partII/3", .inForce, []⟩,
   ⟨"sch2", "partII/4", .inForce, []⟩,
   ⟨"sch2", "partII/5", .inForce, []⟩,
   ⟨"sch2", "partII/6", .inForce, []⟩]
def instr_759_sections : List Section :=
  instr_759_sections_0 ++ (instr_759_sections_1)
def instr_759_defs : List String :=
  ["accident", "Act", "Authority", "Chairman", "decision", "decide", "emergency", "goods", "integrated license", "license", "licensed section", "licensee", "license fee", "Member", "policy guidelines", "prescribed", "person", "railway employee", "railway infrastructure", "railway infrastructure fund", "railway services", "railway network", "rate", "regulated activity", "regulations", "rolling stock", "rules", "terminal", "track access agreement", "track access charge"]
def instr_759_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 3, 17, "body"⟩, ⟨"body:3", "3", "9", 3, 12, "body"⟩, ⟨"body:5", "5", "2", 5, 1, "body"⟩, ⟨"body:5", "5", "3", 5, 2, "body"⟩, ⟨"body:5", "5", "6", 5, 8, "body"⟩, ⟨"body:5", "5", "2", 5, 1, "body"⟩, ⟨"body:5", "5", "3", 5, 2, "body"⟩, ⟨"body:6", "6", "1", 6, 0, "body"⟩, ⟨"body:9", "13", "", 13, 2, "body"⟩, ⟨"body:9", "40", "", 39, 14, "body"⟩, ⟨"body:9", "41", "", 40, 15, "body"⟩, ⟨"body:10", "22", "", 22, 7, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:17", "17", "1", 17, 0, "body"⟩, ⟨"body:17", "17", "3", 17, 2, "body"⟩, ⟨"body:19", "18", "", 18, 3, "body"⟩, ⟨"body:20", "20", "1", 20, 0, "body"⟩, ⟨"body:22", "22", "1", 22, 0, "body"⟩, ⟨"body:29", "29", "1/a", 28, 1, "body"⟩, ⟨"body:29", "29", "1/b", 28, 2, "body"⟩, ⟨"body:29", "29", "1/c", 28, 3, "body"⟩, ⟨"body:29", "29", "1/d", 28, 4, "body"⟩, ⟨"body:29", "29", "1/e", 28, 5, "body"⟩, ⟨"body:29", "29", "1/f", 28, 6, "body"⟩, ⟨"body:29", "29", "1/g", 28, 7, "body"⟩, ⟨"body:29", "29", "1/h", 28, 8, "body"⟩, ⟨"body:29", "29", "1/i", 28, 9, "body"⟩, ⟨"body:29", "29", "1/j", 28, 10, "body"⟩, ⟨"body:29", "29", "1/k", 28, 11, "body"⟩, ⟨"body:29", "29", "1/l", 28, 12, "body"⟩, ⟨"body:29", "29", "1/m", 28, 15, "body"⟩, ⟨"body:29", "29", "1/n", 28, 16, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:31", "37", "", 36, 2, "body"⟩, ⟨"body:34", "10", "", 10, 1, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩]
def instr_759_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1890", 104), ("body:7", "ACT-LXXI-1973", 151), ("body:8", "ACT-XLV-1860", 399), ("body:25", "ORD-X-1961", 775), ("body:29", "Companies Ordinance, 1984", 962), ("body:43", "ACT-I-1894", 5), ("sch2:partI/1", "ACT-IX-1890", 104), ("sch2:partI/1", "ACT-XI-1886", 282), ("sch2:partI/13", "ACT-XLV-1860", 399), ("sch2:partII/2", "ACT-VII-1977", 227)]
def instr_759_defRefs : List (String × String × Nat) :=
  [("sch2:partI/3", "railway employee", 17), ("sch2:partI/4", "licensee", 11), ("sch2:partI/6", "Authority", 2), ("sch2:partI/6", "Authority", 2), ("sch2:partI/7", "Authority", 2), ("sch2:partI/8", "licensee", 11), ("sch2:partI/12", "Act", 1), ("sch2:partI/14", "Act", 1), ("sch2:partI/16", "licensee", 11), ("sch2:partI/18", "rolling stock", 25), ("sch2:partI/19", "Act", 1), ("sch2:partI/21", "Act", 1), ("sch2:partI/22", "rolling stock", 25), ("sch2:partI/23", "Act", 1)]
def instr_759 : Instr :=
  { code := "ORD-XCII-2002",
    title := "Railway Regulatory Authority Ordinance, 2002",
    year := 2002,
    sections := instr_759_sections,
    defs := instr_759_defs,
    internalRefs := instr_759_internalRefs,
    externalRefs := instr_759_externalRefs,
    defRefs := instr_759_defRefs }
theorem instr_759_missing_sec : internalMissingSectionFaults instr_759 = [] := by decide +kernel
theorem instr_759_omitted_sec : internalOmittedSectionFaults instr_759 = [] := by decide +kernel
theorem instr_759_missing_sub : internalMissingSubFaults instr_759 = [] := by decide +kernel
theorem instr_759_omitted_sub : internalOmittedSubFaults instr_759 = [] := by decide +kernel
theorem instr_759_external : externalFaults statuteIndex statuteIndexTree instr_759 = [("body:29", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_759_defrefs : defRefFaults instr_759 = [] := by decide +kernel
theorem instr_759_dup_secs : duplicateSectionKeys instr_759 = ["sch2:partII/2"] := by decide +kernel
def instr_759_dup_subs_expected_0 : List (String × String) := [("body:5", "3")]
theorem instr_759_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_759_sections_0, [], [], [], []⟩ = instr_759_dup_subs_expected_0 := by decide +kernel
def instr_759_dup_subs_expected_1 : List (String × String) := []
theorem instr_759_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_759_sections_1, [], [], [], []⟩ = instr_759_dup_subs_expected_1 := by decide +kernel
theorem instr_759_dup_subs : duplicateSubPaths instr_759 = instr_759_dup_subs_expected_0 ++ (instr_759_dup_subs_expected_1) := ((splitDupSub instr_759_sections_0 (instr_759_sections_1)).trans (appEq instr_759_dup_subs_0 instr_759_dup_subs_1))
theorem instr_759_body_gaps : bodySectionGaps instr_759 = [] := by decide +kernel

-- ORD-XIX-1944: Railway Stores (Unlawful Possession) Ordinance, 1944
def instr_760_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:railway stores", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_760_defs : List String :=
  ["railway stores"]
def instr_760_internalRefs : List InternalRef :=
  []
def instr_760_externalRefs : List (String × String × Nat) :=
  []
def instr_760_defRefs : List (String × String × Nat) :=
  []
def instr_760 : Instr :=
  { code := "ORD-XIX-1944",
    title := "Railway Stores (Unlawful Possession) Ordinance, 1944",
    year := 1944,
    sections := instr_760_sections,
    defs := instr_760_defs,
    internalRefs := instr_760_internalRefs,
    externalRefs := instr_760_externalRefs,
    defRefs := instr_760_defRefs }
theorem instr_760_missing_sec : internalMissingSectionFaults instr_760 = [] := by decide +kernel
theorem instr_760_omitted_sec : internalOmittedSectionFaults instr_760 = [] := by decide +kernel
theorem instr_760_missing_sub : internalMissingSubFaults instr_760 = [] := by decide +kernel
theorem instr_760_omitted_sub : internalOmittedSubFaults instr_760 = [] := by decide +kernel
theorem instr_760_external : externalFaults statuteIndex statuteIndexTree instr_760 = [] := by decide +kernel
theorem instr_760_defrefs : defRefFaults instr_760 = [] := by decide +kernel
theorem instr_760_dup_secs : duplicateSectionKeys instr_760 = [] := by decide +kernel
theorem instr_760_dup_subs : duplicateSubPaths instr_760 = [] := by decide +kernel
theorem instr_760_body_gaps : bodySectionGaps instr_760 = [] := by decide +kernel

-- ACT-XXV-1941: Railways (Local Authorities, Taxation) Act, 1941
def instr_761_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_761_defs : List String :=
  ["local authority"]
def instr_761_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_761_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-X-1897", 260), ("body:2", "ACT-IX-1890", 104)]
def instr_761_defRefs : List (String × String × Nat) :=
  []
def instr_761 : Instr :=
  { code := "ACT-XXV-1941",
    title := "Railways (Local Authorities, Taxation) Act, 1941",
    year := 1941,
    sections := instr_761_sections,
    defs := instr_761_defs,
    internalRefs := instr_761_internalRefs,
    externalRefs := instr_761_externalRefs,
    defRefs := instr_761_defRefs }
theorem instr_761_missing_sec : internalMissingSectionFaults instr_761 = [] := by decide +kernel
theorem instr_761_omitted_sec : internalOmittedSectionFaults instr_761 = [] := by decide +kernel
theorem instr_761_missing_sub : internalMissingSubFaults instr_761 = [] := by decide +kernel
theorem instr_761_omitted_sub : internalOmittedSubFaults instr_761 = [] := by decide +kernel
theorem instr_761_external : externalFaults statuteIndex statuteIndexTree instr_761 = [] := by decide +kernel
theorem instr_761_defrefs : defRefFaults instr_761 = [] := by decide +kernel
theorem instr_761_dup_secs : duplicateSectionKeys instr_761 = [] := by decide +kernel
theorem instr_761_dup_subs : duplicateSubPaths instr_761 = [] := by decide +kernel
theorem instr_761_body_gaps : bodySectionGaps instr_761 = [4] := by decide +kernel

-- ACT-XII-1947: Railways (Transport of Goods) Act, 1947
def instr_762_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:grains and pulses", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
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
   ⟨"sch1", "11", .inForce, []⟩]
def instr_762_defs : List String :=
  ["grains and pulses"]
def instr_762_internalRefs : List InternalRef :=
  []
def instr_762_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1890", 104), ("body:4", "ACT-IX-1890", 104), ("body:5", "ACT-IX-1890", 104)]
def instr_762_defRefs : List (String × String × Nat) :=
  []
def instr_762 : Instr :=
  { code := "ACT-XII-1947",
    title := "Railways (Transport of Goods) Act, 1947",
    year := 1947,
    sections := instr_762_sections,
    defs := instr_762_defs,
    internalRefs := instr_762_internalRefs,
    externalRefs := instr_762_externalRefs,
    defRefs := instr_762_defRefs }
theorem instr_762_missing_sec : internalMissingSectionFaults instr_762 = [] := by decide +kernel
theorem instr_762_omitted_sec : internalOmittedSectionFaults instr_762 = [] := by decide +kernel
theorem instr_762_missing_sub : internalMissingSubFaults instr_762 = [] := by decide +kernel
theorem instr_762_omitted_sub : internalOmittedSubFaults instr_762 = [] := by decide +kernel
theorem instr_762_external : externalFaults statuteIndex statuteIndexTree instr_762 = [] := by decide +kernel
theorem instr_762_defrefs : defRefFaults instr_762 = [] := by decide +kernel
theorem instr_762_dup_secs : duplicateSectionKeys instr_762 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9", "sch1:10", "sch1:11"] := by decide +kernel
theorem instr_762_dup_subs : duplicateSubPaths instr_762 = [] := by decide +kernel
theorem instr_762_body_gaps : bodySectionGaps instr_762 = [] := by decide +kernel

-- ACT-IX-1890: Railways Act, 1890
def instr_763_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:accident", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:ferry", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:inland water", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:one kilogram", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:pass", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:railway", .inForce⟩, ⟨"m/i", .inForce⟩, ⟨"m/ii", .inForce⟩, ⟨"m/iii", .inForce⟩, ⟨"m/iv", .inForce⟩, ⟨"m/v", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:railway administration", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:railway employee", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:rate", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rolling-stock", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:terminals", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:through traffic", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:ticket", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:traffic", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:tramway", .inForce⟩]⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .omitted, []⟩,
   ⟨"body", "22", .omitted, []⟩,
   ⟨"body", "23", .omitted, []⟩,
   ⟨"body", "24", .omitted, []⟩,
   ⟨"body", "25", .omitted, []⟩,
   ⟨"body", "26", .repealed, []⟩,
   ⟨"body", "27", .repealed, []⟩,
   ⟨"body", "28", .repealed, []⟩,
   ⟨"body", "29", .repealed, []⟩,
   ⟨"body", "30", .repealed, []⟩,
   ⟨"body", "31", .repealed, []⟩,
   ⟨"body", "32", .repealed, []⟩,
   ⟨"body", "33", .repealed, []⟩,
   ⟨"body", "34", .repealed, []⟩,
   ⟨"body", "35", .repealed, []⟩,
   ⟨"body", "36", .repealed, []⟩,
   ⟨"body", "37", .repealed, []⟩,
   ⟨"body", "38", .repealed, []⟩,
   ⟨"body", "39", .repealed, []⟩,
   ⟨"body", "40", .repealed, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .omitted, []⟩,
   ⟨"body", "43", .omitted, []⟩,
   ⟨"body", "44", .omitted, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "46A", .omitted, []⟩,
   ⟨"body", "46B", .omitted, []⟩,
   ⟨"body", "47", .omitted, []⟩,
   ⟨"body", "48", .omitted, []⟩,
   ⟨"body", "49", .omitted, []⟩,
   ⟨"body", "50", .omitted, []⟩,
   ⟨"body", "51", .omitted, []⟩,
   ⟨"body", "52", .omitted, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .repealed, []⟩,
   ⟨"body", "82", .omitted, []⟩,
   ⟨"body", "82A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩]
def instr_763_sections_1 : List Section :=
  [⟨"body", "84", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .omitted, []⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .omitted, []⟩,
   ⟨"body", "91", .omitted, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "113A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, []⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, []⟩,
   ⟨"body", "120", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, []⟩,
   ⟨"body", "124", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "126", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, []⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, []⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "130A", .inForce, []⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "131A", .inForce, []⟩,
   ⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, []⟩,
   ⟨"body", "133A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "136", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, [⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .repealed, []⟩,
   ⟨"body", "140", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "144", .omitted, []⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, []⟩,
   ⟨"body", "148", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "149", .repealed, []⟩,
   ⟨"body", "150", .repealed, []⟩]
def instr_763_sections : List Section :=
  instr_763_sections_0 ++ (instr_763_sections_1)
def instr_763_defs : List String :=
  ["accident", "Authority", "Collector", "ferry", "goods", "inland water", "licence", "licensee", "one kilogram", "Ordinance", "pass", "railway", "railway administration", "railway employee", "rate", "rolling-stock", "terminals", "through traffic", "ticket", "traffic", "tramway"]
def instr_763_internalRefs : List InternalRef :=
  [⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:11", "11", "1/a", 11, 1, "body"⟩, ⟨"body:11", "11", "1/b", 11, 2, "body"⟩, ⟨"body:11", "11", "1", 11, 0, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "1", 16, 0, "body"⟩, ⟨"body:15", "15", "1", 16, 0, "body"⟩, ⟨"body:15", "15", "2", 16, 3, "body"⟩, ⟨"body:54", "54", "1", 57, 0, "body"⟩, ⟨"body:55", "55", "1", 58, 0, "body"⟩, ⟨"body:55", "55", "1", 58, 0, "body"⟩, ⟨"body:55", "55", "2", 58, 1, "body"⟩, ⟨"body:55", "55", "3", 58, 2, "body"⟩, ⟨"body:58", "58", "1", 61, 0, "body"⟩, ⟨"body:58", "58", "1", 61, 0, "body"⟩, ⟨"body:58", "58", "1", 61, 0, "body"⟩, ⟨"body:59", "59", "2", 62, 1, "body"⟩, ⟨"body:59", "59", "2", 62, 1, "body"⟩, ⟨"body:61", "61", "1", 64, 0, "body"⟩, ⟨"body:66", "66", "1", 69, 0, "body"⟩, ⟨"body:68", "68", "1", 71, 0, "body"⟩, ⟨"body:71", "71", "2", 74, 1, "body"⟩, ⟨"body:75", "75", "1", 78, 0, "body"⟩, ⟨"body:78", "58", "1", 61, 0, "body"⟩, ⟨"body:82A", "82A", "2", 86, 2, "body"⟩, ⟨"body:82A", "82A", "2", 86, 2, "body"⟩, ⟨"body:82A", "82A", "1", 86, 0, "body"⟩, ⟨"body:87", "13", "", 13, 4, "body"⟩, ⟨"body:89", "54", "2", 57, 1, "body"⟩, ⟨"body:89", "65", "", 68, 0, "body"⟩, ⟨"body:92", "85", "", 89, 0, "body"⟩, ⟨"body:93", "53", "", 56, 3, "body"⟩, ⟨"body:93", "63", "", 66, 0, "body"⟩, ⟨"body:94", "62", "", 65, 0, "body"⟩, ⟨"body:94", "62", "", 65, 0, "body"⟩, ⟨"body:95", "64", "", 67, 2, "body"⟩, ⟨"body:96", "83", "", 87, 5, "body"⟩, ⟨"body:96", "84", "", 88, 3, "body"⟩, ⟨"body:99", "60", "", 63, 0, "body"⟩, ⟨"body:102", "63", "", 66, 0, "body"⟩, ⟨"body:103", "83", "", 87, 5, "body"⟩, ⟨"body:103", "84", "", 88, 3, "body"⟩, ⟨"body:106", "58", "", 61, 8, "body"⟩, ⟨"body:107", "59", "", 62, 5, "body"⟩, ⟨"body:109", "63", "", 66, 0, "body"⟩, ⟨"body:109", "63", "", 66, 0, "body"⟩, ⟨"body:109", "109", "1", 113, 0, "body"⟩, ⟨"body:109", "109", "2", 113, 1, "body"⟩, ⟨"body:110", "110", "1", 114, 0, "body"⟩, ⟨"body:112", "68", "", 71, 2, "body"⟩, ⟨"body:113", "69", "", 72, 0, "body"⟩, ⟨"body:113", "68", "2", 71, 1, "body"⟩, ⟨"body:113", "113", "1", 117, 0, "body"⟩, ⟨"body:113", "113", "2", 117, 1, "body"⟩, ⟨"body:113", "113", "1", 117, 0, "body"⟩, ⟨"body:113", "113", "2", 117, 1, "body"⟩, ⟨"body:113A", "69", "", 72, 0, "body"⟩, ⟨"body:113A", "113", "", 117, 5, "body"⟩, ⟨"body:115", "112", "", 116, 4, "body"⟩, ⟨"body:117", "71", "2", 74, 1, "body"⟩, ⟨"body:117", "71", "2", 74, 1, "body"⟩, ⟨"body:130", "130", "1", 135, 0, "body"⟩, ⟨"body:131", "100", "", 104, 0, "body"⟩, ⟨"body:131", "101", "", 105, 5, "body"⟩, ⟨"body:131", "130", "1", 135, 0, "body"⟩, ⟨"body:132", "113", "", 117, 5, "body"⟩, ⟨"body:134", "134", "1", 142, 0, "body"⟩, ⟨"body:135", "135", "1", 143, 0, "body"⟩, ⟨"body:135", "135", "1", 143, 0, "body"⟩, ⟨"body:136", "136", "1", 144, 0, "body"⟩, ⟨"body:143", "22", "", 23, 0, "body"⟩, ⟨"body:143", "34", "", 35, 0, "body"⟩, ⟨"body:143", "84", "", 88, 3, "body"⟩, ⟨"body:143", "47", "4", 50, 0, "body"⟩, ⟨"body:147", "8A", "", 8, 0, "body"⟩, ⟨"body:147", "11", "", 11, 9, "body"⟩, ⟨"body:148", "3", "5", 2, 49, "body"⟩, ⟨"body:148", "3", "6", 2, 49, "body"⟩, ⟨"body:148", "3", "7", 2, 49, "body"⟩, ⟨"body:148", "3", "4", 2, 49, "body"⟩, ⟨"body:148", "5", "", 4, 0, "body"⟩, ⟨"body:148", "21", "", 22, 0, "body"⟩, ⟨"body:148", "83", "", 87, 5, "body"⟩, ⟨"body:148", "100", "", 104, 0, "body"⟩, ⟨"body:148", "101", "", 105, 5, "body"⟩, ⟨"body:148", "103", "", 107, 0, "body"⟩, ⟨"body:148", "104", "", 108, 2, "body"⟩, ⟨"body:148", "121", "", 126, 0, "body"⟩, ⟨"body:148", "122", "", 127, 3, "body"⟩, ⟨"body:148", "125", "", 130, 5, "body"⟩]
def instr_763_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-XCII-2002", 779), ("body:3", "ACT-XI-1886", 282), ("body:10", "ACT-I-1894", 5), ("body:10", "ACT-I-1894", 5), ("body:59", "ACT-IV-1884", 77), ("body:72", "ACT-IX-1872", 102), ("body:72", "ACT-IX-1872", 102), ("body:72", "ACT-IX-1872", 102), ("body:72", "ACT-III-1865", 43), ("body:83", "ACT-XLV-1860", 399), ("body:112", "ACT-XLV-1860", 399), ("body:125", "ACT-I-1871", 0), ("body:125", "ACT-I-1871", 0), ("body:125", "ACT-I-1871", 0), ("body:125", "ACT-I-1871", 0), ("body:125", "ACT-I-1871", 0), ("body:126", "ACT-VI-1908", 195), ("body:130", "ACT-XLV-1860", 399), ("body:130", "ACT-XLV-1860", 399), ("body:131A", "ACT-V-1898", 164), ("body:132", "ACT-V-1898", 164), ("body:133A", "ACT-V-1898", 164), ("body:135", "ACT-X-1897", 260), ("body:137", "ACT-XLV-1860", 399), ("body:141", "ACT-VI-1898", 194), ("body:145", "ACT-V-1898", 164)]
def instr_763_defRefs : List (String × String × Nat) :=
  [("body:14A", "licensee", 7), ("body:148", "railway", 11)]
def instr_763 : Instr :=
  { code := "ACT-IX-1890",
    title := "Railways Act, 1890",
    year := 1890,
    sections := instr_763_sections,
    defs := instr_763_defs,
    internalRefs := instr_763_internalRefs,
    externalRefs := instr_763_externalRefs,
    defRefs := instr_763_defRefs }
theorem instr_763_missing_sec : internalMissingSectionFaults instr_763 = [] := by decide +kernel
theorem instr_763_omitted_sec : internalOmittedSectionFaults instr_763 = [("body:143", "22"), ("body:143", "34"), ("body:143", "47"), ("body:148", "5"), ("body:148", "21")] := by decide +kernel
theorem instr_763_missing_sub : internalMissingSubFaults instr_763 = [("body:148", "3", "5"), ("body:148", "3", "6"), ("body:148", "3", "7"), ("body:148", "3", "4")] := by decide +kernel
theorem instr_763_omitted_sub : internalOmittedSubFaults instr_763 = [] := by decide +kernel
theorem instr_763_external : externalFaults statuteIndex statuteIndexTree instr_763 = [] := by decide +kernel
theorem instr_763_defrefs : defRefFaults instr_763 = [] := by decide +kernel
theorem instr_763_dup_secs : duplicateSectionKeys instr_763 = [] := by decide +kernel
def instr_763_dup_subs_expected_0 : List (String × String) := []
theorem instr_763_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_763_sections_0, [], [], [], []⟩ = instr_763_dup_subs_expected_0 := by decide +kernel
def instr_763_dup_subs_expected_1 : List (String × String) := []
theorem instr_763_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_763_sections_1, [], [], [], []⟩ = instr_763_dup_subs_expected_1 := by decide +kernel
theorem instr_763_dup_subs : duplicateSubPaths instr_763 = instr_763_dup_subs_expected_0 ++ (instr_763_dup_subs_expected_1) := ((splitDupSub instr_763_sections_0 (instr_763_sections_1)).trans (appEq instr_763_dup_subs_0 instr_763_dup_subs_1))
theorem instr_763_body_gaps : bodySectionGaps instr_763 = [] := by decide +kernel

-- PO-33-1962: Railways Order, 1962
def instr_764_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"c", .omitted⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .omitted⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_764_defs : List String :=
  ["Board", "prescribed"]
def instr_764_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:4A", "4A", "4", 4, 7, "body"⟩, ⟨"body:4A", "4A", "5", 4, 14, "body"⟩, ⟨"body:4A", "4A", "4/b", 4, 9, "body"⟩, ⟨"body:8", "8", "2", 8, 1, "body"⟩, ⟨"body:8", "8", "6", 8, 7, "body"⟩, ⟨"body:9", "9", "2", 9, 3, "body"⟩, ⟨"body:9", "9", "1/b", 9, 2, "body"⟩, ⟨"body:9", "9", "1", 9, 0, "body"⟩]
def instr_764_externalRefs : List (String × String × Nat) :=
  [("body:4", "Railway Board Ordinance, 1959", 962), ("body:4", "ACT-IX-1890", 104), ("body:4A", "ORD-XCII-2002", 779), ("body:4A", "ACT-XXXV-2022", 642)]
def instr_764_defRefs : List (String × String × Nat) :=
  []
def instr_764 : Instr :=
  { code := "PO-33-1962",
    title := "Railways Order, 1962",
    year := 1962,
    sections := instr_764_sections,
    defs := instr_764_defs,
    internalRefs := instr_764_internalRefs,
    externalRefs := instr_764_externalRefs,
    defRefs := instr_764_defRefs }
theorem instr_764_missing_sec : internalMissingSectionFaults instr_764 = [] := by decide +kernel
theorem instr_764_omitted_sec : internalOmittedSectionFaults instr_764 = [] := by decide +kernel
theorem instr_764_missing_sub : internalMissingSubFaults instr_764 = [] := by decide +kernel
theorem instr_764_omitted_sub : internalOmittedSubFaults instr_764 = [] := by decide +kernel
theorem instr_764_external : externalFaults statuteIndex statuteIndexTree instr_764 = [("body:4", "Railway Board Ordinance, 1959")] := by decide +kernel
theorem instr_764_defrefs : defRefFaults instr_764 = [] := by decide +kernel
theorem instr_764_dup_secs : duplicateSectionKeys instr_764 = [] := by decide +kernel
theorem instr_764_dup_subs : duplicateSubPaths instr_764 = [] := by decide +kernel
theorem instr_764_body_gaps : bodySectionGaps instr_764 = [] := by decide +kernel

-- ACT-XVII-2011: Recognition and Enforcement (Arbitration Agreement and Foreign Arbitral) Act, 2011
def instr_765_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Article", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Contracting State", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Convention", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:foreign arbitral award", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩]
def instr_765_defs : List String :=
  ["Article", "Contracting State", "Convention", "Court", "foreign arbitral award"]
def instr_765_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "7", "", 6, 0, "body"⟩, ⟨"body:10", "2", "", 1, 10, "body"⟩]
def instr_765_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1908", 165), ("body:3", "ACT-V-1908", 165), ("body:10", "Arbitration (Protocol and Convention) Act, 1937", 962)]
def instr_765_defRefs : List (String × String × Nat) :=
  []
def instr_765 : Instr :=
  { code := "ACT-XVII-2011",
    title := "Recognition and Enforcement (Arbitration Agreement and Foreign Arbitral) Act, 2011",
    year := 2011,
    sections := instr_765_sections,
    defs := instr_765_defs,
    internalRefs := instr_765_internalRefs,
    externalRefs := instr_765_externalRefs,
    defRefs := instr_765_defRefs }
theorem instr_765_missing_sec : internalMissingSectionFaults instr_765 = [] := by decide +kernel
theorem instr_765_omitted_sec : internalOmittedSectionFaults instr_765 = [] := by decide +kernel
theorem instr_765_missing_sub : internalMissingSubFaults instr_765 = [] := by decide +kernel
theorem instr_765_omitted_sub : internalOmittedSubFaults instr_765 = [] := by decide +kernel
theorem instr_765_external : externalFaults statuteIndex statuteIndexTree instr_765 = [("body:10", "Arbitration (Protocol and Convention) Act, 1937")] := by decide +kernel
theorem instr_765_defrefs : defRefFaults instr_765 = [] := by decide +kernel
theorem instr_765_dup_secs : duplicateSectionKeys instr_765 = ["sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2"] := by decide +kernel
theorem instr_765_dup_subs : duplicateSubPaths instr_765 = [] := by decide +kernel
theorem instr_765_body_gaps : bodySectionGaps instr_765 = [] := by decide +kernel

-- ACT-XIX-1853: Recusant Witnesses Act, 1853
def instr_766_sections : List Section :=
  [⟨"body", "1", .repealed, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .repealed, []⟩,
   ⟨"body", "4", .repealed, []⟩,
   ⟨"body", "5", .repealed, []⟩,
   ⟨"body", "6", .repealed, []⟩,
   ⟨"body", "7", .repealed, []⟩,
   ⟨"body", "8", .repealed, []⟩,
   ⟨"body", "9", .repealed, []⟩,
   ⟨"body", "10", .repealed, []⟩,
   ⟨"body", "11", .repealed, []⟩,
   ⟨"body", "12", .repealed, []⟩,
   ⟨"body", "13", .repealed, []⟩,
   ⟨"body", "14", .repealed, []⟩,
   ⟨"body", "15", .repealed, []⟩,
   ⟨"body", "16", .repealed, []⟩,
   ⟨"body", "17", .repealed, []⟩,
   ⟨"body", "18", .repealed, []⟩,
   ⟨"body", "19", .repealed, []⟩,
   ⟨"body", "20", .repealed, []⟩,
   ⟨"body", "21", .repealed, []⟩,
   ⟨"body", "22", .repealed, []⟩,
   ⟨"body", "23", .repealed, []⟩,
   ⟨"body", "24", .repealed, []⟩,
   ⟨"body", "25", .repealed, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .repealed, []⟩,
   ⟨"body", "28", .repealed, []⟩,
   ⟨"body", "29", .repealed, []⟩,
   ⟨"body", "30", .repealed, []⟩,
   ⟨"body", "31", .repealed, []⟩,
   ⟨"body", "32", .repealed, []⟩,
   ⟨"body", "33", .repealed, []⟩,
   ⟨"body", "34", .repealed, []⟩,
   ⟨"body", "35", .repealed, []⟩,
   ⟨"body", "36", .repealed, []⟩,
   ⟨"body", "37", .repealed, []⟩,
   ⟨"body", "38", .repealed, []⟩,
   ⟨"body", "39", .repealed, []⟩,
   ⟨"body", "40", .repealed, []⟩,
   ⟨"body", "41", .repealed, []⟩,
   ⟨"body", "42", .repealed, []⟩,
   ⟨"body", "43", .repealed, []⟩,
   ⟨"body", "44", .repealed, []⟩]
def instr_766_defs : List String :=
  []
def instr_766_internalRefs : List InternalRef :=
  []
def instr_766_externalRefs : List (String × String × Nat) :=
  []
def instr_766_defRefs : List (String × String × Nat) :=
  []
def instr_766 : Instr :=
  { code := "ACT-XIX-1853",
    title := "Recusant Witnesses Act, 1853",
    year := 1853,
    sections := instr_766_sections,
    defs := instr_766_defs,
    internalRefs := instr_766_internalRefs,
    externalRefs := instr_766_externalRefs,
    defRefs := instr_766_defRefs }
theorem instr_766_missing_sec : internalMissingSectionFaults instr_766 = [] := by decide +kernel
theorem instr_766_omitted_sec : internalOmittedSectionFaults instr_766 = [] := by decide +kernel
theorem instr_766_missing_sub : internalMissingSubFaults instr_766 = [] := by decide +kernel
theorem instr_766_omitted_sub : internalOmittedSubFaults instr_766 = [] := by decide +kernel
theorem instr_766_external : externalFaults statuteIndex statuteIndexTree instr_766 = [] := by decide +kernel
theorem instr_766_defrefs : defRefFaults instr_766 = [] := by decide +kernel
theorem instr_766_dup_secs : duplicateSectionKeys instr_766 = [] := by decide +kernel
theorem instr_766_dup_subs : duplicateSubPaths instr_766 = [] := by decide +kernel
theorem instr_766_body_gaps : bodySectionGaps instr_766 = [] := by decide +kernel

-- ACT-VIII-1897: Reformatory Schools Act, 1897
def instr_767_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .repealed, []⟩,
   ⟨"body", "4", .inForce, [⟨"def:youthful offender", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Inspector General", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/d", .inForce⟩, ⟨"1/ii/e", .inForce⟩, ⟨"1/ii/f", .inForce⟩, ⟨"1/ii/g", .inForce⟩, ⟨"1/ii/h", .inForce⟩, ⟨"1/ii/i", .inForce⟩, ⟨"1/ii/j", .inForce⟩, ⟨"1/ii/k", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .repealed, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩]
def instr_767_defs : List String :=
  ["youthful offender", "Inspector General"]
def instr_767_internalRefs : List InternalRef :=
  [⟨"body:7", "6", "", 5, 4, "body"⟩, ⟨"body:10", "8", "", 7, 5, "body"⟩, ⟨"body:11", "8", "", 7, 5, "body"⟩, ⟨"body:11", "9", "", 8, 2, "body"⟩, ⟨"body:11", "10", "", 9, 0, "body"⟩, ⟨"body:11", "8", "", 7, 5, "body"⟩, ⟨"body:11", "9", "1", 8, 0, "body"⟩, ⟨"body:22", "18", "", 17, 2, "body"⟩, ⟨"body:23", "17", "", 16, 3, "body"⟩, ⟨"body:23", "6", "", 5, 4, "body"⟩, ⟨"body:24", "17", "", 16, 3, "body"⟩, ⟨"body:24", "18", "", 17, 2, "body"⟩, ⟨"body:24", "22", "", 21, 2, "body"⟩, ⟨"body:24", "18", "", 17, 2, "body"⟩, ⟨"body:25", "5", "b", 4, 1, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:27", "26", "", 25, 15, "body"⟩, ⟨"body:31", "8", "", 7, 5, "body"⟩]
def instr_767_externalRefs : List (String × String × Nat) :=
  [("body:16", "ACT-V-1898", 164), ("body:32", "ACT-V-1898", 164)]
def instr_767_defRefs : List (String × String × Nat) :=
  []
def instr_767 : Instr :=
  { code := "ACT-VIII-1897",
    title := "Reformatory Schools Act, 1897",
    year := 1897,
    sections := instr_767_sections,
    defs := instr_767_defs,
    internalRefs := instr_767_internalRefs,
    externalRefs := instr_767_externalRefs,
    defRefs := instr_767_defRefs }
theorem instr_767_missing_sec : internalMissingSectionFaults instr_767 = [] := by decide +kernel
theorem instr_767_omitted_sec : internalOmittedSectionFaults instr_767 = [] := by decide +kernel
theorem instr_767_missing_sub : internalMissingSubFaults instr_767 = [] := by decide +kernel
theorem instr_767_omitted_sub : internalOmittedSubFaults instr_767 = [] := by decide +kernel
theorem instr_767_external : externalFaults statuteIndex statuteIndexTree instr_767 = [] := by decide +kernel
theorem instr_767_defrefs : defRefFaults instr_767 = [] := by decide +kernel
theorem instr_767_dup_secs : duplicateSectionKeys instr_767 = [] := by decide +kernel
theorem instr_767_dup_subs : duplicateSubPaths instr_767 = [] := by decide +kernel
theorem instr_767_body_gaps : bodySectionGaps instr_767 = [] := by decide +kernel

-- ORD-LVI-2001: Regional Development Finance Corporation and Small Business Finance Corporation (Amalgamation and Conversion) Ordinance, 2001
def instr_768_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:contracts", .inForce⟩, ⟨"def:effective date", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:liabilities", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:order", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:proceedings", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:R.D.F.C.", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:S.B.F.C.", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:transfer", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:undertaking", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_768_defs : List String :=
  ["assets", "company", "contracts", "effective date", "liabilities", "order", "proceedings", "R.D.F.C.", "S.B.F.C.", "transfer", "undertaking"]
def instr_768_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:2", "5", "1", 4, 0, "body"⟩, ⟨"body:4", "3", "", 2, 0, "body"⟩, ⟨"body:5", "3", "", 2, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_768_externalRefs : List (String × String × Nat) :=
  [("body:2", "Finance Corporation Ordinance, 1985", 962), ("body:2", "Small Business Finance Corporation Act, 1972", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:4", "Companies Ordinance, 1984", 962), ("body:4", "Companies Ordinance, 1984", 962), ("body:14", "Regional Development Finance Corporation Ordinance, 1985", 962), ("body:14", "Business Finance Corporation Act, 1972", 962)]
def instr_768_defRefs : List (String × String × Nat) :=
  []
def instr_768 : Instr :=
  { code := "ORD-LVI-2001",
    title := "Regional Development Finance Corporation and Small Business Finance Corporation (Amalgamation and Conversion) Ordinance, 2001",
    year := 2001,
    sections := instr_768_sections,
    defs := instr_768_defs,
    internalRefs := instr_768_internalRefs,
    externalRefs := instr_768_externalRefs,
    defRefs := instr_768_defRefs }
theorem instr_768_missing_sec : internalMissingSectionFaults instr_768 = [] := by decide +kernel
theorem instr_768_omitted_sec : internalOmittedSectionFaults instr_768 = [] := by decide +kernel
theorem instr_768_missing_sub : internalMissingSubFaults instr_768 = [] := by decide +kernel
theorem instr_768_omitted_sub : internalOmittedSubFaults instr_768 = [] := by decide +kernel
theorem instr_768_external : externalFaults statuteIndex statuteIndexTree instr_768 = [("body:2", "Finance Corporation Ordinance, 1985"), ("body:2", "Small Business Finance Corporation Act, 1972"), ("body:2", "Companies Ordinance, 1984"), ("body:4", "Companies Ordinance, 1984"), ("body:4", "Companies Ordinance, 1984"), ("body:14", "Regional Development Finance Corporation Ordinance, 1985"), ("body:14", "Business Finance Corporation Act, 1972")] := by decide +kernel
theorem instr_768_defrefs : defRefFaults instr_768 = [] := by decide +kernel
theorem instr_768_dup_secs : duplicateSectionKeys instr_768 = [] := by decide +kernel
theorem instr_768_dup_subs : duplicateSubPaths instr_768 = [] := by decide +kernel
theorem instr_768_body_gaps : bodySectionGaps instr_768 = [] := by decide +kernel

-- ORD-XLV-2000: Registered Designs Ordinance, 2000
def instr_769_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:article", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:assignee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Convention country", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:registration of design", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:design", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Patent Office", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"i/iv", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"def:register", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:registrar", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:set of articles", .inForce⟩, ⟨"1/m/i", .inForce⟩, ⟨"1/m/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩]
def instr_769_defs : List String :=
  ["article", "assignee", "Convention country", "registration of design", "design", "Patent Office", "prescribed", "register", "registrar", "rules", "set of articles"]
def instr_769_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "", 10, 0, "body"⟩, ⟨"body:2", "4", "", 3, 0, "body"⟩, ⟨"body:2", "13", "", 12, 5, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:15", "15", "3", 14, 2, "body"⟩, ⟨"body:17", "17", "2", 16, 1, "body"⟩, ⟨"body:18", "18", "2", 17, 1, "body"⟩, ⟨"body:21", "21", "2", 20, 1, "body"⟩, ⟨"body:22", "22", "2", 21, 1, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:27", "7", "", 6, 4, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩]
def instr_769_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LXI-2000", 730), ("body:26", "ORD-LXI-2000", 730), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962), ("body:36", "Patents and Designs Act, 1911", 962)]
def instr_769_defRefs : List (String × String × Nat) :=
  []
def instr_769 : Instr :=
  { code := "ORD-XLV-2000",
    title := "Registered Designs Ordinance, 2000",
    year := 2000,
    sections := instr_769_sections,
    defs := instr_769_defs,
    internalRefs := instr_769_internalRefs,
    externalRefs := instr_769_externalRefs,
    defRefs := instr_769_defRefs }
theorem instr_769_missing_sec : internalMissingSectionFaults instr_769 = [] := by decide +kernel
theorem instr_769_omitted_sec : internalOmittedSectionFaults instr_769 = [] := by decide +kernel
theorem instr_769_missing_sub : internalMissingSubFaults instr_769 = [] := by decide +kernel
theorem instr_769_omitted_sub : internalOmittedSubFaults instr_769 = [] := by decide +kernel
theorem instr_769_external : externalFaults statuteIndex statuteIndexTree instr_769 = [("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911"), ("body:36", "Patents and Designs Act, 1911")] := by decide +kernel
theorem instr_769_defrefs : defRefFaults instr_769 = [] := by decide +kernel
theorem instr_769_dup_secs : duplicateSectionKeys instr_769 = [] := by decide +kernel
theorem instr_769_dup_subs : duplicateSubPaths instr_769 = [] := by decide +kernel
theorem instr_769_body_gaps : bodySectionGaps instr_769 = [] := by decide +kernel

-- ORD-XLIX-2000: Registered Layout-Designs of Integrated Circuits Ordinance, 2000
def instr_770_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:integrated circuit", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:layout-design", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Patent Office", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:protection", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:registration", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:right-holder", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:regulations", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iii/a", .inForce⟩, ⟨"3/iii/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/iii/c", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/ii", .inForce⟩, ⟨"8/iii", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_770_defs : List String :=
  ["Controller", "integrated circuit", "layout-design", "Patent Office", "prescribed", "protection", "registration", "right-holder", "regulations"]
def instr_770_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 5, "body"⟩, ⟨"body:2", "8", "", 7, 2, "body"⟩, ⟨"body:2", "4", "", 3, 5, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:5", "17", "", 16, 14, "body"⟩, ⟨"body:5", "3", "", 2, 2, "body"⟩, ⟨"body:5", "3", "", 2, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1/ii", 4, 2, "body"⟩, ⟨"body:5", "5", "1/ii", 4, 2, "body"⟩, ⟨"body:5", "5", "1/ii", 4, 2, "body"⟩, ⟨"body:7", "4", "", 3, 5, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩, ⟨"body:7", "7", "4", 6, 12, "body"⟩, ⟨"body:8", "7", "", 6, 16, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "3", "", 2, 2, "body"⟩, ⟨"body:13", "4", "", 3, 5, "body"⟩, ⟨"body:13", "4", "", 3, 5, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 4, "body"⟩, ⟨"body:15", "5", "", 4, 9, "body"⟩, ⟨"body:15", "8", "", 7, 2, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:16", "5", "", 4, 9, "body"⟩, ⟨"body:17", "17", "2", 16, 3, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "5", 16, 6, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1/ii", 16, 2, "body"⟩, ⟨"body:19", "17", "", 16, 14, "body"⟩]
def instr_770_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LXI-2000", 730), ("body:2", "ACT-V-1908", 165), ("body:2", "ORD-LXI-2000", 730)]
def instr_770_defRefs : List (String × String × Nat) :=
  []
def instr_770 : Instr :=
  { code := "ORD-XLIX-2000",
    title := "Registered Layout-Designs of Integrated Circuits Ordinance, 2000",
    year := 2000,
    sections := instr_770_sections,
    defs := instr_770_defs,
    internalRefs := instr_770_internalRefs,
    externalRefs := instr_770_externalRefs,
    defRefs := instr_770_defRefs }
theorem instr_770_missing_sec : internalMissingSectionFaults instr_770 = [] := by decide +kernel
theorem instr_770_omitted_sec : internalOmittedSectionFaults instr_770 = [] := by decide +kernel
theorem instr_770_missing_sub : internalMissingSubFaults instr_770 = [] := by decide +kernel
theorem instr_770_omitted_sub : internalOmittedSubFaults instr_770 = [] := by decide +kernel
theorem instr_770_external : externalFaults statuteIndex statuteIndexTree instr_770 = [] := by decide +kernel
theorem instr_770_defrefs : defRefFaults instr_770 = [] := by decide +kernel
theorem instr_770_dup_secs : duplicateSectionKeys instr_770 = [] := by decide +kernel
theorem instr_770_dup_subs : duplicateSubPaths instr_770 = [] := by decide +kernel
theorem instr_770_body_gaps : bodySectionGaps instr_770 = [] := by decide +kernel

-- ACT-XVI-1908: Registration Act, 1908
def instr_771_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:addition", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:book", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"def:co-operative society", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:District Court", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:endorsed", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:immoveable property", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:lease", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:moveable property", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:representative", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .repealed, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .repealed, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/ba", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "56", .repealed, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_771_sections_1 : List Section :=
  [⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "70A", .inForce, []⟩,
   ⟨"body", "70B", .inForce, [⟨"def:Photo Registrar", .inForce⟩]⟩,
   ⟨"body", "70C", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "70D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "70E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/g/i", .inForce⟩, ⟨"3/g/ii", .inForce⟩]⟩,
   ⟨"body", "70F", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .repealed, []⟩,
   ⟨"body", "93", .repealed, []⟩]
def instr_771_sections : List Section :=
  instr_771_sections_0 ++ (instr_771_sections_1)
def instr_771_defs : List String :=
  ["addition", "book", "co-operative society", "District Court", "endorsed", "immoveable property", "lease", "minor", "moveable property", "representative", "Photo Registrar"]
def instr_771_internalRefs : List InternalRef :=
  [⟨"body:11", "68", "", 69, 2, "body"⟩, ⟨"body:11", "72", "", 79, 2, "body"⟩, ⟨"body:13", "10", "", 9, 1, "body"⟩, ⟨"body:13", "11", "", 10, 0, "body"⟩, ⟨"body:13", "12", "", 11, 0, "body"⟩, ⟨"body:17", "17", "1/o", 16, 25, "body"⟩, ⟨"body:17", "17", "1/b", 16, 2, "body"⟩, ⟨"body:17", "17", "1/c", 16, 5, "body"⟩, ⟨"body:18", "17", "", 16, 25, "body"⟩, ⟨"body:22", "21", "", 20, 4, "body"⟩, ⟨"body:22", "21", "2", 20, 1, "body"⟩, ⟨"body:22", "21", "3", 20, 2, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:23", "24", "", 24, 0, "body"⟩, ⟨"body:23", "25", "", 25, 2, "body"⟩, ⟨"body:23", "26", "", 26, 2, "body"⟩, ⟨"body:28", "17", "1/a", 16, 1, "body"⟩, ⟨"body:28", "17", "1/b", 16, 2, "body"⟩, ⟨"body:28", "17", "1/c", 16, 5, "body"⟩, ⟨"body:28", "17", "1/d", 16, 6, "body"⟩, ⟨"body:28", "17", "1/e", 16, 7, "body"⟩, ⟨"body:28", "17", "2", 16, 9, "body"⟩, ⟨"body:28", "18", "", 17, 0, "body"⟩, ⟨"body:28", "28", "1", 28, 0, "body"⟩, ⟨"body:29", "28", "", 28, 4, "body"⟩, ⟨"body:30", "28", "", 28, 4, "body"⟩, ⟨"body:32", "89", "", 96, 4, "body"⟩, ⟨"body:33", "32", "", 32, 3, "body"⟩, ⟨"body:33", "33", "1/a", 33, 1, "body"⟩, ⟨"body:33", "33", "1/b", 33, 2, "body"⟩, ⟨"body:34", "41", "", 41, 5, "body"⟩, ⟨"body:34", "43", "", 43, 2, "body"⟩, ⟨"body:34", "45", "", 45, 2, "body"⟩, ⟨"body:34", "69", "", 70, 12, "body"⟩, ⟨"body:34", "75", "", 82, 4, "body"⟩, ⟨"body:34", "77", "", 84, 3, "body"⟩, ⟨"body:34", "88", "", 95, 2, "body"⟩, ⟨"body:34", "89", "", 96, 4, "body"⟩, ⟨"body:34", "23", "", 22, 1, "body"⟩, ⟨"body:34", "24", "", 24, 0, "body"⟩, ⟨"body:34", "25", "", 25, 2, "body"⟩, ⟨"body:34", "26", "", 26, 2, "body"⟩, ⟨"body:34", "25", "", 25, 2, "body"⟩, ⟨"body:34", "34", "1", 34, 0, "body"⟩, ⟨"body:34", "34", "1", 34, 0, "body"⟩, ⟨"body:35", "58", "", 59, 5, "body"⟩, ⟨"body:35", "61", "", 62, 2, "body"⟩, ⟨"body:41", "40", "", 40, 2, "body"⟩, ⟨"body:45", "42", "", 42, 2, "body"⟩, ⟨"body:45", "44", "", 44, 0, "body"⟩, ⟨"body:45", "45", "1", 45, 0, "body"⟩, ⟨"body:50", "17", "1/a", 16, 1, "body"⟩, ⟨"body:50", "17", "1/b", 16, 2, "body"⟩, ⟨"body:50", "17", "1/c", 16, 5, "body"⟩, ⟨"body:50", "17", "1/d", 16, 6, "body"⟩, ⟨"body:50", "18", "", 17, 0, "body"⟩, ⟨"body:50", "17", "1", 16, 0, "body"⟩, ⟨"body:50", "50", "1", 51, 0, "body"⟩, ⟨"body:50", "50", "1", 51, 0, "body"⟩, ⟨"body:51", "17", "", 16, 25, "body"⟩, ⟨"body:51", "18", "", 17, 0, "body"⟩, ⟨"body:51", "89", "", 96, 4, "body"⟩, ⟨"body:51", "18", "", 17, 0, "body"⟩, ⟨"body:51", "51", "1", 52, 0, "body"⟩, ⟨"body:52", "62", "", 63, 2, "body"⟩, ⟨"body:55", "21", "", 20, 4, "body"⟩, ⟨"body:55", "55", "1", 56, 0, "body"⟩, ⟨"body:57", "62", "", 63, 2, "body"⟩, ⟨"body:58", "89", "", 96, 4, "body"⟩, ⟨"body:59", "52", "", 53, 5, "body"⟩, ⟨"body:59", "58", "", 59, 5, "body"⟩, ⟨"body:60", "34", "", 34, 9, "body"⟩, ⟨"body:60", "35", "", 35, 10, "body"⟩, ⟨"body:60", "58", "", 59, 5, "body"⟩, ⟨"body:60", "59", "", 60, 0, "body"⟩, ⟨"body:60", "59", "", 60, 0, "body"⟩, ⟨"body:61", "59", "", 60, 0, "body"⟩, ⟨"body:61", "60", "", 61, 2, "body"⟩, ⟨"body:61", "21", "", 20, 4, "body"⟩, ⟨"body:61", "52", "", 53, 5, "body"⟩, ⟨"body:62", "19", "", 18, 0, "body"⟩, ⟨"body:62", "19", "", 18, 0, "body"⟩, ⟨"body:62", "59", "", 60, 0, "body"⟩, ⟨"body:62", "60", "", 61, 2, "body"⟩, ⟨"body:62", "57", "", 58, 5, "body"⟩, ⟨"body:62", "64", "", 65, 0, "body"⟩, ⟨"body:62", "65", "", 66, 2, "body"⟩, ⟨"body:62", "66", "", 67, 4, "body"⟩, ⟨"body:65", "21", "", 20, 4, "body"⟩, ⟨"body:66", "21", "", 20, 4, "body"⟩, ⟨"body:67", "30", "2", 30, 1, "body"⟩, ⟨"body:67", "66", "1", 67, 0, "body"⟩, ⟨"body:69", "21", "", 20, 4, "body"⟩, ⟨"body:69", "25", "", 25, 2, "body"⟩, ⟨"body:69", "34", "", 34, 9, "body"⟩, ⟨"body:69", "63", "", 64, 3, "body"⟩, ⟨"body:69", "51", "", 52, 5, "body"⟩, ⟨"body:70", "25", "", 25, 2, "body"⟩, ⟨"body:70", "34", "", 34, 9, "body"⟩, ⟨"body:70A", "70D", "", 75, 2, "body"⟩, ⟨"body:70E", "70D", "", 75, 2, "body"⟩, ⟨"body:70E", "35", "", 35, 10, "body"⟩, ⟨"body:70E", "41", "", 41, 5, "body"⟩, ⟨"body:70E", "52", "", 53, 5, "body"⟩, ⟨"body:70E", "19", "", 18, 0, "body"⟩, ⟨"body:70E", "62", "", 63, 2, "body"⟩, ⟨"body:70E", "16", "", 15, 3, "body"⟩, ⟨"body:70E", "19", "", 18, 0, "body"⟩, ⟨"body:70E", "21", "4", 20, 3, "body"⟩, ⟨"body:70E", "52", "1/c", 53, 3, "body"⟩, ⟨"body:70E", "53", "", 54, 0, "body"⟩, ⟨"body:70E", "60", "1", 61, 0, "body"⟩, ⟨"body:70E", "61", "1", 62, 0, "body"⟩, ⟨"body:70E", "62", "1", 63, 0, "body"⟩, ⟨"body:72", "58", "", 59, 5, "body"⟩, ⟨"body:72", "59", "", 60, 0, "body"⟩, ⟨"body:72", "60", "", 61, 2, "body"⟩, ⟨"body:73", "71", "", 78, 2, "body"⟩, ⟨"body:75", "58", "", 59, 5, "body"⟩, ⟨"body:75", "59", "", 60, 0, "body"⟩, ⟨"body:75", "60", "", 61, 2, "body"⟩, ⟨"body:75", "74", "", 81, 2, "body"⟩, ⟨"body:76", "72", "", 79, 2, "body"⟩, ⟨"body:76", "75", "", 82, 4, "body"⟩, ⟨"body:76", "72", "", 79, 2, "body"⟩, ⟨"body:77", "72", "", 79, 2, "body"⟩, ⟨"body:77", "76", "", 83, 4, "body"⟩, ⟨"body:77", "75", "2", 82, 1, "body"⟩, ⟨"body:77", "75", "3", 82, 2, "body"⟩, ⟨"body:78", "30", "", 30, 2, "body"⟩, ⟨"body:82", "19", "", 18, 0, "body"⟩, ⟨"body:82", "21", "", 20, 4, "body"⟩, ⟨"body:88", "58", "", 59, 5, "body"⟩, ⟨"body:89", "17", "2/x", 16, 19, "body"⟩, ⟨"body:91", "90", "1/a", 97, 1, "body"⟩, ⟨"body:91", "90", "1/b", 97, 2, "body"⟩, ⟨"body:91", "90", "1/c", 97, 3, "body"⟩, ⟨"body:91", "90", "1/e", 97, 5, "body"⟩, ⟨"body:91", "91", "d", 98, 0, "body"⟩]
def instr_771_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1912", 28), ("body:17", "Indian Registration Act, 1866", 962), ("body:17", "Indian Registration Act, 1871", 962), ("body:17", "Indian Registration Act, 1877", 962), ("body:17", "ACT-XIX-1883", 357), ("body:17", "West Pakistan Agriculturist's Act, 1958", 962), ("body:17", "Agricultural Development Bank Ordinance, 1961", 962), ("body:46", "ACT-XXXIX-1925", 630), ("body:46A", "Registration (Amendment) Ordinance, 1962", 962), ("body:46A", "Registration (Amendment) Ordinance, 1962", 962), ("body:46A", "Records Act, 1917", 962), ("body:48", "ACT-IV-1882", 76), ("body:50", "ACT-IV-1882", 76), ("body:50", "ACT-I-1877", 1), ("body:50", "Indian Registration Act, 1866", 962), ("body:50", "Indian Registration Act, 1871", 962), ("body:50", "Indian Registration Act, 1877", 962), ("body:51", "Act and of the Evidence Act, 1872", 962), ("body:55", "Act and of the Evidence Act, 1872", 962), ("body:75", "ACT-V-1908", 165), ("body:78", "Banking Tribunals Ordinance, 1984", 962), ("body:81", "ACT-XLV-1860", 399), ("body:84", "ACT-XLV-1860", 399), ("body:84", "ACT-XLV-1860", 399), ("body:89", "ACT-XIX-1883", 357), ("body:89", "ACT-V-1908", 165), ("body:90", "Act or in the Indian Registration Act, 1877", 962), ("body:90", "Indian Registration Act, 1871", 962), ("body:90", "Sind Land Revenue Code, 1879", 962), ("body:90", "Sind Land Revenue Code, 1879", 962)]
def instr_771_defRefs : List (String × String × Nat) :=
  []
def instr_771 : Instr :=
  { code := "ACT-XVI-1908",
    title := "Registration Act, 1908",
    year := 1908,
    sections := instr_771_sections,
    defs := instr_771_defs,
    internalRefs := instr_771_internalRefs,
    externalRefs := instr_771_externalRefs,
    defRefs := instr_771_defRefs }
theorem instr_771_missing_sec : internalMissingSectionFaults instr_771 = [] := by decide +kernel
theorem instr_771_omitted_sec : internalOmittedSectionFaults instr_771 = [] := by decide +kernel
theorem instr_771_missing_sub : internalMissingSubFaults instr_771 = [("body:17", "17", "1/o"), ("body:91", "91", "d")] := by decide +kernel
theorem instr_771_omitted_sub : internalOmittedSubFaults instr_771 = [] := by decide +kernel
theorem instr_771_external : externalFaults statuteIndex statuteIndexTree instr_771 = [("body:17", "Indian Registration Act, 1866"), ("body:17", "Indian Registration Act, 1871"), ("body:17", "Indian Registration Act, 1877"), ("body:17", "West Pakistan Agriculturist's Act, 1958"), ("body:17", "Agricultural Development Bank Ordinance, 1961"), ("body:46A", "Registration (Amendment) Ordinance, 1962"), ("body:46A", "Registration (Amendment) Ordinance, 1962"), ("body:46A", "Records Act, 1917"), ("body:50", "Indian Registration Act, 1866"), ("body:50", "Indian Registration Act, 1871"), ("body:50", "Indian Registration Act, 1877"), ("body:51", "Act and of the Evidence Act, 1872"), ("body:55", "Act and of the Evidence Act, 1872"), ("body:78", "Banking Tribunals Ordinance, 1984"), ("body:90", "Act or in the Indian Registration Act, 1877"), ("body:90", "Indian Registration Act, 1871"), ("body:90", "Sind Land Revenue Code, 1879"), ("body:90", "Sind Land Revenue Code, 1879")] := by decide +kernel
theorem instr_771_defrefs : defRefFaults instr_771 = [] := by decide +kernel
theorem instr_771_dup_secs : duplicateSectionKeys instr_771 = [] := by decide +kernel
def instr_771_dup_subs_expected_0 : List (String × String) := [("body:50", "1")]
theorem instr_771_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_771_sections_0, [], [], [], []⟩ = instr_771_dup_subs_expected_0 := by decide +kernel
def instr_771_dup_subs_expected_1 : List (String × String) := []
theorem instr_771_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_771_sections_1, [], [], [], []⟩ = instr_771_dup_subs_expected_1 := by decide +kernel
theorem instr_771_dup_subs : duplicateSubPaths instr_771 = instr_771_dup_subs_expected_0 ++ (instr_771_dup_subs_expected_1) := ((splitDupSub instr_771_sections_0 (instr_771_sections_1)).trans (appEq instr_771_dup_subs_0 instr_771_dup_subs_1))
theorem instr_771_body_gaps : bodySectionGaps instr_771 = [] := by decide +kernel

-- ACT-XVI-1939: Registration of Foreigners Act, 1939
def instr_772_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:foreigner", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .omitted, []⟩]
def instr_772_defs : List String :=
  ["foreigner", "prescribed"]
def instr_772_internalRefs : List InternalRef :=
  []
def instr_772_externalRefs : List (String × String × Nat) :=
  [("body:4", "Evidence Act, 1872", 962)]
def instr_772_defRefs : List (String × String × Nat) :=
  []
def instr_772 : Instr :=
  { code := "ACT-XVI-1939",
    title := "Registration of Foreigners Act, 1939",
    year := 1939,
    sections := instr_772_sections,
    defs := instr_772_defs,
    internalRefs := instr_772_internalRefs,
    externalRefs := instr_772_externalRefs,
    defRefs := instr_772_defRefs }
theorem instr_772_missing_sec : internalMissingSectionFaults instr_772 = [] := by decide +kernel
theorem instr_772_omitted_sec : internalOmittedSectionFaults instr_772 = [] := by decide +kernel
theorem instr_772_missing_sub : internalMissingSubFaults instr_772 = [] := by decide +kernel
theorem instr_772_omitted_sub : internalOmittedSubFaults instr_772 = [] := by decide +kernel
theorem instr_772_external : externalFaults statuteIndex statuteIndexTree instr_772 = [("body:4", "Evidence Act, 1872")] := by decide +kernel
theorem instr_772_defrefs : defRefFaults instr_772 = [] := by decide +kernel
theorem instr_772_dup_secs : duplicateSectionKeys instr_772 = [] := by decide +kernel
theorem instr_772_dup_subs : duplicateSubPaths instr_772 = [] := by decide +kernel
theorem instr_772_body_gaps : bodySectionGaps instr_772 = [] := by decide +kernel

-- ACT-XL-1997: Regulation of Generation Transmission and Distribution of Electric Power Act, 1997
def instr_773_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:bulk-power consumer", .inForce⟩, ⟨"iia", .inForce⟩, ⟨"def:captive generating plant", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"iiia", .inForce⟩, ⟨"def:consolidated accounts", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:consumer", .inForce⟩, ⟨"iva", .inForce⟩, ⟨"def:consumer category", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:distribution", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:distribution company", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:distribution facilities", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:distribution voltage", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:electric power", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:electric power service", .inForce⟩, ⟨"xa", .inForce⟩, ⟨"def:electric power supplier", .inForce⟩, ⟨"xb", .inForce⟩, ⟨"def:electric power trader", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:generation", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:generation company", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:generation facility", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:inter-connection service", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:KESC", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"xviia", .inForce⟩, ⟨"def:market operator", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:minimum transmission voltage", .inForce⟩, ⟨"xixa", .inForce⟩, ⟨"def:national electricity policy", .inForce⟩, ⟨"xixb", .inForce⟩, ⟨"def:national electricity plan", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:national grid company", .inForce⟩, ⟨"xxa", .inForce⟩, ⟨"def:PEDO", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxiia", .inForce⟩, ⟨"def:provincial grid company", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:public sector project", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxiva", .inForce⟩, ⟨"def:renewable electricity", .inForce⟩, ⟨"xxiva/a", .inForce⟩, ⟨"xxiva/b", .inForce⟩, ⟨"xxivb", .inForce⟩, ⟨"def:service territory", .inForce⟩, ⟨"xxv", .omitted⟩, ⟨"xxva", .inForce⟩, ⟨"def:specified", .inForce⟩, ⟨"xxvb", .inForce⟩, ⟨"def:system operator", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:transmission", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:transmission facilities", .inForce⟩, ⟨"xxvii/a", .inForce⟩, ⟨"xxvii/b", .inForce⟩, ⟨"xxviia", .inForce⟩, ⟨"def:uniform tariff applicant", .inForce⟩, ⟨"xxviib", .inForce⟩, ⟨"def:uniform tariff application", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:WAPDA", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"2/d/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/aa", .inForce⟩, ⟨"2/ab", .inForce⟩, ⟨"2/ac", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .omitted⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/ia", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "8B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .omitted⟩]⟩,
   ⟨"body", "12A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"2/b/v", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"2/c/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "12C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "12D", .inForce, []⟩,
   ⟨"body", "12E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12F", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_773_sections_1 : List Section :=
  [⟨"body", "12G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12H", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "12I", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12J", .inForce, []⟩,
   ⟨"body", "12K", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "14C", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .inForce, [⟨"l", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "18A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "18B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "23A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23B", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "23C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "23D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "23E", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "23F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "23G", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩]
def instr_773_sections_2 : List Section :=
  [⟨"body", "27A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "27B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .omitted, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/iii", .inForce⟩, ⟨"7/iv", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/expl", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"ab", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "35A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_773_sections : List Section :=
  instr_773_sections_0 ++ (instr_773_sections_1 ++ (instr_773_sections_2))
def instr_773_defs : List String :=
  ["Authority", "bulk-power consumer", "captive generating plant", "Chairman", "consolidated accounts", "consumer", "consumer category", "distribution", "distribution company", "distribution facilities", "distribution voltage", "electric power", "electric power service", "electric power supplier", "electric power trader", "generation", "generation company", "generation facility", "inter-connection service", "KESC", "licence", "licensee", "market operator", "member", "minimum transmission voltage", "national electricity policy", "national electricity plan", "national grid company", "PEDO", "person", "prescribed", "provincial grid company", "public sector project", "regulations", "renewable electricity", "service territory", "specified", "system operator", "transmission", "transmission facilities", "uniform tariff applicant", "uniform tariff application", "WAPDA"]
def instr_773_internalRefs : List InternalRef :=
  [⟨"body:1", "23A", "", 43, 9, "body"⟩, ⟨"body:1", "23B", "", 44, 5, "body"⟩, ⟨"body:1", "23G", "", 49, 14, "body"⟩, ⟨"body:1", "23H", "", 50, 4, "body"⟩, ⟨"body:2", "3", "", 2, 29, "body"⟩, ⟨"body:2", "14A", "", 28, 12, "body"⟩, ⟨"body:2", "14A", "", 28, 12, "body"⟩, ⟨"body:2", "17", "", 34, 6, "body"⟩, ⟨"body:2", "18A", "", 36, 6, "body"⟩, ⟨"body:2", "20", "", 39, 8, "body"⟩, ⟨"body:2", "2", "a", 1, 91, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:7", "7", "4", 6, 23, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8A", "42", "1/a", 74, 1, "body"⟩, ⟨"body:8A", "8A", "2", 8, 1, "body"⟩, ⟨"body:8A", "8A", "7", 8, 8, "body"⟩, ⟨"body:8A", "8A", "8", 8, 11, "body"⟩, ⟨"body:8A", "8A", "9", 8, 12, "body"⟩, ⟨"body:8A", "8A", "10", 8, 13, "body"⟩, ⟨"body:8A", "8A", "4", 8, 5, "body"⟩, ⟨"body:8A", "8A", "7/a", 8, 9, "body"⟩, ⟨"body:8A", "8A", "7", 8, 8, "body"⟩, ⟨"body:8B", "8B", "1", 9, 0, "body"⟩, ⟨"body:8B", "8B", "1", 9, 0, "body"⟩, ⟨"body:8B", "8B", "3", 9, 5, "body"⟩, ⟨"body:12", "11", "", 13, 0, "body"⟩, ⟨"body:12G", "11", "", 13, 0, "body"⟩, ⟨"body:12G", "12G", "1", 21, 0, "body"⟩, ⟨"body:12H", "12H", "a", 22, 0, "body"⟩, ⟨"body:14A", "14A", "1", 28, 0, "body"⟩, ⟨"body:14A", "14A", "1", 28, 0, "body"⟩, ⟨"body:14A", "14A", "1", 28, 0, "body"⟩, ⟨"body:14B", "14B", "5", 29, 7, "body"⟩, ⟨"body:14D", "23E", "", 47, 11, "body"⟩, ⟨"body:17", "17", "1", 34, 0, "body"⟩, ⟨"body:19", "17", "", 34, 6, "body"⟩, ⟨"body:22", "21", "", 40, 11, "body"⟩, ⟨"body:23A", "23A", "3", 43, 6, "body"⟩, ⟨"body:23A", "23A", "3", 43, 6, "body"⟩, ⟨"body:23C", "23C", "1", 45, 0, "body"⟩, ⟨"body:23F", "44", "", 76, 0, "body"⟩, ⟨"body:23G", "23G", "3", 49, 11, "body"⟩, ⟨"body:23G", "23G", "3", 49, 11, "body"⟩, ⟨"body:25A", "25A", "1", 53, 0, "body"⟩, ⟨"body:27A", "27B", "", 57, 3, "body"⟩, ⟨"body:27A", "28", "", 59, 7, "body"⟩, ⟨"body:27A", "27B", "", 57, 3, "body"⟩, ⟨"body:27A", "27A", "1", 56, 0, "body"⟩, ⟨"body:27A", "27A", "1", 56, 0, "body"⟩, ⟨"body:27A", "27A", "5", 56, 10, "body"⟩, ⟨"body:27C", "27C", "1", 58, 0, "body"⟩, ⟨"body:28", "27B", "", 57, 3, "body"⟩, ⟨"body:28", "28", "2", 59, 2, "body"⟩, ⟨"body:31", "31", "2", 62, 2, "body"⟩, ⟨"body:31", "31", "2", 62, 2, "body"⟩, ⟨"body:31", "31", "3", 62, 9, "body"⟩, ⟨"body:31", "31", "7", 62, 28, "body"⟩, ⟨"body:31", "31", "7", 62, 28, "body"⟩, ⟨"body:35A", "38", "", 70, 10, "body"⟩, ⟨"body:35A", "39", "", 71, 2, "body"⟩, ⟨"body:35A", "27B", "", 57, 3, "body"⟩, ⟨"body:35A", "27B", "", 57, 3, "body"⟩, ⟨"body:37", "37", "1", 69, 0, "body"⟩, ⟨"body:40", "11", "", 13, 0, "body"⟩, ⟨"body:51", "31", "5", 62, 22, "body"⟩]
def instr_773_externalRefs : List (String × String × Nat) :=
  [("body:1", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Pakhtunkhwa Energy Development Organization Act, 1993", 962), ("body:2", "ACT-XXXI-1958", 601), ("body:9", "ACT-XLV-1860", 399), ("body:10", "ACT-LXXI-1973", 151), ("body:12I", "ACT-V-1908", 165), ("body:14B", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:23A", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:23E", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:23G", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:24", "Companies Ordinance, 1984", 962), ("body:38", "ACT-IX-1910", 107), ("body:40", "ACT-V-1908", 165), ("body:49", "ACT-V-1898", 164), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2021", 962)]
def instr_773_defRefs : List (String × String × Nat) :=
  []
def instr_773 : Instr :=
  { code := "ACT-XL-1997",
    title := "Regulation of Generation Transmission and Distribution of Electric Power Act, 1997",
    year := 1997,
    sections := instr_773_sections,
    defs := instr_773_defs,
    internalRefs := instr_773_internalRefs,
    externalRefs := instr_773_externalRefs,
    defRefs := instr_773_defRefs }
theorem instr_773_missing_sec : internalMissingSectionFaults instr_773 = [] := by decide +kernel
theorem instr_773_omitted_sec : internalOmittedSectionFaults instr_773 = [] := by decide +kernel
theorem instr_773_missing_sub : internalMissingSubFaults instr_773 = [("body:2", "2", "a")] := by decide +kernel
theorem instr_773_omitted_sub : internalOmittedSubFaults instr_773 = [] := by decide +kernel
theorem instr_773_external : externalFaults statuteIndex statuteIndexTree instr_773 = [("body:1", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:2", "Companies Act, 1913"), ("body:2", "Pakhtunkhwa Energy Development Organization Act, 1993"), ("body:14B", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:23A", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:23E", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:23G", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:24", "Companies Ordinance, 1984"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2021")] := by decide +kernel
theorem instr_773_defrefs : defRefFaults instr_773 = [] := by decide +kernel
theorem instr_773_dup_secs : duplicateSectionKeys instr_773 = [] := by decide +kernel
def instr_773_dup_subs_expected_0 : List (String × String) := []
theorem instr_773_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_773_sections_0, [], [], [], []⟩ = instr_773_dup_subs_expected_0 := by decide +kernel
def instr_773_dup_subs_expected_1 : List (String × String) := []
theorem instr_773_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_773_sections_1, [], [], [], []⟩ = instr_773_dup_subs_expected_1 := by decide +kernel
def instr_773_dup_subs_expected_2 : List (String × String) := []
theorem instr_773_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_773_sections_2, [], [], [], []⟩ = instr_773_dup_subs_expected_2 := by decide +kernel
theorem instr_773_dup_subs : duplicateSubPaths instr_773 = instr_773_dup_subs_expected_0 ++ (instr_773_dup_subs_expected_1 ++ (instr_773_dup_subs_expected_2)) := ((splitDupSub instr_773_sections_0 (instr_773_sections_1 ++ (instr_773_sections_2))).trans (appEq instr_773_dup_subs_0 ((splitDupSub instr_773_sections_1 (instr_773_sections_2)).trans (appEq instr_773_dup_subs_1 instr_773_dup_subs_2))))
theorem instr_773_body_gaps : bodySectionGaps instr_773 = [] := by decide +kernel

-- ACT-XXIV-1948: Regulation of Mines and Oil Fields and Mineral Development (Federal Control) Act, 1948
def instr_774_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "3B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"def:appropriate Government", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩]
def instr_774_defs : List String :=
  ["appropriate Government"]
def instr_774_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 8, "body"⟩, ⟨"body:3B", "3A", "1", 3, 0, "body"⟩, ⟨"sch1:1", "2", "", 1, 8, "body"⟩]
def instr_774_externalRefs : List (String × String × Nat) :=
  [("sch1:1", "Income-tax Ordinance, 1979", 962), ("sch1:2", "Income Tax Ordinance, 1979", 962), ("sch1:3", "Income Tax Ordinance, 1979", 962), ("sch1:15", "Income Tax Ordinance 1979", 962)]
def instr_774_defRefs : List (String × String × Nat) :=
  []
def instr_774 : Instr :=
  { code := "ACT-XXIV-1948",
    title := "Regulation of Mines and Oil Fields and Mineral Development (Federal Control) Act, 1948",
    year := 1948,
    sections := instr_774_sections,
    defs := instr_774_defs,
    internalRefs := instr_774_internalRefs,
    externalRefs := instr_774_externalRefs,
    defRefs := instr_774_defRefs }
theorem instr_774_missing_sec : internalMissingSectionFaults instr_774 = [] := by decide +kernel
theorem instr_774_omitted_sec : internalOmittedSectionFaults instr_774 = [] := by decide +kernel
theorem instr_774_missing_sub : internalMissingSubFaults instr_774 = [] := by decide +kernel
theorem instr_774_omitted_sub : internalOmittedSubFaults instr_774 = [] := by decide +kernel
theorem instr_774_external : externalFaults statuteIndex statuteIndexTree instr_774 = [("sch1:1", "Income-tax Ordinance, 1979"), ("sch1:2", "Income Tax Ordinance, 1979"), ("sch1:3", "Income Tax Ordinance, 1979"), ("sch1:15", "Income Tax Ordinance 1979")] := by decide +kernel
theorem instr_774_defrefs : defRefFaults instr_774 = [] := by decide +kernel
theorem instr_774_dup_secs : duplicateSectionKeys instr_774 = [] := by decide +kernel
theorem instr_774_dup_subs : duplicateSubPaths instr_774 = [] := by decide +kernel
theorem instr_774_body_gaps : bodySectionGaps instr_774 = [] := by decide +kernel

-- ACT-I-1880: Religious Societies Act, 1880
def instr_775_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_775_defs : List String :=
  []
def instr_775_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 0, "body"⟩, ⟨"body:8", "6", "", 5, 1, "body"⟩, ⟨"body:8", "7", "", 6, 0, "body"⟩]
def instr_775_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XVI-1908", 433)]
def instr_775_defRefs : List (String × String × Nat) :=
  []
def instr_775 : Instr :=
  { code := "ACT-I-1880",
    title := "Religious Societies Act, 1880",
    year := 1880,
    sections := instr_775_sections,
    defs := instr_775_defs,
    internalRefs := instr_775_internalRefs,
    externalRefs := instr_775_externalRefs,
    defRefs := instr_775_defRefs }
theorem instr_775_missing_sec : internalMissingSectionFaults instr_775 = [] := by decide +kernel
theorem instr_775_omitted_sec : internalOmittedSectionFaults instr_775 = [] := by decide +kernel
theorem instr_775_missing_sub : internalMissingSubFaults instr_775 = [] := by decide +kernel
theorem instr_775_omitted_sub : internalOmittedSubFaults instr_775 = [] := by decide +kernel
theorem instr_775_external : externalFaults statuteIndex statuteIndexTree instr_775 = [] := by decide +kernel
theorem instr_775_defrefs : defRefFaults instr_775 = [] := by decide +kernel
theorem instr_775_dup_secs : duplicateSectionKeys instr_775 = [] := by decide +kernel
theorem instr_775_dup_subs : duplicateSubPaths instr_775 = [] := by decide +kernel
theorem instr_775_body_gaps : bodySectionGaps instr_775 = [] := by decide +kernel

-- ACT-ILL-2010: Removal from Service (Special Powers) (Repeal) Act, 2010
def instr_776_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_776_defs : List String :=
  []
def instr_776_internalRefs : List InternalRef :=
  []
def instr_776_externalRefs : List (String × String × Nat) :=
  [("body:2", "Removal from Service (Special Powers) Ordinance, 2000", 962), ("body:2", "ACT-LXXI-1973", 151)]
def instr_776_defRefs : List (String × String × Nat) :=
  []
def instr_776 : Instr :=
  { code := "ACT-ILL-2010",
    title := "Removal from Service (Special Powers) (Repeal) Act, 2010",
    year := 2010,
    sections := instr_776_sections,
    defs := instr_776_defs,
    internalRefs := instr_776_internalRefs,
    externalRefs := instr_776_externalRefs,
    defRefs := instr_776_defRefs }
theorem instr_776_missing_sec : internalMissingSectionFaults instr_776 = [] := by decide +kernel
theorem instr_776_omitted_sec : internalOmittedSectionFaults instr_776 = [] := by decide +kernel
theorem instr_776_missing_sub : internalMissingSubFaults instr_776 = [] := by decide +kernel
theorem instr_776_omitted_sub : internalOmittedSubFaults instr_776 = [] := by decide +kernel
theorem instr_776_external : externalFaults statuteIndex statuteIndexTree instr_776 = [("body:2", "Removal from Service (Special Powers) Ordinance, 2000")] := by decide +kernel
theorem instr_776_defrefs : defRefFaults instr_776 = [] := by decide +kernel
theorem instr_776_dup_secs : duplicateSectionKeys instr_776 = [] := by decide +kernel
theorem instr_776_dup_subs : duplicateSubPaths instr_776 = [] := by decide +kernel
theorem instr_776_body_gaps : bodySectionGaps instr_776 = [] := by decide +kernel

end PkLaw.Gen
