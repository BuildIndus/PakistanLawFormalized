-- shard-weight: 75764 heavy=false
-- Generated shard pk-acts-09 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-IV-1969, ACT-X-1938, ACT-XVIII-1992, ACT-VI-2026, ACT-XXII-2026, ACT-V-1953, ACT-V-2013, ACT-XXVIII-2023, ACT-XLIII-1975, ORD-LVI-2002, ACT-XII-2013, ORD-IV-2026, ORD-XIX-1969, ACT-XLVII-2026, ACT-XXIII-2010, ACT-XVII-1879, ACT-XXXIV-1974, ACT-XXXVII-2016, ACT-LXXXIII-1975, ACT-V-1917, ORD-XXVI-1979, ACT-XIII-1949, ACT-I-2025, ACT-XIX-2025, ACT-XXI-1948, ACT-IX-1972, ACT-XXIX-1957, ACT-II-1963, ORD-XL-1981, ACT-XXV-1972, ACT-VIII-1939, ORD-LIV-1962, ACT-IV-1869, ACT-XIX-1934, ACT-IX-1974, ACT-X-2026, ACT-XX-1966, ACT-V-1910, ACT-XLIII-1976, ACT-XIX-1876, ACT-XXI-2012, ACT-XXXI-1976, ACT-XVII-1957, ACT-XXIV-2022, ACT-V-2011, ACT-V-1882, ORD-XXIII-1981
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

-- ACT-IV-1969: Customs Act, 1969 (Same as on the official website of FBR dated 30-06-2025)
def instr_151_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:adjudicating authority", .inForce⟩, ⟨"ai", .inForce⟩, ⟨"def:advance ruling", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:agent", .inForce⟩, ⟨"aaa", .inForce⟩, ⟨"def:appellate tribunal", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:appropriate officer", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:assessment", .inForce⟩, ⟨"bba", .inForce⟩, ⟨"def:audit", .inForce⟩, ⟨"bbb", .inForce⟩, ⟨"def:baggage", .inForce⟩, ⟨"bbc", .inForce⟩, ⟨"def:bordering and coastal areas", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .omitted⟩, ⟨"e", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"ea", .inForce⟩, ⟨"def:carrier", .inForce⟩, ⟨"eb", .inForce⟩, ⟨"def:Cargo Tracking System", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:coastal goods", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"ff", .inForce⟩, ⟨"def:controlled delivery", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:conveyance", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:customs-airport", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:customs-area", .inForce⟩, ⟨"i/ia", .inForce⟩, ⟨"def:Customs Computerized System", .inForce⟩, ⟨"i/ib", .inForce⟩, ⟨"ic", .inForce⟩, ⟨"def:Customs controls", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:customs-port", .inForce⟩, ⟨"jj", .omitted⟩, ⟨"k", .inForce⟩, ⟨"def:customs-station", .inForce⟩, ⟨"kk", .inForce⟩, ⟨"kka", .inForce⟩, ⟨"def:documents", .inForce⟩, ⟨"kka/i", .inForce⟩, ⟨"kka/ii", .inForce⟩, ⟨"kka/iii", .inForce⟩, ⟨"kka/iv", .inForce⟩, ⟨"def:e-bilty", .inForce⟩, ⟨"kkb", .inForce⟩, ⟨"def:electronic duty drawback filing and payment system", .inForce⟩, ⟨"def:electronic assessment", .inForce⟩, ⟨"kkd", .inForce⟩, ⟨"def:essential commodities", .inForce⟩, ⟨"kkk", .inForce⟩, ⟨"def:export manifest", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"l/i", .inForce⟩, ⟨"l/ii", .inForce⟩, ⟨"l/iii", .inForce⟩, ⟨"l/iv", .inForce⟩, ⟨"l/la", .inForce⟩, ⟨"def:goods declaration", .inForce⟩, ⟨"l/lb", .inForce⟩, ⟨"def:import manifest", .inForce⟩, ⟨"def:KIBOR", .inForce⟩, ⟨"m", .omitted⟩, ⟨"n", .inForce⟩, ⟨"na", .inForce⟩, ⟨"def:nuclear material", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:officer of customs", .inForce⟩, ⟨"oa", .inForce⟩, ⟨"def:other government agencies", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Pakistan customs-waters", .inForce⟩, ⟨"pa", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"pb", .inForce⟩, ⟨"def:Pakistan Single Window", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:person-in-charge", .inForce⟩, ⟨"q/i", .inForce⟩, ⟨"q/ii", .inForce⟩, ⟨"q/iii", .inForce⟩, ⟨"q/iv", .inForce⟩, ⟨"qa", .inForce⟩, ⟨"def:principal", .inForce⟩, ⟨"qaa", .inForce⟩, ⟨"def:radioactive material", .inForce⟩, ⟨"qb", .inForce⟩, ⟨"def:Risk Management System", .inForce⟩, ⟨"qc", .inForce⟩, ⟨"def:Risk Management Committee", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"rr", .inForce⟩, ⟨"def:seize", .inForce⟩, ⟨"rrr", .inForce⟩, ⟨"def:Selectivity Criteria", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:smuggle", .inForce⟩, ⟨"s/i", .inForce⟩, ⟨"s/ii", .inForce⟩, ⟨"s/iii", .inForce⟩, ⟨"s/iv", .inForce⟩, ⟨"ss", .inForce⟩, ⟨"def:Special Judge", .inForce⟩, ⟨"sss", .inForce⟩, ⟨"def:Special Appellate Court", .inForce⟩, ⟨"ssss", .inForce⟩, ⟨"def:surcharge", .inForce⟩, ⟨"sa", .inForce⟩, ⟨"def:trade controls", .inForce⟩, ⟨"sb", .inForce⟩, ⟨"def:un-authorized access", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:warehouse", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:warehousing station", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:wharf", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:default", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:defaulter", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3AA", .inForce, []⟩,
   ⟨"body", "3AAA", .inForce, []⟩,
   ⟨"body", "3B", .inForce, []⟩,
   ⟨"body", "3BB", .inForce, []⟩,
   ⟨"body", "3BBB", .inForce, []⟩,
   ⟨"body", "3C", .inForce, []⟩,
   ⟨"body", "3CC", .inForce, []⟩,
   ⟨"body", "3CCA", .inForce, []⟩,
   ⟨"body", "3CCB", .inForce, []⟩,
   ⟨"body", "3CCC", .inForce, []⟩,
   ⟨"body", "3CCD", .inForce, []⟩,
   ⟨"body", "3CCE", .inForce, []⟩,
   ⟨"body", "3D", .inForce, []⟩,
   ⟨"body", "3DD", .inForce, []⟩,
   ⟨"body", "3DDD", .inForce, []⟩,
   ⟨"body", "3E", .inForce, []⟩,
   ⟨"body", "3F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "8A", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "18A", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_151_sections_1 : List Section :=
  [⟨"body", "18C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18D", .inForce, []⟩,
   ⟨"body", "18E", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "19A", .inForce, []⟩,
   ⟨"body", "19B", .inForce, []⟩,
   ⟨"body", "19C", .inForce, []⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"ab", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/a/i", .inForce⟩, ⟨"7/a/ii", .inForce⟩, ⟨"7/a/iii", .omitted⟩, ⟨"7/a/iv", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"13/d", .inForce⟩, ⟨"13/d/iv", .inForce⟩, ⟨"13/e", .inForce⟩, ⟨"13/f", .inForce⟩, ⟨"13/g", .inForce⟩, ⟨"14", .omitted⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"15/c", .inForce⟩, ⟨"15/d", .inForce⟩, ⟨"15/expl", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"15/c", .inForce⟩, ⟨"15/d", .inForce⟩]⟩,
   ⟨"body", "25A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25AA", .inForce, []⟩,
   ⟨"body", "25B", .omitted, []⟩,
   ⟨"body", "25C", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25D", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩]⟩,
   ⟨"body", "26B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "31A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3A/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩]⟩,
   ⟨"body", "32A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/ca", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32B", .inForce, []⟩,
   ⟨"body", "32C", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3A/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩]
def instr_151_sections_2 : List Section :=
  [⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/a/vi", .inForce⟩, ⟨"2/a/vii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "79A", .omitted, []⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩]⟩,
   ⟨"body", "80A", .omitted, []⟩,
   ⟨"body", "80B", .inForce, []⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩]⟩,
   ⟨"body", "81A", .omitted, []⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"body", "82A", .inForce, []⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "83A", .omitted, []⟩,
   ⟨"body", "83B", .inForce, []⟩,
   ⟨"body", "83C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_151_sections_3 : List Section :=
  [⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "116", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, []⟩,
   ⟨"body", "120", .inForce, []⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, []⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, []⟩,
   ⟨"body", "127", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "129A", .inForce, []⟩,
   ⟨"body", "130", .inForce, []⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "131A", .omitted, []⟩,
   ⟨"body", "132", .inForce, []⟩,
   ⟨"body", "133", .inForce, []⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "136", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "139", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, []⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, []⟩,
   ⟨"body", "144", .inForce, []⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, []⟩,
   ⟨"body", "147", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "149", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, []⟩,
   ⟨"body", "151", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "154", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "155", .inForce, []⟩,
   ⟨"body", "155A", .inForce, []⟩,
   ⟨"body", "155B", .inForce, []⟩,
   ⟨"body", "155C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "155D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "155E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "155F", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "155G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "155H", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "155I", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"body", "155J", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "155K", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "155L", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "155M", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "155N", .inForce, []⟩,
   ⟨"body", "155O", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "155P", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "155Q", .inForce, []⟩,
   ⟨"body", "155R", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_151_sections_4 : List Section :=
  [⟨"body", "156", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/ii", .omitted⟩, ⟨"1/iii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/a", .inForce⟩, ⟨"1/i/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i/c", .inForce⟩, ⟨"1/i/d", .inForce⟩, ⟨"1/i/e", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/d", .inForce⟩, ⟨"1/ii/e", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/v/a", .inForce⟩, ⟨"1/v/a/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/v/b", .inForce⟩, ⟨"1/v/b/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/v/c", .inForce⟩, ⟨"1/v/c/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/iv/d", .inForce⟩, ⟨"1/iv/d/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vi/a", .inForce⟩, ⟨"1/vi/b", .inForce⟩, ⟨"1/vi/c", .inForce⟩, ⟨"1/vi/d", .inForce⟩, ⟨"1/vi/d/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/d", .inForce⟩, ⟨"1/ii/e", .inForce⟩, ⟨"1/ii/f", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iii/a", .inForce⟩, ⟨"1/iii/b", .inForce⟩, ⟨"1/iii/c", .inForce⟩, ⟨"1/iii/d", .inForce⟩, ⟨"1/iii/e", .inForce⟩, ⟨"1/iii/f", .inForce⟩, ⟨"1/iii/g", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/d", .inForce⟩, ⟨"1/ii/e", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"2/b/v", .inForce⟩, ⟨"2/b/vi", .inForce⟩, ⟨"2/b/vii", .inForce⟩, ⟨"2/b/viii", .inForce⟩, ⟨"2/b/ix", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "156A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "157", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "158", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "161", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "164", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, []⟩,
   ⟨"body", "168", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "170A", .inForce, []⟩,
   ⟨"body", "171", .inForce, []⟩,
   ⟨"body", "172", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩]
def instr_151_sections_5 : List Section :=
  [⟨"body", "173", .inForce, []⟩,
   ⟨"body", "174", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, []⟩,
   ⟨"body", "176", .inForce, []⟩,
   ⟨"body", "177", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "178", .inForce, []⟩,
   ⟨"body", "179", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .omitted⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "179A", .omitted, []⟩,
   ⟨"body", "180", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "181", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "182", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "183", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "184", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩]⟩,
   ⟨"body", "185", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "185A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "185B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "185C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "185E", .inForce, []⟩,
   ⟨"body", "185F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "185G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "186", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "187", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "187A", .inForce, []⟩,
   ⟨"body", "188", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "189", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "190", .inForce, []⟩,
   ⟨"body", "191", .inForce, []⟩,
   ⟨"body", "192", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "193", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "193A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "194", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "194A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "194B", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "194C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "195", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "195A", .omitted, []⟩,
   ⟨"body", "195B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "195C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"3/c/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"body", "196", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "196H", .inForce, []⟩,
   ⟨"body", "196I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "196J", .inForce, [⟨"a", .inForce⟩, ⟨"def:Appointed day", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:High Court", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩]⟩,
   ⟨"body", "197", .inForce, []⟩,
   ⟨"body", "198", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "199", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "200", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_151_sections_6 : List Section :=
  [⟨"body", "201", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "202", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "202A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "202B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "203", .inForce, []⟩,
   ⟨"body", "203A", .inForce, []⟩,
   ⟨"body", "204", .inForce, []⟩,
   ⟨"body", "205", .inForce, []⟩,
   ⟨"body", "206", .inForce, []⟩,
   ⟨"body", "207", .inForce, []⟩,
   ⟨"body", "208", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "209", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "210", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "211", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "211A", .inForce, []⟩,
   ⟨"body", "212", .inForce, []⟩,
   ⟨"body", "212A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "212B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .omitted⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "213", .inForce, []⟩,
   ⟨"body", "214", .inForce, []⟩,
   ⟨"body", "215", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "216", .inForce, []⟩,
   ⟨"body", "217", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "218", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "219", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "219A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "220", .omitted, []⟩,
   ⟨"body", "221", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "221A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "222", .inForce, []⟩,
   ⟨"body", "223", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "224", .inForce, []⟩,
   ⟨"body", "225", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "226", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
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
   ⟨"sch3", "15", .inForce, []⟩,
   ⟨"sch3", "16", .inForce, []⟩,
   ⟨"sch3", "17", .inForce, []⟩,
   ⟨"sch3", "18", .inForce, []⟩,
   ⟨"sch3", "19", .inForce, []⟩,
   ⟨"sch3", "20", .inForce, []⟩,
   ⟨"sch3", "21", .inForce, []⟩,
   ⟨"sch3", "22", .inForce, []⟩,
   ⟨"sch3", "22A", .inForce, []⟩,
   ⟨"sch3", "22B", .inForce, []⟩,
   ⟨"sch3", "22C", .inForce, []⟩,
   ⟨"sch3", "23", .inForce, []⟩,
   ⟨"sch5", "1", .inForce, []⟩]
def instr_151_sections : List Section :=
  instr_151_sections_0 ++ (instr_151_sections_1 ++ (instr_151_sections_2 ++ (instr_151_sections_3 ++ (instr_151_sections_4 ++ (instr_151_sections_5 ++ (instr_151_sections_6))))))
def instr_151_defs : List String :=
  ["adjudicating authority", "advance ruling", "agent", "appellate tribunal", "appropriate officer", "assessment", "audit", "baggage", "bordering and coastal areas", "Board", "carrier", "Cargo Tracking System", "coastal goods", "Collector", "controlled delivery", "conveyance", "customs-airport", "customs-area", "Customs Computerized System", "Customs controls", "customs-port", "customs-station", "documents", "e-bilty", "electronic duty drawback filing and payment system", "electronic assessment", "essential commodities", "export manifest", "goods", "goods declaration", "import manifest", "KIBOR", "nuclear material", "officer of customs", "other government agencies", "Pakistan customs-waters", "person", "Pakistan Single Window", "person-in-charge", "principal", "radioactive material", "Risk Management System", "Risk Management Committee", "rules", "seize", "Selectivity Criteria", "smuggle", "Special Judge", "Special Appellate Court", "surcharge", "trade controls", "un-authorized access", "warehouse", "warehousing station", "wharf", "default", "defaulter", "Appointed day", "High Court", "Chairman"]
def instr_151_internalRefs_0 : List InternalRef :=
  [⟨"body:2", "207", "", 300, 0, "body"⟩, ⟨"body:2", "208", "", 301, 3, "body"⟩, ⟨"body:2", "194", "", 275, 10, "body"⟩, ⟨"body:2", "211", "", 304, 3, "body"⟩, ⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:2", "2", "s", 1, 108, "body"⟩, ⟨"body:2", "9", "", 26, 5, "body"⟩, ⟨"body:2", "10", "", 27, 2, "body"⟩, ⟨"body:2", "9", "", 26, 5, "body"⟩, ⟨"body:2", "9", "", 26, 5, "body"⟩, ⟨"body:2", "53", "2", 94, 2, "body"⟩, ⟨"body:2", "79", "", 121, 8, "body"⟩, ⟨"body:2", "104", "", 154, 3, "body"⟩, ⟨"body:2", "43", "", 84, 4, "body"⟩, ⟨"body:2", "44", "", 85, 2, "body"⟩, ⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:2", "9", "", 26, 5, "body"⟩, ⟨"body:2", "10", "", 27, 2, "body"⟩, ⟨"body:2", "185", "", 258, 4, "body"⟩, ⟨"body:2", "21A", "", 48, 2, "body"⟩, ⟨"body:2", "83", "", 130, 3, "body"⟩, ⟨"body:2", "86", "", 136, 5, "body"⟩, ⟨"body:2", "98", "", 148, 10, "body"⟩, ⟨"body:2", "202A", "", 293, 1, "body"⟩, ⟨"body:2", "12", "", 29, 5, "body"⟩, ⟨"body:2", "13", "", 31, 5, "body"⟩, ⟨"body:2", "11", "", 28, 0, "body"⟩, ⟨"body:2", "10", "b", 27, 1, "body"⟩, ⟨"body:2", "202", "2", 292, 4, "body"⟩, ⟨"body:2", "2", "w", 1, 130, "body"⟩, ⟨"body:3F", "3F", "1", 20, 0, "body"⟩, ⟨"body:4", "3", "", 2, 7, "body"⟩, ⟨"body:6", "156", "1", 226, 0, "body"⟩, ⟨"body:6", "9", "", 26, 5, "body"⟩, ⟨"body:6", "6", "1", 22, 0, "body"⟩, ⟨"body:12", "12", "3", 29, 3, "body"⟩, ⟨"body:12A", "12A", "3", 30, 3, "body"⟩, ⟨"body:13", "13", "3", 31, 3, "body"⟩, ⟨"body:15", "179", "", 251, 14, "body"⟩, ⟨"body:17", "15", "", 34, 9, "body"⟩, ⟨"body:17", "16", "", 35, 0, "body"⟩, ⟨"body:18", "25", "", 53, 78, "body"⟩, ⟨"body:18", "25A", "", 54, 7, "body"⟩, ⟨"body:18", "25", "", 53, 78, "body"⟩, ⟨"body:18", "25A", "", 54, 7, "body"⟩, ⟨"body:18", "18", "1", 37, 0, "body"⟩, ⟨"body:18", "18", "3", 37, 6, "body"⟩, ⟨"body:18", "18", "1", 37, 0, "body"⟩, ⟨"body:18", "18", "1", 37, 0, "body"⟩, ⟨"body:18", "18", "5", 37, 10, "body"⟩, ⟨"body:18", "18", "1", 37, 0, "body"⟩, ⟨"body:18", "18", "3", 37, 6, "body"⟩, ⟨"body:18C", "18C", "1", 39, 0, "body"⟩, ⟨"body:18C", "18C", "3", 39, 2, "body"⟩, ⟨"body:18C", "18C", "1", 39, 0, "body"⟩, ⟨"body:18C", "18C", "1", 39, 0, "body"⟩, ⟨"body:18C", "18C", "2", 39, 1, "body"⟩, ⟨"body:19", "19", "1", 42, 0, "body"⟩, ⟨"body:19", "19", "1", 42, 0, "body"⟩, ⟨"body:19", "19", "4", 42, 3, "body"⟩, ⟨"body:21", "18", "", 37, 15, "body"⟩, ⟨"body:21", "18A", "", 38, 1, "body"⟩, ⟨"body:21", "21", "c", 47, 3, "body"⟩, ⟨"body:21A", "21A", "1", 48, 0, "body"⟩, ⟨"body:25", "18", "3", 37, 6, "body"⟩, ⟨"body:25", "131", "", 182, 7, "body"⟩, ⟨"body:25", "25", "2", 53, 10, "body"⟩, ⟨"body:25", "25", "3", 53, 27, "body"⟩, ⟨"body:25", "25", "2/b", 53, 15, "body"⟩, ⟨"body:25", "25", "1", 53, 0, "body"⟩, ⟨"body:25", "25", "1", 53, 0, "body"⟩, ⟨"body:25", "25", "1", 53, 0, "body"⟩, ⟨"body:25", "25", "7", 53, 42, "body"⟩, ⟨"body:25", "25", "8", 53, 50, "body"⟩, ⟨"body:25", "25", "2", 53, 10, "body"⟩, ⟨"body:25", "25", "3/a", 53, 28, "body"⟩, ⟨"body:25", "25", "3/b", 53, 29, "body"⟩, ⟨"body:25", "25", "1", 53, 0, "body"⟩, ⟨"body:25", "25", "1", 53, 0, "body"⟩, ⟨"body:25", "25", "5/a", 53, 36, "body"⟩, ⟨"body:25", "25", "2/a", 53, 11, "body"⟩, ⟨"body:25", "25", "5", 53, 35, "body"⟩, ⟨"body:25", "25", "13/c", 53, 61, "body"⟩, ⟨"body:25", "25", "13/d", 53, 62, "body"⟩, ⟨"body:25", "25", "13/e", 53, 64, "body"⟩, ⟨"body:25", "25", "13/f", 53, 65, "body"⟩, ⟨"body:25", "25", "6/c", 53, 41, "body"⟩, ⟨"body:25", "25", "5", 53, 35, "body"⟩, ⟨"body:25", "25", "6", 53, 40, "body"⟩, ⟨"body:25", "25", "7/a", 53, 43, "body"⟩, ⟨"body:25", "25", "7", 53, 42, "body"⟩, ⟨"body:25", "25", "2/a", 53, 11, "body"⟩, ⟨"body:25", "25", "1", 53, 0, "body"⟩, ⟨"body:25", "25", "5", 53, 35, "body"⟩, ⟨"body:25", "25", "6", 53, 40, "body"⟩, ⟨"body:25", "25", "7", 53, 42, "body"⟩, ⟨"body:25", "25", "8", 53, 50, "body"⟩, ⟨"body:25", "25", "1", 53, 0, "body"⟩, ⟨"body:25", "25", "5", 53, 35, "body"⟩, ⟨"body:25", "25", "6", 53, 40, "body"⟩, ⟨"body:25", "25", "7", 53, 42, "body"⟩, ⟨"body:25", "25", "8", 53, 50, "body"⟩, ⟨"body:25", "25", "1", 53, 0, "body"⟩, ⟨"body:25", "25", "5", 53, 35, "body"⟩, ⟨"body:25", "25", "6", 53, 40, "body"⟩, ⟨"body:25", "25", "7", 53, 42, "body"⟩, ⟨"body:25", "25", "8", 53, 50, "body"⟩, ⟨"body:25", "25", "9", 53, 54, "body"⟩, ⟨"body:25", "25", "7", 53, 42, "body"⟩, ⟨"body:25", "25", "8", 53, 50, "body"⟩, ⟨"body:25A", "25", "", 53, 78, "body"⟩, ⟨"body:25A", "25", "", 53, 78, "body"⟩, ⟨"body:25A", "79", "", 121, 8, "body"⟩, ⟨"body:25A", "131", "", 182, 7, "body"⟩, ⟨"body:25A", "25A", "1", 54, 0, "body"⟩, ⟨"body:25A", "25A", "1", 54, 0, "body"⟩, ⟨"body:25A", "25A", "1", 54, 0, "body"⟩, ⟨"body:25A", "25A", "1", 54, 0, "body"⟩, ⟨"body:25A", "25A", "2A", 54, 4, "body"⟩, ⟨"body:25AA", "219A", "1/b", 316, 2, "body"⟩, ⟨"body:25C", "25", "", 53, 78, "body"⟩, ⟨"body:25C", "25A", "", 54, 7, "body"⟩, ⟨"body:25C", "25C", "1/ii", 57, 2, "body"⟩, ⟨"body:25C", "25C", "1", 57, 0, "body"⟩, ⟨"body:25C", "25C", "2", 57, 4, "body"⟩, ⟨"body:25D", "25A", "", 54, 7, "body"⟩, ⟨"body:26A", "26A", "2/a", 60, 2, "body"⟩, ⟨"body:26B", "26B", "1", 61, 0, "body"⟩, ⟨"body:27", "27", "2", 62, 1, "body"⟩, ⟨"body:29", "88", "", 138, 5, "body"⟩, ⟨"body:30", "79", "", 121, 8, "body"⟩, ⟨"body:30", "104", "", 154, 3, "body"⟩, ⟨"body:30", "104", "", 154, 3, "body"⟩, ⟨"body:30", "104", "", 154, 3, "body"⟩, ⟨"body:30A", "155A", "", 208, 0, "body"⟩, ⟨"body:31", "131", "", 182, 7, "body"⟩, ⟨"body:31A", "30", "", 66, 4, "body"⟩, ⟨"body:31A", "18", "", 37, 15, "body"⟩, ⟨"body:31A", "30", "", 66, 4, "body"⟩, ⟨"body:31A", "30A", "", 67, 4, "body"⟩, ⟨"body:31A", "31", "", 68, 1, "body"⟩, ⟨"body:32", "81", "", 126, 8, "body"⟩, ⟨"body:32", "32", "3", 70, 5, "body"⟩, ⟨"body:32", "32", "2", 70, 4, "body"⟩, ⟨"body:32", "32", "3", 70, 5, "body"⟩, ⟨"body:32", "32", "3A", 70, 7, "body"⟩, ⟨"body:32A", "32A", "1/a", 71, 1, "body"⟩, ⟨"body:32A", "32A", "1/b", 71, 2, "body"⟩, ⟨"body:32A", "32A", "1/c", 71, 3, "body"⟩, ⟨"body:32A", "32A", "1/ca", 71, 4, "body"⟩, ⟨"body:32A", "32A", "1/d", 71, 5, "body"⟩, ⟨"body:32A", "32A", "1", 71, 0, "body"⟩, ⟨"body:32A", "32A", "1", 71, 0, "body"⟩, ⟨"body:32B", "32", "", 70, 16, "body"⟩, ⟨"body:32B", "32A", "", 71, 11, "body"⟩, ⟨"body:33", "81", "", 126, 8, "body"⟩, ⟨"body:35", "131", "", 182, 7, "body"⟩, ⟨"body:36", "35", "", 76, 4, "body"⟩, ⟨"body:42", "42", "1", 83, 0, "body"⟩, ⟨"body:42", "42", "1", 83, 0, "body"⟩, ⟨"body:42", "42", "1", 83, 0, "body"⟩, ⟨"body:42", "42", "2", 83, 1, "body"⟩, ⟨"body:43", "43", "3", 84, 2, "body"⟩, ⟨"body:45", "43", "", 84, 4, "body"⟩, ⟨"body:45", "44", "", 85, 2, "body"⟩, ⟨"body:46", "43", "", 84, 4, "body"⟩, ⟨"body:46", "44", "", 85, 2, "body"⟩, ⟨"body:49", "47", "", 88, 0, "body"⟩, ⟨"body:53", "45", "", 86, 5, "body"⟩, ⟨"body:53", "54", "", 95, 3, "body"⟩, ⟨"body:55", "53", "", 94, 8, "body"⟩, ⟨"body:55", "54", "", 95, 3, "body"⟩, ⟨"body:55", "156", "1", 226, 0, "body"⟩, ⟨"body:55", "156", "1", 226, 0, "body"⟩, ⟨"body:55", "55", "1/d", 96, 6, "body"⟩, ⟨"body:55", "55", "1/e", 96, 7, "body"⟩, ⟨"body:57", "55", "", 96, 9, "body"⟩, ⟨"body:57", "56", "", 97, 0, "body"⟩, ⟨"body:57", "53", "", 94, 8, "body"⟩, ⟨"body:57", "54", "", 95, 3, "body"⟩, ⟨"body:59", "44", "", 85, 2, "body"⟩, ⟨"body:59", "52", "", 93, 0, "body"⟩, ⟨"body:59", "54", "", 95, 3, "body"⟩, ⟨"body:64", "67", "", 108, 0, "body"⟩, ⟨"body:66", "67", "", 108, 0, "body"⟩, ⟨"body:66", "10", "b", 27, 1, "body"⟩, ⟨"body:67", "64", "", 105, 0, "body"⟩, ⟨"body:67", "66", "", 107, 0, "body"⟩, ⟨"body:74", "44", "", 85, 2, "body"⟩, ⟨"body:74", "48", "", 89, 2, "body"⟩, ⟨"body:77", "76", "", 118, 4, "body"⟩, ⟨"body:78", "74", "", 116, 0, "body"⟩, ⟨"body:78", "76", "", 118, 4, "body"⟩, ⟨"body:78", "77", "", 119, 2, "body"⟩, ⟨"body:78", "47", "", 88, 0, "body"⟩, ⟨"body:78", "49", "", 90, 0, "body"⟩, ⟨"body:78", "76", "", 118, 4, "body"⟩, ⟨"body:78", "82", "", 128, 9, "body"⟩, ⟨"body:78", "78", "1/a", 120, 1, "body"⟩]
def instr_151_internalRefs_1 : List InternalRef :=
  [⟨"body:78", "78", "1/b", 120, 2, "body"⟩, ⟨"body:78", "78", "1/c", 120, 3, "body"⟩, ⟨"body:80", "79", "", 121, 8, "body"⟩, ⟨"body:81", "79", "", 121, 8, "body"⟩, ⟨"body:81", "25A", "", 54, 7, "body"⟩, ⟨"body:81", "25D", "", 58, 1, "body"⟩, ⟨"body:81", "81", "2", 126, 2, "body"⟩, ⟨"body:81", "81", "3", 126, 4, "body"⟩, ⟨"body:81", "81", "4", 126, 5, "body"⟩, ⟨"body:82", "179", "", 251, 14, "body"⟩, ⟨"body:82", "193", "", 273, 4, "body"⟩, ⟨"body:82", "194", "", 275, 10, "body"⟩, ⟨"body:82", "196", "", 283, 13, "body"⟩, ⟨"body:82", "201", "", 291, 10, "body"⟩, ⟨"body:82", "201", "", 291, 10, "body"⟩, ⟨"body:83", "80", "", 123, 14, "body"⟩, ⟨"body:86", "80", "", 123, 14, "body"⟩, ⟨"body:86", "81", "", 126, 8, "body"⟩, ⟨"body:86", "109", "", 159, 0, "body"⟩, ⟨"body:87", "85", "", 135, 0, "body"⟩, ⟨"body:87", "86", "", 136, 5, "body"⟩, ⟨"body:89", "94", "", 144, 7, "body"⟩, ⟨"body:90", "90", "2", 140, 1, "body"⟩, ⟨"body:96", "201", "", 291, 10, "body"⟩, ⟨"body:98", "98", "1", 148, 0, "body"⟩, ⟨"body:99", "98", "", 148, 10, "body"⟩, ⟨"body:100", "98", "", 148, 10, "body"⟩, ⟨"body:101", "100", "", 150, 2, "body"⟩, ⟨"body:104", "98", "", 148, 10, "body"⟩, ⟨"body:105", "98", "", 148, 10, "body"⟩, ⟨"body:106", "98", "", 148, 10, "body"⟩, ⟨"body:108", "80", "", 123, 14, "body"⟩, ⟨"body:108", "27", "2", 62, 1, "body"⟩, ⟨"body:109", "86", "", 136, 5, "body"⟩, ⟨"body:111", "97", "", 147, 0, "body"⟩, ⟨"body:111", "98", "", 148, 10, "body"⟩, ⟨"body:111", "86", "", 136, 5, "body"⟩, ⟨"body:111", "94", "", 144, 7, "body"⟩, ⟨"body:111", "95", "", 145, 5, "body"⟩, ⟨"body:111", "115", "", 165, 1, "body"⟩, ⟨"body:111", "94", "", 144, 7, "body"⟩, ⟨"body:112", "86", "", 136, 5, "body"⟩, ⟨"body:112", "201", "", 291, 10, "body"⟩, ⟨"body:114", "113", "", 163, 3, "body"⟩, ⟨"body:115", "86", "", 136, 5, "body"⟩, ⟨"body:116", "110", "", 160, 0, "body"⟩, ⟨"body:119", "112", "", 162, 2, "body"⟩, ⟨"body:121", "15", "", 34, 9, "body"⟩, ⟨"body:123", "121", "2", 171, 2, "body"⟩, ⟨"body:123", "121", "1", 171, 0, "body"⟩, ⟨"body:127", "15", "", 34, 9, "body"⟩, ⟨"body:130", "10", "b", 27, 1, "body"⟩, ⟨"body:130", "50", "", 91, 4, "body"⟩, ⟨"body:131", "131", "1/a", 182, 1, "body"⟩, ⟨"body:131", "131", "1/b", 182, 2, "body"⟩, ⟨"body:131", "131", "1/a", 182, 1, "body"⟩, ⟨"body:131", "131", "1/b", 182, 2, "body"⟩, ⟨"body:131", "131", "1/c", 182, 3, "body"⟩, ⟨"body:133", "25", "", 53, 78, "body"⟩, ⟨"body:136", "135", "", 187, 4, "body"⟩, ⟨"body:138", "79", "", 121, 8, "body"⟩, ⟨"body:139", "2", "s", 1, 108, "body"⟩, ⟨"body:139", "139", "1", 191, 0, "body"⟩, ⟨"body:139", "139", "2", 191, 2, "body"⟩, ⟨"body:140", "139", "", 191, 4, "body"⟩, ⟨"body:142", "139", "", 191, 4, "body"⟩, ⟨"body:143", "139", "", 191, 4, "body"⟩, ⟨"body:145", "144", "", 196, 0, "body"⟩, ⟨"body:149", "148", "", 200, 1, "body"⟩, ⟨"body:149", "149", "1", 201, 0, "body"⟩, ⟨"body:150", "149", "", 201, 2, "body"⟩, ⟨"body:152", "9", "", 26, 5, "body"⟩, ⟨"body:154", "64", "", 105, 0, "body"⟩, ⟨"body:154", "65", "", 106, 3, "body"⟩, ⟨"body:154", "66", "", 107, 0, "body"⟩, ⟨"body:154", "48", "", 89, 2, "body"⟩, ⟨"body:154", "60", "", 101, 0, "body"⟩, ⟨"body:154", "78", "", 120, 7, "body"⟩, ⟨"body:155D", "155D", "1", 211, 0, "body"⟩, ⟨"body:155E", "155E", "1", 212, 0, "body"⟩, ⟨"body:155F", "155C", "3", 210, 2, "body"⟩, ⟨"body:155F", "155D", "3", 211, 2, "body"⟩, ⟨"body:155G", "155G", "1", 214, 0, "body"⟩, ⟨"body:155M", "155M", "1/a", 220, 1, "body"⟩, ⟨"body:155M", "155M", "1/a", 220, 1, "body"⟩, ⟨"body:155O", "155O", "1", 222, 0, "body"⟩, ⟨"body:155R", "29", "", 65, 0, "body"⟩, ⟨"body:156", "9", "", 26, 5, "body"⟩, ⟨"body:156", "9", "c", 26, 2, "body"⟩, ⟨"body:156", "9", "c", 26, 2, "body"⟩, ⟨"body:156", "10", "b", 27, 1, "body"⟩, ⟨"body:156", "9", "", 26, 5, "body"⟩, ⟨"body:156", "9", "", 26, 5, "body"⟩, ⟨"body:156", "14", "", 32, 0, "body"⟩, ⟨"body:156", "28", "", 64, 0, "body"⟩, ⟨"body:156", "32", "", 70, 16, "body"⟩, ⟨"body:156", "32A", "", 71, 11, "body"⟩, ⟨"body:156", "39", "", 80, 3, "body"⟩, ⟨"body:156", "43", "", 84, 4, "body"⟩, ⟨"body:156", "43", "", 84, 4, "body"⟩, ⟨"body:156", "46", "", 87, 1, "body"⟩, ⟨"body:156", "23", "", 51, 0, "body"⟩, ⟨"body:156", "47", "", 88, 0, "body"⟩, ⟨"body:156", "49", "", 90, 0, "body"⟩, ⟨"body:156", "26", "", 59, 9, "body"⟩, ⟨"body:156", "48", "", 89, 2, "body"⟩, ⟨"body:156", "51", "", 92, 2, "body"⟩, ⟨"body:156", "52", "", 93, 0, "body"⟩, ⟨"body:156", "60", "", 101, 0, "body"⟩, ⟨"body:156", "64", "", 105, 0, "body"⟩, ⟨"body:156", "65", "", 106, 3, "body"⟩, ⟨"body:156", "68", "", 109, 5, "body"⟩, ⟨"body:156", "68", "", 109, 5, "body"⟩, ⟨"body:156", "70", "", 111, 0, "body"⟩, ⟨"body:156", "38", "", 79, 2, "body"⟩, ⟨"body:156", "72", "", 113, 2, "body"⟩, ⟨"body:156", "92", "", 142, 2, "body"⟩, ⟨"body:156", "94", "", 144, 7, "body"⟩, ⟨"body:156", "56", "", 97, 0, "body"⟩, ⟨"body:156", "127", "", 177, 2, "body"⟩, ⟨"body:156", "129", "", 179, 1, "body"⟩, ⟨"body:156", "129A", "", 180, 0, "body"⟩, ⟨"body:156", "131", "", 182, 7, "body"⟩, ⟨"body:156", "134", "", 186, 3, "body"⟩, ⟨"body:156", "68", "", 109, 5, "body"⟩, ⟨"body:156", "135", "", 187, 4, "body"⟩, ⟨"body:156", "136", "", 188, 2, "body"⟩, ⟨"body:156", "137", "", 189, 2, "body"⟩, ⟨"body:156", "136", "", 188, 2, "body"⟩, ⟨"body:156", "147", "", 199, 2, "body"⟩, ⟨"body:156", "148", "", 200, 1, "body"⟩, ⟨"body:156", "170", "", 241, 2, "body"⟩, ⟨"body:156", "83", "", 130, 3, "body"⟩, ⟨"body:156", "131", "", 182, 7, "body"⟩, ⟨"body:156", "207", "", 300, 0, "body"⟩, ⟨"body:156", "211", "", 304, 3, "body"⟩, ⟨"body:156", "189", "", 269, 3, "body"⟩, ⟨"body:156", "2", "s", 1, 108, "body"⟩, ⟨"body:156", "156", "1", 226, 0, "body"⟩, ⟨"body:156", "156", "3", 226, 140, "body"⟩, ⟨"body:156", "156", "1/i", 226, 4, "body"⟩, ⟨"body:156", "156", "1", 226, 0, "body"⟩, ⟨"body:156A", "217", "", 313, 2, "body"⟩, ⟨"body:156A", "3", "", 2, 7, "body"⟩, ⟨"body:156A", "3DDD", "", 18, 0, "body"⟩, ⟨"body:156A", "156A", "1", 227, 0, "body"⟩, ⟨"body:156A", "156A", "1", 227, 0, "body"⟩, ⟨"body:158", "158", "1", 229, 0, "body"⟩, ⟨"body:159", "158", "", 229, 2, "body"⟩, ⟨"body:159", "158", "", 229, 2, "body"⟩, ⟨"body:160", "158", "", 229, 2, "body"⟩, ⟨"body:161", "161", "3", 232, 2, "body"⟩, ⟨"body:161", "161", "4", 232, 3, "body"⟩, ⟨"body:161", "161", "4", 232, 3, "body"⟩, ⟨"body:161", "161", "5", 232, 4, "body"⟩, ⟨"body:161", "161", "6", 232, 6, "body"⟩, ⟨"body:161", "161", "3", 232, 2, "body"⟩, ⟨"body:161", "161", "12", 232, 13, "body"⟩, ⟨"body:161", "161", "8", 232, 9, "body"⟩, ⟨"body:161", "161", "10", 232, 11, "body"⟩, ⟨"body:161", "161", "1", 232, 0, "body"⟩, ⟨"body:161", "161", "2", 232, 1, "body"⟩, ⟨"body:161", "161", "4", 232, 3, "body"⟩, ⟨"body:163", "162", "", 233, 2, "body"⟩, ⟨"body:163", "163", "1", 234, 0, "body"⟩, ⟨"body:163", "163", "4/a", 234, 4, "body"⟩, ⟨"body:163", "163", "4", 234, 3, "body"⟩, ⟨"body:163", "163", "1", 234, 0, "body"⟩, ⟨"body:163", "163", "2", 234, 1, "body"⟩, ⟨"body:163", "163", "5", 234, 7, "body"⟩, ⟨"body:163", "163", "4", 234, 3, "body"⟩, ⟨"body:164", "164", "1", 235, 0, "body"⟩, ⟨"body:164", "164", "1", 235, 0, "body"⟩, ⟨"body:165", "165", "1", 236, 0, "body"⟩, ⟨"body:167", "161", "", 232, 18, "body"⟩, ⟨"body:168", "180", "", 253, 3, "body"⟩, ⟨"body:168", "181", "", 254, 2, "body"⟩, ⟨"body:168", "168", "1", 239, 0, "body"⟩, ⟨"body:168", "168", "2", 239, 1, "body"⟩, ⟨"body:168", "168", "3", 239, 3, "body"⟩, ⟨"body:169", "168", "", 239, 5, "body"⟩, ⟨"body:169", "179", "", 251, 14, "body"⟩, ⟨"body:169", "193", "", 273, 4, "body"⟩, ⟨"body:169", "194A", "", 276, 16, "body"⟩, ⟨"body:169", "201", "", 291, 10, "body"⟩, ⟨"body:169", "201", "", 291, 10, "body"⟩, ⟨"body:172", "172", "3", 244, 4, "body"⟩, ⟨"body:173", "172", "3", 244, 4, "body"⟩, ⟨"body:174", "83", "", 130, 3, "body"⟩, ⟨"body:174", "131", "", 182, 7, "body"⟩, ⟨"body:174", "9", "c", 26, 2, "body"⟩, ⟨"body:179", "2", "s", 1, 108, "body"⟩, ⟨"body:179", "179", "2", 251, 8, "body"⟩, ⟨"body:179", "179", "1", 251, 0, "body"⟩, ⟨"body:181", "15", "", 34, 9, "body"⟩, ⟨"body:181", "16", "", 35, 0, "body"⟩, ⟨"body:183", "14", "", 32, 0, "body"⟩, ⟨"body:185", "185", "1", 258, 0, "body"⟩, ⟨"body:185", "185", "2", 258, 1, "body"⟩, ⟨"body:185A", "185A", "1/a", 259, 1, "body"⟩]
def instr_151_internalRefs_2 : List InternalRef :=
  [⟨"body:185A", "185A", "1/c", 259, 10, "body"⟩, ⟨"body:185A", "185A", "3", 259, 5, "body"⟩, ⟨"body:185C", "185C", "1", 261, 0, "body"⟩, ⟨"body:187A", "182", "", 255, 1, "body"⟩, ⟨"body:189", "189", "1", 269, 0, "body"⟩, ⟨"body:189", "189", "1", 269, 0, "body"⟩, ⟨"body:189", "189", "2", 269, 1, "body"⟩, ⟨"body:192", "192", "1", 272, 0, "body"⟩, ⟨"body:193", "33", "", 74, 7, "body"⟩, ⟨"body:193", "79", "", 121, 8, "body"⟩, ⟨"body:193", "80", "", 123, 14, "body"⟩, ⟨"body:193A", "32", "", 70, 16, "body"⟩, ⟨"body:194", "219", "", 315, 6, "body"⟩, ⟨"body:194", "194", "3/a", 275, 4, "body"⟩, ⟨"body:194", "194", "3/b", 275, 5, "body"⟩, ⟨"body:194", "194", "3/c", 275, 6, "body"⟩, ⟨"body:194", "194", "2", 275, 1, "body"⟩, ⟨"body:194", "194", "2", 275, 1, "body"⟩, ⟨"body:194A", "179", "", 251, 14, "body"⟩, ⟨"body:194A", "193", "", 273, 4, "body"⟩, ⟨"body:194A", "195", "", 279, 5, "body"⟩, ⟨"body:194A", "25D", "", 58, 1, "body"⟩, ⟨"body:194A", "181", "", 254, 2, "body"⟩, ⟨"body:194A", "194A", "1", 276, 0, "body"⟩, ⟨"body:194A", "194A", "3", 276, 11, "body"⟩, ⟨"body:194A", "194A", "1", 276, 0, "body"⟩, ⟨"body:194A", "194A", "2", 276, 10, "body"⟩, ⟨"body:194B", "196", "", 283, 13, "body"⟩, ⟨"body:194B", "194B", "1", 277, 0, "body"⟩, ⟨"body:194C", "181", "", 254, 2, "body"⟩, ⟨"body:194C", "194C", "3", 278, 2, "body"⟩, ⟨"body:194C", "194C", "4", 278, 6, "body"⟩, ⟨"body:195", "195", "1", 279, 0, "body"⟩, ⟨"body:195", "195", "1", 279, 0, "body"⟩, ⟨"body:195", "195", "1", 279, 0, "body"⟩, ⟨"body:195C", "195C", "1", 282, 0, "body"⟩, ⟨"body:195C", "195C", "1", 282, 0, "body"⟩, ⟨"body:195C", "195C", "2", 282, 1, "body"⟩, ⟨"body:195C", "195C", "3", 282, 2, "body"⟩, ⟨"body:195C", "195C", "3", 282, 2, "body"⟩, ⟨"body:195C", "195C", "5", 282, 11, "body"⟩, ⟨"body:195C", "195C", "7", 282, 13, "body"⟩, ⟨"body:195C", "195C", "7", 282, 13, "body"⟩, ⟨"body:195C", "195C", "1", 282, 0, "body"⟩, ⟨"body:195C", "195C", "5", 282, 11, "body"⟩, ⟨"body:195C", "195C", "5", 282, 11, "body"⟩, ⟨"body:195C", "195C", "3/b", 282, 4, "body"⟩, ⟨"body:196I", "193", "", 273, 4, "body"⟩, ⟨"body:196I", "195", "", 279, 5, "body"⟩, ⟨"body:196I", "196", "", 283, 13, "body"⟩, ⟨"body:196I", "181", "", 254, 2, "body"⟩, ⟨"body:201", "201", "1", 291, 0, "body"⟩, ⟨"body:202", "202", "1", 292, 0, "body"⟩, ⟨"body:202", "202", "2", 292, 4, "body"⟩, ⟨"body:202", "202", "3", 292, 5, "body"⟩, ⟨"body:202", "202", "3", 292, 5, "body"⟩, ⟨"body:202", "202", "1", 292, 0, "body"⟩, ⟨"body:202", "202", "3", 292, 5, "body"⟩, ⟨"body:203A", "18D", "", 40, 0, "body"⟩, ⟨"body:208", "207", "", 300, 0, "body"⟩, ⟨"body:208", "207", "", 300, 0, "body"⟩, ⟨"body:208", "155C", "", 210, 4, "body"⟩, ⟨"body:208", "208", "2", 301, 1, "body"⟩, ⟨"body:209", "207", "", 300, 0, "body"⟩, ⟨"body:209", "208", "", 301, 3, "body"⟩, ⟨"body:209", "208", "2", 301, 1, "body"⟩, ⟨"body:209", "208", "1", 301, 0, "body"⟩, ⟨"body:211", "211", "1", 304, 0, "body"⟩, ⟨"body:211", "211", "1", 304, 0, "body"⟩, ⟨"body:212B", "212B", "2", 308, 1, "body"⟩, ⟨"body:212B", "212B", "1", 308, 0, "body"⟩, ⟨"body:212B", "212B", "1", 308, 0, "body"⟩, ⟨"body:212B", "212B", "1", 308, 0, "body"⟩, ⟨"body:215", "215", "a", 311, 0, "body"⟩, ⟨"sch3:9", "212", "", 306, 0, "body"⟩, ⟨"sch3:10", "93", "", 143, 2, "body"⟩, ⟨"sch3:10", "94", "", 144, 7, "body"⟩, ⟨"sch3:13", "138", "", 190, 2, "body"⟩, ⟨"sch3:20", "176", "", 248, 0, "body"⟩, ⟨"sch3:22", "212", "", 306, 0, "body"⟩]
def instr_151_internalRefs : List InternalRef :=
  instr_151_internalRefs_0 ++ (instr_151_internalRefs_1 ++ (instr_151_internalRefs_2))
def instr_151_externalRefs : List (String × String × Nat) :=
  [("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-2007", 90), ("body:2", "ORD-III-2001", 688), ("body:2", "ACT-III-2021", 70), ("body:2", "ACT-III-2021", 70), ("body:2", "ORD-III-2001", 688), ("body:2", "ACT-III-2021", 70), ("body:2", "ACT-III-2021", 70), ("body:3A", "ACT-VII-2010", 231), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ORD-XXXIV-1962", 923), ("body:15", "ORD-XLIX-2000", 823), ("body:15", "ORD-XLV-2000", 827), ("body:15", "ORD-LXI-2000", 730), ("body:15", "ORD-XIX-2001", 810), ("body:15", "ORD-XXXIV-1962", 923), ("body:15", "ORD-XLV-2000", 827), ("body:15", "ORD-LXI-2000", 730), ("body:15", "ORD-XXXIV-1962", 923), ("body:15", "Designs of Integrated Circuits Ordinance, 2000", 962), ("body:15", "ORD-LXI-2000", 730), ("body:15", "ORD-XIX-2001", 810), ("body:18A", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:19", "Finance Act, 2015", 962), ("body:25", "ACT-V-1898", 164), ("body:156", "ACT-V-2010", 179), ("body:156", "ACT-V-2010", 179), ("body:156", "Window Act, 2021", 962), ("body:161", "ACT-V-1898", 164), ("body:161", "ACT-V-1898", 164), ("body:162", "ACT-V-1898", 164), ("body:163", "ACT-V-1898", 164), ("body:165", "ACT-V-1898", 164), ("body:166", "ACT-V-1908", 165), ("body:166", "ACT-XLV-1860", 399), ("body:166", "ACT-XLV-1860", 399), ("body:172", "West Pakistan Press and Publication Ordinance, 1963", 962), ("body:172", "ACT-XLV-1860", 399), ("body:173", "ACT-V-1898", 164), ("body:173", "ACT-V-1898", 164), ("body:179", "Finance Act, 2006", 962), ("body:184", "ACT-V-1898", 164), ("body:185A", "ACT-V-1898", 164), ("body:185B", "ACT-XXV-1997", 554), ("body:185B", "ACT-V-1898", 164), ("body:185C", "ACT-V-1898", 164), ("body:185C", "ACT-V-1898", 164), ("body:185F", "ACT-V-1898", 164), ("body:185G", "ACT-V-1898", 164), ("body:194", "ORD-XLV-1977", 826), ("body:194", "Finance Act, 2024", 962), ("body:194C", "ACT-V-1908", 165), ("body:194C", "ACT-XLV-1860", 399), ("body:194C", "ACT-V-1898", 164), ("body:194C", "ACT-V-1898", 164), ("body:196", "ACT-V-1908", 165), ("body:196", "ACT-IX-1908", 106), ("body:202", "ACT-V-1908", 165), ("body:221", "ACT-X-1897", 260), ("body:221", "ACT-X-1897", 260), ("body:221A", "Finance Act, 2017", 962), ("body:221A", "Finance Act, 2018", 962), ("body:221A", "Finance Act, 2017", 962), ("body:221A", "Finance Act, 2018", 962)]
def instr_151_defRefs : List (String × String × Nat) :=
  []
def instr_151 : Instr :=
  { code := "ACT-IV-1969",
    title := "Customs Act, 1969 (Same as on the official website of FBR dated 30-06-2025)",
    year := 1969,
    sections := instr_151_sections,
    defs := instr_151_defs,
    internalRefs := instr_151_internalRefs,
    externalRefs := instr_151_externalRefs,
    defRefs := instr_151_defRefs }
def instr_151_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_151_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_0, [], []⟩ = instr_151_missing_sec_expected_0 := by decide +kernel
def instr_151_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_151_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_1, [], []⟩ = instr_151_missing_sec_expected_1 := by decide +kernel
def instr_151_missing_sec_expected_2 : List (String × String) :=
  []
theorem instr_151_missing_sec_2 : internalMissingSectionFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_2, [], []⟩ = instr_151_missing_sec_expected_2 := by decide +kernel
theorem instr_151_missing_sec : internalMissingSectionFaults instr_151 = instr_151_missing_sec_expected_0 ++ (instr_151_missing_sec_expected_1 ++ (instr_151_missing_sec_expected_2)) :=
  ((splitMissingSection instr_151 instr_151_sections instr_151_internalRefs_0 (instr_151_internalRefs_1 ++ (instr_151_internalRefs_2)) rfl rfl).trans
    (appEq instr_151_missing_sec_0 ((splitMissingSection (⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_1 ++ (instr_151_internalRefs_2), [], []⟩) instr_151_sections instr_151_internalRefs_1 (instr_151_internalRefs_2) rfl rfl).trans
    (appEq instr_151_missing_sec_1 instr_151_missing_sec_2))))
def instr_151_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_151_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_0, [], []⟩ = instr_151_omitted_sec_expected_0 := by decide +kernel
def instr_151_omitted_sec_expected_1 : List (String × String) :=
  []
theorem instr_151_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_1, [], []⟩ = instr_151_omitted_sec_expected_1 := by decide +kernel
def instr_151_omitted_sec_expected_2 : List (String × String) :=
  []
theorem instr_151_omitted_sec_2 : internalOmittedSectionFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_2, [], []⟩ = instr_151_omitted_sec_expected_2 := by decide +kernel
theorem instr_151_omitted_sec : internalOmittedSectionFaults instr_151 = instr_151_omitted_sec_expected_0 ++ (instr_151_omitted_sec_expected_1 ++ (instr_151_omitted_sec_expected_2)) :=
  ((splitOmittedSection instr_151 instr_151_sections instr_151_internalRefs_0 (instr_151_internalRefs_1 ++ (instr_151_internalRefs_2)) rfl rfl).trans
    (appEq instr_151_omitted_sec_0 ((splitOmittedSection (⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_1 ++ (instr_151_internalRefs_2), [], []⟩) instr_151_sections instr_151_internalRefs_1 (instr_151_internalRefs_2) rfl rfl).trans
    (appEq instr_151_omitted_sec_1 instr_151_omitted_sec_2))))
def instr_151_missing_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_151_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_0, [], []⟩ = instr_151_missing_sub_expected_0 := by decide +kernel
def instr_151_missing_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_151_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_1, [], []⟩ = instr_151_missing_sub_expected_1 := by decide +kernel
def instr_151_missing_sub_expected_2 : List (String × String × String) :=
  [("body:185A", "185A", "1/c")]
theorem instr_151_missing_sub_2 : internalMissingSubFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_2, [], []⟩ = instr_151_missing_sub_expected_2 := by decide +kernel
theorem instr_151_missing_sub : internalMissingSubFaults instr_151 = instr_151_missing_sub_expected_0 ++ (instr_151_missing_sub_expected_1 ++ (instr_151_missing_sub_expected_2)) :=
  ((splitMissingSub instr_151 instr_151_sections instr_151_internalRefs_0 (instr_151_internalRefs_1 ++ (instr_151_internalRefs_2)) rfl rfl).trans
    (appEq instr_151_missing_sub_0 ((splitMissingSub (⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_1 ++ (instr_151_internalRefs_2), [], []⟩) instr_151_sections instr_151_internalRefs_1 (instr_151_internalRefs_2) rfl rfl).trans
    (appEq instr_151_missing_sub_1 instr_151_missing_sub_2))))
def instr_151_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_151_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_0, [], []⟩ = instr_151_omitted_sub_expected_0 := by decide +kernel
def instr_151_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_151_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_1, [], []⟩ = instr_151_omitted_sub_expected_1 := by decide +kernel
def instr_151_omitted_sub_expected_2 : List (String × String × String) :=
  []
theorem instr_151_omitted_sub_2 : internalOmittedSubFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_2, [], []⟩ = instr_151_omitted_sub_expected_2 := by decide +kernel
theorem instr_151_omitted_sub : internalOmittedSubFaults instr_151 = instr_151_omitted_sub_expected_0 ++ (instr_151_omitted_sub_expected_1 ++ (instr_151_omitted_sub_expected_2)) :=
  ((splitOmittedSub instr_151 instr_151_sections instr_151_internalRefs_0 (instr_151_internalRefs_1 ++ (instr_151_internalRefs_2)) rfl rfl).trans
    (appEq instr_151_omitted_sub_0 ((splitOmittedSub (⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_1 ++ (instr_151_internalRefs_2), [], []⟩) instr_151_sections instr_151_internalRefs_1 (instr_151_internalRefs_2) rfl rfl).trans
    (appEq instr_151_omitted_sub_1 instr_151_omitted_sub_2))))
theorem instr_151_external : externalFaults statuteIndex statuteIndexTree instr_151 = [("body:2", "Central Board of Revenue Act, 1924"), ("body:15", "Designs of Integrated Circuits Ordinance, 2000"), ("body:19", "Finance Act, 2015"), ("body:156", "Window Act, 2021"), ("body:172", "West Pakistan Press and Publication Ordinance, 1963"), ("body:179", "Finance Act, 2006"), ("body:194", "Finance Act, 2024"), ("body:221A", "Finance Act, 2017"), ("body:221A", "Finance Act, 2018"), ("body:221A", "Finance Act, 2017"), ("body:221A", "Finance Act, 2018")] := by decide +kernel
theorem instr_151_defrefs : defRefFaults instr_151 = [] := by decide +kernel
theorem instr_151_dup_secs : duplicateSectionKeys instr_151 = [] := by decide +kernel
def instr_151_dup_subs_expected_0 : List (String × String) := []
theorem instr_151_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_151_sections_0, [], [], [], []⟩ = instr_151_dup_subs_expected_0 := by decide +kernel
def instr_151_dup_subs_expected_1 : List (String × String) := [("body:25", "15/a"), ("body:25", "15/b"), ("body:25", "15/c"), ("body:25", "15/d"), ("body:32A", "1/c")]
theorem instr_151_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_151_sections_1, [], [], [], []⟩ = instr_151_dup_subs_expected_1 := by decide +kernel
def instr_151_dup_subs_expected_2 : List (String × String) := [("body:42", "2/a"), ("body:42", "2/b"), ("body:82", "1/a"), ("body:82", "1/b"), ("body:82", "1/c")]
theorem instr_151_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_151_sections_2, [], [], [], []⟩ = instr_151_dup_subs_expected_2 := by decide +kernel
def instr_151_dup_subs_expected_3 : List (String × String) := [("body:135", "4")]
theorem instr_151_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_151_sections_3, [], [], [], []⟩ = instr_151_dup_subs_expected_3 := by decide +kernel
def instr_151_dup_subs_expected_4 : List (String × String) := [("body:156", "1"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/i"), ("body:156", "1/ii"), ("body:156", "1/i"), ("body:156", "1/ii"), ("body:156", "1/ii"), ("body:156", "1/i"), ("body:156", "1/ii"), ("body:156", "1/ii/a"), ("body:156", "1/ii/b"), ("body:156", "1/ii/c"), ("body:156", "1/iv"), ("body:156", "1/v"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/iv"), ("body:156", "1/v"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/iv"), ("body:156", "1/v"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/iv"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/vi"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/iv"), ("body:156", "1/v"), ("body:156", "1/i"), ("body:156", "1/ii"), ("body:156", "1/i"), ("body:156", "1/ii"), ("body:156", "1/ii"), ("body:156", "1/i"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/i"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/iv"), ("body:156", "1/ii"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/iv"), ("body:156", "1/ii"), ("body:156", "1/ii"), ("body:156", "1/i"), ("body:156", "1/ii"), ("body:156", "1/ii/a"), ("body:156", "1/ii/b"), ("body:156", "1/ii/c"), ("body:156", "1/ii/d"), ("body:156", "1/ii/e"), ("body:156", "1/iii"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/ii"), ("body:156", "1/iii"), ("body:156", "1/ii"), ("body:156", "1/ii/a"), ("body:156", "1/ii/b"), ("body:156", "1/ii/c"), ("body:156", "1/ii/d"), ("body:156", "1/ii/e"), ("body:156", "1/ii"), ("body:156", "1/i"), ("body:156", "1/ii"), ("body:156", "1/ii/a"), ("body:156", "1/ii/b"), ("body:156", "1/ii/c"), ("body:156", "1/ii/b"), ("body:156", "1/iii"), ("body:156", "1/ii"), ("body:156", "1/ii/a"), ("body:156", "1/ii/b"), ("body:156", "2/b/i"), ("body:156", "2/b/ii"), ("body:156", "2/b/iii"), ("body:156", "2")]
theorem instr_151_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_151_sections_4, [], [], [], []⟩ = instr_151_dup_subs_expected_4 := by decide +kernel
def instr_151_dup_subs_expected_5 : List (String × String) := [("body:185C", "1"), ("body:185C", "2")]
theorem instr_151_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_151_sections_5, [], [], [], []⟩ = instr_151_dup_subs_expected_5 := by decide +kernel
def instr_151_dup_subs_expected_6 : List (String × String) := [("body:202", "3/a")]
theorem instr_151_dup_subs_6 : duplicateSubPaths ⟨"", "", 0, instr_151_sections_6, [], [], [], []⟩ = instr_151_dup_subs_expected_6 := by decide +kernel
theorem instr_151_dup_subs : duplicateSubPaths instr_151 = instr_151_dup_subs_expected_0 ++ (instr_151_dup_subs_expected_1 ++ (instr_151_dup_subs_expected_2 ++ (instr_151_dup_subs_expected_3 ++ (instr_151_dup_subs_expected_4 ++ (instr_151_dup_subs_expected_5 ++ (instr_151_dup_subs_expected_6)))))) := ((splitDupSub instr_151_sections_0 (instr_151_sections_1 ++ (instr_151_sections_2 ++ (instr_151_sections_3 ++ (instr_151_sections_4 ++ (instr_151_sections_5 ++ (instr_151_sections_6))))))).trans (appEq instr_151_dup_subs_0 ((splitDupSub instr_151_sections_1 (instr_151_sections_2 ++ (instr_151_sections_3 ++ (instr_151_sections_4 ++ (instr_151_sections_5 ++ (instr_151_sections_6)))))).trans (appEq instr_151_dup_subs_1 ((splitDupSub instr_151_sections_2 (instr_151_sections_3 ++ (instr_151_sections_4 ++ (instr_151_sections_5 ++ (instr_151_sections_6))))).trans (appEq instr_151_dup_subs_2 ((splitDupSub instr_151_sections_3 (instr_151_sections_4 ++ (instr_151_sections_5 ++ (instr_151_sections_6)))).trans (appEq instr_151_dup_subs_3 ((splitDupSub instr_151_sections_4 (instr_151_sections_5 ++ (instr_151_sections_6))).trans (appEq instr_151_dup_subs_4 ((splitDupSub instr_151_sections_5 (instr_151_sections_6)).trans (appEq instr_151_dup_subs_5 instr_151_dup_subs_6))))))))))))
theorem instr_151_body_gaps : bodySectionGaps instr_151 = [5] := by decide +kernel

-- ACT-X-1938: Cutchi Memons Act, 1938
def instr_152_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_152_defs : List String :=
  []
def instr_152_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩]
def instr_152_externalRefs : List (String × String × Nat) :=
  []
def instr_152_defRefs : List (String × String × Nat) :=
  []
def instr_152 : Instr :=
  { code := "ACT-X-1938",
    title := "Cutchi Memons Act, 1938",
    year := 1938,
    sections := instr_152_sections,
    defs := instr_152_defs,
    internalRefs := instr_152_internalRefs,
    externalRefs := instr_152_externalRefs,
    defRefs := instr_152_defRefs }
theorem instr_152_missing_sec : internalMissingSectionFaults instr_152 = [] := by decide +kernel
theorem instr_152_omitted_sec : internalOmittedSectionFaults instr_152 = [] := by decide +kernel
theorem instr_152_missing_sub : internalMissingSubFaults instr_152 = [] := by decide +kernel
theorem instr_152_omitted_sub : internalOmittedSubFaults instr_152 = [] := by decide +kernel
theorem instr_152_external : externalFaults statuteIndex statuteIndexTree instr_152 = [] := by decide +kernel
theorem instr_152_defrefs : defRefFaults instr_152 = [] := by decide +kernel
theorem instr_152_dup_secs : duplicateSectionKeys instr_152 = [] := by decide +kernel
theorem instr_152_dup_subs : duplicateSubPaths instr_152 = [] := by decide +kernel
theorem instr_152_body_gaps : bodySectionGaps instr_152 = [] := by decide +kernel

-- ACT-XVIII-1992: Cutting of Trees (Prohibition) Act, 1992
def instr_153_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:authorised officer", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:field", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:first zone", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:second zone", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:tree", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_153_defs : List String :=
  ["authorised officer", "field", "first zone", "second zone", "tree"]
def instr_153_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:8", "2", "", 1, 10, "body"⟩]
def instr_153_externalRefs : List (String × String × Nat) :=
  [("body:11", "Cutting of Trees (Prohibition) Act, 1975", 962)]
def instr_153_defRefs : List (String × String × Nat) :=
  []
def instr_153 : Instr :=
  { code := "ACT-XVIII-1992",
    title := "Cutting of Trees (Prohibition) Act, 1992",
    year := 1992,
    sections := instr_153_sections,
    defs := instr_153_defs,
    internalRefs := instr_153_internalRefs,
    externalRefs := instr_153_externalRefs,
    defRefs := instr_153_defRefs }
theorem instr_153_missing_sec : internalMissingSectionFaults instr_153 = [] := by decide +kernel
theorem instr_153_omitted_sec : internalOmittedSectionFaults instr_153 = [] := by decide +kernel
theorem instr_153_missing_sub : internalMissingSubFaults instr_153 = [] := by decide +kernel
theorem instr_153_omitted_sub : internalOmittedSubFaults instr_153 = [] := by decide +kernel
theorem instr_153_external : externalFaults statuteIndex statuteIndexTree instr_153 = [("body:11", "Cutting of Trees (Prohibition) Act, 1975")] := by decide +kernel
theorem instr_153_defrefs : defRefFaults instr_153 = [] := by decide +kernel
theorem instr_153_dup_secs : duplicateSectionKeys instr_153 = [] := by decide +kernel
theorem instr_153_dup_subs : duplicateSubPaths instr_153 = [] := by decide +kernel
theorem instr_153_body_gaps : bodySectionGaps instr_153 = [] := by decide +kernel

-- ACT-VI-2026: Daanish Schools Authority Act, 2026
def instr_154_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Administration", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:destitute child", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Vice-Chairperson", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Daanish School", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:governing body", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:student", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"9/e", .inForce⟩, ⟨"9/f", .inForce⟩, ⟨"9/g", .inForce⟩, ⟨"9/h", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/j", .inForce⟩, ⟨"9/k", .inForce⟩, ⟨"9/l", .inForce⟩, ⟨"9/m", .inForce⟩, ⟨"9/n", .inForce⟩, ⟨"9/o", .inForce⟩, ⟨"9/p", .inForce⟩, ⟨"9/q", .inForce⟩, ⟨"9/r", .inForce⟩, ⟨"9/s", .inForce⟩, ⟨"9/t", .inForce⟩, ⟨"9/u", .inForce⟩, ⟨"9/v", .inForce⟩, ⟨"9/w", .inForce⟩, ⟨"9/x", .inForce⟩, ⟨"9/y", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_154_defs : List String :=
  ["Administration", "Authority", "Chairperson", "destitute child", "Vice-Chairperson", "Daanish School", "Executive Committee", "Fund", "governing body", "Government", "member", "Managing Director", "prescribed", "rules", "regulations", "student", "teacher"]
def instr_154_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:2", "7", "", 6, 4, "body"⟩, ⟨"body:2", "13", "", 12, 3, "body"⟩, ⟨"body:2", "9", "", 8, 9, "body"⟩, ⟨"body:2", "6", "", 5, 4, "body"⟩, ⟨"body:5", "5", "3", 4, 31, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:20", "19", "", 18, 0, "body"⟩]
def instr_154_externalRefs : List (String × String × Nat) :=
  [("body:14", "the Constitution", 962), ("body:14", "ORD-X-1961", 775), ("body:14", "ACT-V-2019-2", 186), ("body:16", "ACT-XLV-1860", 399)]
def instr_154_defRefs : List (String × String × Nat) :=
  []
def instr_154 : Instr :=
  { code := "ACT-VI-2026",
    title := "Daanish Schools Authority Act, 2026",
    year := 2026,
    sections := instr_154_sections,
    defs := instr_154_defs,
    internalRefs := instr_154_internalRefs,
    externalRefs := instr_154_externalRefs,
    defRefs := instr_154_defRefs }
theorem instr_154_missing_sec : internalMissingSectionFaults instr_154 = [] := by decide +kernel
theorem instr_154_omitted_sec : internalOmittedSectionFaults instr_154 = [] := by decide +kernel
theorem instr_154_missing_sub : internalMissingSubFaults instr_154 = [("body:5", "5", "3")] := by decide +kernel
theorem instr_154_omitted_sub : internalOmittedSubFaults instr_154 = [] := by decide +kernel
theorem instr_154_external : externalFaults statuteIndex statuteIndexTree instr_154 = [("body:14", "the Constitution")] := by decide +kernel
theorem instr_154_defrefs : defRefFaults instr_154 = [] := by decide +kernel
theorem instr_154_dup_secs : duplicateSectionKeys instr_154 = [] := by decide +kernel
theorem instr_154_dup_subs : duplicateSubPaths instr_154 = [("body:3", "1")] := by decide +kernel
theorem instr_154_body_gaps : bodySectionGaps instr_154 = [] := by decide +kernel

-- ACT-XXII-2026: Daanish University Islamabad Act, 2026
def instr_155_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Constituent College", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Emergency Committee", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Pro-Rector", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Statutes", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Teacher", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:University", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩, ⟨"3/n/i", .inForce⟩, ⟨"3/n/ii", .inForce⟩, ⟨"3/n/iii", .inForce⟩, ⟨"3/o", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_155_sections_1 : List Section :=
  [⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/h", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/j", .inForce⟩, ⟨"6/k", .inForce⟩, ⟨"6/l", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"a/vi", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"vii/a", .inForce⟩, ⟨"vii/b", .inForce⟩, ⟨"vii/c", .inForce⟩, ⟨"vii/d", .inForce⟩, ⟨"vii/e", .inForce⟩, ⟨"vii/f", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩]
def instr_155_sections : List Section :=
  instr_155_sections_0 ++ (instr_155_sections_1)
def instr_155_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "Commission", "Constituent College", "Dean", "Department", "Director", "Emergency Committee", "Faculty", "Fund", "Government", "prescribed", "Pro-Rector", "Registrar", "Regulations", "Rector", "Review Panel", "Rules", "Search Committee", "Senate", "Schedule", "Statutes", "Teacher", "University"]
def instr_155_internalRefs : List InternalRef :=
  [⟨"body:2", "24", "", 23, 5, "body"⟩, ⟨"body:2", "19", "", 18, 14, "body"⟩, ⟨"body:2", "12", "4", 11, 3, "body"⟩, ⟨"body:2", "31", "", 30, 0, "body"⟩, ⟨"body:2", "24", "", 23, 5, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:28", "6", "1", 5, 0, "body"⟩, ⟨"body:44", "27", "", 26, 13, "body"⟩]
def instr_155_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:20", "Punjab Trust Act, 2020", 962), ("body:33", "ORD-XXII-2002", 873), ("body:33", "Procurement Regulatory Authority Ordinance 2002", 962)]
def instr_155_defRefs : List (String × String × Nat) :=
  []
def instr_155 : Instr :=
  { code := "ACT-XXII-2026",
    title := "Daanish University Islamabad Act, 2026",
    year := 2026,
    sections := instr_155_sections,
    defs := instr_155_defs,
    internalRefs := instr_155_internalRefs,
    externalRefs := instr_155_externalRefs,
    defRefs := instr_155_defRefs }
theorem instr_155_missing_sec : internalMissingSectionFaults instr_155 = [] := by decide +kernel
theorem instr_155_omitted_sec : internalOmittedSectionFaults instr_155 = [] := by decide +kernel
theorem instr_155_missing_sub : internalMissingSubFaults instr_155 = [] := by decide +kernel
theorem instr_155_omitted_sub : internalOmittedSubFaults instr_155 = [] := by decide +kernel
theorem instr_155_external : externalFaults statuteIndex statuteIndexTree instr_155 = [("body:20", "Punjab Trust Act, 2020"), ("body:33", "Procurement Regulatory Authority Ordinance 2002")] := by decide +kernel
theorem instr_155_defrefs : defRefFaults instr_155 = [] := by decide +kernel
theorem instr_155_dup_secs : duplicateSectionKeys instr_155 = [] := by decide +kernel
def instr_155_dup_subs_expected_0 : List (String × String) := []
theorem instr_155_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_155_sections_0, [], [], [], []⟩ = instr_155_dup_subs_expected_0 := by decide +kernel
def instr_155_dup_subs_expected_1 : List (String × String) := []
theorem instr_155_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_155_sections_1, [], [], [], []⟩ = instr_155_dup_subs_expected_1 := by decide +kernel
theorem instr_155_dup_subs : duplicateSubPaths instr_155 = instr_155_dup_subs_expected_0 ++ (instr_155_dup_subs_expected_1) := ((splitDupSub instr_155_sections_0 (instr_155_sections_1)).trans (appEq instr_155_dup_subs_0 instr_155_dup_subs_1))
theorem instr_155_body_gaps : bodySectionGaps instr_155 = [] := by decide +kernel

-- ACT-V-1953: Dangerous Cargoes Act, 1953
def instr_156_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:dangerous cargoes", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Fortress Commander", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_156_defs : List String :=
  ["dangerous cargoes", "Fortress Commander"]
def instr_156_internalRefs : List InternalRef :=
  []
def instr_156_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXX-1934", 586), ("body:11", "Evidence Act, 1872", 962)]
def instr_156_defRefs : List (String × String × Nat) :=
  []
def instr_156 : Instr :=
  { code := "ACT-V-1953",
    title := "Dangerous Cargoes Act, 1953",
    year := 1953,
    sections := instr_156_sections,
    defs := instr_156_defs,
    internalRefs := instr_156_internalRefs,
    externalRefs := instr_156_externalRefs,
    defRefs := instr_156_defRefs }
theorem instr_156_missing_sec : internalMissingSectionFaults instr_156 = [] := by decide +kernel
theorem instr_156_omitted_sec : internalOmittedSectionFaults instr_156 = [] := by decide +kernel
theorem instr_156_missing_sub : internalMissingSubFaults instr_156 = [] := by decide +kernel
theorem instr_156_omitted_sub : internalOmittedSubFaults instr_156 = [] := by decide +kernel
theorem instr_156_external : externalFaults statuteIndex statuteIndexTree instr_156 = [("body:11", "Evidence Act, 1872")] := by decide +kernel
theorem instr_156_defrefs : defRefFaults instr_156 = [] := by decide +kernel
theorem instr_156_dup_secs : duplicateSectionKeys instr_156 = ["body:8"] := by decide +kernel
theorem instr_156_dup_subs : duplicateSubPaths instr_156 = [] := by decide +kernel
theorem instr_156_body_gaps : bodySectionGaps instr_156 = [] := by decide +kernel

-- ACT-V-2013: Dar-ul-Madina International University Islamabad Act, 2013
def instr_157_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Affiliated institution", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Board of trustees", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Constituent college", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Professor emeritus", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Selection committee", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Shariah Advisory Committee", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Trust", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:teacher", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:University Teacher", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"b/vii", .inForce⟩, ⟨"b/viii", .inForce⟩, ⟨"b/ix", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_157_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩]
def instr_157_sections : List Section :=
  instr_157_sections_0 ++ (instr_157_sections_1)
def instr_157_defs : List String :=
  ["Academic Council", "Affiliated institution", "Authority", "Board", "Board of trustees", "Chancellor", "College", "Commission", "Constituent college", "Controller", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Officer", "Patron", "prescribed", "Professor emeritus", "Principal", "Registrar", "Selection committee", "Shariah Advisory Committee", "rules", "Trust", "teacher", "University", "University Teacher", "Vice-Chancellor"]
def instr_157_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 15, "body"⟩, ⟨"body:10", "19", "", 18, 0, "body"⟩, ⟨"body:20", "25", "", 24, 14, "body"⟩, ⟨"body:20", "20", "1/e", 19, 6, "body"⟩, ⟨"body:20", "20", "1/f", 19, 7, "body"⟩, ⟨"body:20", "20", "1/g", 19, 8, "body"⟩, ⟨"body:20", "20", "1/h", 19, 9, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "1/e", 19, 6, "body"⟩, ⟨"body:20", "20", "1/f", 19, 7, "body"⟩, ⟨"body:21", "27", "", 26, 0, "body"⟩, ⟨"body:21", "28", "", 27, 0, "body"⟩, ⟨"body:22", "25", "", 24, 14, "body"⟩, ⟨"body:22", "22", "1/c", 21, 3, "body"⟩, ⟨"body:24", "25", "", 24, 14, "body"⟩, ⟨"body:26", "19", "", 18, 0, "body"⟩, ⟨"body:26", "22", "", 21, 13, "body"⟩, ⟨"body:26", "24", "", 23, 14, "body"⟩, ⟨"body:29", "29", "1/a", 28, 1, "body"⟩, ⟨"body:29", "29", "1/i", 28, 9, "body"⟩, ⟨"body:30", "6", "1", 5, 0, "body"⟩, ⟨"body:30", "30", "1/g", 29, 7, "body"⟩, ⟨"body:30", "30", "1/i", 29, 9, "body"⟩]
def instr_157_externalRefs : List (String × String × Nat) :=
  [("body:23", "ACT-II-1882", 23)]
def instr_157_defRefs : List (String × String × Nat) :=
  []
def instr_157 : Instr :=
  { code := "ACT-V-2013",
    title := "Dar-ul-Madina International University Islamabad Act, 2013",
    year := 2013,
    sections := instr_157_sections,
    defs := instr_157_defs,
    internalRefs := instr_157_internalRefs,
    externalRefs := instr_157_externalRefs,
    defRefs := instr_157_defRefs }
theorem instr_157_missing_sec : internalMissingSectionFaults instr_157 = [] := by decide +kernel
theorem instr_157_omitted_sec : internalOmittedSectionFaults instr_157 = [] := by decide +kernel
theorem instr_157_missing_sub : internalMissingSubFaults instr_157 = [] := by decide +kernel
theorem instr_157_omitted_sub : internalOmittedSubFaults instr_157 = [] := by decide +kernel
theorem instr_157_external : externalFaults statuteIndex statuteIndexTree instr_157 = [] := by decide +kernel
theorem instr_157_defrefs : defRefFaults instr_157 = [] := by decide +kernel
theorem instr_157_dup_secs : duplicateSectionKeys instr_157 = [] := by decide +kernel
def instr_157_dup_subs_expected_0 : List (String × String) := []
theorem instr_157_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_157_sections_0, [], [], [], []⟩ = instr_157_dup_subs_expected_0 := by decide +kernel
def instr_157_dup_subs_expected_1 : List (String × String) := []
theorem instr_157_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_157_sections_1, [], [], [], []⟩ = instr_157_dup_subs_expected_1 := by decide +kernel
theorem instr_157_dup_subs : duplicateSubPaths instr_157 = instr_157_dup_subs_expected_0 ++ (instr_157_dup_subs_expected_1) := ((splitDupSub instr_157_sections_0 (instr_157_sections_1)).trans (appEq instr_157_dup_subs_0 instr_157_dup_subs_1))
theorem instr_157_body_gaps : bodySectionGaps instr_157 = [] := by decide +kernel

-- ACT-XXVIII-2023: Day Care Centres Act, 2023
def instr_158_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:day care", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_158_defs : List String :=
  ["Code", "day care"]
def instr_158_internalRefs : List InternalRef :=
  []
def instr_158_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XXI-1860", 494)]
def instr_158_defRefs : List (String × String × Nat) :=
  []
def instr_158 : Instr :=
  { code := "ACT-XXVIII-2023",
    title := "Day Care Centres Act, 2023",
    year := 2023,
    sections := instr_158_sections,
    defs := instr_158_defs,
    internalRefs := instr_158_internalRefs,
    externalRefs := instr_158_externalRefs,
    defRefs := instr_158_defRefs }
theorem instr_158_missing_sec : internalMissingSectionFaults instr_158 = [] := by decide +kernel
theorem instr_158_omitted_sec : internalOmittedSectionFaults instr_158 = [] := by decide +kernel
theorem instr_158_missing_sub : internalMissingSubFaults instr_158 = [] := by decide +kernel
theorem instr_158_omitted_sub : internalOmittedSubFaults instr_158 = [] := by decide +kernel
theorem instr_158_external : externalFaults statuteIndex statuteIndexTree instr_158 = [] := by decide +kernel
theorem instr_158_defrefs : defRefFaults instr_158 = [] := by decide +kernel
theorem instr_158_dup_secs : duplicateSectionKeys instr_158 = [] := by decide +kernel
theorem instr_158_dup_subs : duplicateSubPaths instr_158 = [] := by decide +kernel
theorem instr_158_body_gaps : bodySectionGaps instr_158 = [] := by decide +kernel

-- ACT-XLIII-1975: Decorations Act, 1975
def instr_159_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:academic distinction", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:decorations", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:gallantry", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:meritorious service in the Armed Forces", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .omitted, []⟩,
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
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, [⟨"5A", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩]
def instr_159_defs : List String :=
  ["academic distinction", "decorations", "gallantry", "meritorious service in the Armed Forces"]
def instr_159_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "5", "", 4, 3, "body"⟩]
def instr_159_externalRefs : List (String × String × Nat) :=
  []
def instr_159_defRefs : List (String × String × Nat) :=
  []
def instr_159 : Instr :=
  { code := "ACT-XLIII-1975",
    title := "Decorations Act, 1975",
    year := 1975,
    sections := instr_159_sections,
    defs := instr_159_defs,
    internalRefs := instr_159_internalRefs,
    externalRefs := instr_159_externalRefs,
    defRefs := instr_159_defRefs }
theorem instr_159_missing_sec : internalMissingSectionFaults instr_159 = [] := by decide +kernel
theorem instr_159_omitted_sec : internalOmittedSectionFaults instr_159 = [] := by decide +kernel
theorem instr_159_missing_sub : internalMissingSubFaults instr_159 = [] := by decide +kernel
theorem instr_159_omitted_sub : internalOmittedSubFaults instr_159 = [] := by decide +kernel
theorem instr_159_external : externalFaults statuteIndex statuteIndexTree instr_159 = [] := by decide +kernel
theorem instr_159_defrefs : defRefFaults instr_159 = [] := by decide +kernel
theorem instr_159_dup_secs : duplicateSectionKeys instr_159 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6"] := by decide +kernel
theorem instr_159_dup_subs : duplicateSubPaths instr_159 = [] := by decide +kernel
theorem instr_159_body_gaps : bodySectionGaps instr_159 = [] := by decide +kernel

-- ORD-LVI-2002: Defamation Ordinance, 2002
def instr_160_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"b", .inForce⟩, ⟨"def:broadcasting", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:editor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:newspaper", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"def:originator", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:publication", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:publisher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_160_defs : List String :=
  ["broadcasting", "Court", "editor", "newspaper", "originator", "publication", "publisher"]
def instr_160_internalRefs : List InternalRef :=
  []
def instr_160_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-V-1908", 165), ("body:10", "PO-X-1984", 961)]
def instr_160_defRefs : List (String × String × Nat) :=
  []
def instr_160 : Instr :=
  { code := "ORD-LVI-2002",
    title := "Defamation Ordinance, 2002",
    year := 2002,
    sections := instr_160_sections,
    defs := instr_160_defs,
    internalRefs := instr_160_internalRefs,
    externalRefs := instr_160_externalRefs,
    defRefs := instr_160_defRefs }
theorem instr_160_missing_sec : internalMissingSectionFaults instr_160 = [] := by decide +kernel
theorem instr_160_omitted_sec : internalOmittedSectionFaults instr_160 = [] := by decide +kernel
theorem instr_160_missing_sub : internalMissingSubFaults instr_160 = [] := by decide +kernel
theorem instr_160_omitted_sub : internalOmittedSubFaults instr_160 = [] := by decide +kernel
theorem instr_160_external : externalFaults statuteIndex statuteIndexTree instr_160 = [] := by decide +kernel
theorem instr_160_defrefs : defRefFaults instr_160 = [] := by decide +kernel
theorem instr_160_dup_secs : duplicateSectionKeys instr_160 = [] := by decide +kernel
theorem instr_160_dup_subs : duplicateSubPaths instr_160 = [] := by decide +kernel
theorem instr_160_body_gaps : bodySectionGaps instr_160 = [] := by decide +kernel

-- ACT-XII-2013: Defence Housing Authority Islamabad Act, 2013
def instr_161_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Administrator", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Executive Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:project", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:scheme", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:specified area", .inForce⟩, ⟨"n", .omitted⟩, ⟨"o", .inForce⟩, ⟨"def:welfare and rehabilitation activities", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/ja", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_161_defs : List String :=
  ["Administrator", "Authority", "Chairman", "Executive Board", "Governing Body", "Government", "member", "prescribed", "President", "project", "scheme", "Secretary", "specified area", "welfare and rehabilitation activities"]
def instr_161_internalRefs : List InternalRef :=
  [⟨"body:2", "8", "", 7, 2, "body"⟩, ⟨"body:2", "3", "", 2, 6, "body"⟩, ⟨"body:2", "4", "", 3, 13, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:23", "17", "", 16, 0, "body"⟩, ⟨"body:23", "18", "", 17, 2, "body"⟩, ⟨"body:23", "19", "", 18, 2, "body"⟩, ⟨"body:23", "22", "", 21, 12, "body"⟩]
def instr_161_externalRefs : List (String × String × Nat) :=
  [("body:22", "Defence Housing Authority Islamabad Ordinance, 2010", 962)]
def instr_161_defRefs : List (String × String × Nat) :=
  []
def instr_161 : Instr :=
  { code := "ACT-XII-2013",
    title := "Defence Housing Authority Islamabad Act, 2013",
    year := 2013,
    sections := instr_161_sections,
    defs := instr_161_defs,
    internalRefs := instr_161_internalRefs,
    externalRefs := instr_161_externalRefs,
    defRefs := instr_161_defRefs }
theorem instr_161_missing_sec : internalMissingSectionFaults instr_161 = [] := by decide +kernel
theorem instr_161_omitted_sec : internalOmittedSectionFaults instr_161 = [] := by decide +kernel
theorem instr_161_missing_sub : internalMissingSubFaults instr_161 = [] := by decide +kernel
theorem instr_161_omitted_sub : internalOmittedSubFaults instr_161 = [] := by decide +kernel
theorem instr_161_external : externalFaults statuteIndex statuteIndexTree instr_161 = [("body:22", "Defence Housing Authority Islamabad Ordinance, 2010")] := by decide +kernel
theorem instr_161_defrefs : defRefFaults instr_161 = [] := by decide +kernel
theorem instr_161_dup_secs : duplicateSectionKeys instr_161 = [] := by decide +kernel
theorem instr_161_dup_subs : duplicateSubPaths instr_161 = [("body:4", "1/c")] := by decide +kernel
theorem instr_161_body_gaps : bodySectionGaps instr_161 = [] := by decide +kernel

-- ORD-IV-2026: Defence Industrial Production and Regulatory Authority of Pakistan Ordinance, 2026
def instr_162_sections : List Section :=
  []
def instr_162_defs : List String :=
  []
def instr_162_internalRefs : List InternalRef :=
  []
def instr_162_externalRefs : List (String × String × Nat) :=
  []
def instr_162_defRefs : List (String × String × Nat) :=
  []
def instr_162 : Instr :=
  { code := "ORD-IV-2026",
    title := "Defence Industrial Production and Regulatory Authority of Pakistan Ordinance, 2026",
    year := 2026,
    sections := instr_162_sections,
    defs := instr_162_defs,
    internalRefs := instr_162_internalRefs,
    externalRefs := instr_162_externalRefs,
    defRefs := instr_162_defRefs }
theorem instr_162_missing_sec : internalMissingSectionFaults instr_162 = [] := by decide +kernel
theorem instr_162_omitted_sec : internalOmittedSectionFaults instr_162 = [] := by decide +kernel
theorem instr_162_missing_sub : internalMissingSubFaults instr_162 = [] := by decide +kernel
theorem instr_162_omitted_sub : internalOmittedSubFaults instr_162 = [] := by decide +kernel
theorem instr_162_external : externalFaults statuteIndex statuteIndexTree instr_162 = [] := by decide +kernel
theorem instr_162_defrefs : defRefFaults instr_162 = [] := by decide +kernel
theorem instr_162_dup_secs : duplicateSectionKeys instr_162 = [] := by decide +kernel
theorem instr_162_dup_subs : duplicateSubPaths instr_162 = [] := by decide +kernel
theorem instr_162_body_gaps : bodySectionGaps instr_162 = [] := by decide +kernel

-- ORD-XIX-1969: Defence Services (Inquiry) (Special Provisions) Ordinance, 1969
def instr_163_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:board of inquiry", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:unit", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩]
def instr_163_defs : List String :=
  ["board of inquiry", "unit"]
def instr_163_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "3/a", 4, 3, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "3/b", 4, 4, "body"⟩]
def instr_163_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ACT-VI-1953", 199), ("body:2", "ORD-XXXV-1961", 933), ("body:2", "ORD-XXXV-1961", 933)]
def instr_163_defRefs : List (String × String × Nat) :=
  []
def instr_163 : Instr :=
  { code := "ORD-XIX-1969",
    title := "Defence Services (Inquiry) (Special Provisions) Ordinance, 1969",
    year := 1969,
    sections := instr_163_sections,
    defs := instr_163_defs,
    internalRefs := instr_163_internalRefs,
    externalRefs := instr_163_externalRefs,
    defRefs := instr_163_defRefs }
theorem instr_163_missing_sec : internalMissingSectionFaults instr_163 = [] := by decide +kernel
theorem instr_163_omitted_sec : internalOmittedSectionFaults instr_163 = [] := by decide +kernel
theorem instr_163_missing_sub : internalMissingSubFaults instr_163 = [] := by decide +kernel
theorem instr_163_omitted_sub : internalOmittedSubFaults instr_163 = [] := by decide +kernel
theorem instr_163_external : externalFaults statuteIndex statuteIndexTree instr_163 = [] := by decide +kernel
theorem instr_163_defrefs : defRefFaults instr_163 = [] := by decide +kernel
theorem instr_163_dup_secs : duplicateSectionKeys instr_163 = [] := by decide +kernel
theorem instr_163_dup_subs : duplicateSubPaths instr_163 = [] := by decide +kernel
theorem instr_163_body_gaps : bodySectionGaps instr_163 = [] := by decide +kernel

-- ACT-XLVII-2026: Defense Forces of Pakistan Act, 2026
def instr_164_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_164_defs : List String :=
  []
def instr_164_internalRefs : List InternalRef :=
  []
def instr_164_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ACT-VI-1953", 199), ("body:2", "Pakistan Navy Ordinance, 1967", 962), ("body:2", "ACT-II-1924", 30), ("body:4", "the Constitution", 962)]
def instr_164_defRefs : List (String × String × Nat) :=
  []
def instr_164 : Instr :=
  { code := "ACT-XLVII-2026",
    title := "Defense Forces of Pakistan Act, 2026",
    year := 2026,
    sections := instr_164_sections,
    defs := instr_164_defs,
    internalRefs := instr_164_internalRefs,
    externalRefs := instr_164_externalRefs,
    defRefs := instr_164_defRefs }
theorem instr_164_missing_sec : internalMissingSectionFaults instr_164 = [] := by decide +kernel
theorem instr_164_omitted_sec : internalOmittedSectionFaults instr_164 = [] := by decide +kernel
theorem instr_164_missing_sub : internalMissingSubFaults instr_164 = [] := by decide +kernel
theorem instr_164_omitted_sub : internalOmittedSubFaults instr_164 = [] := by decide +kernel
theorem instr_164_external : externalFaults statuteIndex statuteIndexTree instr_164 = [("body:2", "Pakistan Navy Ordinance, 1967"), ("body:4", "the Constitution")] := by decide +kernel
theorem instr_164_defrefs : defRefFaults instr_164 = [] := by decide +kernel
theorem instr_164_dup_secs : duplicateSectionKeys instr_164 = [] := by decide +kernel
theorem instr_164_dup_subs : duplicateSubPaths instr_164 = [] := by decide +kernel
theorem instr_164_body_gaps : bodySectionGaps instr_164 = [] := by decide +kernel

-- ACT-XXIII-2010: Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010
def instr_165_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Campus", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:teacher", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Representation Committee", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Syndicate", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxviii/xxvix", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_165_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩]
def instr_165_sections : List Section :=
  instr_165_sections_0 ++ (instr_165_sections_1)
def instr_165_defs : List String :=
  ["Academic Council", "Authority", "Campus", "Chancellor", "College", "teacher", "Commission", "Dean", "Department", "Director", "Faculty", "Government", "prescribed", "Principal", "Pro-Chancellor", "Representation Committee", "Search Committee", "Senate", "rules", "Syndicate"]
def instr_165_internalRefs : List InternalRef :=
  [⟨"body:2", "22", "", 21, 13, "body"⟩, ⟨"body:2", "17", "", 16, 14, "body"⟩, ⟨"body:2", "24", "", 23, 14, "body"⟩, ⟨"body:2", "13", "", 12, 10, "body"⟩, ⟨"body:3", "17", "", 16, 14, "body"⟩, ⟨"body:8", "19", "", 18, 22, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:18", "24", "", 23, 14, "body"⟩, ⟨"body:18", "18", "1/f", 17, 6, "body"⟩, ⟨"body:18", "18", "1/i", 17, 9, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "1/f", 17, 6, "body"⟩, ⟨"body:18", "18", "1/i", 17, 9, "body"⟩, ⟨"body:18", "18", "1/h", 17, 8, "body"⟩, ⟨"body:18", "18", "1/f", 17, 6, "body"⟩, ⟨"body:18", "18", "1/g", 17, 7, "body"⟩, ⟨"body:19", "26", "", 25, 18, "body"⟩, ⟨"body:19", "27", "", 26, 13, "body"⟩, ⟨"body:22", "24", "", 23, 14, "body"⟩, ⟨"body:24", "18", "", 17, 22, "body"⟩, ⟨"body:24", "20", "", 19, 11, "body"⟩, ⟨"body:24", "22", "", 21, 13, "body"⟩, ⟨"body:26", "26", "1/a", 25, 1, "body"⟩, ⟨"body:26", "26", "1/k", 25, 11, "body"⟩, ⟨"body:27", "6", "1", 5, 0, "body"⟩, ⟨"body:27", "27", "1/g", 26, 7, "body"⟩, ⟨"body:27", "27", "1/i", 26, 9, "body"⟩, ⟨"body:40", "26", "", 25, 18, "body"⟩, ⟨"body:40", "27", "", 26, 13, "body"⟩, ⟨"body:45", "45", "1", 44, 0, "body"⟩]
def instr_165_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:21", "Trusts Act, 1882", 962), ("body:34", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:35", "ACT-XIX-1925", 359)]
def instr_165_defRefs : List (String × String × Nat) :=
  []
def instr_165 : Instr :=
  { code := "ACT-XXIII-2010",
    title := "Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010",
    year := 2010,
    sections := instr_165_sections,
    defs := instr_165_defs,
    internalRefs := instr_165_internalRefs,
    externalRefs := instr_165_externalRefs,
    defRefs := instr_165_defRefs }
theorem instr_165_missing_sec : internalMissingSectionFaults instr_165 = [] := by decide +kernel
theorem instr_165_omitted_sec : internalOmittedSectionFaults instr_165 = [] := by decide +kernel
theorem instr_165_missing_sub : internalMissingSubFaults instr_165 = [] := by decide +kernel
theorem instr_165_omitted_sub : internalOmittedSubFaults instr_165 = [] := by decide +kernel
theorem instr_165_external : externalFaults statuteIndex statuteIndexTree instr_165 = [("body:21", "Trusts Act, 1882"), ("body:34", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_165_defrefs : defRefFaults instr_165 = [] := by decide +kernel
theorem instr_165_dup_secs : duplicateSectionKeys instr_165 = [] := by decide +kernel
def instr_165_dup_subs_expected_0 : List (String × String) := []
theorem instr_165_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_165_sections_0, [], [], [], []⟩ = instr_165_dup_subs_expected_0 := by decide +kernel
def instr_165_dup_subs_expected_1 : List (String × String) := []
theorem instr_165_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_165_sections_1, [], [], [], []⟩ = instr_165_dup_subs_expected_1 := by decide +kernel
theorem instr_165_dup_subs : duplicateSubPaths instr_165 = instr_165_dup_subs_expected_0 ++ (instr_165_dup_subs_expected_1) := ((splitDupSub instr_165_sections_0 (instr_165_sections_1)).trans (appEq instr_165_dup_subs_0 instr_165_dup_subs_1))
theorem instr_165_body_gaps : bodySectionGaps instr_165 = [] := by decide +kernel

-- ACT-XVII-1879: Dekkhan Agriculturists Relief Act, 1879
def instr_166_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "2A", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/w", .inForce⟩, ⟨"3/x", .inForce⟩, ⟨"3/y", .inForce⟩, ⟨"3/z", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "8", .repealed, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "10A", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .repealed, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "15A", .inForce, []⟩,
   ⟨"body", "15AA", .inForce, []⟩,
   ⟨"body", "15B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15C", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .repealed, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "22A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"x", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "48A", .repealed, []⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "63A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "71A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "73", .repealed, []⟩,
   ⟨"body", "73A", .inForce, []⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "74A", .inForce, []⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, []⟩]
def instr_166_defs : List String :=
  []
def instr_166_internalRefs : List InternalRef :=
  [⟨"body:1", "11", "", 12, 0, "body"⟩, ⟨"body:1", "56", "", 65, 1, "body"⟩, ⟨"body:1", "60", "", 69, 0, "body"⟩, ⟨"body:1", "62", "", 71, 0, "body"⟩, ⟨"body:2", "69", "", 79, 0, "body"⟩, ⟨"body:4", "3", "b", 3, 1, "body"⟩, ⟨"body:5", "28", "", 36, 0, "body"⟩, ⟨"body:11", "3", "3/w", 3, 5, "body"⟩, ⟨"body:12", "3", "3/w", 3, 5, "body"⟩, ⟨"body:12", "3", "3/y", 3, 7, "body"⟩, ⟨"body:12", "3", "3/z", 3, 8, "body"⟩, ⟨"body:13", "12", "", 13, 0, "body"⟩, ⟨"body:13A", "13", "", 14, 7, "body"⟩, ⟨"body:15A", "3", "3/z", 3, 8, "body"⟩, ⟨"body:15B", "3", "3/y", 3, 7, "body"⟩, ⟨"body:15B", "3", "3/z", 3, 8, "body"⟩, ⟨"body:15C", "3", "3/y", 3, 7, "body"⟩, ⟨"body:15D", "15B", "", 20, 4, "body"⟩, ⟨"body:15D", "15D", "3", 22, 2, "body"⟩, ⟨"body:17", "16", "", 23, 0, "body"⟩, ⟨"body:18", "16", "", 23, 0, "body"⟩, ⟨"body:20", "19", "", 26, 0, "body"⟩, ⟨"body:22", "29", "", 37, 1, "body"⟩, ⟨"body:22", "31", "", 39, 0, "body"⟩, ⟨"body:26", "25", "", 33, 0, "body"⟩, ⟨"body:28", "12", "", 13, 0, "body"⟩, ⟨"body:28", "12", "", 13, 0, "body"⟩, ⟨"body:28", "15", "", 17, 0, "body"⟩, ⟨"body:31", "29", "", 37, 1, "body"⟩, ⟨"body:31", "30", "", 38, 0, "body"⟩, ⟨"body:35", "3", "", 3, 9, "body"⟩, ⟨"body:35", "35", "w", 43, 2, "body"⟩, ⟨"body:35", "35", "x", 43, 0, "body"⟩, ⟨"body:44", "46", "", 54, 0, "body"⟩, ⟨"body:47", "46", "", 54, 0, "body"⟩, ⟨"body:48", "39", "", 47, 0, "body"⟩, ⟨"body:48", "46", "", 54, 0, "body"⟩, ⟨"body:51", "44", "", 52, 5, "body"⟩, ⟨"body:52", "51", "", 60, 3, "body"⟩, ⟨"body:53", "52", "", 61, 3, "body"⟩, ⟨"body:54", "52", "", 61, 3, "body"⟩, ⟨"body:57", "56", "", 65, 1, "body"⟩, ⟨"body:63A", "57", "", 66, 0, "body"⟩, ⟨"body:63A", "59", "", 68, 4, "body"⟩, ⟨"body:64", "58", "", 67, 0, "body"⟩, ⟨"body:66", "64", "", 74, 0, "body"⟩, ⟨"body:66", "65", "", 75, 0, "body"⟩, ⟨"body:67", "64", "", 74, 0, "body"⟩, ⟨"body:67", "65", "", 75, 0, "body"⟩, ⟨"body:67", "66", "", 76, 0, "body"⟩, ⟨"body:71A", "13", "", 14, 7, "body"⟩, ⟨"body:72", "3", "3/w", 3, 5, "body"⟩, ⟨"body:73A", "22", "", 29, 0, "body"⟩, ⟨"body:73A", "29", "", 37, 1, "body"⟩, ⟨"body:74A", "2", "", 1, 2, "body"⟩, ⟨"body:74A", "21", "", 28, 0, "body"⟩]
def instr_166_externalRefs : List (String × String × Nat) :=
  [("body:10A", "Evidence Act, 1872", 962), ("body:10A", "ACT-XVI-1908", 433), ("body:11", "ACT-V-1908", 165), ("body:22A", "Code of Civil Procedure", 962), ("body:22A", "Code of Civil Procedure", 962), ("body:24", "ACT-V-1908", 165), ("body:24", "Code of Civil Procedure", 962), ("body:30", "Code of Civil Procedure", 962), ("body:33", "Code of Civil Procedure", 962), ("body:36", "Code of Civil Procedure", 962), ("body:40", "ACT-XLV-1860", 399), ("body:54", "Code of Civil Procedure", 962), ("body:56", "Registration Act, 1877", 962), ("body:60", "Registration Act, 1877", 962), ("body:63A", "Registration Act, 1877", 962), ("body:63A", "Registration Act, 1877", 962), ("body:71", "Code of Civil Procedure", 962), ("body:72", "Indian Limitation Act, 1877", 962), ("body:74", "Code of Civil Procedure", 962), ("body:74A", "Co-operative Credit Societies Act, 1904", 962)]
def instr_166_defRefs : List (String × String × Nat) :=
  []
def instr_166 : Instr :=
  { code := "ACT-XVII-1879",
    title := "Dekkhan Agriculturists Relief Act, 1879",
    year := 1879,
    sections := instr_166_sections,
    defs := instr_166_defs,
    internalRefs := instr_166_internalRefs,
    externalRefs := instr_166_externalRefs,
    defRefs := instr_166_defRefs }
theorem instr_166_missing_sec : internalMissingSectionFaults instr_166 = [] := by decide +kernel
theorem instr_166_omitted_sec : internalOmittedSectionFaults instr_166 = [("body:20", "19")] := by decide +kernel
theorem instr_166_missing_sub : internalMissingSubFaults instr_166 = [("body:35", "35", "w")] := by decide +kernel
theorem instr_166_omitted_sub : internalOmittedSubFaults instr_166 = [] := by decide +kernel
theorem instr_166_external : externalFaults statuteIndex statuteIndexTree instr_166 = [("body:10A", "Evidence Act, 1872"), ("body:22A", "Code of Civil Procedure"), ("body:22A", "Code of Civil Procedure"), ("body:24", "Code of Civil Procedure"), ("body:30", "Code of Civil Procedure"), ("body:33", "Code of Civil Procedure"), ("body:36", "Code of Civil Procedure"), ("body:54", "Code of Civil Procedure"), ("body:56", "Registration Act, 1877"), ("body:60", "Registration Act, 1877"), ("body:63A", "Registration Act, 1877"), ("body:63A", "Registration Act, 1877"), ("body:71", "Code of Civil Procedure"), ("body:72", "Indian Limitation Act, 1877"), ("body:74", "Code of Civil Procedure"), ("body:74A", "Co-operative Credit Societies Act, 1904")] := by decide +kernel
theorem instr_166_defrefs : defRefFaults instr_166 = [] := by decide +kernel
theorem instr_166_dup_secs : duplicateSectionKeys instr_166 = [] := by decide +kernel
theorem instr_166_dup_subs : duplicateSubPaths instr_166 = [] := by decide +kernel
theorem instr_166_body_gaps : bodySectionGaps instr_166 = [] := by decide +kernel

-- ACT-XXXIV-1974: Delimitation of Constituencies Act, 1974
def instr_167_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Article", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"def:local government", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:local government law", .inForce⟩, ⟨"bc", .inForce⟩, ⟨"def:council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:population", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, []⟩,
   ⟨"body", "10B", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_167_defs : List String :=
  ["Article", "Commission", "local government", "local government law", "council", "population"]
def instr_167_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 5, 0, "body"⟩, ⟨"body:8", "7", "", 7, 3, "body"⟩, ⟨"body:8", "7", "", 7, 3, "body"⟩, ⟨"body:8", "8", "4", 8, 5, "body"⟩, ⟨"body:10", "10", "1", 10, 0, "body"⟩, ⟨"body:10", "10", "1", 10, 0, "body"⟩, ⟨"body:10A", "10A", "3", 11, 0, "body"⟩]
def instr_167_externalRefs : List (String × String × Nat) :=
  [("body:2", "the constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:3", "the Constitution", 962), ("body:7", "the Constitution", 962)]
def instr_167_defRefs : List (String × String × Nat) :=
  []
def instr_167 : Instr :=
  { code := "ACT-XXXIV-1974",
    title := "Delimitation of Constituencies Act, 1974",
    year := 1974,
    sections := instr_167_sections,
    defs := instr_167_defs,
    internalRefs := instr_167_internalRefs,
    externalRefs := instr_167_externalRefs,
    defRefs := instr_167_defRefs }
theorem instr_167_missing_sec : internalMissingSectionFaults instr_167 = [] := by decide +kernel
theorem instr_167_omitted_sec : internalOmittedSectionFaults instr_167 = [] := by decide +kernel
theorem instr_167_missing_sub : internalMissingSubFaults instr_167 = [("body:10A", "10A", "3")] := by decide +kernel
theorem instr_167_omitted_sub : internalOmittedSubFaults instr_167 = [] := by decide +kernel
theorem instr_167_external : externalFaults statuteIndex statuteIndexTree instr_167 = [("body:2", "the constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:3", "the Constitution"), ("body:7", "the Constitution")] := by decide +kernel
theorem instr_167_defrefs : defRefFaults instr_167 = [] := by decide +kernel
theorem instr_167_dup_secs : duplicateSectionKeys instr_167 = [] := by decide +kernel
theorem instr_167_dup_subs : duplicateSubPaths instr_167 = [] := by decide +kernel
theorem instr_167_body_gaps : bodySectionGaps instr_167 = [] := by decide +kernel

-- ACT-XXXVII-2016: Deposit Protection Corporation Act, 2016
def instr_168_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"def:bridge institution", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"da", .inForce⟩, ⟨"def:eligible depositors", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:failed institution", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Governor", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:member institution", .inForce⟩, ⟨"i/la", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:protected deposit", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:seal", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:State Bank", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .omitted⟩, ⟨"1A", .inForce⟩, ⟨"1A/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/ba", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, []⟩,
   ⟨"body", "22B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25A", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩]
def instr_168_sections_1 : List Section :=
  [⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩]
def instr_168_sections : List Section :=
  instr_168_sections_0 ++ (instr_168_sections_1)
def instr_168_defs : List String :=
  ["Board", "bridge institution", "Chairman", "Director", "eligible depositors", "Corporation", "failed institution", "Governor", "Managing Director", "member institution", "prescribed", "protected deposit", "regulations", "rules", "seal", "State Bank"]
def instr_168_internalRefs : List InternalRef :=
  [⟨"body:2", "8", "1", 8, 0, "body"⟩, ⟨"body:2", "3", "1", 2, 0, "body"⟩, ⟨"body:2", "21", "1", 21, 0, "body"⟩, ⟨"body:2", "12", "", 12, 6, "body"⟩, ⟨"body:2", "7", "", 7, 4, "body"⟩, ⟨"body:7", "21", "1", 21, 0, "body"⟩, ⟨"body:7", "7", "1", 7, 0, "body"⟩, ⟨"body:8", "21", "1", 21, 0, "body"⟩, ⟨"body:8", "8", "1/b", 8, 2, "body"⟩, ⟨"body:8", "8", "1/c", 8, 3, "body"⟩, ⟨"body:8", "8", "1/d", 8, 4, "body"⟩, ⟨"body:9", "19", "", 19, 5, "body"⟩, ⟨"body:9", "9", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "2/b", 10, 3, "body"⟩, ⟨"body:14", "13", "", 13, 7, "body"⟩, ⟨"body:15", "15", "1", 15, 0, "body"⟩, ⟨"body:18", "18", "1/a", 18, 1, "body"⟩, ⟨"body:18", "18", "1/b", 18, 2, "body"⟩, ⟨"body:20", "21", "1", 21, 0, "body"⟩, ⟨"body:20", "20", "2", 20, 1, "body"⟩, ⟨"body:20", "20", "1", 20, 0, "body"⟩, ⟨"body:21", "22A", "", 23, 0, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "2", 21, 4, "body"⟩, ⟨"body:22", "21", "1", 21, 0, "body"⟩, ⟨"body:22B", "21", "", 21, 21, "body"⟩, ⟨"body:22B", "22B", "1", 24, 0, "body"⟩, ⟨"body:22C", "21", "2", 21, 4, "body"⟩, ⟨"body:24", "24", "3", 27, 2, "body"⟩, ⟨"body:24", "24", "4", 27, 3, "body"⟩, ⟨"body:29", "29", "1", 33, 0, "body"⟩, ⟨"body:29", "29", "2", 33, 1, "body"⟩, ⟨"body:33", "33", "3", 37, 2, "body"⟩, ⟨"body:34", "34", "1", 38, 0, "body"⟩, ⟨"body:35", "35", "1", 39, 0, "body"⟩]
def instr_168_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LVII-1962", 726), ("body:2", "ORD-LVII-1962", 726), ("body:2", "ORD-LVII-1962", 726), ("body:2", "ACT-XXXIII-1956", 617), ("body:5A", "ACT-XXXIII-1956", 617), ("body:5A", "ORD-LV-2001", 723), ("body:8", "ACT-XIX-2017", 374), ("body:8", "ACT-VII-2010", 231), ("body:13", "Companies Ordinance, 1984", 962), ("body:13", "ORD-LVII-1962", 726), ("body:21", "ORD-LVII-1962", 726), ("body:21", "ORD-LVII-1962", 726), ("body:22", "ACT-XIX-2017", 374), ("body:22", "ORD-LVII-1962", 726), ("body:22A", "ORD-LVII-1962", 726), ("body:22B", "ORD-LVII-1962", 726), ("body:22C", "ORD-LVII-1962", 726), ("body:22C", "ORD-LVII-1962", 726), ("body:22C", "ORD-LVII-1962", 726), ("body:22C", "ORD-LVII-1962", 726), ("body:22C", "ORD-LVII-1962", 726), ("body:22C", "ORD-LVII-1962", 726), ("body:24", "ORD-X-1961", 775), ("body:27", "ACT-V-1908", 165), ("body:28", "ACT-XLV-1860", 399), ("body:31", "Wealth Tax Act, 1963", 962), ("body:31", "ORD-XLIX-2001", 824), ("body:31", "ACT-II-1899", 26), ("body:39", "ACT-XIX-1974", 369)]
def instr_168_defRefs : List (String × String × Nat) :=
  []
def instr_168 : Instr :=
  { code := "ACT-XXXVII-2016",
    title := "Deposit Protection Corporation Act, 2016",
    year := 2016,
    sections := instr_168_sections,
    defs := instr_168_defs,
    internalRefs := instr_168_internalRefs,
    externalRefs := instr_168_externalRefs,
    defRefs := instr_168_defRefs }
theorem instr_168_missing_sec : internalMissingSectionFaults instr_168 = [] := by decide +kernel
theorem instr_168_omitted_sec : internalOmittedSectionFaults instr_168 = [] := by decide +kernel
theorem instr_168_missing_sub : internalMissingSubFaults instr_168 = [] := by decide +kernel
theorem instr_168_omitted_sub : internalOmittedSubFaults instr_168 = [] := by decide +kernel
theorem instr_168_external : externalFaults statuteIndex statuteIndexTree instr_168 = [("body:13", "Companies Ordinance, 1984"), ("body:31", "Wealth Tax Act, 1963")] := by decide +kernel
theorem instr_168_defrefs : defRefFaults instr_168 = [] := by decide +kernel
theorem instr_168_dup_secs : duplicateSectionKeys instr_168 = [] := by decide +kernel
def instr_168_dup_subs_expected_0 : List (String × String) := []
theorem instr_168_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_168_sections_0, [], [], [], []⟩ = instr_168_dup_subs_expected_0 := by decide +kernel
def instr_168_dup_subs_expected_1 : List (String × String) := []
theorem instr_168_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_168_sections_1, [], [], [], []⟩ = instr_168_dup_subs_expected_1 := by decide +kernel
theorem instr_168_dup_subs : duplicateSubPaths instr_168 = instr_168_dup_subs_expected_0 ++ (instr_168_dup_subs_expected_1) := ((splitDupSub instr_168_sections_0 (instr_168_sections_1)).trans (appEq instr_168_dup_subs_0 instr_168_dup_subs_1))
theorem instr_168_body_gaps : bodySectionGaps instr_168 = [] := by decide +kernel

-- ACT-LXXXIII-1975: Deputy Chairman and Deputy Speaker (Salaries, Allowances and Privileges) Act, 1975
def instr_169_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Assembly", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Deputy Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Deputy Speaker", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:official residence", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17A", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "19A", .inForce, []⟩,
   ⟨"body", "19B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .omitted, []⟩]
def instr_169_defs : List String :=
  ["Assembly", "Deputy Chairman", "Deputy Speaker", "official residence"]
def instr_169_internalRefs : List InternalRef :=
  [⟨"body:9", "10", "", 10, 4, "body"⟩, ⟨"body:9", "10", "", 10, 4, "body"⟩, ⟨"body:9", "9", "4/e", 9, 17, "body"⟩, ⟨"body:9", "9", "4/f", 9, 18, "body"⟩, ⟨"body:10", "10", "1", 10, 0, "body"⟩, ⟨"body:10", "10", "2/a", 10, 2, "body"⟩, ⟨"body:14", "14", "2", 14, 1, "body"⟩, ⟨"body:16", "16", "2", 16, 1, "body"⟩, ⟨"body:16", "16", "2", 16, 1, "body"⟩]
def instr_169_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_169_defRefs : List (String × String × Nat) :=
  []
def instr_169 : Instr :=
  { code := "ACT-LXXXIII-1975",
    title := "Deputy Chairman and Deputy Speaker (Salaries, Allowances and Privileges) Act, 1975",
    year := 1975,
    sections := instr_169_sections,
    defs := instr_169_defs,
    internalRefs := instr_169_internalRefs,
    externalRefs := instr_169_externalRefs,
    defRefs := instr_169_defRefs }
theorem instr_169_missing_sec : internalMissingSectionFaults instr_169 = [] := by decide +kernel
theorem instr_169_omitted_sec : internalOmittedSectionFaults instr_169 = [] := by decide +kernel
theorem instr_169_missing_sub : internalMissingSubFaults instr_169 = [] := by decide +kernel
theorem instr_169_omitted_sub : internalOmittedSubFaults instr_169 = [] := by decide +kernel
theorem instr_169_external : externalFaults statuteIndex statuteIndexTree instr_169 = [("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_169_defrefs : defRefFaults instr_169 = [] := by decide +kernel
theorem instr_169_dup_secs : duplicateSectionKeys instr_169 = [] := by decide +kernel
theorem instr_169_dup_subs : duplicateSubPaths instr_169 = [] := by decide +kernel
theorem instr_169_body_gaps : bodySectionGaps instr_169 = [] := by decide +kernel

-- ACT-V-1917: Destruction of Record Act, 1917
def instr_170_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_170_defs : List String :=
  []
def instr_170_internalRefs : List InternalRef :=
  []
def instr_170_externalRefs : List (String × String × Nat) :=
  [("body:4", "Destruction of Records Act, 1879", 962), ("body:6", "Repealing Act, 1927", 962), ("body:6", "Repealing Act, 1927", 962)]
def instr_170_defRefs : List (String × String × Nat) :=
  []
def instr_170 : Instr :=
  { code := "ACT-V-1917",
    title := "Destruction of Record Act, 1917",
    year := 1917,
    sections := instr_170_sections,
    defs := instr_170_defs,
    internalRefs := instr_170_internalRefs,
    externalRefs := instr_170_externalRefs,
    defRefs := instr_170_defRefs }
theorem instr_170_missing_sec : internalMissingSectionFaults instr_170 = [] := by decide +kernel
theorem instr_170_omitted_sec : internalOmittedSectionFaults instr_170 = [] := by decide +kernel
theorem instr_170_missing_sub : internalMissingSubFaults instr_170 = [] := by decide +kernel
theorem instr_170_omitted_sub : internalOmittedSubFaults instr_170 = [] := by decide +kernel
theorem instr_170_external : externalFaults statuteIndex statuteIndexTree instr_170 = [("body:4", "Destruction of Records Act, 1879"), ("body:6", "Repealing Act, 1927"), ("body:6", "Repealing Act, 1927")] := by decide +kernel
theorem instr_170_defrefs : defRefFaults instr_170 = [] := by decide +kernel
theorem instr_170_dup_secs : duplicateSectionKeys instr_170 = [] := by decide +kernel
theorem instr_170_dup_subs : duplicateSubPaths instr_170 = [] := by decide +kernel
theorem instr_170_body_gaps : bodySectionGaps instr_170 = [] := by decide +kernel

-- ORD-XXVI-1979: Development of Industries (Federal Control) (Repeal) Ordinance, 1979
def instr_171_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:commencing day", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:managed company", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_171_defs : List String :=
  ["Act", "commencing day", "Corporation", "managed company"]
def instr_171_internalRefs : List InternalRef :=
  [⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩]
def instr_171_externalRefs : List (String × String × Nat) :=
  [("body:2", "Development of Industries (Federal Control) Act, 1972", 962), ("body:2", "Companies Act, 1913", 962), ("body:10", "Development of Industries (Federal Control) Act, 1972", 962)]
def instr_171_defRefs : List (String × String × Nat) :=
  []
def instr_171 : Instr :=
  { code := "ORD-XXVI-1979",
    title := "Development of Industries (Federal Control) (Repeal) Ordinance, 1979",
    year := 1979,
    sections := instr_171_sections,
    defs := instr_171_defs,
    internalRefs := instr_171_internalRefs,
    externalRefs := instr_171_externalRefs,
    defRefs := instr_171_defRefs }
theorem instr_171_missing_sec : internalMissingSectionFaults instr_171 = [] := by decide +kernel
theorem instr_171_omitted_sec : internalOmittedSectionFaults instr_171 = [] := by decide +kernel
theorem instr_171_missing_sub : internalMissingSubFaults instr_171 = [] := by decide +kernel
theorem instr_171_omitted_sub : internalOmittedSubFaults instr_171 = [] := by decide +kernel
theorem instr_171_external : externalFaults statuteIndex statuteIndexTree instr_171 = [("body:2", "Development of Industries (Federal Control) Act, 1972"), ("body:2", "Companies Act, 1913"), ("body:10", "Development of Industries (Federal Control) Act, 1972")] := by decide +kernel
theorem instr_171_defrefs : defRefFaults instr_171 = [] := by decide +kernel
theorem instr_171_dup_secs : duplicateSectionKeys instr_171 = [] := by decide +kernel
theorem instr_171_dup_subs : duplicateSubPaths instr_171 = [] := by decide +kernel
theorem instr_171_body_gaps : bodySectionGaps instr_171 = [] := by decide +kernel

-- ACT-XIII-1949: Development of Industries (Government Control) Act, 1949
def instr_172_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:industry", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:specified", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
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
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩]
def instr_172_defs : List String :=
  ["industry", "specified", "appropriate Government"]
def instr_172_internalRefs : List InternalRef :=
  []
def instr_172_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:5", "ACT-X-1897", 260)]
def instr_172_defRefs : List (String × String × Nat) :=
  []
def instr_172 : Instr :=
  { code := "ACT-XIII-1949",
    title := "Development of Industries (Government Control) Act, 1949",
    year := 1949,
    sections := instr_172_sections,
    defs := instr_172_defs,
    internalRefs := instr_172_internalRefs,
    externalRefs := instr_172_externalRefs,
    defRefs := instr_172_defRefs }
theorem instr_172_missing_sec : internalMissingSectionFaults instr_172 = [] := by decide +kernel
theorem instr_172_omitted_sec : internalOmittedSectionFaults instr_172 = [] := by decide +kernel
theorem instr_172_missing_sub : internalMissingSubFaults instr_172 = [] := by decide +kernel
theorem instr_172_omitted_sub : internalOmittedSubFaults instr_172 = [] := by decide +kernel
theorem instr_172_external : externalFaults statuteIndex statuteIndexTree instr_172 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_172_defrefs : defRefFaults instr_172 = [] := by decide +kernel
theorem instr_172_dup_secs : duplicateSectionKeys instr_172 = [] := by decide +kernel
theorem instr_172_dup_subs : duplicateSubPaths instr_172 = [] := by decide +kernel
theorem instr_172_body_gaps : bodySectionGaps instr_172 = [] := by decide +kernel

-- ACT-I-2025: Digital Nation Pakistan Act, 2025
def instr_173_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Data Exchange Layer", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:data governance", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:digital citizen journeys", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:digital economy", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:digital Identity", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:digital governance", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:digital nation", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Digital Nation Fund", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:DPI", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:digital society", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:digitalisation", .inForce⟩, ⟨"pa", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:emerging technologies", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:implementation plan", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:National Data Strategy", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Masterplan", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:sectoral plan", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩]⟩,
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
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/prov", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"15/c", .inForce⟩, ⟨"15/d", .inForce⟩, ⟨"15/e", .inForce⟩, ⟨"15/f", .inForce⟩, ⟨"15/g", .inForce⟩, ⟨"15/h", .inForce⟩, ⟨"15/i", .inForce⟩, ⟨"15/j", .inForce⟩, ⟨"15/k", .inForce⟩, ⟨"15/l", .inForce⟩, ⟨"15/m", .inForce⟩, ⟨"15/n", .inForce⟩, ⟨"15/o", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"10/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩]
def instr_173_defs : List String :=
  ["Authority", "Chairperson", "Commission", "Committee", "Data Exchange Layer", "data governance", "digital citizen journeys", "digital economy", "digital Identity", "digital governance", "digital nation", "Digital Nation Fund", "DPI", "digital society", "digitalisation", "Division concerned", "emerging technologies", "implementation plan", "Member", "National Data Strategy", "Masterplan", "prescribed", "regulations", "rules", "sectoral plan"]
def instr_173_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 0, "body"⟩, ⟨"body:2", "7", "", 6, 0, "body"⟩, ⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:2", "9", "", 8, 0, "body"⟩, ⟨"body:2", "13", "", 12, 0, "body"⟩, ⟨"body:2", "11", "", 10, 0, "body"⟩, ⟨"body:2", "7", "", 6, 0, "body"⟩, ⟨"body:2", "11", "", 10, 0, "body"⟩, ⟨"body:2", "11", "", 10, 0, "body"⟩, ⟨"body:18", "28", "", 27, 3, "body"⟩, ⟨"body:18", "18", "6", 17, 4, "body"⟩, ⟨"body:18", "18", "7", 17, 5, "body"⟩, ⟨"body:18", "18", "2", 17, 0, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:28", "28", "2", 27, 1, "body"⟩, ⟨"body:28", "28", "3", 27, 2, "body"⟩]
def instr_173_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VIII-2000", 771), ("body:18", "ACT-V-2019-2", 186), ("body:18", "ACT-V-2019-2", 186), ("body:18", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:18", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:18", "ACT-V-2019-2", 186), ("body:21", "ACT-XLV-1860", 399), ("body:21", "ACT-LXXI-1973", 151), ("body:21", "ACT-LXXI-1973", 151)]
def instr_173_defRefs : List (String × String × Nat) :=
  []
def instr_173 : Instr :=
  { code := "ACT-I-2025",
    title := "Digital Nation Pakistan Act, 2025",
    year := 2025,
    sections := instr_173_sections,
    defs := instr_173_defs,
    internalRefs := instr_173_internalRefs,
    externalRefs := instr_173_externalRefs,
    defRefs := instr_173_defRefs }
theorem instr_173_missing_sec : internalMissingSectionFaults instr_173 = [] := by decide +kernel
theorem instr_173_omitted_sec : internalOmittedSectionFaults instr_173 = [] := by decide +kernel
theorem instr_173_missing_sub : internalMissingSubFaults instr_173 = [] := by decide +kernel
theorem instr_173_omitted_sub : internalOmittedSubFaults instr_173 = [] := by decide +kernel
theorem instr_173_external : externalFaults statuteIndex statuteIndexTree instr_173 = [("body:18", "the Constitution of the Islamic Republic of Pakistan"), ("body:18", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_173_defrefs : defRefFaults instr_173 = [] := by decide +kernel
theorem instr_173_dup_secs : duplicateSectionKeys instr_173 = [] := by decide +kernel
theorem instr_173_dup_subs : duplicateSubPaths instr_173 = [("body:4", "1"), ("body:18", "2"), ("body:18", "3"), ("body:18", "4"), ("body:18", "1"), ("body:18", "2"), ("body:18", "3"), ("body:18", "4"), ("body:18", "5"), ("body:18", "6"), ("body:18", "7"), ("body:18", "8"), ("body:18", "1"), ("body:18", "2"), ("body:18", "1"), ("body:18", "3"), ("body:18", "4"), ("body:18", "5"), ("body:18", "5/a"), ("body:18", "5/b"), ("body:18", "5/c"), ("body:18", "5/d"), ("body:18", "6"), ("body:18", "7"), ("body:18", "8"), ("body:18", "9"), ("body:18", "10"), ("body:18", "1"), ("body:18", "2"), ("body:18", "3"), ("body:18", "4"), ("body:18", "5"), ("body:18", "1"), ("body:18", "2"), ("body:18", "3"), ("body:18", "4"), ("body:18", "1"), ("body:18", "2"), ("body:18", "3"), ("body:18", "4"), ("body:18", "1"), ("body:18", "2"), ("body:18", "3"), ("body:18", "4"), ("body:18", "5"), ("body:18", "6"), ("body:18", "1"), ("body:18", "2")] := by decide +kernel
theorem instr_173_body_gaps : bodySectionGaps instr_173 = [] := by decide +kernel

-- ACT-XIX-2025: Digital Presence Proceeds Tax Act, 2025
def instr_174_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:digitally delivered services", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:e-commerce", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:e-store", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:online marketplace", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:payment Intermediary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩]⟩]
def instr_174_defs : List String :=
  ["Authority", "Board", "digitally delivered services", "e-commerce", "e-store", "online marketplace", "payment Intermediary"]
def instr_174_internalRefs : List InternalRef :=
  [⟨"body:3", "4", "", 3, 5, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "3", "", 2, 13, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "3", "", 2, 13, "body"⟩, ⟨"body:7", "5", "", 4, 5, "body"⟩, ⟨"body:7", "5", "", 4, 5, "body"⟩, ⟨"body:7", "6", "", 5, 2, "body"⟩, ⟨"body:7", "5", "3", 4, 3, "body"⟩, ⟨"body:7", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "5", "", 4, 5, "body"⟩, ⟨"body:8", "5", "", 4, 5, "body"⟩, ⟨"body:8", "6", "", 5, 2, "body"⟩, ⟨"body:8", "5", "", 4, 5, "body"⟩, ⟨"body:8", "6", "", 5, 2, "body"⟩, ⟨"body:8", "5", "", 4, 5, "body"⟩, ⟨"body:8", "6", "", 5, 2, "body"⟩, ⟨"body:10", "8", "", 7, 6, "body"⟩, ⟨"body:10", "9", "", 8, 0, "body"⟩, ⟨"body:11", "7", "", 6, 7, "body"⟩, ⟨"body:11", "6", "", 5, 2, "body"⟩, ⟨"body:15", "3", "2", 2, 1, "body"⟩]
def instr_174_externalRefs : List (String × String × Nat) :=
  [("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-2007", 90), ("body:2", "ACT-IV-2007", 90), ("body:7", "ORD-XLIX-2001", 824)]
def instr_174_defRefs : List (String × String × Nat) :=
  []
def instr_174 : Instr :=
  { code := "ACT-XIX-2025",
    title := "Digital Presence Proceeds Tax Act, 2025",
    year := 2025,
    sections := instr_174_sections,
    defs := instr_174_defs,
    internalRefs := instr_174_internalRefs,
    externalRefs := instr_174_externalRefs,
    defRefs := instr_174_defRefs }
theorem instr_174_missing_sec : internalMissingSectionFaults instr_174 = [] := by decide +kernel
theorem instr_174_omitted_sec : internalOmittedSectionFaults instr_174 = [] := by decide +kernel
theorem instr_174_missing_sub : internalMissingSubFaults instr_174 = [] := by decide +kernel
theorem instr_174_omitted_sub : internalOmittedSubFaults instr_174 = [] := by decide +kernel
theorem instr_174_external : externalFaults statuteIndex statuteIndexTree instr_174 = [("body:2", "Central Board of Revenue Act, 1924")] := by decide +kernel
theorem instr_174_defrefs : defRefFaults instr_174 = [] := by decide +kernel
theorem instr_174_dup_secs : duplicateSectionKeys instr_174 = [] := by decide +kernel
theorem instr_174_dup_subs : duplicateSubPaths instr_174 = [] := by decide +kernel
theorem instr_174_body_gaps : bodySectionGaps instr_174 = [] := by decide +kernel

-- ACT-XXI-1948: Diplomatic and Consular Officers (Oaths and Fees) Act, 1948
def instr_175_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:consular officer", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:diplomatic officer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_175_defs : List String :=
  ["consular officer", "diplomatic officer"]
def instr_175_internalRefs : List InternalRef :=
  []
def instr_175_externalRefs : List (String × String × Nat) :=
  []
def instr_175_defRefs : List (String × String × Nat) :=
  []
def instr_175 : Instr :=
  { code := "ACT-XXI-1948",
    title := "Diplomatic and Consular Officers (Oaths and Fees) Act, 1948",
    year := 1948,
    sections := instr_175_sections,
    defs := instr_175_defs,
    internalRefs := instr_175_internalRefs,
    externalRefs := instr_175_externalRefs,
    defRefs := instr_175_defRefs }
theorem instr_175_missing_sec : internalMissingSectionFaults instr_175 = [] := by decide +kernel
theorem instr_175_omitted_sec : internalOmittedSectionFaults instr_175 = [] := by decide +kernel
theorem instr_175_missing_sub : internalMissingSubFaults instr_175 = [] := by decide +kernel
theorem instr_175_omitted_sub : internalOmittedSubFaults instr_175 = [] := by decide +kernel
theorem instr_175_external : externalFaults statuteIndex statuteIndexTree instr_175 = [] := by decide +kernel
theorem instr_175_defrefs : defRefFaults instr_175 = [] := by decide +kernel
theorem instr_175_dup_secs : duplicateSectionKeys instr_175 = [] := by decide +kernel
theorem instr_175_dup_subs : duplicateSubPaths instr_175 = [] := by decide +kernel
theorem instr_175_body_gaps : bodySectionGaps instr_175 = [] := by decide +kernel

-- ACT-IX-1972: Diplomatic and Consular Privileges Act, 1972
def instr_176_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "36", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, []⟩,
   ⟨"sch1", "31", .inForce, []⟩,
   ⟨"sch1", "32", .inForce, []⟩,
   ⟨"sch1", "33", .inForce, []⟩,
   ⟨"sch1", "34", .inForce, []⟩,
   ⟨"sch1", "35", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "sectionI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch2", "sectionI/1", .inForce, []⟩,
   ⟨"sch2", "sectionI/2", .inForce, []⟩,
   ⟨"sch2", "sectionI/3", .inForce, []⟩,
   ⟨"sch2", "sectionI/1", .inForce, []⟩,
   ⟨"sch2", "sectionI/2", .inForce, []⟩,
   ⟨"sch2", "sectionI/1", .inForce, []⟩,
   ⟨"sch2", "sectionI/2", .inForce, []⟩,
   ⟨"sch2", "sectionI/3", .inForce, []⟩,
   ⟨"sch2", "sectionI/4", .inForce, []⟩,
   ⟨"sch2", "sectionI/5", .inForce, []⟩,
   ⟨"sch2", "sectionI/6", .inForce, []⟩,
   ⟨"sch2", "sectionI/7", .inForce, []⟩,
   ⟨"sch2", "sectionI/1", .inForce, []⟩,
   ⟨"sch2", "sectionI/2", .inForce, []⟩,
   ⟨"sch2", "sectionII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/3", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/3", .inForce, []⟩,
   ⟨"sch2", "sectionII/4", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "sectionII/3", .inForce, []⟩,
   ⟨"sch2", "sectionII/4", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/3", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/3", .inForce, []⟩,
   ⟨"sch2", "sectionII/4", .inForce, []⟩,
   ⟨"sch2", "sectionII/5", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/3", .inForce, []⟩,
   ⟨"sch2", "sectionII/4", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/3", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/4", .inForce, []⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩]
def instr_176_defs : List String :=
  []
def instr_176_internalRefs : List InternalRef :=
  []
def instr_176_externalRefs : List (String × String × Nat) :=
  [("body:6", "Diplomatic and Consular Privileges Ordinance, 1972", 962)]
def instr_176_defRefs : List (String × String × Nat) :=
  []
def instr_176 : Instr :=
  { code := "ACT-IX-1972",
    title := "Diplomatic and Consular Privileges Act, 1972",
    year := 1972,
    sections := instr_176_sections,
    defs := instr_176_defs,
    internalRefs := instr_176_internalRefs,
    externalRefs := instr_176_externalRefs,
    defRefs := instr_176_defRefs }
theorem instr_176_missing_sec : internalMissingSectionFaults instr_176 = [] := by decide +kernel
theorem instr_176_omitted_sec : internalOmittedSectionFaults instr_176 = [] := by decide +kernel
theorem instr_176_missing_sub : internalMissingSubFaults instr_176 = [] := by decide +kernel
theorem instr_176_omitted_sub : internalOmittedSubFaults instr_176 = [] := by decide +kernel
theorem instr_176_external : externalFaults statuteIndex statuteIndexTree instr_176 = [("body:6", "Diplomatic and Consular Privileges Ordinance, 1972")] := by decide +kernel
theorem instr_176_defrefs : defRefFaults instr_176 = [] := by decide +kernel
theorem instr_176_dup_secs : duplicateSectionKeys instr_176 = ["sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch2:1", "sch2:2", "sch2:3", "sch2:1", "sch2:2", "sch2:sectionI/1", "sch2:sectionI/2", "sch2:sectionI/1", "sch2:sectionI/2", "sch2:sectionI/3", "sch2:sectionI/1", "sch2:sectionI/2", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/3", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/3", "sch2:sectionII/4", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/3", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/3", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/3", "sch2:sectionII/4", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/3", "sch2:sectionII/4", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/1", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/3", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/1", "sch2:sectionII/2", "sch2:sectionII/4", "sch2:sectionII/1", "sch2:sectionII/2"] := by decide +kernel
theorem instr_176_dup_subs : duplicateSubPaths instr_176 = [] := by decide +kernel
theorem instr_176_body_gaps : bodySectionGaps instr_176 = [] := by decide +kernel

-- ACT-XXIX-1957: Diplomatic Immunities (Common wealth Countries Representatives), Act, 1957
def instr_177_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:chief representative", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:envoy", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_177_defs : List String :=
  ["chief representative", "envoy", "prescribed"]
def instr_177_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "2", 3, 4, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_177_externalRefs : List (String × String × Nat) :=
  []
def instr_177_defRefs : List (String × String × Nat) :=
  []
def instr_177 : Instr :=
  { code := "ACT-XXIX-1957",
    title := "Diplomatic Immunities (Common wealth Countries Representatives), Act, 1957",
    year := 1957,
    sections := instr_177_sections,
    defs := instr_177_defs,
    internalRefs := instr_177_internalRefs,
    externalRefs := instr_177_externalRefs,
    defRefs := instr_177_defRefs }
theorem instr_177_missing_sec : internalMissingSectionFaults instr_177 = [] := by decide +kernel
theorem instr_177_omitted_sec : internalOmittedSectionFaults instr_177 = [] := by decide +kernel
theorem instr_177_missing_sub : internalMissingSubFaults instr_177 = [] := by decide +kernel
theorem instr_177_omitted_sub : internalOmittedSubFaults instr_177 = [] := by decide +kernel
theorem instr_177_external : externalFaults statuteIndex statuteIndexTree instr_177 = [] := by decide +kernel
theorem instr_177_defrefs : defRefFaults instr_177 = [] := by decide +kernel
theorem instr_177_dup_secs : duplicateSectionKeys instr_177 = [] := by decide +kernel
theorem instr_177_dup_subs : duplicateSubPaths instr_177 = [] := by decide +kernel
theorem instr_177_body_gaps : bodySectionGaps instr_177 = [] := by decide +kernel

-- ACT-II-1963: Diplomatic Immunities (Conferences with Common wealth Countries) Act, 1963
def instr_178_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:envoy", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:list", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:official staff", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Secretary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_178_defs : List String :=
  ["envoy", "list", "official staff", "Secretary"]
def instr_178_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 7, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩]
def instr_178_externalRefs : List (String × String × Nat) :=
  []
def instr_178_defRefs : List (String × String × Nat) :=
  []
def instr_178 : Instr :=
  { code := "ACT-II-1963",
    title := "Diplomatic Immunities (Conferences with Common wealth Countries) Act, 1963",
    year := 1963,
    sections := instr_178_sections,
    defs := instr_178_defs,
    internalRefs := instr_178_internalRefs,
    externalRefs := instr_178_externalRefs,
    defRefs := instr_178_defRefs }
theorem instr_178_missing_sec : internalMissingSectionFaults instr_178 = [] := by decide +kernel
theorem instr_178_omitted_sec : internalOmittedSectionFaults instr_178 = [] := by decide +kernel
theorem instr_178_missing_sub : internalMissingSubFaults instr_178 = [] := by decide +kernel
theorem instr_178_omitted_sub : internalOmittedSubFaults instr_178 = [] := by decide +kernel
theorem instr_178_external : externalFaults statuteIndex statuteIndexTree instr_178 = [] := by decide +kernel
theorem instr_178_defrefs : defRefFaults instr_178 = [] := by decide +kernel
theorem instr_178_dup_secs : duplicateSectionKeys instr_178 = [] := by decide +kernel
theorem instr_178_dup_subs : duplicateSubPaths instr_178 = [] := by decide +kernel
theorem instr_178_body_gaps : bodySectionGaps instr_178 = [] := by decide +kernel

-- ORD-XL-1981: Disabled Persons (Employment and Rehabilitation) Ordinance, 1981
def instr_179_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:disabled person", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:disease", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Government establishment", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:National Council", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Provincial Council", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Secretary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_179_defs : List String :=
  ["Chairman", "disabled person", "disease", "employee", "establishment", "Fund", "Government establishment", "National Council", "prescribed", "Provincial Council", "Secretary"]
def instr_179_internalRefs : List InternalRef :=
  [⟨"body:2", "17", "", 16, 11, "body"⟩, ⟨"body:2", "3", "", 2, 16, "body"⟩, ⟨"body:2", "5", "", 4, 15, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:10", "12", "", 11, 5, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "10", "", 9, 3, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "15", "", 14, 2, "body"⟩, ⟨"body:17", "11", "", 10, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "11", "", 10, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩]
def instr_179_externalRefs : List (String × String × Nat) :=
  []
def instr_179_defRefs : List (String × String × Nat) :=
  []
def instr_179 : Instr :=
  { code := "ORD-XL-1981",
    title := "Disabled Persons (Employment and Rehabilitation) Ordinance, 1981",
    year := 1981,
    sections := instr_179_sections,
    defs := instr_179_defs,
    internalRefs := instr_179_internalRefs,
    externalRefs := instr_179_externalRefs,
    defRefs := instr_179_defRefs }
theorem instr_179_missing_sec : internalMissingSectionFaults instr_179 = [] := by decide +kernel
theorem instr_179_omitted_sec : internalOmittedSectionFaults instr_179 = [] := by decide +kernel
theorem instr_179_missing_sub : internalMissingSubFaults instr_179 = [] := by decide +kernel
theorem instr_179_omitted_sub : internalOmittedSubFaults instr_179 = [] := by decide +kernel
theorem instr_179_external : externalFaults statuteIndex statuteIndexTree instr_179 = [] := by decide +kernel
theorem instr_179_defrefs : defRefFaults instr_179 = [] := by decide +kernel
theorem instr_179_dup_secs : duplicateSectionKeys instr_179 = [] := by decide +kernel
theorem instr_179_dup_subs : duplicateSubPaths instr_179 = [] := by decide +kernel
theorem instr_179_body_gaps : bodySectionGaps instr_179 = [] := by decide +kernel

-- ACT-XXV-1972: Discontinuance of Medical Reimbursement Act, 1972
def instr_180_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_180_defs : List String :=
  []
def instr_180_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩]
def instr_180_externalRefs : List (String × String × Nat) :=
  []
def instr_180_defRefs : List (String × String × Nat) :=
  []
def instr_180 : Instr :=
  { code := "ACT-XXV-1972",
    title := "Discontinuance of Medical Reimbursement Act, 1972",
    year := 1972,
    sections := instr_180_sections,
    defs := instr_180_defs,
    internalRefs := instr_180_internalRefs,
    externalRefs := instr_180_externalRefs,
    defRefs := instr_180_defRefs }
theorem instr_180_missing_sec : internalMissingSectionFaults instr_180 = [] := by decide +kernel
theorem instr_180_omitted_sec : internalOmittedSectionFaults instr_180 = [] := by decide +kernel
theorem instr_180_missing_sub : internalMissingSubFaults instr_180 = [] := by decide +kernel
theorem instr_180_omitted_sub : internalOmittedSubFaults instr_180 = [] := by decide +kernel
theorem instr_180_external : externalFaults statuteIndex statuteIndexTree instr_180 = [] := by decide +kernel
theorem instr_180_defrefs : defRefFaults instr_180 = [] := by decide +kernel
theorem instr_180_dup_secs : duplicateSectionKeys instr_180 = [] := by decide +kernel
theorem instr_180_dup_subs : duplicateSubPaths instr_180 = [] := by decide +kernel
theorem instr_180_body_gaps : bodySectionGaps instr_180 = [] := by decide +kernel

-- ACT-VIII-1939: Dissolution of Muslim Marriages Act, 1939
def instr_181_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iia", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"viia", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"viii/a", .inForce⟩, ⟨"viii/b", .inForce⟩, ⟨"viii/c", .inForce⟩, ⟨"viii/d", .inForce⟩, ⟨"viii/e", .inForce⟩, ⟨"viii/f", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"ix/a", .inForce⟩, ⟨"ix/b", .inForce⟩, ⟨"ix/c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .repealed, []⟩]
def instr_181_defs : List String :=
  []
def instr_181_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "i", 1, 0, "body"⟩, ⟨"body:4", "2", "", 1, 22, "body"⟩]
def instr_181_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VIII-1961", 768)]
def instr_181_defRefs : List (String × String × Nat) :=
  []
def instr_181 : Instr :=
  { code := "ACT-VIII-1939",
    title := "Dissolution of Muslim Marriages Act, 1939",
    year := 1939,
    sections := instr_181_sections,
    defs := instr_181_defs,
    internalRefs := instr_181_internalRefs,
    externalRefs := instr_181_externalRefs,
    defRefs := instr_181_defRefs }
theorem instr_181_missing_sec : internalMissingSectionFaults instr_181 = [] := by decide +kernel
theorem instr_181_omitted_sec : internalOmittedSectionFaults instr_181 = [] := by decide +kernel
theorem instr_181_missing_sub : internalMissingSubFaults instr_181 = [] := by decide +kernel
theorem instr_181_omitted_sub : internalOmittedSubFaults instr_181 = [] := by decide +kernel
theorem instr_181_external : externalFaults statuteIndex statuteIndexTree instr_181 = [] := by decide +kernel
theorem instr_181_defrefs : defRefFaults instr_181 = [] := by decide +kernel
theorem instr_181_dup_secs : duplicateSectionKeys instr_181 = [] := by decide +kernel
theorem instr_181_dup_subs : duplicateSubPaths instr_181 = [] := by decide +kernel
theorem instr_181_body_gaps : bodySectionGaps instr_181 = [] := by decide +kernel

-- ORD-LIV-1962: Disturbed Areas (Special Powers) Ordinance, 1962
def instr_182_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:disturbed area", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:officer of the Armed Forces", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:officer of the Civil Armed Forces", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_182_defs : List String :=
  ["disturbed area", "officer of the Armed Forces", "officer of the Civil Armed Forces"]
def instr_182_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:4", "4", "b", 3, 1, "body"⟩, ⟨"body:5", "3", "", 2, 2, "body"⟩, ⟨"body:5", "4", "", 3, 3, "body"⟩]
def instr_182_externalRefs : List (String × String × Nat) :=
  []
def instr_182_defRefs : List (String × String × Nat) :=
  []
def instr_182 : Instr :=
  { code := "ORD-LIV-1962",
    title := "Disturbed Areas (Special Powers) Ordinance, 1962",
    year := 1962,
    sections := instr_182_sections,
    defs := instr_182_defs,
    internalRefs := instr_182_internalRefs,
    externalRefs := instr_182_externalRefs,
    defRefs := instr_182_defRefs }
theorem instr_182_missing_sec : internalMissingSectionFaults instr_182 = [] := by decide +kernel
theorem instr_182_omitted_sec : internalOmittedSectionFaults instr_182 = [] := by decide +kernel
theorem instr_182_missing_sub : internalMissingSubFaults instr_182 = [] := by decide +kernel
theorem instr_182_omitted_sub : internalOmittedSubFaults instr_182 = [] := by decide +kernel
theorem instr_182_external : externalFaults statuteIndex statuteIndexTree instr_182 = [] := by decide +kernel
theorem instr_182_defrefs : defRefFaults instr_182 = [] := by decide +kernel
theorem instr_182_dup_secs : duplicateSectionKeys instr_182 = [] := by decide +kernel
theorem instr_182_dup_subs : duplicateSubPaths instr_182 = [] := by decide +kernel
theorem instr_182_body_gaps : bodySectionGaps instr_182 = [] := by decide +kernel

-- ACT-IV-1869: Divorce Act,1869
def instr_183_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"2", .inForce⟩, ⟨"def:Court of Civil Judge", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:minor children", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:incestuous adultery", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:bigamy with adultery", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:marriage with another woman'", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:property", .inForce⟩]⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "17A", .omitted, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .omitted, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_183_defs : List String :=
  ["Court of Civil Judge", "Court", "minor children", "incestuous adultery", "bigamy with adultery", "marriage with another woman'", "property"]
def instr_183_internalRefs : List InternalRef :=
  [⟨"body:39", "34", "", 34, 0, "body"⟩, ⟨"body:61", "2", "", 1, 0, "body"⟩, ⟨"body:61", "10", "", 9, 0, "body"⟩, ⟨"body:62", "10", "", 9, 0, "body"⟩, ⟨"body:62", "34", "", 34, 0, "body"⟩, ⟨"body:62", "18", "", 18, 0, "body"⟩, ⟨"body:62", "22", "", 22, 0, "body"⟩, ⟨"body:62", "22", "", 22, 0, "body"⟩, ⟨"body:62", "24", "", 24, 1, "body"⟩, ⟨"body:62", "27", "", 27, 0, "body"⟩, ⟨"body:62", "36", "", 36, 1, "body"⟩, ⟨"body:62", "49", "", 49, 0, "body"⟩]
def instr_183_externalRefs : List (String × String × Nat) :=
  [("body:27", "Indian Succession Act, 1865", 962), ("body:45", "ACT-V-1908", 165), ("body:62", "ACT-V-1908", 165)]
def instr_183_defRefs : List (String × String × Nat) :=
  []
def instr_183 : Instr :=
  { code := "ACT-IV-1869",
    title := "Divorce Act,1869",
    year := 1869,
    sections := instr_183_sections,
    defs := instr_183_defs,
    internalRefs := instr_183_internalRefs,
    externalRefs := instr_183_externalRefs,
    defRefs := instr_183_defRefs }
theorem instr_183_missing_sec : internalMissingSectionFaults instr_183 = [] := by decide +kernel
theorem instr_183_omitted_sec : internalOmittedSectionFaults instr_183 = [] := by decide +kernel
theorem instr_183_missing_sub : internalMissingSubFaults instr_183 = [] := by decide +kernel
theorem instr_183_omitted_sub : internalOmittedSubFaults instr_183 = [] := by decide +kernel
theorem instr_183_external : externalFaults statuteIndex statuteIndexTree instr_183 = [("body:27", "Indian Succession Act, 1865")] := by decide +kernel
theorem instr_183_defrefs : defRefFaults instr_183 = [] := by decide +kernel
theorem instr_183_dup_secs : duplicateSectionKeys instr_183 = [] := by decide +kernel
theorem instr_183_dup_subs : duplicateSubPaths instr_183 = [] := by decide +kernel
theorem instr_183_body_gaps : bodySectionGaps instr_183 = [] := by decide +kernel

-- ACT-XIX-1934: Dock Labourers Act, 1934
def instr_184_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:the processes", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:worker", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_184_defs : List String :=
  ["the processes", "worker"]
def instr_184_internalRefs : List InternalRef :=
  [⟨"body:4", "6", "", 5, 2, "body"⟩, ⟨"body:4", "5", "", 4, 27, "body"⟩, ⟨"body:5", "8", "", 7, 0, "body"⟩, ⟨"body:5", "4", "c", 3, 2, "body"⟩, ⟨"body:7", "5", "", 4, 27, "body"⟩, ⟨"body:7", "6", "", 5, 2, "body"⟩, ⟨"body:9", "4", "", 3, 3, "body"⟩]
def instr_184_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 399)]
def instr_184_defRefs : List (String × String × Nat) :=
  []
def instr_184 : Instr :=
  { code := "ACT-XIX-1934",
    title := "Dock Labourers Act, 1934",
    year := 1934,
    sections := instr_184_sections,
    defs := instr_184_defs,
    internalRefs := instr_184_internalRefs,
    externalRefs := instr_184_externalRefs,
    defRefs := instr_184_defRefs }
theorem instr_184_missing_sec : internalMissingSectionFaults instr_184 = [] := by decide +kernel
theorem instr_184_omitted_sec : internalOmittedSectionFaults instr_184 = [] := by decide +kernel
theorem instr_184_missing_sub : internalMissingSubFaults instr_184 = [] := by decide +kernel
theorem instr_184_omitted_sub : internalOmittedSubFaults instr_184 = [] := by decide +kernel
theorem instr_184_external : externalFaults statuteIndex statuteIndexTree instr_184 = [] := by decide +kernel
theorem instr_184_defrefs : defRefFaults instr_184 = [] := by decide +kernel
theorem instr_184_dup_secs : duplicateSectionKeys instr_184 = [] := by decide +kernel
theorem instr_184_dup_subs : duplicateSubPaths instr_184 = [] := by decide +kernel
theorem instr_184_body_gaps : bodySectionGaps instr_184 = [] := by decide +kernel

-- ACT-IX-1974: Dock Workers (Regulation of Employment) Act, 1974
def instr_185_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:cargo", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:dock worker", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:scheme", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_185_defs : List String :=
  ["cargo", "dock worker", "scheme"]
def instr_185_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:6", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "2", 4, 1, "body"⟩]
def instr_185_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1898", 164), ("body:9", "Dock Workers (Regulation of Employment) Ordinance, 1973", 962)]
def instr_185_defRefs : List (String × String × Nat) :=
  []
def instr_185 : Instr :=
  { code := "ACT-IX-1974",
    title := "Dock Workers (Regulation of Employment) Act, 1974",
    year := 1974,
    sections := instr_185_sections,
    defs := instr_185_defs,
    internalRefs := instr_185_internalRefs,
    externalRefs := instr_185_externalRefs,
    defRefs := instr_185_defRefs }
theorem instr_185_missing_sec : internalMissingSectionFaults instr_185 = [] := by decide +kernel
theorem instr_185_omitted_sec : internalOmittedSectionFaults instr_185 = [] := by decide +kernel
theorem instr_185_missing_sub : internalMissingSubFaults instr_185 = [] := by decide +kernel
theorem instr_185_omitted_sub : internalOmittedSubFaults instr_185 = [] := by decide +kernel
theorem instr_185_external : externalFaults statuteIndex statuteIndexTree instr_185 = [("body:9", "Dock Workers (Regulation of Employment) Ordinance, 1973")] := by decide +kernel
theorem instr_185_defrefs : defRefFaults instr_185 = [] := by decide +kernel
theorem instr_185_dup_secs : duplicateSectionKeys instr_185 = [] := by decide +kernel
theorem instr_185_dup_subs : duplicateSubPaths instr_185 = [] := by decide +kernel
theorem instr_185_body_gaps : bodySectionGaps instr_185 = [] := by decide +kernel

-- ACT-X-2026: Domestic Violence (Prevention and Protection) Act, 2026
def instr_186_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:aggrieved person", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"def:domestic relationship", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:household", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:informer", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"def:monetary relief", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"def:Penal code", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:Protection Committee", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"def:Protection Officer", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"def:Protection Order", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"def:respondent", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:residence order", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"def:service provider", .inForce⟩, ⟨"1/xxii", .inForce⟩, ⟨"def:vulnerable person", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"c/vi", .inForce⟩, ⟨"c/vii", .inForce⟩, ⟨"c/viii", .inForce⟩, ⟨"c/ix", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_186_defs : List String :=
  ["aggrieved person", "child", "Code", "Court", "Division concerned", "domestic relationship", "household", "Government", "informer", "monetary relief", "notification", "Penal code", "prescribed", "Protection Committee", "Protection Officer", "Protection Order", "respondent", "residence order", "Rules", "service provider", "vulnerable person"]
def instr_186_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 14, "body"⟩, ⟨"body:2", "9", "", 8, 8, "body"⟩, ⟨"body:2", "15", "", 14, 3, "body"⟩, ⟨"body:2", "19", "", 18, 3, "body"⟩, ⟨"body:2", "8", "", 7, 16, "body"⟩, ⟨"body:2", "9", "", 8, 8, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "8", "", 7, 16, "body"⟩, ⟨"body:7", "9", "", 8, 8, "body"⟩, ⟨"body:7", "10", "", 9, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 6, "body"⟩, ⟨"body:8", "8", "3", 7, 9, "body"⟩, ⟨"body:8", "8", "2", 7, 6, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 6, "body"⟩, ⟨"body:11", "7", "", 6, 2, "body"⟩, ⟨"body:11", "8", "", 7, 16, "body"⟩, ⟨"body:11", "10", "", 9, 1, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:13", "12", "", 11, 2, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:19", "24", "", 23, 0, "body"⟩, ⟨"body:20", "9", "", 8, 8, "body"⟩, ⟨"body:20", "10", "", 9, 1, "body"⟩]
def instr_186_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "Courts Act, 1964", 962), ("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:4", "ACT-XLV-1860", 399), ("body:10", "ACT-VIII-1890", 240)]
def instr_186_defRefs : List (String × String × Nat) :=
  []
def instr_186 : Instr :=
  { code := "ACT-X-2026",
    title := "Domestic Violence (Prevention and Protection) Act, 2026",
    year := 2026,
    sections := instr_186_sections,
    defs := instr_186_defs,
    internalRefs := instr_186_internalRefs,
    externalRefs := instr_186_externalRefs,
    defRefs := instr_186_defRefs }
theorem instr_186_missing_sec : internalMissingSectionFaults instr_186 = [] := by decide +kernel
theorem instr_186_omitted_sec : internalOmittedSectionFaults instr_186 = [] := by decide +kernel
theorem instr_186_missing_sub : internalMissingSubFaults instr_186 = [] := by decide +kernel
theorem instr_186_omitted_sub : internalOmittedSubFaults instr_186 = [] := by decide +kernel
theorem instr_186_external : externalFaults statuteIndex statuteIndexTree instr_186 = [("body:2", "Courts Act, 1964")] := by decide +kernel
theorem instr_186_defrefs : defRefFaults instr_186 = [] := by decide +kernel
theorem instr_186_dup_secs : duplicateSectionKeys instr_186 = [] := by decide +kernel
theorem instr_186_dup_subs : duplicateSubPaths instr_186 = [] := by decide +kernel
theorem instr_186_body_gaps : bodySectionGaps instr_186 = [] := by decide +kernel

-- ACT-XX-1966: Dormant Funds (Administration) Act, 1966
def instr_187_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_187_defs : List String :=
  []
def instr_187_internalRefs : List InternalRef :=
  []
def instr_187_externalRefs : List (String × String × Nat) :=
  []
def instr_187_defRefs : List (String × String × Nat) :=
  []
def instr_187 : Instr :=
  { code := "ACT-XX-1966",
    title := "Dormant Funds (Administration) Act, 1966",
    year := 1966,
    sections := instr_187_sections,
    defs := instr_187_defs,
    internalRefs := instr_187_internalRefs,
    externalRefs := instr_187_externalRefs,
    defRefs := instr_187_defRefs }
theorem instr_187_missing_sec : internalMissingSectionFaults instr_187 = [] := by decide +kernel
theorem instr_187_omitted_sec : internalOmittedSectionFaults instr_187 = [] := by decide +kernel
theorem instr_187_missing_sub : internalMissingSubFaults instr_187 = [] := by decide +kernel
theorem instr_187_omitted_sub : internalOmittedSubFaults instr_187 = [] := by decide +kernel
theorem instr_187_external : externalFaults statuteIndex statuteIndexTree instr_187 = [] := by decide +kernel
theorem instr_187_defrefs : defRefFaults instr_187 = [] := by decide +kernel
theorem instr_187_dup_secs : duplicateSectionKeys instr_187 = [] := by decide +kernel
theorem instr_187_dup_subs : duplicateSubPaths instr_187 = [] := by decide +kernel
theorem instr_187_body_gaps : bodySectionGaps instr_187 = [] := by decide +kernel

-- ACT-V-1910: Dourine Act, 1910
def instr_188_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:veterinary practitioner", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_188_defs : List String :=
  ["veterinary practitioner"]
def instr_188_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "", 4, 3, "body"⟩, ⟨"body:7", "6", "", 5, 0, "body"⟩, ⟨"body:8", "5", "", 4, 3, "body"⟩, ⟨"body:9", "8", "", 7, 4, "body"⟩, ⟨"body:10", "9", "", 8, 2, "body"⟩, ⟨"body:10", "8", "", 7, 4, "body"⟩, ⟨"body:11", "10", "", 9, 2, "body"⟩, ⟨"body:12", "10", "", 9, 2, "body"⟩, ⟨"body:12", "11", "", 10, 2, "body"⟩, ⟨"body:14", "5", "", 4, 3, "body"⟩, ⟨"body:14", "8", "", 7, 4, "body"⟩, ⟨"body:15", "3", "", 2, 0, "body"⟩, ⟨"body:15", "5", "b", 4, 1, "body"⟩, ⟨"body:15", "5", "c", 4, 2, "body"⟩]
def instr_188_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 399)]
def instr_188_defRefs : List (String × String × Nat) :=
  []
def instr_188 : Instr :=
  { code := "ACT-V-1910",
    title := "Dourine Act, 1910",
    year := 1910,
    sections := instr_188_sections,
    defs := instr_188_defs,
    internalRefs := instr_188_internalRefs,
    externalRefs := instr_188_externalRefs,
    defRefs := instr_188_defRefs }
theorem instr_188_missing_sec : internalMissingSectionFaults instr_188 = [] := by decide +kernel
theorem instr_188_omitted_sec : internalOmittedSectionFaults instr_188 = [] := by decide +kernel
theorem instr_188_missing_sub : internalMissingSubFaults instr_188 = [] := by decide +kernel
theorem instr_188_omitted_sub : internalOmittedSubFaults instr_188 = [] := by decide +kernel
theorem instr_188_external : externalFaults statuteIndex statuteIndexTree instr_188 = [] := by decide +kernel
theorem instr_188_defrefs : defRefFaults instr_188 = [] := by decide +kernel
theorem instr_188_dup_secs : duplicateSectionKeys instr_188 = [] := by decide +kernel
theorem instr_188_dup_subs : duplicateSubPaths instr_188 = [] := by decide +kernel
theorem instr_188_body_gaps : bodySectionGaps instr_188 = [] := by decide +kernel

-- ACT-XLIII-1976: Dowry and Bridal Gifts (Restriction) Act, 1976
def instr_189_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:bridal gift", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:dowry", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:marriage", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:parents", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:present", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Registrar", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩, ⟨"khandan", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .omitted, []⟩]
def instr_189_defs : List String :=
  ["bridal gift", "dowry", "marriage", "parents", "present", "property", "Registrar"]
def instr_189_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:8", "3", "2", 2, 2, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩]
def instr_189_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:2", "ORD-VIII-1961", 768), ("body:9", "ACT-XXXV-1964", 637), ("body:9", "ACT-V-1898", 164)]
def instr_189_defRefs : List (String × String × Nat) :=
  []
def instr_189 : Instr :=
  { code := "ACT-XLIII-1976",
    title := "Dowry and Bridal Gifts (Restriction) Act, 1976",
    year := 1976,
    sections := instr_189_sections,
    defs := instr_189_defs,
    internalRefs := instr_189_internalRefs,
    externalRefs := instr_189_externalRefs,
    defRefs := instr_189_defRefs }
theorem instr_189_missing_sec : internalMissingSectionFaults instr_189 = [] := by decide +kernel
theorem instr_189_omitted_sec : internalOmittedSectionFaults instr_189 = [] := by decide +kernel
theorem instr_189_missing_sub : internalMissingSubFaults instr_189 = [] := by decide +kernel
theorem instr_189_omitted_sub : internalOmittedSubFaults instr_189 = [] := by decide +kernel
theorem instr_189_external : externalFaults statuteIndex statuteIndexTree instr_189 = [] := by decide +kernel
theorem instr_189_defrefs : defRefFaults instr_189 = [] := by decide +kernel
theorem instr_189_dup_secs : duplicateSectionKeys instr_189 = [] := by decide +kernel
theorem instr_189_dup_subs : duplicateSubPaths instr_189 = [] := by decide +kernel
theorem instr_189_body_gaps : bodySectionGaps instr_189 = [] := by decide +kernel

-- ACT-XIX-1876: Dramatic Performances Act, 1876
def instr_190_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .repealed, []⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_190_defs : List String :=
  []
def instr_190_internalRefs : List InternalRef :=
  []
def instr_190_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-XLV-1860", 399), ("body:9", "ACT-XLV-1860", 399), ("body:9", "ACT-XLV-1860", 399)]
def instr_190_defRefs : List (String × String × Nat) :=
  []
def instr_190 : Instr :=
  { code := "ACT-XIX-1876",
    title := "Dramatic Performances Act, 1876",
    year := 1876,
    sections := instr_190_sections,
    defs := instr_190_defs,
    internalRefs := instr_190_internalRefs,
    externalRefs := instr_190_externalRefs,
    defRefs := instr_190_defRefs }
theorem instr_190_missing_sec : internalMissingSectionFaults instr_190 = [] := by decide +kernel
theorem instr_190_omitted_sec : internalOmittedSectionFaults instr_190 = [] := by decide +kernel
theorem instr_190_missing_sub : internalMissingSubFaults instr_190 = [] := by decide +kernel
theorem instr_190_omitted_sub : internalOmittedSubFaults instr_190 = [] := by decide +kernel
theorem instr_190_external : externalFaults statuteIndex statuteIndexTree instr_190 = [] := by decide +kernel
theorem instr_190_defrefs : defRefFaults instr_190 = [] := by decide +kernel
theorem instr_190_dup_secs : duplicateSectionKeys instr_190 = [] := by decide +kernel
theorem instr_190_dup_subs : duplicateSubPaths instr_190 = [] := by decide +kernel
theorem instr_190_body_gaps : bodySectionGaps instr_190 = [] := by decide +kernel

-- ACT-XXI-2012: Drug Regulatory Authority Act, 2012
def instr_191_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Alternative Medicine", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Appellate Board", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Biologicals", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:CEO", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:civil servant", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:decision", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:drug", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:fee", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Licensing Board", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Medical Device", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Medicated Cosmetics", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:OTC", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:penalty", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Pension Endowment Fund", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:pharmaceutical field", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:pharmacy services", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:pharmaceutical evaluation", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:pharmaceutical dossier", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:Prohibitions", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:regulation", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:Registration Board", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:Therapeutic goods", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"c/vi", .inForce⟩, ⟨"c/vii", .inForce⟩, ⟨"c/viii", .inForce⟩, ⟨"c/ix", .inForce⟩, ⟨"c/x", .inForce⟩, ⟨"c/xi", .inForce⟩, ⟨"c/xii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩]
def instr_191_sections_1 : List Section :=
  [⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/f", .inForce⟩, ⟨"8/g", .inForce⟩, ⟨"8/h", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, []⟩]
def instr_191_sections : List Section :=
  instr_191_sections_0 ++ (instr_191_sections_1)
def instr_191_defs : List String :=
  ["Act", "Alternative Medicine", "Appellate Board", "Authority", "Biologicals", "Board", "CEO", "Chairperson", "civil servant", "decision", "Director", "drug", "fee", "Fund", "Inspector", "Licensing Board", "Medical Device", "Medicated Cosmetics", "Member", "OTC", "penalty", "person", "Pension Endowment Fund", "pharmaceutical field", "pharmacy services", "pharmaceutical evaluation", "pharmaceutical dossier", "prescribed", "Prohibitions", "regulation", "Registration Board", "rules", "Secretary", "Schedule", "Therapeutic goods"]
def instr_191_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 2, "body"⟩, ⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:2", "9", "", 8, 16, "body"⟩, ⟨"body:2", "5", "", 4, 19, "body"⟩, ⟨"body:2", "19", "", 18, 12, "body"⟩, ⟨"body:2", "7", "", 6, 37, "body"⟩, ⟨"body:2", "7", "", 6, 37, "body"⟩, ⟨"body:9", "9", "3", 8, 12, "body"⟩, ⟨"body:9", "9", "1/j", 8, 10, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "12", "", 11, 2, "body"⟩, ⟨"body:15", "3", "4", 2, 3, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:40", "40", "2", 39, 1, "body"⟩, ⟨"body:41", "41", "1", 40, 0, "body"⟩]
def instr_191_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXI-1976", 603), ("body:2", "ACT-LXXI-1973", 151), ("body:7", "ACT-XXXI-1976", 603), ("body:16", "ACT-LXXI-1973", 151), ("body:17", "ACT-XLV-1860", 399), ("body:22", "Chartered Accountants Act, 1961", 962), ("body:28", "ACT-XXXI-1976", 603), ("body:32", "ACT-XXXI-1976", 603), ("body:37", "ACT-LIII-1952", 129), ("body:40", "Drug Regulatory Agency of Pakistan Ordinance, 2012", 962), ("body:40", "Drug Regulatory Agency of Pakistan Ordinance, 2012", 962)]
def instr_191_defRefs : List (String × String × Nat) :=
  []
def instr_191 : Instr :=
  { code := "ACT-XXI-2012",
    title := "Drug Regulatory Authority Act, 2012",
    year := 2012,
    sections := instr_191_sections,
    defs := instr_191_defs,
    internalRefs := instr_191_internalRefs,
    externalRefs := instr_191_externalRefs,
    defRefs := instr_191_defRefs }
theorem instr_191_missing_sec : internalMissingSectionFaults instr_191 = [] := by decide +kernel
theorem instr_191_omitted_sec : internalOmittedSectionFaults instr_191 = [] := by decide +kernel
theorem instr_191_missing_sub : internalMissingSubFaults instr_191 = [] := by decide +kernel
theorem instr_191_omitted_sub : internalOmittedSubFaults instr_191 = [] := by decide +kernel
theorem instr_191_external : externalFaults statuteIndex statuteIndexTree instr_191 = [("body:22", "Chartered Accountants Act, 1961"), ("body:40", "Drug Regulatory Agency of Pakistan Ordinance, 2012"), ("body:40", "Drug Regulatory Agency of Pakistan Ordinance, 2012")] := by decide +kernel
theorem instr_191_defrefs : defRefFaults instr_191 = [] := by decide +kernel
theorem instr_191_dup_secs : duplicateSectionKeys instr_191 = [] := by decide +kernel
def instr_191_dup_subs_expected_0 : List (String × String) := []
theorem instr_191_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_191_sections_0, [], [], [], []⟩ = instr_191_dup_subs_expected_0 := by decide +kernel
def instr_191_dup_subs_expected_1 : List (String × String) := []
theorem instr_191_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_191_sections_1, [], [], [], []⟩ = instr_191_dup_subs_expected_1 := by decide +kernel
theorem instr_191_dup_subs : duplicateSubPaths instr_191 = instr_191_dup_subs_expected_0 ++ (instr_191_dup_subs_expected_1) := ((splitDupSub instr_191_sections_0 (instr_191_sections_1)).trans (appEq instr_191_dup_subs_0 instr_191_dup_subs_1))
theorem instr_191_body_gaps : bodySectionGaps instr_191 = [] := by decide +kernel

-- ACT-XXXI-1976: Drugs Act, 1976
def instr_192_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:adulterated drug", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Appellate Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:batch", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:batch number", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Central Licensing Board", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:counterfeit drug", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:drug", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩, ⟨"g/v", .inForce⟩, ⟨"g/vi", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:expiry date", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:expert", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:generic name", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Government Analyst", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:label", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:labelling", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:licensing authority", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:misbranded drug", .inForce⟩, ⟨"s/i", .inForce⟩, ⟨"s/ii", .inForce⟩, ⟨"s/iii", .inForce⟩, ⟨"s/iv", .inForce⟩, ⟨"s/v", .inForce⟩, ⟨"s/vi", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Provincial Quality Control Board", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Registration Board", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:registered drug", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Drug Court", .inForce⟩, ⟨"z", .inForce⟩, ⟨"z/i", .inForce⟩, ⟨"z/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"8/iii", .inForce⟩, ⟨"8/iii/za", .inForce⟩, ⟨"def:sell", .inForce⟩, ⟨"8/iii/zb", .inForce⟩, ⟨"def:spurious drug", .inForce⟩, ⟨"8/iii/zb/i", .inForce⟩, ⟨"8/ii", .inForce⟩, ⟨"8/iii", .inForce⟩, ⟨"8/iv", .inForce⟩, ⟨"8/iv/zc", .inForce⟩, ⟨"def:storage", .inForce⟩, ⟨"8/iv/zz", .inForce⟩, ⟨"def:sub-standard drug", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/expl", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/c", .inForce⟩, ⟨"11/d", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/h", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/a/vii", .inForce⟩, ⟨"1/a/viii", .inForce⟩, ⟨"1/a/ix", .inForce⟩, ⟨"1/a/x", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/i", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_192_sections_1 : List Section :=
  [⟨"body", "24", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def instr_192_sections : List Section :=
  instr_192_sections_0 ++ (instr_192_sections_1)
def instr_192_defs : List String :=
  ["adulterated drug", "Appellate Board", "batch", "batch number", "Central Licensing Board", "counterfeit drug", "drug", "expiry date", "expert", "generic name", "Government Analyst", "Inspector", "label", "labelling", "licensing authority", "misbranded drug", "prescribed", "Provincial Quality Control Board", "Registration Board", "registered drug", "rules", "Drug Court", "sell", "spurious drug", "storage", "sub-standard drug"]
def instr_192_internalRefs : List InternalRef :=
  [⟨"body:3", "9", "", 8, 8, "body"⟩, ⟨"body:3", "5", "", 4, 5, "body"⟩, ⟨"body:3", "16", "", 17, 1, "body"⟩, ⟨"body:3", "17", "", 18, 1, "body"⟩, ⟨"body:3", "11", "", 11, 16, "body"⟩, ⟨"body:3", "7", "", 6, 22, "body"⟩, ⟨"body:3", "7", "", 6, 22, "body"⟩, ⟨"body:3", "31", "", 32, 9, "body"⟩, ⟨"body:3", "3", "g/i", 2, 19, "body"⟩, ⟨"body:3", "3", "g/ii", 2, 20, "body"⟩, ⟨"body:3", "3", "g/iii", 2, 21, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:5", "5", "4", 4, 3, "body"⟩, ⟨"body:7", "7", "4", 6, 4, "body"⟩, ⟨"body:9", "12", "", 13, 5, "body"⟩, ⟨"body:9", "9", "4", 8, 3, "body"⟩, ⟨"body:9A", "9A", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "5", 11, 4, "body"⟩, ⟨"body:12", "12", "1", 13, 0, "body"⟩, ⟨"body:18", "19", "", 20, 15, "body"⟩, ⟨"body:18", "18", "1/f", 19, 6, "body"⟩, ⟨"body:18", "18", "1/g", 19, 8, "body"⟩, ⟨"body:18", "18", "1/h", 19, 9, "body"⟩, ⟨"body:18", "18", "1/i", 19, 10, "body"⟩, ⟨"body:18", "18", "1/j", 19, 11, "body"⟩, ⟨"body:19", "32", "3", 33, 3, "body"⟩, ⟨"body:19", "18", "", 19, 13, "body"⟩, ⟨"body:19", "30", "", 31, 8, "body"⟩, ⟨"body:22", "32", "3", 33, 3, "body"⟩, ⟨"body:22", "19", "3", 20, 3, "body"⟩, ⟨"body:22", "22", "1", 23, 0, "body"⟩, ⟨"body:22", "22", "4", 23, 7, "body"⟩, ⟨"body:22", "22", "5", 23, 8, "body"⟩, ⟨"body:23", "23", "1", 24, 0, "body"⟩, ⟨"body:26", "7", "6", 6, 6, "body"⟩, ⟨"body:27", "23", "", 24, 24, "body"⟩, ⟨"body:27", "27", "1", 28, 0, "body"⟩, ⟨"body:27", "27", "2", 28, 5, "body"⟩, ⟨"body:27", "27", "3", 28, 11, "body"⟩, ⟨"body:28", "27", "1", 28, 0, "body"⟩, ⟨"body:28", "27", "2", 28, 5, "body"⟩, ⟨"body:28", "27", "4", 28, 12, "body"⟩, ⟨"body:29", "27", "1", 28, 0, "body"⟩, ⟨"body:29", "29", "1", 30, 0, "body"⟩, ⟨"body:30", "19", "", 20, 15, "body"⟩, ⟨"body:30", "23", "1/h", 24, 18, "body"⟩, ⟨"body:30", "24", "", 25, 4, "body"⟩, ⟨"body:32", "23", "", 24, 24, "body"⟩, ⟨"body:32", "23", "", 24, 24, "body"⟩, ⟨"body:32", "32", "3/b", 33, 5, "body"⟩, ⟨"body:33", "27", "", 28, 13, "body"⟩, ⟨"body:43", "44", "", 45, 10, "body"⟩, ⟨"body:43", "14", "", 15, 0, "body"⟩, ⟨"body:43", "22", "", 23, 10, "body"⟩, ⟨"body:43", "33", "", 34, 2, "body"⟩]
def instr_192_externalRefs : List (String × String × Nat) :=
  [("body:2", "Dangerous Drugs Act, 1930", 962), ("body:18", "ACT-V-1908", 165), ("body:18", "ACT-V-1908", 165), ("body:18", "ACT-V-1898", 164), ("body:30", "ACT-V-1898", 164), ("body:31", "ACT-V-1898", 164), ("body:31", "ACT-V-1898", 164), ("body:31", "ACT-IX-1908", 106), ("body:31", "ACT-IX-1908", 106), ("body:33", "ACT-IV-1969", 87), ("body:37", "ACT-XLV-1860", 399), ("body:45", "Drugs Act, 1940", 962), ("body:45", "Drugs (Generic Names) Act, 1972", 962), ("body:45", "Drugs Ordinance, 1976", 962), ("body:45", "Drugs Act, 1940", 962), ("body:45", "Drugs Act, 1940", 962)]
def instr_192_defRefs : List (String × String × Nat) :=
  []
def instr_192 : Instr :=
  { code := "ACT-XXXI-1976",
    title := "Drugs Act, 1976",
    year := 1976,
    sections := instr_192_sections,
    defs := instr_192_defs,
    internalRefs := instr_192_internalRefs,
    externalRefs := instr_192_externalRefs,
    defRefs := instr_192_defRefs }
theorem instr_192_missing_sec : internalMissingSectionFaults instr_192 = [] := by decide +kernel
theorem instr_192_omitted_sec : internalOmittedSectionFaults instr_192 = [] := by decide +kernel
theorem instr_192_missing_sub : internalMissingSubFaults instr_192 = [] := by decide +kernel
theorem instr_192_omitted_sub : internalOmittedSubFaults instr_192 = [] := by decide +kernel
theorem instr_192_external : externalFaults statuteIndex statuteIndexTree instr_192 = [("body:2", "Dangerous Drugs Act, 1930"), ("body:45", "Drugs Act, 1940"), ("body:45", "Drugs (Generic Names) Act, 1972"), ("body:45", "Drugs Ordinance, 1976"), ("body:45", "Drugs Act, 1940"), ("body:45", "Drugs Act, 1940")] := by decide +kernel
theorem instr_192_defrefs : defRefFaults instr_192 = [] := by decide +kernel
theorem instr_192_dup_secs : duplicateSectionKeys instr_192 = [] := by decide +kernel
def instr_192_dup_subs_expected_0 : List (String × String) := [("body:3", "8/iii")]
theorem instr_192_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_192_sections_0, [], [], [], []⟩ = instr_192_dup_subs_expected_0 := by decide +kernel
def instr_192_dup_subs_expected_1 : List (String × String) := []
theorem instr_192_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_192_sections_1, [], [], [], []⟩ = instr_192_dup_subs_expected_1 := by decide +kernel
theorem instr_192_dup_subs : duplicateSubPaths instr_192 = instr_192_dup_subs_expected_0 ++ (instr_192_dup_subs_expected_1) := ((splitDupSub instr_192_sections_0 (instr_192_sections_1)).trans (appEq instr_192_dup_subs_0 instr_192_dup_subs_1))
theorem instr_192_body_gaps : bodySectionGaps instr_192 = [] := by decide +kernel

-- ACT-XVII-1957: Drugs and Medicines (lndemnity) Act, 1957
def instr_193_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_193_defs : List String :=
  []
def instr_193_internalRefs : List InternalRef :=
  []
def instr_193_externalRefs : List (String × String × Nat) :=
  []
def instr_193_defRefs : List (String × String × Nat) :=
  []
def instr_193 : Instr :=
  { code := "ACT-XVII-1957",
    title := "Drugs and Medicines (lndemnity) Act, 1957",
    year := 1957,
    sections := instr_193_sections,
    defs := instr_193_defs,
    internalRefs := instr_193_internalRefs,
    externalRefs := instr_193_externalRefs,
    defRefs := instr_193_defRefs }
theorem instr_193_missing_sec : internalMissingSectionFaults instr_193 = [] := by decide +kernel
theorem instr_193_omitted_sec : internalOmittedSectionFaults instr_193 = [] := by decide +kernel
theorem instr_193_missing_sub : internalMissingSubFaults instr_193 = [] := by decide +kernel
theorem instr_193_omitted_sub : internalOmittedSubFaults instr_193 = [] := by decide +kernel
theorem instr_193_external : externalFaults statuteIndex statuteIndexTree instr_193 = [] := by decide +kernel
theorem instr_193_defrefs : defRefFaults instr_193 = [] := by decide +kernel
theorem instr_193_dup_secs : duplicateSectionKeys instr_193 = [] := by decide +kernel
theorem instr_193_dup_subs : duplicateSubPaths instr_193 = [] := by decide +kernel
theorem instr_193_body_gaps : bodySectionGaps instr_193 = [] := by decide +kernel

-- ACT-XXIV-2022: Dyslexia Special Measures Act, 2022
def instr_194_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:associated disorders", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:dyslexia", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:special educator", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_194_defs : List String :=
  ["associated disorders", "child", "dyslexia", "Government", "rules", "special educator"]
def instr_194_internalRefs : List InternalRef :=
  []
def instr_194_externalRefs : List (String × String × Nat) :=
  []
def instr_194_defRefs : List (String × String × Nat) :=
  []
def instr_194 : Instr :=
  { code := "ACT-XXIV-2022",
    title := "Dyslexia Special Measures Act, 2022",
    year := 2022,
    sections := instr_194_sections,
    defs := instr_194_defs,
    internalRefs := instr_194_internalRefs,
    externalRefs := instr_194_externalRefs,
    defRefs := instr_194_defRefs }
theorem instr_194_missing_sec : internalMissingSectionFaults instr_194 = [] := by decide +kernel
theorem instr_194_omitted_sec : internalOmittedSectionFaults instr_194 = [] := by decide +kernel
theorem instr_194_missing_sub : internalMissingSubFaults instr_194 = [] := by decide +kernel
theorem instr_194_omitted_sub : internalOmittedSubFaults instr_194 = [] := by decide +kernel
theorem instr_194_external : externalFaults statuteIndex statuteIndexTree instr_194 = [] := by decide +kernel
theorem instr_194_defrefs : defRefFaults instr_194 = [] := by decide +kernel
theorem instr_194_dup_secs : duplicateSectionKeys instr_194 = [] := by decide +kernel
theorem instr_194_dup_subs : duplicateSubPaths instr_194 = [] := by decide +kernel
theorem instr_194_body_gaps : bodySectionGaps instr_194 = [] := by decide +kernel

-- ACT-V-2011: Earthquake Reconstruction and Rehabilitation Authority Act, 2011
def instr_195_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:affected areas", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Deputy Chairman", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:ECNEC", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:fund", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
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
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_195_defs : List String :=
  ["affected areas", "Authority", "Board", "Chairman", "Council", "Deputy Chairman", "ECNEC", "fund", "regulations", "rules"]
def instr_195_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 17, "body"⟩, ⟨"body:2", "8", "", 7, 12, "body"⟩, ⟨"body:2", "15", "", 14, 5, "body"⟩, ⟨"body:12", "12", "2", 11, 2, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩]
def instr_195_externalRefs : List (String × String × Nat) :=
  [("body:19", "ORD-XLIX-2001", 824), ("body:24", "ACT-XLV-1860", 399), ("body:25", "Industrial Relations Ordinance, 2002", 962)]
def instr_195_defRefs : List (String × String × Nat) :=
  []
def instr_195 : Instr :=
  { code := "ACT-V-2011",
    title := "Earthquake Reconstruction and Rehabilitation Authority Act, 2011",
    year := 2011,
    sections := instr_195_sections,
    defs := instr_195_defs,
    internalRefs := instr_195_internalRefs,
    externalRefs := instr_195_externalRefs,
    defRefs := instr_195_defRefs }
theorem instr_195_missing_sec : internalMissingSectionFaults instr_195 = [] := by decide +kernel
theorem instr_195_omitted_sec : internalOmittedSectionFaults instr_195 = [] := by decide +kernel
theorem instr_195_missing_sub : internalMissingSubFaults instr_195 = [] := by decide +kernel
theorem instr_195_omitted_sub : internalOmittedSubFaults instr_195 = [] := by decide +kernel
theorem instr_195_external : externalFaults statuteIndex statuteIndexTree instr_195 = [("body:25", "Industrial Relations Ordinance, 2002")] := by decide +kernel
theorem instr_195_defrefs : defRefFaults instr_195 = [] := by decide +kernel
theorem instr_195_dup_secs : duplicateSectionKeys instr_195 = [] := by decide +kernel
theorem instr_195_dup_subs : duplicateSubPaths instr_195 = [] := by decide +kernel
theorem instr_195_body_gaps : bodySectionGaps instr_195 = [] := by decide +kernel

-- ACT-V-1882: Easements Act, 1882
def instr_196_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩,
   ⟨"body", "4", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩]
def instr_196_defs : List String :=
  []
def instr_196_internalRefs : List InternalRef :=
  [⟨"body:9", "8", "", 7, 4, "body"⟩, ⟨"body:10", "8", "", 7, 4, "body"⟩, ⟨"body:13", "13", "a", 12, 0, "body"⟩, ⟨"body:13", "13", "c", 12, 2, "body"⟩, ⟨"body:13", "13", "e", 12, 4, "body"⟩, ⟨"body:14", "13", "", 12, 20, "body"⟩, ⟨"body:17", "15", "", 14, 4, "body"⟩, ⟨"body:23", "22", "", 21, 2, "body"⟩, ⟨"body:33", "34", "", 33, 0, "body"⟩, ⟨"body:36", "24", "", 23, 6, "body"⟩, ⟨"body:37", "10", "", 9, 1, "body"⟩, ⟨"body:37", "10", "", 9, 1, "body"⟩, ⟨"body:44", "14", "", 13, 0, "body"⟩, ⟨"body:48", "47", "", 46, 4, "body"⟩, ⟨"body:50", "26", "", 25, 0, "body"⟩, ⟨"body:51", "45", "", 44, 0, "body"⟩, ⟨"body:51", "46", "", 45, 7, "body"⟩, ⟨"body:51", "47", "", 46, 4, "body"⟩]
def instr_196_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-I-1894", 5), ("body:35", "ACT-I-1877", 1), ("body:35", "ACT-I-1877", 1), ("body:47", "ACT-XVI-1908", 433)]
def instr_196_defRefs : List (String × String × Nat) :=
  []
def instr_196 : Instr :=
  { code := "ACT-V-1882",
    title := "Easements Act, 1882",
    year := 1882,
    sections := instr_196_sections,
    defs := instr_196_defs,
    internalRefs := instr_196_internalRefs,
    externalRefs := instr_196_externalRefs,
    defRefs := instr_196_defRefs }
theorem instr_196_missing_sec : internalMissingSectionFaults instr_196 = [] := by decide +kernel
theorem instr_196_omitted_sec : internalOmittedSectionFaults instr_196 = [] := by decide +kernel
theorem instr_196_missing_sub : internalMissingSubFaults instr_196 = [] := by decide +kernel
theorem instr_196_omitted_sub : internalOmittedSubFaults instr_196 = [] := by decide +kernel
theorem instr_196_external : externalFaults statuteIndex statuteIndexTree instr_196 = [] := by decide +kernel
theorem instr_196_defrefs : defRefFaults instr_196 = [] := by decide +kernel
theorem instr_196_dup_secs : duplicateSectionKeys instr_196 = [] := by decide +kernel
theorem instr_196_dup_subs : duplicateSubPaths instr_196 = [("body:7", "a"), ("body:7", "b"), ("body:13", "a"), ("body:13", "b"), ("body:13", "c"), ("body:13", "d"), ("body:13", "e"), ("body:13", "f"), ("body:38", "a"), ("body:38", "b")] := by decide +kernel
theorem instr_196_body_gaps : bodySectionGaps instr_196 = [] := by decide +kernel

-- ORD-XXIII-1981: Ehtram-e-Ramazan Ordinance, 1981
def instr_197_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:public place", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_197_defs : List String :=
  ["public place"]
def instr_197_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "7", "2", 6, 1, "body"⟩, ⟨"body:9", "5", "a", 4, 0, "body"⟩, ⟨"body:9", "5", "b", 4, 1, "body"⟩, ⟨"body:9", "5", "c", 4, 2, "body"⟩, ⟨"body:9", "5", "d", 4, 3, "body"⟩, ⟨"body:9", "4", "", 3, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩]
def instr_197_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1898", 164), ("body:8", "ACT-V-1898", 164)]
def instr_197_defRefs : List (String × String × Nat) :=
  []
def instr_197 : Instr :=
  { code := "ORD-XXIII-1981",
    title := "Ehtram-e-Ramazan Ordinance, 1981",
    year := 1981,
    sections := instr_197_sections,
    defs := instr_197_defs,
    internalRefs := instr_197_internalRefs,
    externalRefs := instr_197_externalRefs,
    defRefs := instr_197_defRefs }
theorem instr_197_missing_sec : internalMissingSectionFaults instr_197 = [] := by decide +kernel
theorem instr_197_omitted_sec : internalOmittedSectionFaults instr_197 = [] := by decide +kernel
theorem instr_197_missing_sub : internalMissingSubFaults instr_197 = [] := by decide +kernel
theorem instr_197_omitted_sub : internalOmittedSubFaults instr_197 = [] := by decide +kernel
theorem instr_197_external : externalFaults statuteIndex statuteIndexTree instr_197 = [] := by decide +kernel
theorem instr_197_defrefs : defRefFaults instr_197 = [] := by decide +kernel
theorem instr_197_dup_secs : duplicateSectionKeys instr_197 = [] := by decide +kernel
theorem instr_197_dup_subs : duplicateSubPaths instr_197 = [] := by decide +kernel
theorem instr_197_body_gaps : bodySectionGaps instr_197 = [] := by decide +kernel

end PkLaw.Gen
