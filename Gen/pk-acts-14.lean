-- shard-weight: 73365 heavy=true
-- Generated shard pk-acts-14 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ORD-XLIX-2001
import PkLaw.Basic
import PkLaw.Index

set_option maxRecDepth 8192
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

-- ORD-XLIX-2001: Income Tax Ordinance, 2001 (Same as on the official website of FBR dated 31-06-2026)
def instr_334_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_334_sections_1 : List Section :=
  [⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"def:active taxpayer' list", .inForce⟩, ⟨"1AA", .inForce⟩, ⟨"def:algorithmic settlement mechanism", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"def:amalgamation", .inForce⟩, ⟨"1B/a", .inForce⟩, ⟨"1B/b", .inForce⟩, ⟨"1B/c", .omitted⟩, ⟨"2", .inForce⟩, ⟨"def:Appellate Tribunal", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:approved gratuity fund", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"def:Approved Annuity Plan", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"def:Approved Income Payment Plan", .inForce⟩, ⟨"3C", .inForce⟩, ⟨"def:Approved Pension Fund", .inForce⟩, ⟨"3D", .inForce⟩, ⟨"def:Approved Employment Pension or Annuity Scheme", .inForce⟩, ⟨"3E", .inForce⟩, ⟨"def:Approved Occupational Savings Scheme", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:approved superannuation fund", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:assessment", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"def:assessment year", .inForce⟩, ⟨"5B", .inForce⟩, ⟨"def:asset management company", .inForce⟩, ⟨"5C", .inForce⟩, ⟨"def:assets move", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:association of persons", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"6A/a", .inForce⟩, ⟨"6A/b", .inForce⟩, ⟨"6A/b/i", .inForce⟩, ⟨"6A/b/ii", .inForce⟩, ⟨"6A/b/iii", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:banking company", .inForce⟩, ⟨"7A", .inForce⟩, ⟨"def:beneficial owner", .inForce⟩, ⟨"7A/a", .inForce⟩, ⟨"7A/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:bonus shares", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:business", .inForce⟩, ⟨"10A", .inForce⟩, ⟨"def:business bank account", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:capital asset", .inForce⟩, ⟨"11A", .inForce⟩, ⟨"def:charitable purpose", .inForce⟩, ⟨"11B", .inForce⟩, ⟨"def:Chief Commissioner", .inForce⟩, ⟨"11C", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"13A", .inForce⟩, ⟨"13AA", .inForce⟩, ⟨"13AA/a", .inForce⟩, ⟨"13AA/b", .inForce⟩, ⟨"13AA/c", .inForce⟩, ⟨"13AA/d", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"13AB", .inForce⟩, ⟨"def:consumer goods", .inForce⟩, ⟨"13B", .inForce⟩, ⟨"def:Contribution to an Approved Pension Fund", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:co-operative society", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:debt", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:deductible allowance", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:depreciable asset", .inForce⟩, ⟨"def:Developmental REIT Scheme", .inForce⟩, ⟨"17B", .inForce⟩, ⟨"def:digital means", .inForce⟩, ⟨"17C", .inForce⟩, ⟨"def:digitally delivered services", .inForce⟩, ⟨"18", .inForce⟩, ⟨"18A", .inForce⟩, ⟨"def:distributor", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:dividend", .inForce⟩, ⟨"19/a", .inForce⟩, ⟨"19/b", .inForce⟩, ⟨"19/c", .inForce⟩, ⟨"19/d", .inForce⟩, ⟨"19/e", .inForce⟩, ⟨"19/f", .inForce⟩, ⟨"19/f/i", .inForce⟩, ⟨"19/f/ii", .inForce⟩, ⟨"19/f/iii", .inForce⟩, ⟨"19/f/iv", .inForce⟩, ⟨"19A", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"19AA", .inForce⟩, ⟨"def:e-commerce", .inForce⟩, ⟨"19B", .inForce⟩, ⟨"19C", .inForce⟩, ⟨"def:electronic record", .inForce⟩, ⟨"19D", .inForce⟩, ⟨"def:electronic resource", .inForce⟩, ⟨"19DA", .inForce⟩, ⟨"def:electronically readable format", .inForce⟩, ⟨"19E", .inForce⟩, ⟨"def:telecommunication system", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:employment", .inForce⟩, ⟨"22/a", .inForce⟩, ⟨"22/b", .inForce⟩, ⟨"22/c", .inForce⟩, ⟨"22A", .omitted⟩, ⟨"22AA", .inForce⟩, ⟨"def:fair market value", .inForce⟩, ⟨"22B", .inForce⟩, ⟨"def:fee for offshore digital services", .inForce⟩, ⟨"22C", .inForce⟩, ⟨"def:FBR Refund Settlement Company Limited", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:fee for technical services", .inForce⟩, ⟨"23/a", .inForce⟩, ⟨"23/b", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:finance society", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:firm", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:foreign-source income", .inForce⟩, ⟨"27A", .inForce⟩, ⟨"def:greenfield industrial undertaking", .inForce⟩, ⟨"27A/a", .inForce⟩, ⟨"27A/a/i", .inForce⟩, ⟨"27A/a/ii", .inForce⟩, ⟨"27A/a/iii", .inForce⟩, ⟨"27A/a/iv", .inForce⟩, ⟨"27A/b", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:House Building Finance Corporation", .inForce⟩, ⟨"28A", .inForce⟩, ⟨"29", .inForce⟩, ⟨"def:income", .inForce⟩, ⟨"29A", .inForce⟩, ⟨"def:income year", .inForce⟩, ⟨"29B", .inForce⟩, ⟨"def:Individual Pension Account", .inForce⟩, ⟨"29C", .inForce⟩, ⟨"def:Industrial undertaking", .inForce⟩, ⟨"29C/a", .inForce⟩, ⟨"29C/a/i", .inForce⟩, ⟨"29C/a/ii", .inForce⟩, ⟨"29C/a/iii", .inForce⟩, ⟨"29C/a/iv", .inForce⟩, ⟨"29C/aa", .inForce⟩, ⟨"29C/ab", .inForce⟩, ⟨"29C/b", .omitted⟩, ⟨"29C/c", .inForce⟩, ⟨"30", .inForce⟩, ⟨"def:intangible", .inForce⟩, ⟨"30A", .inForce⟩, ⟨"def:integrated enterprise", .inForce⟩, ⟨"30AA", .inForce⟩, ⟨"def:investment company", .inForce⟩, ⟨"30AB", .inForce⟩, ⟨"30AC", .inForce⟩, ⟨"def:Iris", .inForce⟩, ⟨"30AD", .inForce⟩, ⟨"30AE", .inForce⟩, ⟨"30B", .inForce⟩, ⟨"def:leasing company", .inForce⟩, ⟨"30C", .inForce⟩, ⟨"def:liaison office", .inForce⟩, ⟨"30C/a", .inForce⟩, ⟨"30C/b", .inForce⟩, ⟨"30C/b/i", .inForce⟩, ⟨"30C/c", .inForce⟩, ⟨"30C/c/ii", .inForce⟩, ⟨"30C/b/iii", .inForce⟩, ⟨"30C/d", .inForce⟩, ⟨"30C/e", .inForce⟩, ⟨"30D", .inForce⟩, ⟨"31", .inForce⟩, ⟨"31A", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"def:minor child", .inForce⟩, ⟨"34", .inForce⟩, ⟨"def:modaraba", .inForce⟩, ⟨"35", .inForce⟩, ⟨"def:modaraba certificate", .inForce⟩, ⟨"35A", .inForce⟩, ⟨"def:Mutual Fund", .inForce⟩, ⟨"def:National faceless center", .inForce⟩, ⟨"35AA", .inForce⟩, ⟨"def:NCCPL", .inForce⟩, ⟨"35B", .inForce⟩, ⟨"def:non-banking finance company", .inForce⟩, ⟨"36", .inForce⟩, ⟨"def:non-profit organization", .inForce⟩, ⟨"36/a", .inForce⟩, ⟨"36/b", .inForce⟩, ⟨"36/c", .inForce⟩, ⟨"37", .inForce⟩, ⟨"def:non-resident person", .inForce⟩, ⟨"38", .inForce⟩, ⟨"def:non-resident taxpayer", .inForce⟩, ⟨"38A", .inForce⟩, ⟨"def:Officer of Inland Revenue", .inForce⟩, ⟨"38AA", .inForce⟩, ⟨"38AB", .inForce⟩, ⟨"def:offshore evader", .inForce⟩, ⟨"38AC", .inForce⟩, ⟨"def:offshore enabler", .inForce⟩, ⟨"38B", .inForce⟩, ⟨"def:online marketplace", .inForce⟩, ⟨"39", .inForce⟩, ⟨"def:Originator", .inForce⟩, ⟨"40", .inForce⟩, ⟨"def:Pakistan-source income", .inForce⟩, ⟨"40A", .inForce⟩, ⟨"def:Pension Fund Manager", .inForce⟩, ⟨"41", .inForce⟩, ⟨"41/a", .inForce⟩, ⟨"41/b", .inForce⟩, ⟨"41/ba", .inForce⟩, ⟨"41/bb", .inForce⟩, ⟨"41/c", .inForce⟩, ⟨"41/d", .inForce⟩, ⟨"41/e", .inForce⟩, ⟨"41/e/i", .inForce⟩, ⟨"41/c/ii", .inForce⟩, ⟨"41/f", .inForce⟩, ⟨"41/g", .inForce⟩, ⟨"41/g/i", .inForce⟩, ⟨"41/g/ii", .inForce⟩, ⟨"def:cohesive business operation", .inForce⟩, ⟨"42", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"42A", .inForce⟩, ⟨"def:PMEX", .inForce⟩, ⟨"42AA", .inForce⟩, ⟨"def:PRAL", .inForce⟩, ⟨"43", .inForce⟩, ⟨"def:pre-commencement expenditure", .inForce⟩, ⟨"44", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"44A", .inForce⟩, ⟨"44A/a", .inForce⟩, ⟨"44A/b", .inForce⟩, ⟨"45", .inForce⟩, ⟨"def:private company", .inForce⟩, ⟨"45A", .omitted⟩, ⟨"45B", .omitted⟩, ⟨"46", .inForce⟩, ⟨"46/a", .inForce⟩, ⟨"46/b", .inForce⟩, ⟨"47", .inForce⟩, ⟨"def:public company", .inForce⟩, ⟨"47/a", .inForce⟩, ⟨"47/ab", .inForce⟩, ⟨"47/b", .inForce⟩, ⟨"47/c", .inForce⟩, ⟨"47A", .inForce⟩, ⟨"def:REIT Scheme", .inForce⟩, ⟨"47B", .inForce⟩, ⟨"47C", .inForce⟩, ⟨"def:Rental REIT Scheme", .inForce⟩, ⟨"48", .inForce⟩, ⟨"def:recognised provident fund", .inForce⟩, ⟨"49", .inForce⟩, ⟨"def:rent", .inForce⟩, ⟨"49A", .inForce⟩, ⟨"def:repealed Ordinance", .inForce⟩, ⟨"50", .inForce⟩, ⟨"def:resident company", .inForce⟩, ⟨"51", .inForce⟩, ⟨"def:resident individual", .inForce⟩, ⟨"52", .inForce⟩, ⟨"def:resident person", .inForce⟩, ⟨"53", .inForce⟩, ⟨"def:resident taxpayer", .inForce⟩, ⟨"54", .inForce⟩, ⟨"54/a", .inForce⟩, ⟨"54/b", .inForce⟩, ⟨"54/c", .inForce⟩, ⟨"54/d", .inForce⟩, ⟨"54/e", .inForce⟩, ⟨"54/f", .inForce⟩, ⟨"54/g", .inForce⟩, ⟨"55", .inForce⟩, ⟨"def:salary", .inForce⟩, ⟨"56", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"57", .inForce⟩, ⟨"def:securitization", .inForce⟩, ⟨"58", .inForce⟩, ⟨"59", .inForce⟩, ⟨"59A", .inForce⟩, ⟨"def:small and medium enterprise", .inForce⟩, ⟨"59AB", .inForce⟩, ⟨"def:Small Company", .inForce⟩, ⟨"59AB/i", .inForce⟩, ⟨"59AB/ia", .inForce⟩, ⟨"59AB/ii", .inForce⟩, ⟨"59AB/iii", .inForce⟩, ⟨"59AB/iv", .inForce⟩, ⟨"59B", .inForce⟩, ⟨"def:Special Judge", .inForce⟩, ⟨"60", .omitted⟩, ⟨"60A", .inForce⟩, ⟨"def:specified jurisdiction", .inForce⟩, ⟨"61", .inForce⟩, ⟨"def:speculation business", .inForce⟩, ⟨"61A", .inForce⟩, ⟨"def:stock fund", .inForce⟩, ⟨"62", .inForce⟩, ⟨"def:stock-in-trade", .inForce⟩, ⟨"62A", .inForce⟩, ⟨"def:startup", .inForce⟩, ⟨"62A/i", .inForce⟩, ⟨"62A/ii", .inForce⟩, ⟨"62B", .inForce⟩, ⟨"def:SWAPS agent", .inForce⟩, ⟨"63", .inForce⟩, ⟨"def:tax", .inForce⟩, ⟨"64", .inForce⟩, ⟨"def:taxable income", .inForce⟩, ⟨"65", .omitted⟩, ⟨"66", .inForce⟩, ⟨"def:taxpayer", .inForce⟩, ⟨"66/a", .inForce⟩, ⟨"66/b", .inForce⟩, ⟨"66A", .inForce⟩, ⟨"def:tax invoice", .inForce⟩, ⟨"67", .inForce⟩, ⟨"def:tax treaty", .inForce⟩, ⟨"68", .inForce⟩, ⟨"def:tax year", .inForce⟩, ⟨"69", .inForce⟩, ⟨"def:total income", .inForce⟩, ⟨"70", .inForce⟩, ⟨"def:trust", .inForce⟩, ⟨"70A", .inForce⟩, ⟨"def:turnover", .inForce⟩, ⟨"71", .inForce⟩, ⟨"def:underlying ownership", .inForce⟩, ⟨"72", .inForce⟩, ⟨"def:units", .inForce⟩, ⟨"73", .inForce⟩, ⟨"def:unit trust", .inForce⟩, ⟨"73A", .inForce⟩, ⟨"def:unspecified jurisdiction", .inForce⟩, ⟨"74", .inForce⟩, ⟨"75", .inForce⟩, ⟨"def:whistleblower", .inForce⟩]⟩]
def instr_334_sections_2 : List Section :=
  [⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4AB", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4C", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "5AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "7C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "7D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "7E", .omitted, []⟩,
   ⟨"body", "7F", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/e/i", .inForce⟩, ⟨"2/e/ii", .inForce⟩, ⟨"2/e/iii", .inForce⟩, ⟨"2/e/iv", .inForce⟩, ⟨"2/e/v", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/i", .inForce⟩, ⟨"2A/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/a", .inForce⟩, ⟨"14/a/i", .inForce⟩, ⟨"14/a/ii", .inForce⟩, ⟨"14/b", .inForce⟩, ⟨"14/c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .omitted⟩, ⟨"7", .omitted⟩]⟩]
def instr_334_sections_3 : List Section :=
  [⟨"body", "15A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/j/i", .inForce⟩, ⟨"1/j/ii", .inForce⟩, ⟨"1/j/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .omitted⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"ea", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .omitted⟩, ⟨"l", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"la", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"13/d", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"15/c", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩]⟩,
   ⟨"body", "23A", .omitted, []⟩,
   ⟨"body", "23B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "29A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"3B", .omitted⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4A", .omitted⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .omitted⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .omitted⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"prov", .inForce⟩]⟩]
def instr_334_sections_4 : List Section :=
  [⟨"body", "37A", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/i", .inForce⟩, ⟨"1A/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3A/a", .inForce⟩, ⟨"3A/b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/cc", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/fa", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/lb", .inForce⟩, ⟨"1/m", .omitted⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"4A/a", .inForce⟩, ⟨"4A/b", .inForce⟩, ⟨"4B", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .omitted⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .omitted⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "44A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .omitted, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1A", .omitted⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "53A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56A", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"2C", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "57A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "59A", .inForce, [⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "59AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "59B", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/ba", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "59C", .omitted, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "60A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "60B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "60C", .omitted, []⟩,
   ⟨"body", "60D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_334_sections_5 : List Section :=
  [⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "62", .omitted, []⟩,
   ⟨"body", "62A", .omitted, []⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2/iii", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "63A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "64", .omitted, []⟩,
   ⟨"body", "64B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "64C", .omitted, []⟩,
   ⟨"body", "64D", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "65A", .omitted, []⟩,
   ⟨"body", "65B", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "65C", .omitted, []⟩,
   ⟨"body", "65D", .omitted, []⟩,
   ⟨"body", "65E", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "65F", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1/c", .omitted⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "65G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "65H", .omitted, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/ab", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"6/iv", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/i", .inForce⟩, ⟨"2A/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "75A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"2/b/v", .inForce⟩, ⟨"2/b/va", .inForce⟩, ⟨"2/b/vb", .inForce⟩, ⟨"2/b/vi", .inForce⟩, ⟨"2/b/vii", .inForce⟩, ⟨"2/b/viii", .inForce⟩, ⟨"2/b/ix", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_334_sections_6 : List Section :=
  [⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"ab", .omitted⟩, ⟨"b", .omitted⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/e/i", .inForce⟩, ⟨"3/e/ii", .inForce⟩, ⟨"3/e/iii", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/f/i", .inForce⟩, ⟨"3/f/ii", .inForce⟩, ⟨"3/f/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/i/a", .inForce⟩, ⟨"5/i/b", .inForce⟩, ⟨"5/ii", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "88A", .omitted, []⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/a/i", .inForce⟩, ⟨"8/a/ii", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"4A", .inForce⟩]⟩,
   ⟨"body", "93", .omitted, []⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "97A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "98A", .inForce, []⟩,
   ⟨"body", "98B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "98C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "99A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "99B", .inForce, []⟩,
   ⟨"body", "99C", .inForce, []⟩,
   ⟨"body", "99D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "100A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "100B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .omitted⟩, ⟨"2/d", .omitted⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "100BA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_334_sections_7 : List Section :=
  [⟨"body", "100C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/d/i", .inForce⟩, ⟨"4/d/ii", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "100D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/e/i", .inForce⟩, ⟨"3/e/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/b/iv", .inForce⟩, ⟨"4/b/v", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"9/d/i", .inForce⟩, ⟨"9/d/ii", .inForce⟩, ⟨"9/d/iii", .inForce⟩, ⟨"9/d/iv", .inForce⟩, ⟨"9/e", .inForce⟩, ⟨"9/f", .inForce⟩, ⟨"9/f/i", .inForce⟩, ⟨"9/f/ii", .inForce⟩, ⟨"9/g", .inForce⟩, ⟨"9/h", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "100E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "100F", .omitted, []⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"3B/a", .inForce⟩, ⟨"3B/b", .inForce⟩, ⟨"3B/b/i", .inForce⟩, ⟨"3B/b/ii", .inForce⟩, ⟨"3B/b/iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩, ⟨"12A", .inForce⟩, ⟨"12A/a", .inForce⟩, ⟨"12A/b", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13A", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"16", .inForce⟩]⟩,
   ⟨"body", "101A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩]⟩,
   ⟨"body", "106A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/b/i", .inForce⟩, ⟨"6/b/ii", .inForce⟩, ⟨"6/b/iii", .inForce⟩, ⟨"6/b/iv", .inForce⟩, ⟨"6/b/v", .inForce⟩, ⟨"6/b/vi", .inForce⟩, ⟨"6/b/vii", .inForce⟩, ⟨"6/b/viii", .inForce⟩, ⟨"6/b/ix", .inForce⟩, ⟨"6/b/x", .inForce⟩, ⟨"6/b/xi", .inForce⟩]⟩]
def instr_334_sections_8 : List Section :=
  [⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "108A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "108B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "109A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/i", .inForce⟩, ⟨"11/ii", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5/iv", .inForce⟩, ⟨"5/v", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "113B", .omitted, []⟩,
   ⟨"body", "113C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/ii", .inForce⟩, ⟨"8/xii", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/ab", .inForce⟩, ⟨"1/ac", .inForce⟩, ⟨"1/ad", .omitted⟩, ⟨"1/ae", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"1/b/ix", .inForce⟩, ⟨"1/b/x", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .omitted⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/ba", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"6B", .inForce⟩, ⟨"6B/a", .inForce⟩, ⟨"6B/b", .inForce⟩, ⟨"6B/c", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "114A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "114B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "114C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, [⟨"2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .omitted⟩, ⟨"4A", .omitted⟩, ⟨"4B", .omitted⟩]⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "116A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_334_sections_9 : List Section :=
  [⟨"body", "118", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .omitted⟩, ⟨"1/c", .omitted⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"5", .omitted⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/i", .inForce⟩, ⟨"2A/ii", .inForce⟩, ⟨"2A/iii", .inForce⟩, ⟨"2A/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/b/i", .inForce⟩, ⟨"7/b/ii", .inForce⟩, ⟨"7/b/iii", .inForce⟩]⟩,
   ⟨"body", "120A", .omitted, []⟩,
   ⟨"body", "120B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .omitted⟩, ⟨"1/ab", .inForce⟩, ⟨"1/ac", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"5AA", .inForce⟩, ⟨"5B", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "122A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "122B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "122C", .omitted, []⟩,
   ⟨"body", "122D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "122E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"4B", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "124A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "126A", .omitted, []⟩,
   ⟨"body", "127", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1AA", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"5", .omitted⟩, ⟨"6", .omitted⟩, ⟨"7", .omitted⟩]⟩,
   ⟨"body", "129A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩]
def instr_334_sections_10 : List Section :=
  [⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "133A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "134", .omitted, []⟩,
   ⟨"body", "134A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"3/c/iii", .inForce⟩, ⟨"3/c/iv", .inForce⟩, ⟨"3/c/v", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10A", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"18/a", .inForce⟩, ⟨"18/b", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩]⟩,
   ⟨"body", "134B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "135", .omitted, []⟩,
   ⟨"body", "136", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .omitted⟩]⟩,
   ⟨"body", "138", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3A/a", .inForce⟩, ⟨"3A/b", .inForce⟩, ⟨"3A/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "138A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "138B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "139", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"6A/a", .inForce⟩, ⟨"6A/b", .inForce⟩, ⟨"6A/c", .inForce⟩, ⟨"7", .omitted⟩, ⟨"8", .omitted⟩, ⟨"9", .omitted⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "146A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "146B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "146C", .inForce, []⟩,
   ⟨"body", "146D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩]
def instr_334_sections_11 : List Section :=
  [⟨"body", "147", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .omitted⟩, ⟨"1/b", .inForce⟩, ⟨"1/ba", .omitted⟩, ⟨"1/c", .inForce⟩, ⟨"1/ca", .omitted⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"4AA", .inForce⟩, ⟨"4B", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"5A/a", .inForce⟩, ⟨"5A/b", .inForce⟩, ⟨"5A/c", .inForce⟩, ⟨"5A/d", .inForce⟩, ⟨"5B", .inForce⟩, ⟨"5C", .inForce⟩, ⟨"5C/i", .inForce⟩, ⟨"5C/ii", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"6A/a", .inForce⟩, ⟨"6A/b", .inForce⟩, ⟨"6B", .inForce⟩, ⟨"6C", .omitted⟩, ⟨"7", .inForce⟩, ⟨"7A", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .omitted⟩]⟩,
   ⟨"body", "147A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .omitted⟩, ⟨"2A", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"4A", .omitted⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7A", .inForce⟩, ⟨"7A/i", .inForce⟩, ⟨"7A/ii", .inForce⟩, ⟨"7A/iii", .inForce⟩, ⟨"7A/iv", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩]⟩,
   ⟨"body", "149", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/i", .inForce⟩, ⟨"1A/ii", .inForce⟩, ⟨"1A/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, []⟩,
   ⟨"body", "150A", .omitted, []⟩,
   ⟨"body", "151", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "151A", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "151B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "152", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"1AA", .inForce⟩, ⟨"1AAA", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1BA", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1D", .inForce⟩, ⟨"1DA", .inForce⟩, ⟨"1DB", .inForce⟩, ⟨"1DC", .inForce⟩, ⟨"1DD", .inForce⟩, ⟨"1E", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/a", .inForce⟩, ⟨"2A/b", .inForce⟩, ⟨"2A/c", .inForce⟩, ⟨"2AA", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"4B", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/a/i", .inForce⟩, ⟨"7/a/ii", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "152A", .omitted, []⟩,
   ⟨"body", "153", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/i", .inForce⟩, ⟨"2A/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/b", .omitted⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .omitted⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .omitted⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .omitted⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/i/a", .inForce⟩, ⟨"7/i/b", .inForce⟩, ⟨"7/i/c", .inForce⟩, ⟨"7/i/d", .inForce⟩, ⟨"7/i/e", .inForce⟩, ⟨"7/i/f", .inForce⟩, ⟨"7/i/g", .inForce⟩, ⟨"7/i/h", .inForce⟩, ⟨"7/i/i", .inForce⟩, ⟨"7/i/j", .inForce⟩, ⟨"7/i/k", .inForce⟩, ⟨"7/i/l", .inForce⟩, ⟨"7/i/m", .inForce⟩, ⟨"7/i/n", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/iia", .inForce⟩, ⟨"7/iia/a", .inForce⟩, ⟨"7/iia/b", .inForce⟩, ⟨"7/iia/c", .inForce⟩, ⟨"7/iia/d", .inForce⟩, ⟨"7/iib", .inForce⟩, ⟨"7/iii", .inForce⟩, ⟨"7/iv", .inForce⟩, ⟨"7/iv/a", .inForce⟩, ⟨"7/iv/b", .inForce⟩, ⟨"7/iv/v", .inForce⟩, ⟨"7/iv/c", .inForce⟩, ⟨"7/iv/d", .inForce⟩]⟩,
   ⟨"body", "153A", .omitted, []⟩,
   ⟨"body", "153B", .omitted, []⟩,
   ⟨"body", "154", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"3C", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "154A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/da", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "154B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_334_sections_12 : List Section :=
  [⟨"body", "155", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/via", .inForce⟩, ⟨"3/vib", .inForce⟩, ⟨"3/vii", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "156A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "156B", .omitted, []⟩,
   ⟨"body", "157", .omitted, []⟩,
   ⟨"body", "158", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1B/a", .inForce⟩, ⟨"1B/b", .inForce⟩, ⟨"1B/c", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"1D", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, []⟩,
   ⟨"body", "161", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, []⟩,
   ⟨"body", "164", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "164A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "165A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .omitted⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "165AB", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/a/i", .inForce⟩, ⟨"6/a/ii", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/b/i", .inForce⟩, ⟨"6/b/ii", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩]⟩,
   ⟨"body", "165B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "165C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, []⟩,
   ⟨"body", "168", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/ca", .inForce⟩, ⟨"3/cb", .inForce⟩, ⟨"3/e", .omitted⟩, ⟨"3/ea", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/g/i", .omitted⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .omitted⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "170A", .inForce, []⟩,
   ⟨"body", "171", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "171A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "172", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_334_sections_13 : List Section :=
  [⟨"body", "173", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "174", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "175A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "175AA", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "175B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/ii/a", .inForce⟩, ⟨"2/ii/b", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "175C", .inForce, []⟩,
   ⟨"body", "176", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "177", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2AA", .inForce⟩, ⟨"2AA/a", .inForce⟩, ⟨"2AA/b", .inForce⟩, ⟨"2AA/c", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩, ⟨"6", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"6B", .inForce⟩, ⟨"6B/a", .inForce⟩, ⟨"6B/b", .inForce⟩, ⟨"6B/d", .inForce⟩, ⟨"6B/e", .inForce⟩, ⟨"6B/e/i", .inForce⟩, ⟨"6B/e/ii", .inForce⟩, ⟨"6B/e/iii", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/c", .inForce⟩, ⟨"11/d", .inForce⟩, ⟨"11/e", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩]⟩,
   ⟨"body", "178", .inForce, []⟩,
   ⟨"body", "179", .inForce, []⟩,
   ⟨"body", "180", .inForce, []⟩,
   ⟨"body", "181", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "181A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "181AA", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "181B", .inForce, []⟩,
   ⟨"body", "181C", .inForce, []⟩,
   ⟨"body", "181D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "181E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "182", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "182A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "183", .inForce, []⟩,
   ⟨"body", "184", .omitted, []⟩,
   ⟨"body", "185", .omitted, []⟩,
   ⟨"body", "186", .omitted, []⟩,
   ⟨"body", "187", .omitted, []⟩,
   ⟨"body", "188", .omitted, []⟩,
   ⟨"body", "189", .omitted, []⟩,
   ⟨"body", "190", .omitted, []⟩,
   ⟨"body", "191", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/ca", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "191A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "191B", .inForce, []⟩,
   ⟨"body", "192", .inForce, []⟩,
   ⟨"body", "192A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "192B", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "193", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "194", .inForce, []⟩,
   ⟨"body", "195", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "195A", .inForce, []⟩,
   ⟨"body", "195B", .inForce, []⟩,
   ⟨"body", "196", .inForce, []⟩,
   ⟨"body", "197", .inForce, []⟩,
   ⟨"body", "198", .inForce, []⟩,
   ⟨"body", "199", .inForce, []⟩,
   ⟨"body", "200", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "201", .inForce, []⟩,
   ⟨"body", "202", .inForce, []⟩,
   ⟨"body", "203", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "203A", .inForce, []⟩,
   ⟨"body", "203B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"prov", .inForce⟩]⟩]
def instr_334_sections_14 : List Section :=
  [⟨"body", "203C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "203D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "203E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "203F", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "203G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "203H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "203I", .inForce, []⟩,
   ⟨"body", "204", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "205", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "205A", .inForce, []⟩,
   ⟨"body", "206", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "206A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "207", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/ga", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/ia", .inForce⟩, ⟨"1/i/ib", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "208", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "209", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "209A", .omitted, []⟩,
   ⟨"body", "209B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "210", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "211", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "212", .inForce, []⟩,
   ⟨"body", "213", .inForce, []⟩,
   ⟨"body", "214", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "214A", .inForce, [⟨"expl", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "214B", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "214C", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "214D", .omitted, []⟩,
   ⟨"body", "214E", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "215", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "216", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/ba", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/ka", .inForce⟩, ⟨"3/kb", .omitted⟩, ⟨"3/kc", .inForce⟩, ⟨"3/kd", .inForce⟩, ⟨"3/ke", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩, ⟨"3/o", .inForce⟩, ⟨"3/p", .inForce⟩, ⟨"3/q", .inForce⟩, ⟨"3/r", .inForce⟩, ⟨"3/s", .inForce⟩, ⟨"3/t", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"6B", .inForce⟩, ⟨"6C", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "216A", .omitted, []⟩,
   ⟨"body", "217", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "218", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "219", .inForce, []⟩,
   ⟨"body", "220", .inForce, []⟩,
   ⟨"body", "221", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "222", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "222A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_334_sections_15 : List Section :=
  [⟨"body", "223", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/c", .inForce⟩]⟩,
   ⟨"body", "224", .inForce, []⟩,
   ⟨"body", "225", .inForce, []⟩,
   ⟨"body", "226", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "227", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "227A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "227B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/aa", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "227BA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "227C", .omitted, []⟩,
   ⟨"body", "227D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "227E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "228", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "228A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "229", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "230", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "230A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "230B", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "230C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "230D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "230F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"21/a", .inForce⟩, ⟨"21/b", .inForce⟩, ⟨"21/c", .inForce⟩, ⟨"21/d", .inForce⟩, ⟨"22", .inForce⟩]⟩,
   ⟨"body", "230G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "230H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "230I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "230J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "230K", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "231", .omitted, []⟩,
   ⟨"body", "231A", .omitted, []⟩,
   ⟨"body", "231AA", .omitted, []⟩,
   ⟨"body", "231AB", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "231B", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .omitted⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/iii", .inForce⟩]⟩,
   ⟨"body", "231C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "232", .omitted, []⟩,
   ⟨"body", "233", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "233A", .omitted, []⟩,
   ⟨"body", "233AA", .omitted, []⟩,
   ⟨"body", "234", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "234A", .omitted, []⟩,
   ⟨"body", "235", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "235A", .omitted, []⟩,
   ⟨"body", "235B", .omitted, []⟩]
def instr_334_sections_16 : List Section :=
  [⟨"body", "236", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "236A", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "236B", .omitted, []⟩,
   ⟨"body", "236C", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "236CA", .omitted, []⟩,
   ⟨"body", "236CB", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "236D", .omitted, []⟩,
   ⟨"body", "236F", .omitted, []⟩,
   ⟨"body", "236G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "236H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "236HA", .omitted, []⟩,
   ⟨"body", "236I", .omitted, []⟩,
   ⟨"body", "236J", .omitted, []⟩,
   ⟨"body", "236K", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "236L", .omitted, []⟩,
   ⟨"body", "236M", .omitted, []⟩,
   ⟨"body", "236N", .omitted, []⟩,
   ⟨"body", "236O", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "236P", .omitted, []⟩,
   ⟨"body", "236Q", .omitted, []⟩,
   ⟨"body", "236R", .omitted, []⟩,
   ⟨"body", "236S", .omitted, []⟩,
   ⟨"body", "236T", .omitted, []⟩,
   ⟨"body", "236U", .omitted, []⟩,
   ⟨"body", "236V", .omitted, []⟩,
   ⟨"body", "236W", .omitted, []⟩,
   ⟨"body", "236X", .omitted, []⟩,
   ⟨"body", "236Y", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "236Z", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "237", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/ab", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/da", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "237A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "237B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "237C", .inForce, []⟩,
   ⟨"body", "238", .inForce, []⟩,
   ⟨"body", "239", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩]⟩,
   ⟨"body", "239A", .inForce, []⟩,
   ⟨"body", "239B", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "240", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "241", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "242", .inForce, []⟩,
   ⟨"sch1", "partI", .inForce, [⟨"divisionI", .inForce⟩, ⟨"divisionII", .inForce⟩, ⟨"divisionIIA", .inForce⟩, ⟨"divisionIIB", .inForce⟩, ⟨"divisionIII", .inForce⟩, ⟨"divisionIIIA", .inForce⟩, ⟨"divisionIIIB", .inForce⟩, ⟨"divisionIV", .inForce⟩, ⟨"divisionIVA", .inForce⟩, ⟨"divisionV", .inForce⟩, ⟨"divisionVII", .inForce⟩, ⟨"divisionVIII", .inForce⟩, ⟨"divisionVIIIA", .inForce⟩, ⟨"divisionVIIIB", .inForce⟩, ⟨"divisionIX", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionI", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"2/2", .omitted⟩]⟩,
   ⟨"sch1", "partI/divisionI/1", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionI/1", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/2", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/3", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/4", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/5", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionI/2", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionI/1", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/2", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/3", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/4", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/5", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/6", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/7", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionI/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionI/1", .inForce, []⟩,
   ⟨"sch1", "partI/divisionI/2", .inForce, [⟨"2", .omitted⟩]⟩,
   ⟨"sch1", "partI/divisionII", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIIA", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIIA/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIIA/1", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIIA/2", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIIB", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIIB/1", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIIB/2", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIIB/3", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIIB/4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIII", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"ba/prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIII/a", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIII/b", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIII/ba", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIII/c", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIII/d", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIIIA", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/c", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIIIA/a", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIIIA/b", .inForce, [⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIIIA/c", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIIIB", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIIIB/a", .inForce, []⟩]
def instr_334_sections_17 : List Section :=
  [⟨"sch1", "partI/divisionIIIB/b", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIIIB/c", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIV", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIVA", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIVA/i", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIVA/ii", .inForce, []⟩,
   ⟨"sch1", "partI/divisionV", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionV/a", .inForce, []⟩,
   ⟨"sch1", "partI/divisionV/b", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVII", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/ii", .inForce⟩, ⟨"8/expl", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionVII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionVII/1", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVII/2", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVII/3", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVII/4", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVII/5", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVII/6", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVII/7", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVII/8", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionVIII", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionVIII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionVIII/1", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVIII/2", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVIII/3", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVIII/4", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVIII/5", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVIII/6", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVIII/7", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVIIIA", .inForce, []⟩,
   ⟨"sch1", "partI/divisionVIIIB", .inForce, []⟩,
   ⟨"sch1", "partI/divisionIX", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIX/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIX/1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIX/2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIX/3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"sch1", "partI/divisionIX/4", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIIB", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partIII", .inForce, [⟨"divisionI", .inForce⟩, ⟨"divisionIA", .inForce⟩, ⟨"divisionIB", .inForce⟩, ⟨"divisionIC", .inForce⟩, ⟨"divisionII", .inForce⟩, ⟨"divisionIII", .inForce⟩, ⟨"divisionIIIAA", .inForce⟩, ⟨"divisionIIIAB", .inForce⟩, ⟨"divisionIV", .inForce⟩, ⟨"divisionIVA", .inForce⟩, ⟨"divisionV", .inForce⟩, ⟨"divisionVI", .inForce⟩, ⟨"divisionVIA", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionI", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"ba/prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionI/a", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionI/b", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionI/ba", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionI/c", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionI/d", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIA", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIA/a", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIA/b", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIA/c", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIA/a", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIB", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIB/a", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIB/b", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIB/c", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIC", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIC/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionII", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionII/1", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionII/1A", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionII/2", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionII/3", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionII/3A", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionII/4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionII/5", .inForce, [⟨"i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionII/6", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIII", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/tower", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3A/i", .inForce⟩, ⟨"3A/ii", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIII/1", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIII/1", .inForce, [⟨"expl", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIII/2", .inForce, [⟨"i", .inForce⟩, ⟨"i/tower", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIII/3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIII/3A", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIIIAA", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIIIAB", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIV", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .omitted⟩, ⟨"3", .inForce⟩]⟩]
def instr_334_sections_18 : List Section :=
  [⟨"sch1", "partIII/divisionIV/1", .inForce, [⟨"2", .omitted⟩]⟩,
   ⟨"sch1", "partIII/divisionIV/3", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIVA", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIVA/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionIVA/1", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionIVA/2", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionV", .inForce, [⟨"a", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionV/a", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionV/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionV/1", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionV/2", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionV/3", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionV/4", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionV/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionVI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/divisionVI/1", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionVI/2", .inForce, []⟩,
   ⟨"sch1", "partIII/divisionVIA", .inForce, []⟩,
   ⟨"sch1", "partIV", .inForce, [⟨"divisionII", .inForce⟩, ⟨"divisionIII", .inForce⟩, ⟨"divisionIV", .inForce⟩, ⟨"divisionV", .inForce⟩, ⟨"divisionVII", .inForce⟩, ⟨"divisionVIII", .inForce⟩, ⟨"divisionVIII/prov", .inForce⟩, ⟨"divisionX", .inForce⟩, ⟨"divisionXI", .inForce⟩, ⟨"divisionXIV", .inForce⟩, ⟨"divisionXV", .inForce⟩, ⟨"divisionXVIII", .inForce⟩, ⟨"divisionXXVII", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionII", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionII/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionII/2", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionII/3", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionIII", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionIII/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionIII/1A", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionIII/2", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionIII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionIII/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionIII/3", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionIII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionIII/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionIII/4", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionIII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionIII/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionIV", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionIV/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionIV/2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionV", .inForce, [⟨"a", .inForce⟩, ⟨"a/b", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionV/a", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionVII", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"9/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionVII/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionVII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionVII/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionVII/9", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionVII/2", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionVII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionVII/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionVII/9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionVII/3", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionVII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionVII/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionVIII", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionX", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionXI", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionXIV", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"1/3", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionXIV/1", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionXIV/1", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionXIV/2", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partIV/divisionXV", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionXVIII", .inForce, []⟩,
   ⟨"sch1", "partIV/divisionXXVII", .inForce, []⟩]
def instr_334_sections_19 : List Section :=
  [⟨"sch2", "partI", .inForce, [⟨"1", .omitted⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"3/4", .omitted⟩, ⟨"3/5", .omitted⟩, ⟨"5A", .inForce⟩, ⟨"5A/6", .omitted⟩, ⟨"5A/7", .omitted⟩, ⟨"5A/8", .omitted⟩, ⟨"9", .inForce⟩, ⟨"9/i", .omitted⟩, ⟨"9/ii", .inForce⟩, ⟨"9/10", .omitted⟩, ⟨"9/11", .omitted⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/i", .inForce⟩, ⟨"13/ii", .inForce⟩, ⟨"13/iii", .inForce⟩, ⟨"13/iv", .inForce⟩, ⟨"13/prov", .inForce⟩, ⟨"13/iv/a", .inForce⟩, ⟨"13/iv/b", .inForce⟩, ⟨"13/iv/c", .inForce⟩, ⟨"13/14", .omitted⟩, ⟨"13/15", .omitted⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"17/18", .omitted⟩, ⟨"19", .inForce⟩, ⟨"19/20", .omitted⟩, ⟨"19/21", .omitted⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"23A", .inForce⟩, ⟨"23A/a", .inForce⟩, ⟨"23A/b", .inForce⟩, ⟨"23A/c", .inForce⟩, ⟨"23A/prov", .inForce⟩, ⟨"23A/23B", .omitted⟩, ⟨"23C", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"25/i", .omitted⟩, ⟨"25/ii", .omitted⟩, ⟨"25/iii", .omitted⟩, ⟨"25/iv", .omitted⟩, ⟨"26", .inForce⟩, ⟨"26/28", .omitted⟩, ⟨"26/29", .omitted⟩, ⟨"26/30", .omitted⟩, ⟨"26/31", .omitted⟩, ⟨"26/32", .omitted⟩, ⟨"26/33", .omitted⟩, ⟨"26/34", .omitted⟩, ⟨"26/35", .omitted⟩, ⟨"26/36", .omitted⟩, ⟨"26/37", .omitted⟩, ⟨"26/38", .omitted⟩, ⟨"26/39", .omitted⟩, ⟨"39A", .inForce⟩, ⟨"40", .inForce⟩, ⟨"40/41", .omitted⟩, ⟨"40/42", .omitted⟩, ⟨"40/43", .omitted⟩, ⟨"40/44", .omitted⟩, ⟨"40/45", .omitted⟩, ⟨"40/46", .omitted⟩, ⟨"40/47", .omitted⟩, ⟨"40/48", .omitted⟩, ⟨"40/49", .omitted⟩, ⟨"40/50", .omitted⟩, ⟨"51", .inForce⟩, ⟨"52", .inForce⟩, ⟨"52/53", .omitted⟩, ⟨"53A", .inForce⟩, ⟨"53A/i", .omitted⟩, ⟨"53A/ii", .inForce⟩, ⟨"53A/iii", .inForce⟩, ⟨"53A/iv", .inForce⟩, ⟨"53A/v", .inForce⟩, ⟨"53A/54", .omitted⟩, ⟨"55", .inForce⟩, ⟨"56", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"57", .inForce⟩, ⟨"57/1", .inForce⟩, ⟨"57/1/i", .inForce⟩, ⟨"57/1/ii", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"3/ix", .inForce⟩, ⟨"3/x", .omitted⟩, ⟨"3/xiv", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/xiv/a", .inForce⟩, ⟨"3/xiv/b", .inForce⟩, ⟨"3/xiv/c", .inForce⟩, ⟨"3/xv", .inForce⟩, ⟨"3/xvi", .inForce⟩, ⟨"3/xvii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"1/61", .omitted⟩, ⟨"1/62", .omitted⟩, ⟨"1/63", .omitted⟩, ⟨"1/63A", .omitted⟩, ⟨"1/63B", .omitted⟩, ⟨"1/64", .omitted⟩, ⟨"1/64A", .omitted⟩, ⟨"1/64B", .omitted⟩, ⟨"65A", .inForce⟩, ⟨"65B", .inForce⟩, ⟨"65B/prov", .inForce⟩, ⟨"66", .inForce⟩, ⟨"1/2/i", .inForce⟩, ⟨"1/2/ii", .inForce⟩, ⟨"1/2/iii", .inForce⟩, ⟨"1/2/xxix", .inForce⟩, ⟨"1/2/xxx", .inForce⟩, ⟨"1/2/xxxi", .inForce⟩, ⟨"1/2/xxxii", .inForce⟩, ⟨"1/2/xxxiii", .inForce⟩, ⟨"1/2/xxxiv", .inForce⟩, ⟨"1/2/xxxv", .inForce⟩, ⟨"1/2/xxxvi", .inForce⟩, ⟨"1/2/xxxvii", .inForce⟩, ⟨"1/2/xxxviii", .inForce⟩, ⟨"1/2/xxxix", .inForce⟩, ⟨"1/2/xxxix/xl", .inForce⟩, ⟨"1/2/xxxix/xli", .inForce⟩, ⟨"1/2/xxxix/xlii", .inForce⟩, ⟨"1/2/xxxix/xliii", .inForce⟩, ⟨"1/2/xxxix/xliv", .inForce⟩, ⟨"1/2/xxxix/xlv", .inForce⟩, ⟨"1/2/xxxix/xlvi", .inForce⟩, ⟨"1/2/xxxix/xlvii", .inForce⟩, ⟨"1/2/xxxix/xlviii", .inForce⟩, ⟨"1/2/xxxix/xlix", .inForce⟩, ⟨"1/2/xxxix/l", .inForce⟩, ⟨"1/2/xxxix/li", .inForce⟩, ⟨"1/2/xxxix/lii", .inForce⟩, ⟨"1/2/xxxix/liii", .inForce⟩, ⟨"1/2/xxxix/liv", .inForce⟩, ⟨"1/2/xxxix/lv", .inForce⟩, ⟨"1/2/xxxix/lvi", .inForce⟩, ⟨"1/2/xxxix/lvii", .inForce⟩, ⟨"1/2/xxxix/lviii", .inForce⟩, ⟨"1/67", .omitted⟩, ⟨"1/68", .omitted⟩, ⟨"1/69", .omitted⟩, ⟨"1/70", .omitted⟩, ⟨"1/71", .omitted⟩, ⟨"1/71A", .omitted⟩, ⟨"1/73", .omitted⟩, ⟨"1/74", .omitted⟩, ⟨"1/74A", .omitted⟩, ⟨"75", .inForce⟩, ⟨"75/76", .omitted⟩, ⟨"75/77", .omitted⟩, ⟨"78", .inForce⟩, ⟨"79", .inForce⟩, ⟨"79/81", .omitted⟩, ⟨"79/81A", .omitted⟩, ⟨"79/82", .omitted⟩, ⟨"79/83", .omitted⟩, ⟨"79/84", .omitted⟩, ⟨"79/85", .omitted⟩, ⟨"79/86", .omitted⟩, ⟨"79/87", .omitted⟩, ⟨"79/88", .omitted⟩, ⟨"79/88A", .omitted⟩, ⟨"79/92", .omitted⟩, ⟨"79/93", .omitted⟩, ⟨"79/94", .omitted⟩, ⟨"79/95", .omitted⟩, ⟨"79/96", .omitted⟩, ⟨"79/97", .omitted⟩, ⟨"98AA", .inForce⟩, ⟨"99", .inForce⟩, ⟨"99/prov", .inForce⟩, ⟨"99/expl", .inForce⟩, ⟨"99A", .inForce⟩, ⟨"99A/expl", .inForce⟩, ⟨"99B", .inForce⟩, ⟨"99B/expl", .inForce⟩, ⟨"99C", .inForce⟩, ⟨"99C/prov", .inForce⟩, ⟨"103A", .inForce⟩, ⟨"103A/103B", .omitted⟩, ⟨"103D", .inForce⟩, ⟨"105B", .inForce⟩, ⟨"105C", .inForce⟩, ⟨"105C/106", .omitted⟩, ⟨"105C/106A", .omitted⟩, ⟨"107", .inForce⟩, ⟨"107A", .inForce⟩, ⟨"107A/108", .omitted⟩, ⟨"107A/109", .omitted⟩, ⟨"107A/110", .omitted⟩, ⟨"107A/110A", .omitted⟩, ⟨"114B", .inForce⟩, ⟨"114B/115", .omitted⟩, ⟨"114B/119", .omitted⟩, ⟨"114B/121", .omitted⟩, ⟨"114B/122", .omitted⟩, ⟨"114B/123", .omitted⟩, ⟨"114B/124", .omitted⟩, ⟨"114B/125", .omitted⟩, ⟨"126", .inForce⟩, ⟨"126/126A", .inForce⟩, ⟨"126AA", .inForce⟩, ⟨"126AB", .inForce⟩, ⟨"126AB/a", .inForce⟩, ⟨"126AB/b", .inForce⟩, ⟨"126AC", .inForce⟩, ⟨"126AD", .inForce⟩, ⟨"126AD/1", .inForce⟩, ⟨"126B", .inForce⟩, ⟨"126B/a", .inForce⟩, ⟨"126B/b", .inForce⟩, ⟨"126B/prov", .inForce⟩, ⟨"126B/126BA", .omitted⟩, ⟨"126B/126C", .omitted⟩, ⟨"126D", .inForce⟩, ⟨"126E", .inForce⟩, ⟨"126E/prov", .inForce⟩, ⟨"126E/a", .inForce⟩, ⟨"126E/b", .inForce⟩, ⟨"126EA", .inForce⟩, ⟨"126EA/a", .inForce⟩, ⟨"126EA/b", .inForce⟩, ⟨"126EA/c", .inForce⟩, ⟨"126EA/126G", .omitted⟩, ⟨"126EA/126H", .omitted⟩, ⟨"126EA/126I", .omitted⟩, ⟨"126EA/126J", .omitted⟩, ⟨"126EA/126K", .omitted⟩, ⟨"126EA/126L", .omitted⟩, ⟨"126M", .inForce⟩, ⟨"126M/a", .inForce⟩, ⟨"126M/b", .inForce⟩, ⟨"126M/c", .inForce⟩, ⟨"126M/prov", .inForce⟩, ⟨"126M/126N", .omitted⟩, ⟨"126M/126O", .omitted⟩, ⟨"126M/128", .omitted⟩, ⟨"126M/129", .omitted⟩, ⟨"126M/130", .omitted⟩, ⟨"126M/131", .omitted⟩, ⟨"132", .inForce⟩, ⟨"132/a", .inForce⟩, ⟨"132/b", .inForce⟩, ⟨"132/c", .inForce⟩, ⟨"132/prov", .inForce⟩, ⟨"132/132A", .omitted⟩, ⟨"132AA", .inForce⟩, ⟨"132AA/132B", .omitted⟩, ⟨"132C", .inForce⟩, ⟨"132C/133", .omitted⟩, ⟨"132C/133A", .omitted⟩, ⟨"132C/134", .omitted⟩, ⟨"132C/135", .omitted⟩, ⟨"132C/137", .omitted⟩, ⟨"132C/138", .omitted⟩, ⟨"139", .inForce⟩, ⟨"139/a", .inForce⟩, ⟨"139/prov", .inForce⟩, ⟨"139/c", .omitted⟩, ⟨"140", .inForce⟩, ⟨"140A", .inForce⟩, ⟨"140A/141", .omitted⟩, ⟨"142", .inForce⟩, ⟨"142/expl", .inForce⟩, ⟨"142/143", .omitted⟩, ⟨"145A", .inForce⟩, ⟨"145A/146", .omitted⟩, ⟨"147", .inForce⟩, ⟨"149", .inForce⟩, ⟨"149/i", .inForce⟩, ⟨"149/ii", .inForce⟩, ⟨"149/expl", .inForce⟩, ⟨"150", .inForce⟩, ⟨"151", .inForce⟩, ⟨"151/prov", .inForce⟩, ⟨"151/152", .omitted⟩, ⟨"153", .inForce⟩]⟩]
def instr_334_sections_20 : List Section :=
  [⟨"sch2", "partI/3", .inForce, [⟨"4", .omitted⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"sch2", "partI/5A", .inForce, [⟨"6", .omitted⟩, ⟨"7", .omitted⟩, ⟨"8", .omitted⟩]⟩,
   ⟨"sch2", "partI/9", .inForce, [⟨"i", .omitted⟩, ⟨"ii", .inForce⟩, ⟨"10", .omitted⟩, ⟨"11", .omitted⟩]⟩,
   ⟨"sch2", "partI/12", .inForce, []⟩,
   ⟨"sch2", "partI/13", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"iv/a", .inForce⟩, ⟨"iv/b", .inForce⟩, ⟨"iv/c", .inForce⟩, ⟨"14", .omitted⟩, ⟨"15", .omitted⟩]⟩,
   ⟨"sch2", "partI/16", .inForce, []⟩,
   ⟨"sch2", "partI/17", .inForce, [⟨"18", .omitted⟩]⟩,
   ⟨"sch2", "partI/19", .inForce, [⟨"20", .omitted⟩, ⟨"21", .omitted⟩]⟩,
   ⟨"sch2", "partI/22", .inForce, []⟩,
   ⟨"sch2", "partI/23", .inForce, []⟩,
   ⟨"sch2", "partI/23A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"23B", .omitted⟩]⟩,
   ⟨"sch2", "partI/23C", .inForce, []⟩,
   ⟨"sch2", "partI/24", .inForce, []⟩,
   ⟨"sch2", "partI/25", .inForce, [⟨"i", .omitted⟩, ⟨"ii", .omitted⟩, ⟨"iii", .omitted⟩, ⟨"iv", .omitted⟩]⟩,
   ⟨"sch2", "partI/26", .inForce, [⟨"28", .omitted⟩, ⟨"29", .omitted⟩, ⟨"30", .omitted⟩, ⟨"31", .omitted⟩, ⟨"32", .omitted⟩, ⟨"33", .omitted⟩, ⟨"34", .omitted⟩, ⟨"35", .omitted⟩, ⟨"36", .omitted⟩, ⟨"37", .omitted⟩, ⟨"38", .omitted⟩, ⟨"39", .omitted⟩]⟩,
   ⟨"sch2", "partI/39A", .inForce, []⟩,
   ⟨"sch2", "partI/40", .inForce, [⟨"41", .omitted⟩, ⟨"42", .omitted⟩, ⟨"43", .omitted⟩, ⟨"44", .omitted⟩, ⟨"45", .omitted⟩, ⟨"46", .omitted⟩, ⟨"47", .omitted⟩, ⟨"48", .omitted⟩, ⟨"49", .omitted⟩, ⟨"50", .omitted⟩]⟩,
   ⟨"sch2", "partI/51", .inForce, []⟩,
   ⟨"sch2", "partI/52", .inForce, [⟨"53", .omitted⟩]⟩,
   ⟨"sch2", "partI/53A", .inForce, [⟨"i", .omitted⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"54", .omitted⟩]⟩,
   ⟨"sch2", "partI/55", .inForce, []⟩,
   ⟨"sch2", "partI/56", .inForce, []⟩,
   ⟨"sch2", "partI/1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch2", "partI/2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch2", "partI/3", .inForce, []⟩,
   ⟨"sch2", "partI/57", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩]⟩,
   ⟨"sch2", "partI/2", .inForce, []⟩,
   ⟨"sch2", "partI/3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .omitted⟩, ⟨"xiv", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"xiv/a", .inForce⟩, ⟨"xiv/b", .inForce⟩, ⟨"xiv/c", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩]⟩,
   ⟨"sch2", "partI/4", .inForce, []⟩,
   ⟨"sch2", "partI/1", .inForce, [⟨"2", .inForce⟩, ⟨"61", .omitted⟩, ⟨"62", .omitted⟩, ⟨"63", .omitted⟩, ⟨"63A", .omitted⟩, ⟨"63B", .omitted⟩, ⟨"64", .omitted⟩, ⟨"64A", .omitted⟩, ⟨"64B", .omitted⟩]⟩,
   ⟨"sch2", "partI/65A", .inForce, []⟩,
   ⟨"sch2", "partI/65B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partI/66", .inForce, []⟩,
   ⟨"sch2", "partI/1", .inForce, [⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"2/xxxii", .inForce⟩, ⟨"2/xxxiii", .inForce⟩, ⟨"2/xxxiv", .inForce⟩, ⟨"2/xxxv", .inForce⟩, ⟨"2/xxxvi", .inForce⟩, ⟨"2/xxxvii", .inForce⟩, ⟨"2/xxxviii", .inForce⟩, ⟨"2/xxxix", .inForce⟩, ⟨"2/xxxix/xl", .inForce⟩, ⟨"2/xxxix/xli", .inForce⟩, ⟨"2/xxxix/xlii", .inForce⟩, ⟨"2/xxxix/xliii", .inForce⟩, ⟨"2/xxxix/xliv", .inForce⟩, ⟨"2/xxxix/xlv", .inForce⟩, ⟨"2/xxxix/xlvi", .inForce⟩, ⟨"2/xxxix/xlvii", .inForce⟩, ⟨"2/xxxix/xlviii", .inForce⟩, ⟨"2/xxxix/xlix", .inForce⟩, ⟨"2/xxxix/l", .inForce⟩, ⟨"2/xxxix/li", .inForce⟩, ⟨"2/xxxix/lii", .inForce⟩, ⟨"2/xxxix/liii", .inForce⟩, ⟨"2/xxxix/liv", .inForce⟩, ⟨"2/xxxix/lv", .inForce⟩, ⟨"2/xxxix/lvi", .inForce⟩, ⟨"2/xxxix/lvii", .inForce⟩, ⟨"2/xxxix/lviii", .inForce⟩, ⟨"67", .omitted⟩, ⟨"68", .omitted⟩, ⟨"69", .omitted⟩, ⟨"70", .omitted⟩, ⟨"71", .omitted⟩, ⟨"71A", .omitted⟩, ⟨"73", .omitted⟩, ⟨"74", .omitted⟩, ⟨"74A", .omitted⟩]⟩,
   ⟨"sch2", "partI/75", .inForce, [⟨"76", .omitted⟩, ⟨"77", .omitted⟩]⟩,
   ⟨"sch2", "partI/78", .inForce, []⟩,
   ⟨"sch2", "partI/79", .inForce, [⟨"81", .omitted⟩, ⟨"81A", .omitted⟩, ⟨"82", .omitted⟩, ⟨"83", .omitted⟩, ⟨"84", .omitted⟩, ⟨"85", .omitted⟩, ⟨"86", .omitted⟩, ⟨"87", .omitted⟩, ⟨"88", .omitted⟩, ⟨"88A", .omitted⟩, ⟨"92", .omitted⟩, ⟨"93", .omitted⟩, ⟨"94", .omitted⟩, ⟨"95", .omitted⟩, ⟨"96", .omitted⟩, ⟨"97", .omitted⟩]⟩,
   ⟨"sch2", "partI/98AA", .inForce, []⟩,
   ⟨"sch2", "partI/99", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"sch2", "partI/99A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch2", "partI/99B", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch2", "partI/99C", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partI/103A", .inForce, [⟨"103B", .omitted⟩]⟩,
   ⟨"sch2", "partI/103D", .inForce, []⟩,
   ⟨"sch2", "partI/105B", .inForce, []⟩,
   ⟨"sch2", "partI/105C", .inForce, [⟨"106", .omitted⟩, ⟨"106A", .omitted⟩]⟩,
   ⟨"sch2", "partI/107", .inForce, []⟩,
   ⟨"sch2", "partI/107A", .inForce, [⟨"108", .omitted⟩, ⟨"109", .omitted⟩, ⟨"110", .omitted⟩, ⟨"110A", .omitted⟩]⟩,
   ⟨"sch2", "partI/114B", .inForce, [⟨"115", .omitted⟩, ⟨"119", .omitted⟩, ⟨"121", .omitted⟩, ⟨"122", .omitted⟩, ⟨"123", .omitted⟩, ⟨"124", .omitted⟩, ⟨"125", .omitted⟩]⟩,
   ⟨"sch2", "partI/126", .inForce, [⟨"126A", .inForce⟩]⟩,
   ⟨"sch2", "partI/126AA", .inForce, []⟩,
   ⟨"sch2", "partI/126AB", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "partI/126AC", .inForce, []⟩,
   ⟨"sch2", "partI/126AD", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch2", "partI/2", .inForce, []⟩,
   ⟨"sch2", "partI/126B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"126BA", .omitted⟩, ⟨"126C", .omitted⟩]⟩,
   ⟨"sch2", "partI/126D", .inForce, []⟩,
   ⟨"sch2", "partI/126E", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_334_sections_21 : List Section :=
  [⟨"sch2", "partI/126EA", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"126G", .omitted⟩, ⟨"126H", .omitted⟩, ⟨"126I", .omitted⟩, ⟨"126J", .omitted⟩, ⟨"126K", .omitted⟩, ⟨"126L", .omitted⟩]⟩,
   ⟨"sch2", "partI/126M", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"126N", .omitted⟩, ⟨"126O", .omitted⟩, ⟨"128", .omitted⟩, ⟨"129", .omitted⟩, ⟨"130", .omitted⟩, ⟨"131", .omitted⟩]⟩,
   ⟨"sch2", "partI/132", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"132A", .omitted⟩]⟩,
   ⟨"sch2", "partI/132AA", .inForce, [⟨"132B", .omitted⟩]⟩,
   ⟨"sch2", "partI/132C", .inForce, [⟨"133", .omitted⟩, ⟨"133A", .omitted⟩, ⟨"134", .omitted⟩, ⟨"135", .omitted⟩, ⟨"137", .omitted⟩, ⟨"138", .omitted⟩]⟩,
   ⟨"sch2", "partI/139", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .omitted⟩]⟩,
   ⟨"sch2", "partI/140", .inForce, []⟩,
   ⟨"sch2", "partI/140A", .inForce, [⟨"141", .omitted⟩]⟩,
   ⟨"sch2", "partI/142", .inForce, [⟨"expl", .inForce⟩, ⟨"143", .omitted⟩]⟩,
   ⟨"sch2", "partI/145A", .inForce, [⟨"146", .omitted⟩]⟩,
   ⟨"sch2", "partI/147", .inForce, []⟩,
   ⟨"sch2", "partI/149", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"sch2", "partI/150", .inForce, []⟩,
   ⟨"sch2", "partI/151", .inForce, [⟨"prov", .inForce⟩, ⟨"152", .omitted⟩]⟩,
   ⟨"sch2", "partI/153", .inForce, []⟩,
   ⟨"sch2", "partII", .inForce, [⟨"1", .omitted⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"3A", .omitted⟩, ⟨"3B", .omitted⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩, ⟨"5A", .inForce⟩, ⟨"78", .inForce⟩, ⟨"78/prov", .inForce⟩, ⟨"5AA", .inForce⟩, ⟨"5AA/prov", .inForce⟩, ⟨"5AB", .inForce⟩, ⟨"5AB/prov", .inForce⟩, ⟨"5AC", .inForce⟩, ⟨"5AC/7", .omitted⟩, ⟨"5AC/8", .omitted⟩, ⟨"5AC/9", .omitted⟩, ⟨"5AC/9A", .omitted⟩, ⟨"9AA", .inForce⟩, ⟨"9AB", .inForce⟩, ⟨"9AB/9AC", .omitted⟩, ⟨"9AD", .inForce⟩, ⟨"9AD/i", .inForce⟩, ⟨"9AD/ii", .inForce⟩, ⟨"9AD/iii", .inForce⟩, ⟨"9AD/9B", .omitted⟩, ⟨"9AD/9C", .omitted⟩, ⟨"9AD/10", .omitted⟩, ⟨"9AD/11", .omitted⟩, ⟨"9AD/12", .omitted⟩, ⟨"9AD/13", .omitted⟩, ⟨"9AD/13A", .omitted⟩, ⟨"9AD/13B", .omitted⟩, ⟨"9AD/13C", .omitted⟩, ⟨"9AD/13D", .omitted⟩, ⟨"9AD/13E", .omitted⟩, ⟨"9AD/13F", .omitted⟩, ⟨"9AD/13G", .omitted⟩, ⟨"9AD/13H", .omitted⟩, ⟨"9AD/13HH", .omitted⟩, ⟨"9AD/13HHH", .omitted⟩, ⟨"9AD/14A", .omitted⟩, ⟨"9AD/14B", .omitted⟩, ⟨"9AD/14", .omitted⟩, ⟨"9AD/15", .omitted⟩, ⟨"9AD/16", .omitted⟩, ⟨"9AD/17", .omitted⟩, ⟨"9AD/18", .omitted⟩, ⟨"9AD/18A", .omitted⟩, ⟨"9AD/18B", .omitted⟩, ⟨"18C", .inForce⟩, ⟨"18C/prov", .inForce⟩, ⟨"18C/expl", .inForce⟩, ⟨"18C/19", .omitted⟩, ⟨"18C/20", .omitted⟩, ⟨"18C/21", .omitted⟩, ⟨"18C/22", .omitted⟩, ⟨"18C/23", .omitted⟩, ⟨"18C/24", .omitted⟩, ⟨"24A", .inForce⟩, ⟨"24A/24AA", .omitted⟩, ⟨"24A/24B", .omitted⟩, ⟨"24C", .inForce⟩, ⟨"24C/prov", .inForce⟩, ⟨"24C/24CA", .omitted⟩, ⟨"24CB", .inForce⟩, ⟨"24CB/prov", .inForce⟩, ⟨"24D", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/25", .omitted⟩, ⟨"14/26", .omitted⟩, ⟨"27", .inForce⟩, ⟨"27/28", .omitted⟩, ⟨"27/29", .omitted⟩, ⟨"27/30", .omitted⟩, ⟨"27/28B", .omitted⟩, ⟨"28C", .inForce⟩, ⟨"28D", .inForce⟩, ⟨"28D/prov", .inForce⟩, ⟨"28D/expl", .inForce⟩, ⟨"28E", .inForce⟩, ⟨"28F", .inForce⟩, ⟨"31", .inForce⟩]⟩,
   ⟨"sch2", "partII/5A", .inForce, []⟩,
   ⟨"sch2", "partII/78", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partII/5AA", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partII/5AB", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partII/5AC", .inForce, [⟨"7", .omitted⟩, ⟨"8", .omitted⟩, ⟨"9", .omitted⟩, ⟨"9A", .omitted⟩]⟩,
   ⟨"sch2", "partII/9AA", .inForce, []⟩,
   ⟨"sch2", "partII/9AB", .inForce, [⟨"9AC", .omitted⟩]⟩,
   ⟨"sch2", "partII/9AD", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"9B", .omitted⟩, ⟨"9C", .omitted⟩, ⟨"10", .omitted⟩, ⟨"11", .omitted⟩, ⟨"12", .omitted⟩, ⟨"13", .omitted⟩, ⟨"13A", .omitted⟩, ⟨"13B", .omitted⟩, ⟨"13C", .omitted⟩, ⟨"13D", .omitted⟩, ⟨"13E", .omitted⟩, ⟨"13F", .omitted⟩, ⟨"13G", .omitted⟩, ⟨"13H", .omitted⟩, ⟨"13HH", .omitted⟩, ⟨"13HHH", .omitted⟩, ⟨"14A", .omitted⟩, ⟨"14B", .omitted⟩, ⟨"14", .omitted⟩, ⟨"15", .omitted⟩, ⟨"16", .omitted⟩, ⟨"17", .omitted⟩, ⟨"18", .omitted⟩, ⟨"18A", .omitted⟩, ⟨"18B", .omitted⟩]⟩,
   ⟨"sch2", "partII/18C", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"19", .omitted⟩, ⟨"20", .omitted⟩, ⟨"21", .omitted⟩, ⟨"22", .omitted⟩, ⟨"23", .omitted⟩, ⟨"24", .omitted⟩]⟩,
   ⟨"sch2", "partII/24A", .inForce, [⟨"24AA", .omitted⟩, ⟨"24B", .omitted⟩]⟩,
   ⟨"sch2", "partII/24C", .inForce, [⟨"prov", .inForce⟩, ⟨"24CA", .omitted⟩]⟩,
   ⟨"sch2", "partII/24CB", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partII/24D", .inForce, []⟩,
   ⟨"sch2", "partII/1", .inForce, [⟨"2", .inForce⟩]⟩,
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
   ⟨"sch2", "partII/14", .inForce, [⟨"25", .omitted⟩, ⟨"26", .omitted⟩]⟩,
   ⟨"sch2", "partII/27", .inForce, [⟨"28", .omitted⟩, ⟨"29", .omitted⟩, ⟨"30", .omitted⟩, ⟨"28B", .omitted⟩]⟩,
   ⟨"sch2", "partII/28C", .inForce, []⟩,
   ⟨"sch2", "partII/28D", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"sch2", "partII/28E", .inForce, []⟩,
   ⟨"sch2", "partII/28F", .inForce, []⟩,
   ⟨"sch2", "partII/31", .inForce, []⟩]
def instr_334_sections_22 : List Section :=
  [⟨"sch2", "partIII", .inForce, [⟨"1", .omitted⟩, ⟨"1A", .omitted⟩, ⟨"1AA", .omitted⟩, ⟨"3A", .inForce⟩, ⟨"3A/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/5", .omitted⟩, ⟨"4/6", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"9/7", .omitted⟩, ⟨"9/8", .omitted⟩, ⟨"9/9", .omitted⟩, ⟨"9A", .inForce⟩, ⟨"9A/prov", .inForce⟩, ⟨"9B", .inForce⟩, ⟨"9B/prov", .inForce⟩, ⟨"9B/10", .omitted⟩, ⟨"9B/11", .omitted⟩, ⟨"9B/12", .omitted⟩, ⟨"9B/13", .omitted⟩, ⟨"9B/14", .omitted⟩, ⟨"9B/15", .omitted⟩, ⟨"9B/16", .omitted⟩, ⟨"17", .inForce⟩, ⟨"17/prov", .inForce⟩, ⟨"18", .inForce⟩, ⟨"18/i", .inForce⟩, ⟨"18/ii", .inForce⟩, ⟨"18/iii", .inForce⟩, ⟨"18/iv", .inForce⟩, ⟨"19", .inForce⟩, ⟨"19/expl", .inForce⟩, ⟨"19/prov", .inForce⟩, ⟨"19/20", .omitted⟩]⟩,
   ⟨"sch2", "partIII/3A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partIII/4", .inForce, [⟨"5", .omitted⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch2", "partIII/9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"7", .omitted⟩, ⟨"8", .omitted⟩, ⟨"9", .omitted⟩]⟩,
   ⟨"sch2", "partIII/9A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partIII/9B", .inForce, [⟨"prov", .inForce⟩, ⟨"10", .omitted⟩, ⟨"11", .omitted⟩, ⟨"12", .omitted⟩, ⟨"13", .omitted⟩, ⟨"14", .omitted⟩, ⟨"15", .omitted⟩, ⟨"16", .omitted⟩]⟩,
   ⟨"sch2", "partIII/17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partIII/18", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"sch2", "partIII/19", .inForce, [⟨"expl", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"20", .omitted⟩]⟩]
def instr_334_sections_23 : List Section :=
  [⟨"sch2", "partIV", .inForce, [⟨"1", .omitted⟩, ⟨"1A", .inForce⟩, ⟨"1A/2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"3/3A", .omitted⟩, ⟨"3/4", .omitted⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"9AA", .inForce⟩, ⟨"9AA/prov", .inForce⟩, ⟨"9AA/6", .omitted⟩, ⟨"9AA/7", .omitted⟩, ⟨"9AA/8", .omitted⟩, ⟨"9AA/9", .omitted⟩, ⟨"9AA/10", .omitted⟩, ⟨"9AA/10A", .omitted⟩, ⟨"9AA/11", .omitted⟩, ⟨"11A", .inForce⟩, ⟨"11A/i", .inForce⟩, ⟨"11A/ii", .inForce⟩, ⟨"11A/prov", .inForce⟩, ⟨"11A/expl", .inForce⟩, ⟨"11A/iii", .inForce⟩, ⟨"11A/iv", .omitted⟩, ⟨"11A/v", .inForce⟩, ⟨"11A/vi", .inForce⟩, ⟨"11A/vii", .inForce⟩, ⟨"11A/viii", .inForce⟩, ⟨"11A/xi", .inForce⟩, ⟨"11A/xii", .inForce⟩, ⟨"11A/xiii", .omitted⟩, ⟨"11A/xiv", .inForce⟩, ⟨"11A/xv", .omitted⟩, ⟨"11A/xvi", .inForce⟩, ⟨"11A/xvii", .inForce⟩, ⟨"11A/xviii", .inForce⟩, ⟨"11A/xix", .inForce⟩, ⟨"11A/xx", .inForce⟩, ⟨"11A/xxi", .inForce⟩, ⟨"11A/xxii", .inForce⟩, ⟨"11A/xxiii", .inForce⟩, ⟨"11A/xxiv", .inForce⟩, ⟨"11A/xxv", .inForce⟩, ⟨"11A/xxvi", .inForce⟩, ⟨"11A/xxvii", .inForce⟩, ⟨"11A/xxviii", .inForce⟩, ⟨"11A/xxix", .omitted⟩, ⟨"11A/xxx", .inForce⟩, ⟨"11A/xxxi", .inForce⟩, ⟨"11A/xxxii", .inForce⟩, ⟨"11A/xxxiii", .inForce⟩, ⟨"11A/xxxiv", .inForce⟩, ⟨"11A/xxxv", .inForce⟩, ⟨"11A/xxxvi", .inForce⟩, ⟨"11A/xxxvii", .inForce⟩, ⟨"11A/xxxviii", .inForce⟩, ⟨"11A/xxxix", .inForce⟩, ⟨"11A/xxxix/xl", .inForce⟩, ⟨"11A/xxxix/xli", .inForce⟩, ⟨"11A/xxxix/xlii", .omitted⟩, ⟨"11A/xxxix/xliii", .inForce⟩, ⟨"11A/xxxix/xliv", .inForce⟩, ⟨"11A/xxxix/xlv", .inForce⟩, ⟨"11A/xxxix/xlvi", .inForce⟩, ⟨"11B", .inForce⟩, ⟨"11C", .inForce⟩, ⟨"11D", .inForce⟩, ⟨"11E", .inForce⟩, ⟨"11E/12", .inForce⟩, ⟨"11E/12/a", .inForce⟩, ⟨"11E/12/b", .inForce⟩, ⟨"12A", .inForce⟩, ⟨"12B", .inForce⟩, ⟨"12BA", .inForce⟩, ⟨"12C", .inForce⟩, ⟨"12D", .inForce⟩, ⟨"12E", .inForce⟩, ⟨"12E/i", .inForce⟩, ⟨"12E/ii", .inForce⟩, ⟨"12E/iii", .inForce⟩, ⟨"12E/prov", .inForce⟩, ⟨"12E/12F", .omitted⟩, ⟨"12E/12G", .omitted⟩, ⟨"12H", .inForce⟩, ⟨"12H/a", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"12I", .inForce⟩, ⟨"12I/12J", .omitted⟩, ⟨"12K", .inForce⟩, ⟨"12K/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"12L", .inForce⟩, ⟨"12M", .inForce⟩, ⟨"12N", .inForce⟩, ⟨"12N/a", .inForce⟩, ⟨"7", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"17", .inForce⟩, ⟨"19", .inForce⟩, ⟨"21", .inForce⟩, ⟨"23", .inForce⟩, ⟨"40", .inForce⟩, ⟨"41", .inForce⟩, ⟨"51", .inForce⟩, ⟨"52", .inForce⟩, ⟨"53", .inForce⟩, ⟨"54", .inForce⟩, ⟨"55", .inForce⟩, ⟨"56", .inForce⟩, ⟨"60", .inForce⟩, ⟨"61", .inForce⟩, ⟨"62", .inForce⟩, ⟨"63", .inForce⟩, ⟨"64", .inForce⟩, ⟨"69", .inForce⟩, ⟨"75", .inForce⟩, ⟨"78", .inForce⟩, ⟨"80", .inForce⟩, ⟨"85", .inForce⟩, ⟨"86", .inForce⟩, ⟨"87", .inForce⟩, ⟨"96", .inForce⟩, ⟨"103", .inForce⟩, ⟨"110", .inForce⟩, ⟨"111", .inForce⟩, ⟨"113", .inForce⟩, ⟨"114", .inForce⟩, ⟨"115", .inForce⟩, ⟨"116", .inForce⟩, ⟨"117", .inForce⟩, ⟨"119", .inForce⟩, ⟨"120", .inForce⟩, ⟨"122", .inForce⟩, ⟨"122/b", .inForce⟩, ⟨"43", .inForce⟩, ⟨"45", .inForce⟩, ⟨"49", .inForce⟩, ⟨"68", .inForce⟩, ⟨"82", .inForce⟩, ⟨"84", .inForce⟩, ⟨"91", .inForce⟩, ⟨"93", .inForce⟩, ⟨"107", .inForce⟩, ⟨"107/i", .inForce⟩, ⟨"107/ii", .inForce⟩, ⟨"107/iii", .inForce⟩, ⟨"107/iv", .inForce⟩, ⟨"107/v", .inForce⟩, ⟨"12O", .inForce⟩, ⟨"12P", .inForce⟩, ⟨"12P/13", .omitted⟩, ⟨"12P/13A", .omitted⟩, ⟨"12P/14", .omitted⟩, ⟨"12P/15", .omitted⟩, ⟨"16", .inForce⟩, ⟨"16/prov", .inForce⟩, ⟨"16/16A", .omitted⟩, ⟨"16/17", .omitted⟩, ⟨"16/18", .omitted⟩, ⟨"19/20", .omitted⟩, ⟨"19/21", .omitted⟩, ⟨"19/22", .omitted⟩, ⟨"19/22A", .omitted⟩, ⟨"19/23", .omitted⟩, ⟨"19/24", .omitted⟩, ⟨"19/25", .omitted⟩, ⟨"19/26", .omitted⟩, ⟨"19/27", .omitted⟩, ⟨"19/28", .omitted⟩, ⟨"19/29", .omitted⟩, ⟨"19/30", .omitted⟩, ⟨"19/31", .omitted⟩, ⟨"19/31A", .omitted⟩, ⟨"19/31B", .omitted⟩, ⟨"19/32", .omitted⟩, ⟨"19/33", .omitted⟩, ⟨"19/34", .omitted⟩, ⟨"19/35", .omitted⟩, ⟨"19/36", .omitted⟩, ⟨"36A", .inForce⟩, ⟨"36B", .inForce⟩, ⟨"36C", .inForce⟩, ⟨"36D", .inForce⟩, ⟨"36E", .inForce⟩, ⟨"36E/37", .omitted⟩, ⟨"38", .inForce⟩, ⟨"38A", .inForce⟩, ⟨"38AA", .inForce⟩, ⟨"38AAA", .inForce⟩, ⟨"38AAA/38B", .omitted⟩, ⟨"38C", .inForce⟩, ⟨"38D", .inForce⟩, ⟨"38D/39", .omitted⟩, ⟨"38D/41", .omitted⟩, ⟨"38D/41A", .omitted⟩, ⟨"38D/41AA", .omitted⟩, ⟨"38D/41AAA", .omitted⟩, ⟨"38D/41B", .omitted⟩, ⟨"42", .inForce⟩, ⟨"42/42A", .omitted⟩, ⟨"42/43", .omitted⟩, ⟨"43A", .inForce⟩, ⟨"43B", .inForce⟩, ⟨"43C", .inForce⟩, ⟨"43D", .inForce⟩, ⟨"43D/prov", .inForce⟩, ⟨"43E", .inForce⟩, ⟨"43F", .inForce⟩, ⟨"43G", .inForce⟩, ⟨"43H", .inForce⟩, ⟨"43H/44", .omitted⟩, ⟨"45/prov", .inForce⟩, ⟨"45/a", .inForce⟩, ⟨"45/b", .inForce⟩, ⟨"45A", .inForce⟩, ⟨"45A/i", .inForce⟩, ⟨"45A/ii", .inForce⟩, ⟨"45A/iii", .inForce⟩, ⟨"45A/iv", .inForce⟩, ⟨"45A/v", .inForce⟩, ⟨"45A/expl", .inForce⟩, ⟨"45A/1", .inForce⟩, ⟨"45A/1/v", .inForce⟩, ⟨"45A/prov", .inForce⟩, ⟨"45A/1/b", .omitted⟩, ⟨"45A/1/c", .omitted⟩, ⟨"45B", .inForce⟩, ⟨"46", .inForce⟩, ⟨"46/46A", .omitted⟩, ⟨"46AA", .inForce⟩, ⟨"46AA/i", .inForce⟩, ⟨"46AA/ii", .inForce⟩, ⟨"46AA/iii", .inForce⟩, ⟨"46AA/iv", .inForce⟩, ⟨"46AA/prov", .inForce⟩, ⟨"46AA/v", .inForce⟩, ⟨"46AA/vi", .inForce⟩, ⟨"46AA/vii", .inForce⟩, ⟨"46AA/viii", .inForce⟩, ⟨"46AA/ix", .inForce⟩, ⟨"46AA/x", .inForce⟩, ⟨"46AA/x/a", .inForce⟩, ⟨"46AA/x/b", .inForce⟩, ⟨"46AA/x/c", .inForce⟩, ⟨"46AA/46B", .omitted⟩, ⟨"46AA/46C", .omitted⟩, ⟨"46AA/47", .omitted⟩, ⟨"47A", .inForce⟩, ⟨"47B", .inForce⟩, ⟨"47B/expl", .inForce⟩, ⟨"47C", .inForce⟩, ⟨"47D", .inForce⟩, ⟨"47D/48", .omitted⟩, ⟨"47D/49", .omitted⟩, ⟨"47D/50", .omitted⟩, ⟨"47D/51", .omitted⟩, ⟨"47D/52", .omitted⟩, ⟨"47D/53", .omitted⟩, ⟨"47D/54", .omitted⟩, ⟨"47D/55", .omitted⟩, ⟨"56/i", .inForce⟩, ⟨"56/ia", .inForce⟩, ⟨"56/ii", .inForce⟩, ⟨"56/iii", .inForce⟩, ⟨"56/iiia", .inForce⟩, ⟨"56/iv", .inForce⟩, ⟨"56/v", .inForce⟩, ⟨"56/vi", .inForce⟩, ⟨"56/vii", .inForce⟩, ⟨"56/viii", .inForce⟩, ⟨"56/ix", .inForce⟩, ⟨"56/x", .inForce⟩, ⟨"56/xi", .inForce⟩, ⟨"56/xii", .inForce⟩, ⟨"56/xiii", .inForce⟩, ⟨"56/xiv", .inForce⟩, ⟨"56/xv", .inForce⟩, ⟨"56/xvi", .inForce⟩, ⟨"56/xvii", .inForce⟩, ⟨"56/xviii", .inForce⟩, ⟨"56/xix", .inForce⟩, ⟨"56/xx", .inForce⟩, ⟨"56/56A", .omitted⟩, ⟨"56/56B", .omitted⟩, ⟨"56F", .inForce⟩, ⟨"56F/57", .omitted⟩, ⟨"56F/57A", .omitted⟩, ⟨"56F/58", .omitted⟩, ⟨"59", .inForce⟩, ⟨"59/i", .omitted⟩, ⟨"59/ii", .inForce⟩, ⟨"59/iii", .omitted⟩, ⟨"59/iv", .inForce⟩, ⟨"59/iv/a", .omitted⟩, ⟨"59/iv/b", .inForce⟩, ⟨"60A", .inForce⟩, ⟨"60A/a", .inForce⟩, ⟨"60A/b", .inForce⟩, ⟨"60AA", .inForce⟩, ⟨"60B", .inForce⟩, ⟨"60B/a", .inForce⟩, ⟨"60B/b", .inForce⟩, ⟨"60C", .inForce⟩, ⟨"60D", .inForce⟩, ⟨"60DA", .inForce⟩, ⟨"60DA/a", .inForce⟩, ⟨"60DA/b", .inForce⟩, ⟨"60DA/c", .inForce⟩, ⟨"60E", .inForce⟩, ⟨"60E/61", .omitted⟩, ⟨"60E/61A", .omitted⟩, ⟨"62/a", .inForce⟩, ⟨"62/b", .inForce⟩, ⟨"62/prov", .inForce⟩, ⟨"62/b/i", .inForce⟩, ⟨"62/b/ii", .inForce⟩, ⟨"62/b/iii", .inForce⟩, ⟨"62/b/iv", .inForce⟩, ⟨"62/b/v", .inForce⟩, ⟨"62/63", .omitted⟩, ⟨"62/64", .omitted⟩, ⟨"65", .inForce⟩, ⟨"66", .inForce⟩, ⟨"66/a", .inForce⟩, ⟨"66/b", .inForce⟩, ⟨"66/c", .inForce⟩, ⟨"66/d", .inForce⟩, ⟨"66/e", .inForce⟩, ⟨"67", .inForce⟩, ⟨"67A", .inForce⟩, ⟨"70", .inForce⟩, ⟨"71", .inForce⟩, ⟨"72", .inForce⟩, ⟨"72/72A", .omitted⟩, ⟨"72AA", .inForce⟩, ⟨"72AA/72B", .omitted⟩, ⟨"73", .inForce⟩, ⟨"74", .inForce⟩, ⟨"75/prov", .inForce⟩, ⟨"75/76", .omitted⟩, ⟨"77", .inForce⟩, ⟨"78/i", .inForce⟩, ⟨"78/ii", .inForce⟩, ⟨"78/79", .omitted⟩, ⟨"79A", .inForce⟩, ⟨"79A/80", .omitted⟩, ⟨"79A/81", .omitted⟩, ⟨"79A/81A", .omitted⟩, ⟨"79A/82", .omitted⟩, ⟨"79A/83", .omitted⟩, ⟨"79A/84", .omitted⟩, ⟨"79A/85", .omitted⟩, ⟨"79A/86", .omitted⟩, ⟨"79A/87", .omitted⟩, ⟨"79A/88", .omitted⟩, ⟨"79A/89", .omitted⟩, ⟨"79A/90", .omitted⟩, ⟨"91/i", .inForce⟩, ⟨"91/ii", .inForce⟩, ⟨"91/iii", .inForce⟩, ⟨"91/iv", .inForce⟩, ⟨"91/v", .inForce⟩, ⟨"91/vi", .inForce⟩, ⟨"91/vii", .inForce⟩, ⟨"91/viii", .inForce⟩, ⟨"91/ix", .inForce⟩, ⟨"91/x", .inForce⟩, ⟨"91/xi", .inForce⟩, ⟨"91/xii", .inForce⟩, ⟨"91/xiv", .inForce⟩, ⟨"91/xv", .inForce⟩, ⟨"91/xvi", .inForce⟩, ⟨"91/xvii", .inForce⟩, ⟨"91/xviii", .inForce⟩, ⟨"91/xix", .inForce⟩, ⟨"91/xiii", .inForce⟩, ⟨"92", .inForce⟩, ⟨"93/94", .omitted⟩, ⟨"95", .inForce⟩, ⟨"95A", .inForce⟩, ⟨"97", .inForce⟩, ⟨"97A", .inForce⟩, ⟨"98", .inForce⟩, ⟨"98/prov", .inForce⟩, ⟨"99", .inForce⟩, ⟨"99/100", .omitted⟩, ⟨"99/101", .omitted⟩, ⟨"99/101A", .omitted⟩, ⟨"99/101AA", .omitted⟩, ⟨"102", .inForce⟩, ⟨"102A", .inForce⟩, ⟨"104", .inForce⟩, ⟨"104A", .inForce⟩, ⟨"104A/a", .inForce⟩, ⟨"104A/b", .inForce⟩, ⟨"104A/c", .inForce⟩, ⟨"104A/prov", .inForce⟩, ⟨"104B", .inForce⟩, ⟨"104B/105", .omitted⟩, ⟨"105A", .inForce⟩, ⟨"105A/prov", .inForce⟩, ⟨"105A/106", .omitted⟩, ⟨"108", .inForce⟩, ⟨"108/109", .omitted⟩, ⟨"109A", .inForce⟩, ⟨"111A", .inForce⟩, ⟨"111AB", .inForce⟩, ⟨"111AC", .inForce⟩, ⟨"111AC/112", .omitted⟩, ⟨"111AC/112A", .omitted⟩, ⟨"114A", .inForce⟩, ⟨"114A/prov", .inForce⟩, ⟨"114A/a", .inForce⟩, ⟨"114A/b", .inForce⟩, ⟨"114A/c", .inForce⟩, ⟨"114A/d", .inForce⟩, ⟨"114A/e", .inForce⟩, ⟨"115/expl", .inForce⟩, ⟨"116/117", .omitted⟩, ⟨"118", .inForce⟩, ⟨"120/prov", .inForce⟩, ⟨"121", .inForce⟩, ⟨"123", .inForce⟩, ⟨"124", .inForce⟩]⟩]
def instr_334_sections_24 : List Section :=
  [⟨"sch2", "partIV/1A", .inForce, [⟨"2", .omitted⟩]⟩,
   ⟨"sch2", "partIV/3", .inForce, [⟨"3A", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"sch2", "partIV/4A", .inForce, []⟩,
   ⟨"sch2", "partIV/5", .inForce, [⟨"i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch2", "partIV/9AA", .inForce, [⟨"prov", .inForce⟩, ⟨"6", .omitted⟩, ⟨"7", .omitted⟩, ⟨"8", .omitted⟩, ⟨"9", .omitted⟩, ⟨"10", .omitted⟩, ⟨"10A", .omitted⟩, ⟨"11", .omitted⟩]⟩,
   ⟨"sch2", "partIV/11A", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .omitted⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .omitted⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .omitted⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .omitted⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"xxxix/xl", .inForce⟩, ⟨"xxxix/xli", .inForce⟩, ⟨"xxxix/xlii", .omitted⟩, ⟨"xxxix/xliii", .inForce⟩, ⟨"xxxix/xliv", .inForce⟩, ⟨"xxxix/xlv", .inForce⟩, ⟨"xxxix/xlvi", .inForce⟩]⟩,
   ⟨"sch2", "partIV/11B", .inForce, []⟩,
   ⟨"sch2", "partIV/11C", .inForce, []⟩,
   ⟨"sch2", "partIV/11D", .inForce, []⟩,
   ⟨"sch2", "partIV/11E", .inForce, [⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩]⟩,
   ⟨"sch2", "partIV/12A", .inForce, []⟩,
   ⟨"sch2", "partIV/12B", .inForce, []⟩,
   ⟨"sch2", "partIV/12BA", .inForce, []⟩,
   ⟨"sch2", "partIV/12C", .inForce, []⟩,
   ⟨"sch2", "partIV/12D", .inForce, []⟩,
   ⟨"sch2", "partIV/12E", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"12F", .omitted⟩, ⟨"12G", .omitted⟩]⟩,
   ⟨"sch2", "partIV/12H", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch2", "partIV/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIV/1", .inForce, []⟩,
   ⟨"sch2", "partIV/2", .inForce, []⟩,
   ⟨"sch2", "partIV/3", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "partIV/12I", .inForce, [⟨"12J", .omitted⟩]⟩,
   ⟨"sch2", "partIV/12K", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch2", "partIV/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIV/1", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "partIV/12L", .inForce, []⟩,
   ⟨"sch2", "partIV/12M", .inForce, []⟩,
   ⟨"sch2", "partIV/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIV/1", .inForce, []⟩,
   ⟨"sch2", "partIV/2", .inForce, []⟩,
   ⟨"sch2", "partIV/3", .inForce, []⟩,
   ⟨"sch2", "partIV/12N", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch2", "partIV/5", .inForce, []⟩,
   ⟨"sch2", "partIV/7", .inForce, []⟩,
   ⟨"sch2", "partIV/13", .inForce, []⟩,
   ⟨"sch2", "partIV/14", .inForce, []⟩,
   ⟨"sch2", "partIV/15", .inForce, []⟩,
   ⟨"sch2", "partIV/17", .inForce, []⟩,
   ⟨"sch2", "partIV/19", .inForce, []⟩,
   ⟨"sch2", "partIV/21", .inForce, []⟩,
   ⟨"sch2", "partIV/23", .inForce, []⟩,
   ⟨"sch2", "partIV/40", .inForce, []⟩,
   ⟨"sch2", "partIV/41", .inForce, []⟩,
   ⟨"sch2", "partIV/51", .inForce, []⟩,
   ⟨"sch2", "partIV/52", .inForce, []⟩,
   ⟨"sch2", "partIV/53", .inForce, []⟩,
   ⟨"sch2", "partIV/54", .inForce, []⟩,
   ⟨"sch2", "partIV/55", .inForce, []⟩,
   ⟨"sch2", "partIV/56", .inForce, []⟩,
   ⟨"sch2", "partIV/60", .inForce, []⟩,
   ⟨"sch2", "partIV/61", .inForce, []⟩,
   ⟨"sch2", "partIV/62", .inForce, []⟩,
   ⟨"sch2", "partIV/63", .inForce, []⟩,
   ⟨"sch2", "partIV/64", .inForce, []⟩,
   ⟨"sch2", "partIV/69", .inForce, []⟩,
   ⟨"sch2", "partIV/75", .inForce, []⟩,
   ⟨"sch2", "partIV/78", .inForce, []⟩,
   ⟨"sch2", "partIV/80", .inForce, []⟩,
   ⟨"sch2", "partIV/85", .inForce, []⟩,
   ⟨"sch2", "partIV/86", .inForce, []⟩,
   ⟨"sch2", "partIV/87", .inForce, []⟩,
   ⟨"sch2", "partIV/96", .inForce, []⟩,
   ⟨"sch2", "partIV/103", .inForce, []⟩,
   ⟨"sch2", "partIV/110", .inForce, []⟩,
   ⟨"sch2", "partIV/111", .inForce, []⟩,
   ⟨"sch2", "partIV/113", .inForce, []⟩,
   ⟨"sch2", "partIV/114", .inForce, []⟩,
   ⟨"sch2", "partIV/115", .inForce, []⟩,
   ⟨"sch2", "partIV/116", .inForce, []⟩,
   ⟨"sch2", "partIV/117", .inForce, []⟩,
   ⟨"sch2", "partIV/119", .inForce, []⟩,
   ⟨"sch2", "partIV/120", .inForce, []⟩,
   ⟨"sch2", "partIV/122", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "partIV/1", .inForce, []⟩,
   ⟨"sch2", "partIV/3", .inForce, []⟩,
   ⟨"sch2", "partIV/14", .inForce, []⟩,
   ⟨"sch2", "partIV/43", .inForce, []⟩,
   ⟨"sch2", "partIV/45", .inForce, []⟩,
   ⟨"sch2", "partIV/49", .inForce, []⟩,
   ⟨"sch2", "partIV/52", .inForce, []⟩,
   ⟨"sch2", "partIV/68", .inForce, []⟩,
   ⟨"sch2", "partIV/75", .inForce, []⟩,
   ⟨"sch2", "partIV/82", .inForce, []⟩,
   ⟨"sch2", "partIV/84", .inForce, []⟩,
   ⟨"sch2", "partIV/91", .inForce, []⟩,
   ⟨"sch2", "partIV/93", .inForce, []⟩,
   ⟨"sch2", "partIV/107", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch2", "partIV/12O", .inForce, []⟩,
   ⟨"sch2", "partIV/12P", .inForce, [⟨"13", .omitted⟩, ⟨"13A", .omitted⟩, ⟨"14", .omitted⟩, ⟨"15", .omitted⟩]⟩,
   ⟨"sch2", "partIV/16", .inForce, [⟨"prov", .inForce⟩, ⟨"16A", .omitted⟩, ⟨"17", .omitted⟩, ⟨"18", .omitted⟩]⟩,
   ⟨"sch2", "partIV/19", .inForce, [⟨"20", .omitted⟩, ⟨"21", .omitted⟩, ⟨"22", .omitted⟩, ⟨"22A", .omitted⟩, ⟨"23", .omitted⟩, ⟨"24", .omitted⟩, ⟨"25", .omitted⟩, ⟨"26", .omitted⟩, ⟨"27", .omitted⟩, ⟨"28", .omitted⟩, ⟨"29", .omitted⟩, ⟨"30", .omitted⟩, ⟨"31", .omitted⟩, ⟨"31A", .omitted⟩, ⟨"31B", .omitted⟩, ⟨"32", .omitted⟩, ⟨"33", .omitted⟩, ⟨"34", .omitted⟩, ⟨"35", .omitted⟩, ⟨"36", .omitted⟩]⟩,
   ⟨"sch2", "partIV/36A", .inForce, []⟩,
   ⟨"sch2", "partIV/36B", .inForce, []⟩,
   ⟨"sch2", "partIV/36C", .inForce, []⟩,
   ⟨"sch2", "partIV/36D", .inForce, []⟩,
   ⟨"sch2", "partIV/36E", .inForce, [⟨"37", .omitted⟩]⟩,
   ⟨"sch2", "partIV/38", .inForce, []⟩,
   ⟨"sch2", "partIV/38A", .inForce, []⟩,
   ⟨"sch2", "partIV/38AA", .inForce, []⟩,
   ⟨"sch2", "partIV/38AAA", .inForce, [⟨"38B", .omitted⟩]⟩,
   ⟨"sch2", "partIV/38C", .inForce, []⟩,
   ⟨"sch2", "partIV/38D", .inForce, [⟨"39", .omitted⟩, ⟨"41", .omitted⟩, ⟨"41A", .omitted⟩, ⟨"41AA", .omitted⟩, ⟨"41AAA", .omitted⟩, ⟨"41B", .omitted⟩]⟩,
   ⟨"sch2", "partIV/42", .inForce, [⟨"42A", .omitted⟩, ⟨"43", .omitted⟩]⟩,
   ⟨"sch2", "partIV/43A", .inForce, []⟩,
   ⟨"sch2", "partIV/43B", .inForce, []⟩,
   ⟨"sch2", "partIV/43C", .inForce, []⟩,
   ⟨"sch2", "partIV/43D", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partIV/43E", .inForce, []⟩,
   ⟨"sch2", "partIV/43F", .inForce, []⟩,
   ⟨"sch2", "partIV/43G", .inForce, []⟩,
   ⟨"sch2", "partIV/43H", .inForce, [⟨"44", .omitted⟩]⟩,
   ⟨"sch2", "partIV/45", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_334_sections_25 : List Section :=
  [⟨"sch2", "partIV/45A", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/b", .omitted⟩, ⟨"1/c", .omitted⟩]⟩,
   ⟨"sch2", "partIV/45B", .inForce, []⟩,
   ⟨"sch2", "partIV/46", .inForce, [⟨"46A", .omitted⟩]⟩,
   ⟨"sch2", "partIV/46AA", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"x/a", .inForce⟩, ⟨"x/b", .inForce⟩, ⟨"x/c", .inForce⟩, ⟨"46B", .omitted⟩, ⟨"46C", .omitted⟩, ⟨"47", .omitted⟩]⟩,
   ⟨"sch2", "partIV/47A", .inForce, []⟩,
   ⟨"sch2", "partIV/47B", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch2", "partIV/47C", .inForce, []⟩,
   ⟨"sch2", "partIV/47D", .inForce, [⟨"48", .omitted⟩, ⟨"49", .omitted⟩, ⟨"50", .omitted⟩, ⟨"51", .omitted⟩, ⟨"52", .omitted⟩, ⟨"53", .omitted⟩, ⟨"54", .omitted⟩, ⟨"55", .omitted⟩]⟩,
   ⟨"sch2", "partIV/56", .inForce, [⟨"i", .inForce⟩, ⟨"ia", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iiia", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"56A", .omitted⟩, ⟨"56B", .omitted⟩]⟩,
   ⟨"sch2", "partIV/56F", .inForce, [⟨"57", .omitted⟩, ⟨"57A", .omitted⟩, ⟨"58", .omitted⟩]⟩,
   ⟨"sch2", "partIV/59", .inForce, [⟨"i", .omitted⟩, ⟨"ii", .inForce⟩, ⟨"iii", .omitted⟩, ⟨"iv", .inForce⟩, ⟨"iv/a", .omitted⟩, ⟨"iv/b", .inForce⟩]⟩,
   ⟨"sch2", "partIV/60", .inForce, []⟩,
   ⟨"sch2", "partIV/60A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "partIV/60AA", .inForce, []⟩,
   ⟨"sch2", "partIV/60B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "partIV/60C", .inForce, []⟩,
   ⟨"sch2", "partIV/60D", .inForce, []⟩,
   ⟨"sch2", "partIV/60DA", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch2", "partIV/60E", .inForce, [⟨"61", .omitted⟩, ⟨"61A", .omitted⟩]⟩,
   ⟨"sch2", "partIV/62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"63", .omitted⟩, ⟨"64", .omitted⟩]⟩,
   ⟨"sch2", "partIV/65", .inForce, []⟩,
   ⟨"sch2", "partIV/66", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch2", "partIV/67", .inForce, []⟩,
   ⟨"sch2", "partIV/67A", .inForce, []⟩,
   ⟨"sch2", "partIV/68", .inForce, []⟩,
   ⟨"sch2", "partIV/69", .inForce, []⟩,
   ⟨"sch2", "partIV/70", .inForce, []⟩,
   ⟨"sch2", "partIV/71", .inForce, []⟩,
   ⟨"sch2", "partIV/72", .inForce, [⟨"72A", .omitted⟩]⟩,
   ⟨"sch2", "partIV/72AA", .inForce, [⟨"72B", .omitted⟩]⟩,
   ⟨"sch2", "partIV/73", .inForce, []⟩,
   ⟨"sch2", "partIV/74", .inForce, []⟩,
   ⟨"sch2", "partIV/75", .inForce, [⟨"prov", .inForce⟩, ⟨"76", .omitted⟩]⟩,
   ⟨"sch2", "partIV/77", .inForce, []⟩,
   ⟨"sch2", "partIV/78", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"79", .omitted⟩]⟩,
   ⟨"sch2", "partIV/79A", .inForce, [⟨"80", .omitted⟩, ⟨"81", .omitted⟩, ⟨"81A", .omitted⟩, ⟨"82", .omitted⟩, ⟨"83", .omitted⟩, ⟨"84", .omitted⟩, ⟨"85", .omitted⟩, ⟨"86", .omitted⟩, ⟨"87", .omitted⟩, ⟨"88", .omitted⟩, ⟨"89", .omitted⟩, ⟨"90", .omitted⟩]⟩,
   ⟨"sch2", "partIV/91", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xiii", .inForce⟩]⟩,
   ⟨"sch2", "partIV/92", .inForce, []⟩,
   ⟨"sch2", "partIV/93", .inForce, [⟨"94", .omitted⟩]⟩,
   ⟨"sch2", "partIV/95", .inForce, []⟩,
   ⟨"sch2", "partIV/95A", .inForce, []⟩,
   ⟨"sch2", "partIV/96", .inForce, []⟩,
   ⟨"sch2", "partIV/97", .inForce, []⟩,
   ⟨"sch2", "partIV/97A", .inForce, []⟩,
   ⟨"sch2", "partIV/98", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partIV/99", .inForce, [⟨"100", .omitted⟩, ⟨"101", .omitted⟩, ⟨"101A", .omitted⟩, ⟨"101AA", .omitted⟩]⟩,
   ⟨"sch2", "partIV/102", .inForce, []⟩,
   ⟨"sch2", "partIV/102A", .inForce, []⟩,
   ⟨"sch2", "partIV/103", .inForce, []⟩,
   ⟨"sch2", "partIV/104", .inForce, []⟩,
   ⟨"sch2", "partIV/104A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partIV/104B", .inForce, [⟨"105", .omitted⟩]⟩,
   ⟨"sch2", "partIV/105A", .inForce, [⟨"prov", .inForce⟩, ⟨"106", .omitted⟩]⟩,
   ⟨"sch2", "partIV/107", .inForce, []⟩,
   ⟨"sch2", "partIV/108", .inForce, [⟨"109", .omitted⟩]⟩,
   ⟨"sch2", "partIV/109A", .inForce, []⟩,
   ⟨"sch2", "partIV/110", .inForce, []⟩,
   ⟨"sch2", "partIV/111", .inForce, []⟩,
   ⟨"sch2", "partIV/111A", .inForce, []⟩,
   ⟨"sch2", "partIV/111AB", .inForce, []⟩,
   ⟨"sch2", "partIV/111AC", .inForce, [⟨"112", .omitted⟩, ⟨"112A", .omitted⟩]⟩,
   ⟨"sch2", "partIV/113", .inForce, []⟩,
   ⟨"sch2", "partIV/114", .inForce, []⟩,
   ⟨"sch2", "partIV/114A", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch2", "partIV/115", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch2", "partIV/116", .inForce, [⟨"117", .omitted⟩]⟩,
   ⟨"sch2", "partIV/118", .inForce, []⟩,
   ⟨"sch2", "partIV/119", .inForce, []⟩,
   ⟨"sch2", "partIV/120", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "partIV/121", .inForce, []⟩,
   ⟨"sch2", "partIV/122", .inForce, []⟩,
   ⟨"sch2", "partIV/123", .inForce, []⟩,
   ⟨"sch2", "partIV/124", .inForce, []⟩,
   ⟨"sch3", "partI", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch3", "partI/b", .inForce, []⟩,
   ⟨"sch3", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch3", "partII/1", .inForce, []⟩,
   ⟨"sch3", "partII/2", .inForce, []⟩,
   ⟨"sch3", "partIII", .inForce, []⟩,
   ⟨"sch4", "1", .inForce, []⟩,
   ⟨"sch4", "2", .inForce, []⟩]
def instr_334_sections_26 : List Section :=
  [⟨"sch4", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch4", "6", .inForce, []⟩,
   ⟨"sch4", "6B", .inForce, [⟨"6C", .inForce⟩]⟩,
   ⟨"sch4", "6D", .inForce, []⟩,
   ⟨"sch4", "6DA", .inForce, [⟨"6DB", .inForce⟩]⟩,
   ⟨"sch4", "6E", .inForce, []⟩,
   ⟨"sch4", "7", .inForce, []⟩,
   ⟨"sch5", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"4/1", .inForce⟩, ⟨"4/2", .inForce⟩, ⟨"4/3", .inForce⟩, ⟨"4/4", .inForce⟩, ⟨"4/4A", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"4AA", .inForce⟩, ⟨"4AB", .inForce⟩, ⟨"4AC", .inForce⟩]⟩,
   ⟨"sch5", "partI/1", .inForce, []⟩,
   ⟨"sch5", "partI/2", .inForce, []⟩,
   ⟨"sch5", "partI/3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch5", "partI/4", .inForce, []⟩,
   ⟨"sch5", "partI/5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch5", "partI/6", .inForce, []⟩,
   ⟨"sch5", "partI/7", .inForce, []⟩,
   ⟨"sch5", "partI/8", .inForce, []⟩,
   ⟨"sch5", "partI/3", .inForce, []⟩,
   ⟨"sch5", "partI/4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch5", "partI/4A", .inForce, []⟩,
   ⟨"sch5", "partI/4AA", .inForce, []⟩,
   ⟨"sch5", "partI/4AB", .inForce, []⟩,
   ⟨"sch5", "partI/4AC", .inForce, []⟩,
   ⟨"sch5", "partI/5", .inForce, []⟩,
   ⟨"sch5", "partI/6", .inForce, []⟩,
   ⟨"sch5", "partI/1", .inForce, []⟩,
   ⟨"sch5", "partI/2", .inForce, []⟩,
   ⟨"sch5", "partI/3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch5", "partI/4", .inForce, []⟩,
   ⟨"sch5", "partI/5", .inForce, []⟩,
   ⟨"sch5", "partI/6", .inForce, []⟩,
   ⟨"sch5", "partI/7", .inForce, []⟩,
   ⟨"sch5", "partI/8", .inForce, []⟩,
   ⟨"sch5", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/1", .inForce⟩, ⟨"2/2", .inForce⟩, ⟨"2/3", .inForce⟩, ⟨"2/4", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/1", .inForce⟩, ⟨"3/2", .inForce⟩, ⟨"3/3", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch5", "partII/1", .inForce, []⟩,
   ⟨"sch5", "partII/2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch5", "partII/2A", .inForce, []⟩,
   ⟨"sch5", "partII/3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch5", "partII/5", .inForce, []⟩,
   ⟨"sch5", "partII/6", .inForce, []⟩,
   ⟨"sch5", "partII/1", .inForce, []⟩,
   ⟨"sch5", "partII/2", .inForce, []⟩,
   ⟨"sch6", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"1/1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"2/1", .inForce⟩, ⟨"2/1/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/1/b", .inForce⟩, ⟨"2/1/c", .inForce⟩, ⟨"2/1/c/i", .inForce⟩, ⟨"2/1/c/ii", .inForce⟩, ⟨"2/1/d", .inForce⟩, ⟨"2/1/e", .inForce⟩, ⟨"2/1/f", .inForce⟩, ⟨"2/1/g", .inForce⟩, ⟨"2/1/g/i", .inForce⟩, ⟨"2/1/g/ii", .inForce⟩, ⟨"2/1/g/iii", .inForce⟩, ⟨"2/1/h", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4/1", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/1", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/1", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/1", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/1", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"13/d", .inForce⟩, ⟨"13/e", .inForce⟩, ⟨"13/f", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/a", .inForce⟩, ⟨"14/def:accumulated balance due to an employee", .inForce⟩, ⟨"14/b", .inForce⟩, ⟨"14/c", .inForce⟩, ⟨"14/def:balance to the credit of an employee", .inForce⟩, ⟨"14/d", .inForce⟩, ⟨"14/def:contribution", .inForce⟩, ⟨"14/e", .inForce⟩, ⟨"14/def:employee", .inForce⟩, ⟨"14/f", .inForce⟩, ⟨"14/def:employer", .inForce⟩, ⟨"14/g", .inForce⟩, ⟨"14/def:regulations of fund", .inForce⟩, ⟨"14/h", .inForce⟩, ⟨"14/def:salary", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"sch6", "partI/1", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partI/2", .inForce, []⟩,
   ⟨"sch6", "partI/3", .inForce, []⟩,
   ⟨"sch6", "partI/4", .inForce, []⟩,
   ⟨"sch6", "partI/5", .inForce, []⟩,
   ⟨"sch6", "partI/2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/g/i", .inForce⟩, ⟨"1/g/ii", .inForce⟩, ⟨"1/g/iii", .inForce⟩, ⟨"1/h", .inForce⟩]⟩,
   ⟨"sch6", "partI/3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch6", "partI/4", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partI/2", .inForce, []⟩,
   ⟨"sch6", "partI/5", .inForce, []⟩,
   ⟨"sch6", "partI/6", .inForce, []⟩,
   ⟨"sch6", "partI/7", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partI/2", .inForce, []⟩,
   ⟨"sch6", "partI/3", .inForce, []⟩,
   ⟨"sch6", "partI/4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch6", "partI/5", .inForce, []⟩,
   ⟨"sch6", "partI/8", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partI/2", .inForce, []⟩,
   ⟨"sch6", "partI/9", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partI/2", .inForce, []⟩,
   ⟨"sch6", "partI/10", .inForce, []⟩,
   ⟨"sch6", "partI/11", .inForce, []⟩,
   ⟨"sch6", "partI/12", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partI/2", .inForce, []⟩,
   ⟨"sch6", "partI/3", .inForce, []⟩,
   ⟨"sch6", "partI/13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch6", "partI/14", .inForce, [⟨"a", .inForce⟩, ⟨"def:accumulated balance due to an employee", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:balance to the credit of an employee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:contribution", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:regulations of fund", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:salary", .inForce⟩]⟩,
   ⟨"sch6", "partI/15", .inForce, []⟩]
def instr_334_sections_27 : List Section :=
  [⟨"sch6", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"1/1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3/1", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/1", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/1", .inForce⟩, ⟨"11/1/a", .inForce⟩, ⟨"11/1/b", .inForce⟩, ⟨"11/1/c", .inForce⟩, ⟨"11/1/d", .inForce⟩, ⟨"11/1/e", .inForce⟩, ⟨"11/1/f", .inForce⟩, ⟨"11/1/g", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"sch6", "partII/1", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partII/2", .inForce, []⟩,
   ⟨"sch6", "partII/3", .inForce, []⟩,
   ⟨"sch6", "partII/2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch6", "partII/3", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partII/2", .inForce, []⟩,
   ⟨"sch6", "partII/4", .inForce, []⟩,
   ⟨"sch6", "partII/5", .inForce, []⟩,
   ⟨"sch6", "partII/6", .inForce, []⟩,
   ⟨"sch6", "partII/7", .inForce, []⟩,
   ⟨"sch6", "partII/8", .inForce, []⟩,
   ⟨"sch6", "partII/9", .inForce, []⟩,
   ⟨"sch6", "partII/10", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partII/2", .inForce, []⟩,
   ⟨"sch6", "partII/3", .inForce, []⟩,
   ⟨"sch6", "partII/11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩]⟩,
   ⟨"sch6", "partII/12", .inForce, []⟩,
   ⟨"sch6", "partIII", .inForce, [⟨"1", .inForce⟩, ⟨"1/1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3/1", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/1", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/1", .inForce⟩, ⟨"10/1/a", .inForce⟩, ⟨"10/1/b", .inForce⟩, ⟨"10/1/c", .inForce⟩, ⟨"10/1/d", .inForce⟩, ⟨"10/1/e", .inForce⟩, ⟨"10/1/f", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"sch6", "partIII/1", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partIII/2", .inForce, []⟩,
   ⟨"sch6", "partIII/3", .inForce, []⟩,
   ⟨"sch6", "partIII/2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch6", "partIII/3", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partIII/2", .inForce, []⟩,
   ⟨"sch6", "partIII/4", .inForce, []⟩,
   ⟨"sch6", "partIII/5", .inForce, []⟩,
   ⟨"sch6", "partIII/6", .inForce, []⟩,
   ⟨"sch6", "partIII/7", .inForce, []⟩,
   ⟨"sch6", "partIII/8", .inForce, []⟩,
   ⟨"sch6", "partIII/9", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "partIII/2", .inForce, []⟩,
   ⟨"sch6", "partIII/3", .inForce, []⟩,
   ⟨"sch6", "partIII/10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"sch6", "partIII/11", .inForce, []⟩,
   ⟨"sch7", "1", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"aa/i", .inForce⟩, ⟨"aa/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"d", .inForce⟩, ⟨"da", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"xxxx", .inForce⟩, ⟨"xxxx/i", .inForce⟩, ⟨"xxxx/ii", .inForce⟩, ⟨"xxxx/iii", .inForce⟩, ⟨"xxxx/iv", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"sch7", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch7", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch7", "3A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch7", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"sch7", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch7", "6", .inForce, []⟩,
   ⟨"sch7", "6C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"6A/i", .inForce⟩, ⟨"6A/ii", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch7", "7A", .inForce, [⟨"7B", .inForce⟩, ⟨"7C", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"7CA", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"7CB", .inForce⟩]⟩,
   ⟨"sch7", "7D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch7", "7E", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch7", "7F", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch7", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch7", "8A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch7", "9", .inForce, []⟩,
   ⟨"sch7", "10", .inForce, []⟩,
   ⟨"sch8", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"sch8", "2", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch8", "3", .inForce, []⟩,
   ⟨"sch8", "4", .inForce, []⟩,
   ⟨"sch8", "4A", .inForce, []⟩,
   ⟨"sch8", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch8", "7", .inForce, []⟩]
def instr_334_sections_28 : List Section :=
  [⟨"sch9", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch9", "partI/1", .inForce, []⟩,
   ⟨"sch9", "partI/2", .inForce, []⟩,
   ⟨"sch9", "partI/3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch9", "partI/4", .inForce, []⟩,
   ⟨"sch9", "partI/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "partI/5", .inForce, []⟩,
   ⟨"sch9", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch9", "partII/1", .inForce, []⟩,
   ⟨"sch9", "partII/2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch9", "partII/3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch9", "partII/4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch9", "partII/5", .inForce, []⟩,
   ⟨"sch9", "partII/6", .inForce, []⟩,
   ⟨"sch9", "partIII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/expl", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩]⟩,
   ⟨"sch9", "partIII/1", .inForce, []⟩,
   ⟨"sch9", "partIII/2", .inForce, []⟩,
   ⟨"sch9", "partIII/3", .inForce, []⟩,
   ⟨"sch9", "partIII/4", .inForce, []⟩,
   ⟨"sch9", "partIII/5", .inForce, []⟩,
   ⟨"sch9", "partIII/1", .inForce, []⟩,
   ⟨"sch9", "partIII/6", .inForce, []⟩,
   ⟨"sch9", "partIII/7", .inForce, []⟩,
   ⟨"sch9", "partIII/8", .inForce, []⟩,
   ⟨"sch9", "partIII/9", .inForce, []⟩,
   ⟨"sch9", "partIII/10", .inForce, []⟩,
   ⟨"sch9", "partIII/11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"sch9", "partIII/12", .inForce, []⟩,
   ⟨"sch9", "partIII/13", .inForce, []⟩,
   ⟨"sch9", "partIII/14", .inForce, []⟩,
   ⟨"sch9", "partIII/15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch9", "partIII/16", .inForce, []⟩,
   ⟨"sch9", "partIII/17", .inForce, []⟩,
   ⟨"sch9", "partIII/1", .inForce, []⟩,
   ⟨"sch9", "partIII/2", .inForce, []⟩,
   ⟨"sch9", "partIII/3", .inForce, []⟩,
   ⟨"sch9", "partIII/4", .inForce, []⟩,
   ⟨"sch9", "partIII/5", .inForce, []⟩,
   ⟨"sch9", "partIII/6", .inForce, []⟩,
   ⟨"sch10", "1", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch10", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch10", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch10", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch10", "5", .inForce, []⟩,
   ⟨"sch10", "6", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch10", "7", .inForce, []⟩,
   ⟨"sch10", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch10", "9", .inForce, []⟩,
   ⟨"sch10", "10", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/ba", .inForce⟩, ⟨"2A/bb", .inForce⟩, ⟨"2A/c", .inForce⟩, ⟨"2A/ca", .inForce⟩, ⟨"2A/d", .inForce⟩, ⟨"2A/e", .omitted⟩, ⟨"2A/f", .omitted⟩, ⟨"2A/g", .inForce⟩, ⟨"2A/ga", .inForce⟩, ⟨"2A/h", .inForce⟩, ⟨"2A/ha", .inForce⟩, ⟨"2A/ha/i", .inForce⟩, ⟨"2A/j", .omitted⟩, ⟨"2A/k", .inForce⟩, ⟨"2A/l", .inForce⟩, ⟨"2A/m", .omitted⟩, ⟨"2A/n", .inForce⟩, ⟨"2A/o", .inForce⟩, ⟨"2A/p", .omitted⟩, ⟨"2A/q", .inForce⟩, ⟨"2A/r", .omitted⟩, ⟨"2A/s", .omitted⟩, ⟨"2A/t", .inForce⟩, ⟨"2A/y", .inForce⟩]⟩,
   ⟨"sch11", "1", .inForce, []⟩,
   ⟨"sch11", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch11", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch11", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch11", "5", .inForce, []⟩,
   ⟨"sch11", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch11", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch11", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch11", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:area", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:commercial building", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:commencement of project", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:completion of project", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:NAPHDA", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:NESPAK", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:residential building", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:unit", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch11", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch12", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩]⟩,
   ⟨"sch12", "partI/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch12", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩]⟩,
   ⟨"sch12", "partII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch12", "partIII", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩]⟩,
   ⟨"sch12", "partIII/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch13", "1", .inForce, []⟩,
   ⟨"sch13", "2", .inForce, []⟩,
   ⟨"sch13", "3", .inForce, []⟩,
   ⟨"sch13", "4", .inForce, []⟩,
   ⟨"sch13", "5", .inForce, []⟩,
   ⟨"sch13", "6", .inForce, []⟩,
   ⟨"sch13", "7", .inForce, []⟩,
   ⟨"sch13", "8", .inForce, []⟩,
   ⟨"sch13", "9", .inForce, []⟩,
   ⟨"sch13", "10", .inForce, []⟩,
   ⟨"sch13", "11", .inForce, []⟩,
   ⟨"sch13", "12", .inForce, []⟩,
   ⟨"sch13", "13", .inForce, []⟩]
def instr_334_sections_29 : List Section :=
  [⟨"sch13", "14", .inForce, []⟩,
   ⟨"sch13", "15", .inForce, []⟩,
   ⟨"sch13", "16", .inForce, []⟩,
   ⟨"sch13", "17", .inForce, []⟩,
   ⟨"sch13", "18", .inForce, []⟩,
   ⟨"sch13", "19", .inForce, []⟩,
   ⟨"sch13", "20", .inForce, []⟩,
   ⟨"sch13", "21", .inForce, []⟩,
   ⟨"sch13", "22", .inForce, []⟩,
   ⟨"sch13", "23", .inForce, []⟩,
   ⟨"sch13", "24", .inForce, []⟩,
   ⟨"sch13", "25", .inForce, []⟩,
   ⟨"sch13", "26", .inForce, []⟩,
   ⟨"sch13", "27", .inForce, []⟩,
   ⟨"sch13", "28", .inForce, []⟩,
   ⟨"sch13", "29", .inForce, []⟩,
   ⟨"sch13", "30", .inForce, []⟩,
   ⟨"sch13", "31", .inForce, []⟩,
   ⟨"sch13", "32", .inForce, []⟩,
   ⟨"sch13", "33", .inForce, []⟩,
   ⟨"sch13", "34", .inForce, []⟩,
   ⟨"sch13", "35", .inForce, []⟩,
   ⟨"sch13", "36", .inForce, []⟩,
   ⟨"sch13", "37", .inForce, []⟩,
   ⟨"sch13", "38", .inForce, []⟩,
   ⟨"sch13", "39", .inForce, []⟩,
   ⟨"sch13", "40", .inForce, []⟩,
   ⟨"sch13", "41", .inForce, []⟩,
   ⟨"sch13", "42", .inForce, []⟩,
   ⟨"sch13", "43", .inForce, []⟩,
   ⟨"sch13", "44", .inForce, []⟩,
   ⟨"sch13", "45", .inForce, []⟩,
   ⟨"sch13", "46", .inForce, []⟩,
   ⟨"sch13", "47", .inForce, []⟩,
   ⟨"sch13", "48", .inForce, []⟩,
   ⟨"sch13", "49", .inForce, []⟩,
   ⟨"sch13", "50", .inForce, []⟩,
   ⟨"sch13", "51", .inForce, []⟩,
   ⟨"sch13", "52", .inForce, []⟩,
   ⟨"sch13", "53", .inForce, []⟩,
   ⟨"sch13", "54", .inForce, []⟩,
   ⟨"sch13", "55", .inForce, []⟩,
   ⟨"sch13", "56", .inForce, []⟩,
   ⟨"sch13", "57", .inForce, []⟩,
   ⟨"sch13", "58", .inForce, []⟩,
   ⟨"sch13", "59", .inForce, []⟩,
   ⟨"sch13", "60", .inForce, []⟩,
   ⟨"sch13", "61", .inForce, []⟩,
   ⟨"sch13", "62", .inForce, []⟩,
   ⟨"sch13", "63", .inForce, []⟩,
   ⟨"sch13", "64", .inForce, []⟩,
   ⟨"sch13", "65", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch14", "1", .inForce, []⟩,
   ⟨"sch14", "2", .inForce, []⟩,
   ⟨"sch14", "3", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch14", "1", .inForce, []⟩,
   ⟨"sch14", "2", .inForce, []⟩,
   ⟨"sch14", "4", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch14", "1", .inForce, []⟩,
   ⟨"sch14", "2", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch14", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch14", "6", .inForce, []⟩,
   ⟨"sch14", "7", .inForce, []⟩,
   ⟨"sch14", "8", .inForce, []⟩,
   ⟨"sch14", "9", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_334_sections : List Section :=
  instr_334_sections_0 ++ (instr_334_sections_1 ++ (instr_334_sections_2 ++ (instr_334_sections_3 ++ (instr_334_sections_4 ++ (instr_334_sections_5 ++ (instr_334_sections_6 ++ (instr_334_sections_7 ++ (instr_334_sections_8 ++ (instr_334_sections_9 ++ (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))))))))))))))))))))
def instr_334_defs : List String :=
  ["active taxpayer' list", "algorithmic settlement mechanism", "amalgamation", "Appellate Tribunal", "approved gratuity fund", "Approved Annuity Plan", "Approved Income Payment Plan", "Approved Pension Fund", "Approved Employment Pension or Annuity Scheme", "Approved Occupational Savings Scheme", "approved superannuation fund", "assessment", "assessment year", "asset management company", "assets move", "association of persons", "banking company", "beneficial owner", "Board", "bonus shares", "business", "business bank account", "capital asset", "charitable purpose", "Chief Commissioner", "company", "Commissioner", "consumer goods", "Contribution to an Approved Pension Fund", "co-operative society", "debt", "deductible allowance", "depreciable asset", "Developmental REIT Scheme", "digital means", "digitally delivered services", "distributor", "dividend", "e-commerce", "electronic record", "electronic resource", "electronically readable format", "telecommunication system", "employee", "employer", "employment", "fair market value", "fee for offshore digital services", "FBR Refund Settlement Company Limited", "fee for technical services", "financial institution", "finance society", "firm", "foreign-source income", "greenfield industrial undertaking", "House Building Finance Corporation", "income", "income year", "Individual Pension Account", "Industrial undertaking", "intangible", "integrated enterprise", "investment company", "Iris", "leasing company", "liaison office", "minor child", "modaraba", "modaraba certificate", "Mutual Fund", "National faceless center", "NCCPL", "non-banking finance company", "non-profit organization", "non-resident person", "non-resident taxpayer", "Officer of Inland Revenue", "offshore evader", "offshore enabler", "online marketplace", "Originator", "Pakistan-source income", "Pension Fund Manager", "cohesive business operation", "person", "PMEX", "PRAL", "pre-commencement expenditure", "prescribed", "private company", "public company", "REIT Scheme", "Rental REIT Scheme", "recognised provident fund", "rent", "repealed Ordinance", "resident company", "resident individual", "resident person", "resident taxpayer", "salary", "Schedule", "securitization", "small and medium enterprise", "Small Company", "Special Judge", "specified jurisdiction", "speculation business", "stock fund", "stock-in-trade", "startup", "SWAPS agent", "tax", "taxable income", "taxpayer", "tax invoice", "tax treaty", "tax year", "total income", "trust", "turnover", "underlying ownership", "units", "unit trust", "unspecified jurisdiction", "whistleblower", "accumulated balance due to an employee", "balance to the credit of an employee", "contribution", "regulations of fund", "area", "building", "commercial building", "commencement of project", "completion of project", "NAPHDA", "NESPAK", "residential building", "unit"]
def instr_334_internalRefs_0 : List InternalRef :=
  [⟨"body:2", "181A", "", 293, 2⟩, ⟨"body:2", "134B", "", 217, 13⟩, ⟨"body:2", "130", "", 210, 14⟩, ⟨"body:2", "80", "", 123, 21⟩, ⟨"body:2", "143", "", 228, 8⟩, ⟨"body:2", "172", "", 279, 21⟩, ⟨"body:2", "172", "", 279, 21⟩, ⟨"body:2", "181", "", 292, 5⟩, ⟨"body:2", "37", "", 53, 21⟩, ⟨"body:2", "208", "", 343, 3⟩, ⟨"body:2", "80", "", 123, 21⟩, ⟨"body:2", "208", "", 343, 3⟩, ⟨"body:2", "208", "", 343, 3⟩, ⟨"body:2", "111", "1", 175, 0⟩, ⟨"body:2", "22", "", 35, 28⟩, ⟨"body:2", "75", "", 117, 10⟩, ⟨"body:2", "63", "", 93, 7⟩, ⟨"body:2", "68", "", 110, 11⟩, ⟨"body:2", "80", "", 123, 21⟩, ⟨"body:2", "101", "16", 160, 45⟩, ⟨"body:2", "148", "", 238, 20⟩, ⟨"body:2", "234", "5", 402, 5⟩, ⟨"body:2", "236Z", "", 435, 7⟩, ⟨"body:2", "24", "", 39, 17⟩, ⟨"body:2", "227D", "", 376, 6⟩, ⟨"body:2", "81", "", 124, 4⟩, ⟨"body:2", "101", "", 160, 46⟩, ⟨"body:2", "80", "", 123, 21⟩, ⟨"body:2", "25", "", 40, 5⟩, ⟨"body:2", "15", "2", 27, 1⟩, ⟨"body:2", "16", "", 29, 3⟩, ⟨"body:2", "12", "", 24, 32⟩, ⟨"body:2", "203", "", 327, 7⟩, ⟨"body:2", "19", "", 32, 8⟩, ⟨"body:2", "35", "", 51, 9⟩, ⟨"body:2", "9", "", 21, 0⟩, ⟨"body:2", "107", "", 168, 10⟩, ⟨"body:2", "74", "1", 116, 0⟩, ⟨"body:2", "74", "", 116, 14⟩, ⟨"body:2", "10", "", 22, 2⟩, ⟨"body:2", "80", "", 123, 21⟩, ⟨"body:2", "113", "3", 177, 12⟩, ⟨"body:2", "98", "", 143, 4⟩, ⟨"body:2", "80", "", 123, 21⟩, ⟨"body:2", "227B", "", 373, 9⟩, ⟨"body:2", "2", "19/a", 1, 99⟩, ⟨"body:2", "2", "19/b", 1, 100⟩, ⟨"body:2", "2", "19/e", 1, 103⟩, ⟨"body:2", "2", "19/c", 1, 101⟩, ⟨"body:2", "2", "3", 1, 15⟩, ⟨"body:2", "2", "59A", 1, 318⟩, ⟨"body:4", "103", "", 163, 12⟩, ⟨"body:4", "8", "", 20, 10⟩, ⟨"body:4", "169", "", 274, 17⟩, ⟨"body:4", "4", "4", 3, 6⟩, ⟨"body:4B", "2", "28A", 1, 160⟩, ⟨"body:4B", "137", "1", 220, 0⟩, ⟨"body:4B", "4B", "2/i", 5, 2⟩, ⟨"body:4B", "4B", "2/i", 5, 2⟩, ⟨"body:4B", "4B", "1", 5, 0⟩, ⟨"body:4B", "4B", "1", 5, 0⟩, ⟨"body:4C", "2", "28A", 1, 160⟩, ⟨"body:4C", "137", "1", 220, 0⟩, ⟨"body:4C", "147", "", 236, 41⟩, ⟨"body:4C", "4C", "2/i", 6, 3⟩, ⟨"body:4C", "4C", "2/i", 6, 3⟩, ⟨"body:4C", "4C", "1", 6, 0⟩, ⟨"body:4C", "4C", "1", 6, 0⟩, ⟨"body:5", "2", "19", 1, 97⟩, ⟨"body:5", "5", "1", 7, 0⟩, ⟨"body:5A", "118", "2", 188, 1⟩, ⟨"body:5A", "5A", "1", 8, 0⟩, ⟨"body:5AA", "5AA", "1", 9, 0⟩, ⟨"body:6", "6", "1", 10, 0⟩, ⟨"body:6", "6", "1", 10, 0⟩, ⟨"body:6", "6", "3/a", 10, 3⟩, ⟨"body:6", "6", "3/b", 10, 4⟩, ⟨"body:6A", "154", "", 250, 7⟩, ⟨"body:6A", "154A", "", 251, 17⟩, ⟨"body:6A", "8", "", 20, 10⟩, ⟨"body:6A", "6A", "1", 11, 0⟩, ⟨"body:6A", "6A", "1", 11, 0⟩, ⟨"body:7", "7", "1", 12, 0⟩, ⟨"body:7", "7", "1", 12, 0⟩, ⟨"body:7B", "151", "1/a", 242, 1⟩, ⟨"body:7B", "151", "1/b", 242, 2⟩, ⟨"body:7B", "151", "1/c", 242, 3⟩, ⟨"body:7B", "151", "1/d", 242, 4⟩, ⟨"body:7B", "7B", "1", 14, 0⟩, ⟨"body:7C", "7C", "1", 15, 0⟩, ⟨"body:7D", "7D", "1", 16, 0⟩, ⟨"body:7F", "9", "", 21, 0⟩, ⟨"body:7F", "7F", "1/a", 18, 1⟩, ⟨"body:7F", "7F", "1/b", 18, 2⟩, ⟨"body:7F", "7F", "1/c", 18, 3⟩, ⟨"body:7F", "7F", "1", 18, 0⟩, ⟨"body:7G", "7G", "1", 19, 0⟩, ⟨"body:7G", "7G", "1", 19, 0⟩, ⟨"body:8", "143", "", 228, 8⟩, ⟨"body:8", "144", "", 229, 5⟩, ⟨"body:12", "14", "", 26, 15⟩, ⟨"body:12", "12", "2/f", 24, 15⟩, ⟨"body:12", "12", "2/e", 24, 9⟩, ⟨"body:12", "12", "6", 24, 26⟩, ⟨"body:12", "12", "7", 24, 28⟩, ⟨"body:13", "12", "", 24, 32⟩, ⟨"body:13", "12", "2/c", 24, 4⟩, ⟨"body:13", "12", "2/d", 24, 8⟩, ⟨"body:13", "13", "7", 25, 7⟩, ⟨"body:13", "13", "7", 25, 7⟩, ⟨"body:13", "13", "3", 25, 3⟩, ⟨"body:13", "13", "14/a/i", 25, 19⟩, ⟨"body:14", "14", "3", 26, 2⟩, ⟨"body:14", "14", "2", 26, 1⟩, ⟨"body:14", "14", "3", 26, 2⟩, ⟨"body:15", "15", "3", 27, 2⟩, ⟨"body:15", "15", "5", 27, 5⟩, ⟨"body:15", "15", "4", 27, 4⟩, ⟨"body:15A", "21", "", 34, 28⟩, ⟨"body:15A", "15A", "1/j", 28, 10⟩, ⟨"body:15A", "15A", "3", 28, 15⟩, ⟨"body:16", "16", "1", 29, 0⟩, ⟨"body:16", "16", "3", 29, 2⟩, ⟨"body:16", "16", "2", 29, 1⟩, ⟨"body:16", "16", "1", 29, 0⟩, ⟨"body:18", "5A", "", 8, 5⟩, ⟨"body:18", "5AA", "", 9, 3⟩, ⟨"body:18", "6", "", 10, 7⟩, ⟨"body:18", "7", "", 12, 5⟩, ⟨"body:18", "7A", "", 13, 6⟩, ⟨"body:19", "58", "", 79, 3⟩, ⟨"body:20", "22", "", 35, 28⟩, ⟨"body:20", "23", "", 36, 10⟩, ⟨"body:20", "24", "", 39, 17⟩, ⟨"body:20", "25", "", 40, 5⟩, ⟨"body:20", "20", "1", 33, 0⟩, ⟨"body:21", "161", "", 261, 8⟩, ⟨"body:21", "162", "", 262, 2⟩, ⟨"body:21", "149", "", 239, 11⟩, ⟨"body:21", "114A", "", 181, 2⟩, ⟨"body:21", "21", "la", 34, 20⟩, ⟨"body:22", "23", "", 36, 10⟩, ⟨"body:22", "23", "", 36, 10⟩, ⟨"body:22", "23", "", 36, 10⟩, ⟨"body:22", "23", "", 36, 10⟩, ⟨"body:22", "22", "1", 35, 0⟩, ⟨"body:22", "22", "3", 35, 3⟩, ⟨"body:22", "22", "3", 35, 3⟩, ⟨"body:22", "22", "8", 35, 11⟩, ⟨"body:22", "22", "3", 35, 3⟩, ⟨"body:22", "22", "13/a", 35, 19⟩, ⟨"body:22", "22", "8", 35, 11⟩, ⟨"body:22", "22", "13/a", 35, 19⟩, ⟨"body:22", "22", "13", 35, 18⟩, ⟨"body:22", "22", "14", 35, 23⟩, ⟨"body:23", "76", "", 119, 16⟩, ⟨"body:23", "23", "2", 36, 1⟩, ⟨"body:23B", "23", "", 36, 10⟩, ⟨"body:23B", "23", "", 36, 10⟩, ⟨"body:24", "77", "", 120, 9⟩, ⟨"body:24", "24", "7", 39, 8⟩, ⟨"body:24", "24", "3", 39, 4⟩, ⟨"body:24", "24", "5", 39, 6⟩, ⟨"body:24", "24", "8", 39, 9⟩, ⟨"body:25", "22", "", 35, 28⟩, ⟨"body:25", "24", "", 39, 17⟩, ⟨"body:28", "28", "1/b", 43, 2⟩, ⟨"body:28", "28", "1/b", 43, 2⟩, ⟨"body:30", "30", "1", 46, 0⟩, ⟨"body:31", "31", "1", 47, 0⟩, ⟨"body:31", "31", "1", 47, 0⟩, ⟨"body:32", "32", "3", 48, 2⟩, ⟨"body:34", "34", "5", 50, 4⟩, ⟨"body:35", "35", "2/b", 51, 3⟩, ⟨"body:36", "36", "2", 52, 1⟩, ⟨"body:37", "21", "", 34, 28⟩, ⟨"body:37", "22", "", 35, 28⟩, ⟨"body:37", "24", "", 39, 17⟩, ⟨"body:37", "38", "5", 55, 4⟩, ⟨"body:37", "68", "", 110, 11⟩, ⟨"body:37", "101A", "4", 161, 5⟩, ⟨"body:37", "161", "", 261, 8⟩, ⟨"body:37", "162", "", 262, 2⟩, ⟨"body:37", "191", "1/c", 309, 3⟩, ⟨"body:37", "205", "", 338, 13⟩, ⟨"body:37", "37", "1", 53, 0⟩, ⟨"body:37", "37", "4", 53, 5⟩, ⟨"body:37", "37", "2", 53, 2⟩, ⟨"body:37", "37", "6", 53, 15⟩, ⟨"body:37A", "37", "", 53, 21⟩, ⟨"body:38", "37", "4", 53, 5⟩, ⟨"body:38", "38", "3", 55, 2⟩, ⟨"body:39", "85", "5", 128, 20⟩, ⟨"body:39", "2", "", 1, 376⟩, ⟨"body:39", "39", "3", 56, 18⟩, ⟨"body:39", "39", "1/k", 56, 13⟩, ⟨"body:39", "39", "4", 56, 19⟩, ⟨"body:39", "39", "3", 56, 18⟩, ⟨"body:39", "39", "4A", 56, 20⟩, ⟨"body:40", "22", "", 35, 28⟩]
def instr_334_internalRefs_1 : List InternalRef :=
  [⟨"body:40", "23", "", 36, 10⟩, ⟨"body:40", "21", "", 34, 28⟩, ⟨"body:41", "41", "2/b/ii", 58, 5⟩, ⟨"body:41", "41", "2/a", 58, 2⟩, ⟨"body:41", "41", "2/b", 58, 3⟩, ⟨"body:41", "41", "2/b/ii", 58, 5⟩, ⟨"body:41", "41", "2/b/iii", 58, 6⟩, ⟨"body:49", "49", "2", 67, 1⟩, ⟨"body:50", "50", "2", 68, 3⟩, ⟨"body:53", "53", "2", 71, 6⟩, ⟨"body:53", "53", "3", 71, 10⟩, ⟨"body:53A", "113", "", 177, 17⟩, ⟨"body:56", "58", "", 79, 3⟩, ⟨"body:56", "59", "", 80, 3⟩, ⟨"body:56", "11", "", 23, 11⟩, ⟨"body:56", "56", "1", 75, 0⟩, ⟨"body:56A", "56", "", 75, 4⟩, ⟨"body:56A", "57", "", 77, 9⟩, ⟨"body:57", "58", "", 79, 3⟩, ⟨"body:57", "56", "", 75, 4⟩, ⟨"body:57", "22", "", 35, 28⟩, ⟨"body:57", "23", "", 36, 10⟩, ⟨"body:57", "22", "", 35, 28⟩, ⟨"body:57", "23", "", 36, 10⟩, ⟨"body:57", "57", "4", 77, 6⟩, ⟨"body:57", "57", "1", 77, 0⟩, ⟨"body:57", "57", "1", 77, 0⟩, ⟨"body:57", "57", "2", 77, 1⟩, ⟨"body:57", "57", "2", 77, 1⟩, ⟨"body:57", "57", "2", 77, 1⟩, ⟨"body:57", "57", "1", 77, 0⟩, ⟨"body:57A", "57", "4", 77, 6⟩, ⟨"body:57A", "57", "5", 77, 8⟩, ⟨"body:57A", "57A", "1", 78, 0⟩, ⟨"body:57A", "57A", "2", 78, 1⟩, ⟨"body:58", "58", "1", 79, 0⟩, ⟨"body:58", "58", "1", 79, 0⟩, ⟨"body:59", "59", "1", 80, 0⟩, ⟨"body:59A", "56", "", 75, 4⟩, ⟨"body:59A", "57", "", 77, 9⟩, ⟨"body:59A", "58", "", 79, 3⟩, ⟨"body:59A", "59", "", 80, 3⟩, ⟨"body:59A", "22", "12", 35, 17⟩, ⟨"body:59A", "22", "", 35, 28⟩, ⟨"body:59A", "23", "", 36, 10⟩, ⟨"body:59A", "24", "", 39, 17⟩, ⟨"body:59A", "25", "", 40, 5⟩, ⟨"body:59A", "57", "4", 77, 6⟩, ⟨"body:59A", "56", "", 75, 4⟩, ⟨"body:59A", "58", "2", 79, 1⟩, ⟨"body:59A", "59A", "6", 81, 5⟩, ⟨"body:59A", "59A", "5", 81, 4⟩, ⟨"body:59B", "57", "", 77, 9⟩, ⟨"body:59B", "59B", "2", 83, 3⟩, ⟨"body:59B", "59B", "1A", 83, 2⟩, ⟨"body:59B", "59B", "1", 83, 0⟩, ⟨"body:60D", "149", "", 239, 11⟩, ⟨"body:60D", "60D", "1", 89, 0⟩, ⟨"body:60D", "60D", "1", 89, 0⟩, ⟨"body:61", "100C", "", 156, 38⟩, ⟨"body:61", "2", "36/c", 1, 222⟩, ⟨"body:61", "61", "1", 90, 0⟩, ⟨"body:61", "61", "1", 90, 0⟩, ⟨"body:61", "61", "2", 90, 5⟩, ⟨"body:61", "61", "2", 90, 5⟩, ⟨"body:63", "2", "19A", 1, 109⟩, ⟨"body:63", "63", "1", 93, 0⟩, ⟨"body:63", "63", "1", 93, 0⟩, ⟨"body:63A", "15A", "", 28, 20⟩, ⟨"body:63A", "63A", "1", 94, 0⟩, ⟨"body:63A", "63A", "1", 94, 0⟩, ⟨"body:64B", "64B", "1", 96, 0⟩, ⟨"body:64D", "64D", "1", 98, 0⟩, ⟨"body:65", "92", "1", 136, 0⟩, ⟨"body:65", "63", "2", 93, 1⟩, ⟨"body:65", "64", "2", 1204, 0⟩, ⟨"body:65", "92", "1", 136, 0⟩, ⟨"body:65", "63", "2", 93, 1⟩, ⟨"body:65", "64", "2", 1204, 0⟩, ⟨"body:65", "92", "1", 136, 0⟩, ⟨"body:65", "4", "3", 3, 2⟩, ⟨"body:65", "4", "3", 3, 2⟩, ⟨"body:65", "92", "1", 136, 0⟩, ⟨"body:65", "65B", "", 101, 7⟩, ⟨"body:65", "65D", "", 103, 0⟩, ⟨"body:65", "65E", "", 104, 11⟩, ⟨"body:65", "169", "2/d", 274, 9⟩, ⟨"body:65", "113", "1/d", 177, 4⟩, ⟨"body:65", "65", "4", 99, 5⟩, ⟨"body:65", "65", "3", 99, 4⟩, ⟨"body:65", "65", "3", 99, 4⟩, ⟨"body:65", "65", "4", 99, 5⟩, ⟨"body:65B", "65E", "7", 104, 9⟩, ⟨"body:65B", "65B", "5", 101, 5⟩, ⟨"body:65B", "65B", "1", 101, 0⟩, ⟨"body:65B", "65B", "1", 101, 0⟩, ⟨"body:65B", "65B", "1", 101, 0⟩, ⟨"body:65B", "65B", "4", 101, 4⟩, ⟨"body:65B", "65B", "1", 101, 0⟩, ⟨"body:65B", "65B", "4", 101, 4⟩, ⟨"body:65E", "65E", "2", 104, 3⟩, ⟨"body:65E", "65E", "3", 104, 4⟩, ⟨"body:65E", "65E", "3A", 104, 5⟩, ⟨"body:65E", "65E", "1", 104, 0⟩, ⟨"body:65E", "65E", "1", 104, 0⟩, ⟨"body:65F", "2", "62A", 1, 338⟩, ⟨"body:65F", "65F", "1/a", 105, 1⟩, ⟨"body:65F", "65F", "1", 105, 0⟩, ⟨"body:65G", "2", "27A", 1, 150⟩, ⟨"body:65G", "65G", "2", 106, 1⟩, ⟨"body:65G", "65G", "3", 106, 2⟩, ⟨"body:66", "66", "2", 108, 3⟩, ⟨"body:67", "4", "4", 3, 6⟩, ⟨"body:67", "4", "5", 3, 9⟩, ⟨"body:68", "37", "2", 53, 2⟩, ⟨"body:68", "111", "", 175, 22⟩, ⟨"body:68", "68", "1", 110, 0⟩, ⟨"body:68", "68", "1", 110, 0⟩, ⟨"body:68", "68", "3", 110, 2⟩, ⟨"body:68", "68", "4", 110, 3⟩, ⟨"body:68", "68", "4", 110, 3⟩, ⟨"body:68", "68", "5", 110, 4⟩, ⟨"body:68", "68", "4", 110, 3⟩, ⟨"body:68", "68", "5", 110, 4⟩, ⟨"body:68", "68", "4", 110, 3⟩, ⟨"body:68", "68", "5", 110, 4⟩, ⟨"body:74", "74", "3", 116, 5⟩, ⟨"body:74", "74", "3", 116, 5⟩, ⟨"body:74", "74", "5", 116, 7⟩, ⟨"body:74", "74", "2", 116, 1⟩, ⟨"body:74", "74", "5", 116, 7⟩, ⟨"body:74", "74", "3", 116, 5⟩, ⟨"body:74", "74", "4", 116, 6⟩, ⟨"body:74", "74", "3", 116, 5⟩, ⟨"body:74", "74", "4", 116, 6⟩, ⟨"body:74", "74", "3", 116, 5⟩, ⟨"body:74", "74", "4", 116, 6⟩, ⟨"body:74", "74", "3", 116, 5⟩, ⟨"body:74", "74", "4", 116, 6⟩, ⟨"body:74", "74", "3", 116, 5⟩, ⟨"body:74", "74", "4", 116, 6⟩, ⟨"body:74", "74", "3", 116, 5⟩, ⟨"body:74", "74", "4", 116, 6⟩, ⟨"body:74", "74", "7", 116, 9⟩, ⟨"body:75A", "68", "4", 110, 3⟩, ⟨"body:75A", "22", "", 35, 28⟩, ⟨"body:75A", "23", "", 36, 10⟩, ⟨"body:75A", "24", "", 39, 17⟩, ⟨"body:75A", "25", "", 40, 5⟩, ⟨"body:75A", "76", "", 119, 16⟩, ⟨"body:75A", "75A", "1", 118, 0⟩, ⟨"body:76", "75", "6", 117, 8⟩, ⟨"body:76", "68", "5", 110, 4⟩, ⟨"body:76", "76", "3", 119, 5⟩, ⟨"body:76", "76", "2/b", 119, 3⟩, ⟨"body:76", "76", "2/c", 119, 4⟩, ⟨"body:76", "76", "2/b", 119, 3⟩, ⟨"body:76", "76", "2/c", 119, 4⟩, ⟨"body:76", "76", "5", 119, 7⟩, ⟨"body:77", "75", "3", 117, 4⟩, ⟨"body:77", "75", "3A", 117, 5⟩, ⟨"body:78", "78", "a", 121, 0⟩, ⟨"body:79", "85", "5", 128, 20⟩, ⟨"body:79", "79", "2", 122, 8⟩, ⟨"body:79", "79", "1", 122, 0⟩, ⟨"body:79", "79", "1/d", 122, 5⟩, ⟨"body:79", "79", "1/e", 122, 6⟩, ⟨"body:79", "79", "1/f", 122, 7⟩, ⟨"body:79", "79", "1/a", 122, 1⟩, ⟨"body:79", "79", "1/b", 122, 2⟩, ⟨"body:79", "79", "1/c", 122, 4⟩, ⟨"body:79", "79", "1/e", 122, 6⟩, ⟨"body:79", "79", "1/f", 122, 7⟩, ⟨"body:79", "79", "1/d", 122, 5⟩, ⟨"body:80", "2", "", 1, 376⟩, ⟨"body:85", "85", "2", 128, 5⟩, ⟨"body:85", "85", "1", 128, 0⟩, ⟨"body:85", "85", "4", 128, 19⟩, ⟨"body:85", "85", "3/a", 128, 7⟩, ⟨"body:85", "85", "3/b", 128, 8⟩, ⟨"body:88", "92", "1", 136, 0⟩, ⟨"body:88", "92", "1", 136, 0⟩, ⟨"body:88", "92", "1", 136, 0⟩, ⟨"body:90", "90", "2", 134, 1⟩, ⟨"body:90", "90", "1", 134, 0⟩, ⟨"body:90", "90", "5", 134, 6⟩, ⟨"body:90", "90", "4/a", 134, 4⟩, ⟨"body:90", "90", "4", 134, 3⟩, ⟨"body:90", "90", "5/a", 134, 7⟩, ⟨"body:90", "90", "5", 134, 6⟩, ⟨"body:91", "91", "1", 135, 0⟩, ⟨"body:94", "5", "", 7, 3⟩, ⟨"body:95", "35", "4", 51, 5⟩, ⟨"body:95", "22", "", 35, 28⟩, ⟨"body:95", "23", "", 36, 10⟩, ⟨"body:95", "24", "", 39, 17⟩, ⟨"body:95", "22", "", 35, 28⟩, ⟨"body:95", "23", "", 36, 10⟩, ⟨"body:95", "24", "", 39, 17⟩, ⟨"body:95", "95", "1", 139, 0⟩]
def instr_334_internalRefs_2 : List InternalRef :=
  [⟨"body:95", "95", "2/b", 139, 9⟩, ⟨"body:95", "95", "2/d/i", 139, 15⟩, ⟨"body:95", "95", "2/c", 139, 13⟩, ⟨"body:96", "35", "4", 51, 5⟩, ⟨"body:96", "92", "1", 136, 0⟩, ⟨"body:96", "22", "", 35, 28⟩, ⟨"body:96", "23", "", 36, 10⟩, ⟨"body:96", "24", "", 39, 17⟩, ⟨"body:96", "22", "", 35, 28⟩, ⟨"body:96", "23", "", 36, 10⟩, ⟨"body:96", "24", "", 39, 17⟩, ⟨"body:96", "96", "1", 140, 0⟩, ⟨"body:96", "96", "2/b", 140, 10⟩, ⟨"body:96", "96", "2/d/i", 140, 16⟩, ⟨"body:96", "96", "2/c", 140, 14⟩, ⟨"body:97", "35", "4", 51, 5⟩, ⟨"body:97", "22", "", 35, 28⟩, ⟨"body:97", "23", "", 36, 10⟩, ⟨"body:97", "24", "", 39, 17⟩, ⟨"body:97", "22", "", 35, 28⟩, ⟨"body:97", "23", "", 36, 10⟩, ⟨"body:97", "24", "", 39, 17⟩, ⟨"body:97", "97", "1", 141, 0⟩, ⟨"body:97", "97", "2/b", 141, 7⟩, ⟨"body:97", "97", "2/c", 141, 11⟩, ⟨"body:97A", "35", "4", 51, 5⟩, ⟨"body:97A", "22", "", 35, 28⟩, ⟨"body:97A", "23", "", 36, 10⟩, ⟨"body:97A", "24", "", 39, 17⟩, ⟨"body:97A", "22", "", 35, 28⟩, ⟨"body:97A", "23", "", 36, 10⟩, ⟨"body:97A", "24", "", 39, 17⟩, ⟨"body:97A", "97A", "1", 142, 0⟩, ⟨"body:97A", "97A", "2/c", 142, 8⟩, ⟨"body:97A", "97A", "2", 142, 5⟩, ⟨"body:98", "92", "1", 136, 0⟩, ⟨"body:98B", "117", "", 187, 4⟩, ⟨"body:98C", "98C", "1", 146, 0⟩, ⟨"body:99A", "235", "1", 404, 0⟩, ⟨"body:99A", "235", "1", 404, 0⟩, ⟨"body:99A", "100BA", "", 155, 2⟩, ⟨"body:99A", "99A", "2", 148, 1⟩, ⟨"body:99A", "99A", "2", 148, 1⟩, ⟨"body:100", "100", "2", 152, 4⟩, ⟨"body:100", "100", "1", 152, 0⟩, ⟨"body:100A", "2", "7", 1, 45⟩, ⟨"body:100A", "100A", "2", 153, 1⟩, ⟨"body:100A", "100A", "1", 153, 0⟩, ⟨"body:100A", "100A", "1", 153, 0⟩, ⟨"body:100B", "4C", "", 6, 12⟩, ⟨"body:100B", "37A", "", 54, 17⟩, ⟨"body:100B", "37A", "", 54, 17⟩, ⟨"body:100BA", "118", "", 188, 12⟩, ⟨"body:100BA", "119", "", 189, 14⟩, ⟨"body:100BA", "214A", "", 352, 2⟩, ⟨"body:100C", "2", "36", 1, 218⟩, ⟨"body:100C", "2", "36", 1, 218⟩, ⟨"body:100C", "100C", "2", 156, 1⟩, ⟨"body:100C", "100C", "3", 156, 12⟩, ⟨"body:100C", "100C", "4", 156, 21⟩, ⟨"body:100C", "100C", "2/a", 156, 2⟩, ⟨"body:100C", "100C", "2/b", 156, 3⟩, ⟨"body:100C", "100C", "2/h", 156, 9⟩, ⟨"body:100C", "100C", "1", 156, 0⟩, ⟨"body:100C", "100C", "5", 156, 31⟩, ⟨"body:100D", "236A", "", 408, 7⟩, ⟨"body:100D", "236K", "", 420, 6⟩, ⟨"body:100D", "113", "", 177, 17⟩, ⟨"body:100D", "113C", "", 179, 18⟩, ⟨"body:100D", "111", "", 175, 22⟩, ⟨"body:100D", "111", "", 175, 22⟩, ⟨"body:100D", "68", "4", 110, 3⟩, ⟨"body:100D", "100D", "9", 157, 45⟩, ⟨"body:100D", "100D", "1", 157, 0⟩, ⟨"body:100D", "100D", "1/a", 157, 1⟩, ⟨"body:100D", "100D", "3/a", 157, 15⟩, ⟨"body:100D", "100D", "3/b", 157, 18⟩, ⟨"body:100D", "100D", "3", 157, 14⟩, ⟨"body:100D", "100D", "4", 157, 26⟩, ⟨"body:100D", "100D", "5/a", 157, 37⟩, ⟨"body:100D", "100D", "5/b", 157, 38⟩, ⟨"body:100D", "100D", "3", 157, 14⟩, ⟨"body:100D", "100D", "4", 157, 26⟩, ⟨"body:100E", "2", "59A", 1, 318⟩, ⟨"body:101", "5A", "", 8, 5⟩, ⟨"body:101", "5AA", "", 9, 3⟩, ⟨"body:101", "6", "", 10, 7⟩, ⟨"body:101", "7", "", 12, 5⟩, ⟨"body:101", "7A", "", 13, 6⟩, ⟨"body:101", "2", "19/f", 1, 104⟩, ⟨"body:101", "101", "3/d", 160, 8⟩, ⟨"body:101", "101", "3B/a", 160, 13⟩, ⟨"body:101", "101", "3B/b", 160, 14⟩, ⟨"body:101", "101", "3", 160, 4⟩, ⟨"body:101", "101", "2", 160, 3⟩, ⟨"body:101", "101", "3", 160, 4⟩, ⟨"body:101", "101", "4", 160, 19⟩, ⟨"body:101", "101", "9", 160, 30⟩, ⟨"body:101", "101", "9", 160, 30⟩, ⟨"body:101", "101", "3", 160, 4⟩, ⟨"body:101", "101", "14", 160, 41⟩, ⟨"body:101", "101", "3", 160, 4⟩, ⟨"body:101A", "68", "", 110, 11⟩, ⟨"body:101A", "22", "8", 35, 11⟩, ⟨"body:101A", "37", "", 53, 21⟩, ⟨"body:101A", "37A", "", 54, 17⟩, ⟨"body:101A", "101A", "1", 161, 0⟩, ⟨"body:101A", "101A", "10", 161, 12⟩, ⟨"body:101A", "101A", "3", 161, 2⟩, ⟨"body:101A", "101A", "4", 161, 5⟩, ⟨"body:101A", "101A", "8", 161, 10⟩, ⟨"body:101A", "101A", "9", 161, 11⟩, ⟨"body:101A", "101A", "7", 161, 8⟩, ⟨"body:101A", "101A", "10", 161, 12⟩, ⟨"body:101A", "101A", "8", 161, 10⟩, ⟨"body:101A", "101A", "10", 161, 12⟩, ⟨"body:101A", "101A", "9", 161, 11⟩, ⟨"body:101A", "101A", "8", 161, 10⟩, ⟨"body:101A", "101A", "9", 161, 11⟩, ⟨"body:103", "4", "3", 3, 2⟩, ⟨"body:103", "4", "3", 3, 2⟩, ⟨"body:103", "67", "1", 109, 0⟩, ⟨"body:103", "103", "1/b", 163, 2⟩, ⟨"body:103", "103", "3", 163, 4⟩, ⟨"body:104", "67", "", 109, 5⟩, ⟨"body:104", "104", "1", 164, 0⟩, ⟨"body:104", "104", "4/a", 164, 4⟩, ⟨"body:106A", "108", "", 169, 11⟩, ⟨"body:106A", "109", "", 172, 8⟩, ⟨"body:106A", "106", "", 166, 7⟩, ⟨"body:106A", "106", "", 166, 7⟩, ⟨"body:106A", "106", "", 166, 7⟩, ⟨"body:107", "216", "3/a", 358, 6⟩, ⟨"body:107", "109", "", 172, 8⟩, ⟨"body:107", "107", "1", 168, 0⟩, ⟨"body:107", "107", "1", 168, 0⟩, ⟨"body:107", "107", "2", 168, 3⟩, ⟨"body:107", "107", "1", 168, 0⟩, ⟨"body:108", "108", "1", 169, 0⟩, ⟨"body:108", "108", "3/a", 169, 3⟩, ⟨"body:108", "108", "3/b", 169, 4⟩, ⟨"body:108", "108", "3/c", 169, 5⟩, ⟨"body:108", "108", "3", 169, 2⟩, ⟨"body:108", "108", "4", 169, 7⟩, ⟨"body:108", "108", "4", 169, 7⟩, ⟨"body:108", "108", "1", 169, 0⟩, ⟨"body:108A", "122", "8", 194, 22⟩, ⟨"body:108A", "108A", "1", 170, 0⟩, ⟨"body:108A", "108A", "3", 170, 2⟩, ⟨"body:109", "2", "41/g", 1, 253⟩, ⟨"body:109", "107", "", 168, 10⟩, ⟨"body:109", "109", "2", 172, 6⟩, ⟨"body:109A", "103", "8", 163, 9⟩, ⟨"body:109A", "103", "", 163, 12⟩, ⟨"body:109A", "109A", "2", 173, 1⟩, ⟨"body:109A", "109A", "3", 173, 6⟩, ⟨"body:109A", "109A", "1", 173, 0⟩, ⟨"body:109A", "109A", "2", 173, 1⟩, ⟨"body:109A", "109A", "9", 173, 14⟩, ⟨"body:109A", "109A", "1", 173, 0⟩, ⟨"body:111", "111", "1", 175, 0⟩, ⟨"body:111", "111", "2/ii", 175, 10⟩, ⟨"body:111", "111", "1", 175, 0⟩, ⟨"body:111", "111", "1", 175, 0⟩, ⟨"body:113", "169", "", 274, 17⟩, ⟨"body:113", "4B", "", 5, 10⟩, ⟨"body:113", "113", "3", 177, 12⟩, ⟨"body:113", "113", "1", 177, 0⟩, ⟨"body:113", "113", "1", 177, 0⟩, ⟨"body:113", "113", "1", 177, 0⟩, ⟨"body:113", "113", "1", 177, 0⟩, ⟨"body:113C", "113", "", 177, 17⟩, ⟨"body:113C", "65D", "", 103, 0⟩, ⟨"body:113C", "64B", "", 96, 9⟩, ⟨"body:113C", "113C", "7", 179, 10⟩, ⟨"body:113C", "113C", "11", 179, 17⟩, ⟨"body:113C", "113C", "8", 179, 11⟩, ⟨"body:113C", "113C", "7", 179, 10⟩, ⟨"body:113C", "113C", "8", 179, 11⟩, ⟨"body:113C", "113C", "4", 179, 6⟩, ⟨"body:113C", "113C", "4", 179, 6⟩, ⟨"body:113C", "113C", "8", 179, 11⟩, ⟨"body:113C", "113C", "2", 179, 1⟩, ⟨"body:114", "2", "36", 1, 218⟩, ⟨"body:114", "116A", "", 186, 5⟩, ⟨"body:114", "172", "", 279, 21⟩, ⟨"body:114", "116", "", 185, 11⟩, ⟨"body:114", "116A", "", 186, 5⟩, ⟨"body:114", "121", "", 193, 16⟩, ⟨"body:114", "122", "", 194, 25⟩, ⟨"body:114", "122A", "", 195, 7⟩, ⟨"body:114", "120", "", 190, 23⟩, ⟨"body:114", "177", "", 288, 40⟩, ⟨"body:114", "122", "9", 194, 23⟩, ⟨"body:114", "122", "9", 194, 23⟩, ⟨"body:114", "114", "1/a", 180, 1⟩, ⟨"body:114", "114", "1/ab", 180, 2⟩, ⟨"body:114", "114", "1/ac", 180, 3⟩, ⟨"body:114", "114", "1/ad", 180, 4⟩, ⟨"body:114", "114", "1", 180, 0⟩]
def instr_334_internalRefs_3 : List InternalRef :=
  [⟨"body:114", "114", "1A", 180, 18⟩, ⟨"body:114", "114", "5", 180, 35⟩, ⟨"body:114", "114", "4", 180, 34⟩, ⟨"body:114", "114", "4", 180, 34⟩, ⟨"body:114", "114", "6A", 180, 41⟩, ⟨"body:114", "114", "6/ba", 180, 39⟩, ⟨"body:114", "114", "6/ba", 180, 39⟩, ⟨"body:114", "114", "6/ba", 180, 39⟩, ⟨"body:114", "114", "6/ba", 180, 39⟩, ⟨"body:114", "114", "6", 180, 36⟩, ⟨"body:114", "114", "6A", 180, 41⟩, ⟨"body:114", "114", "6", 180, 36⟩, ⟨"body:114A", "181", "", 292, 5⟩, ⟨"body:114B", "114", "4", 180, 34⟩, ⟨"body:114B", "114", "4", 180, 34⟩, ⟨"body:114B", "114B", "1", 182, 0⟩, ⟨"body:114B", "114B", "1", 182, 0⟩, ⟨"body:114C", "111", "", 175, 22⟩, ⟨"body:114C", "114C", "1", 183, 0⟩, ⟨"body:114C", "114C", "1/d", 183, 4⟩, ⟨"body:114C", "114C", "5", 183, 16⟩, ⟨"body:114C", "114C", "1", 183, 0⟩, ⟨"body:114C", "114C", "1/a", 183, 1⟩, ⟨"body:114C", "114C", "1/b", 183, 2⟩, ⟨"body:114C", "114C", "1/c", 183, 3⟩, ⟨"body:114C", "114C", "1", 183, 0⟩, ⟨"body:115", "114", "1/b", 180, 6⟩, ⟨"body:116", "122", "9", 194, 23⟩, ⟨"body:116A", "116A", "1", 186, 0⟩, ⟨"body:117", "120", "", 190, 23⟩, ⟨"body:117", "117", "1", 187, 0⟩, ⟨"body:118", "114", "", 180, 47⟩, ⟨"body:118", "116", "", 185, 11⟩, ⟨"body:118", "114", "", 180, 47⟩, ⟨"body:118", "116", "", 185, 11⟩, ⟨"body:118", "116", "2", 185, 7⟩, ⟨"body:118", "117", "", 187, 4⟩, ⟨"body:118", "118", "3/a", 188, 7⟩, ⟨"body:119", "114", "", 180, 47⟩, ⟨"body:119", "117", "", 187, 4⟩, ⟨"body:119", "116", "", 185, 11⟩, ⟨"body:119", "205", "1", 338, 0⟩, ⟨"body:119", "137", "", 220, 8⟩, ⟨"body:119", "119", "1", 189, 0⟩, ⟨"body:119", "119", "1", 189, 0⟩, ⟨"body:119", "119", "3", 189, 6⟩, ⟨"body:119", "119", "3", 189, 6⟩, ⟨"body:119", "119", "4", 189, 10⟩, ⟨"body:119", "119", "3", 189, 6⟩, ⟨"body:120", "114", "6", 180, 36⟩, ⟨"body:120", "177", "", 288, 40⟩, ⟨"body:120", "114", "2", 180, 19⟩, ⟨"body:120", "114", "2", 180, 19⟩, ⟨"body:120", "120", "2A", 190, 8⟩, ⟨"body:120", "120", "2A", 190, 8⟩, ⟨"body:120", "120", "2A", 190, 8⟩, ⟨"body:120", "120", "2A", 190, 8⟩, ⟨"body:120", "120", "2A", 190, 8⟩, ⟨"body:120", "120", "1/a", 190, 1⟩, ⟨"body:120", "120", "1/b", 190, 2⟩, ⟨"body:120", "120", "2A", 190, 8⟩, ⟨"body:120", "120", "2A", 190, 8⟩, ⟨"body:120", "120", "1/a", 190, 1⟩, ⟨"body:120", "120", "2A", 190, 8⟩, ⟨"body:120", "120", "1/b", 190, 2⟩, ⟨"body:120", "120", "1", 190, 0⟩, ⟨"body:120", "120", "3", 190, 13⟩, ⟨"body:120", "120", "3", 190, 13⟩, ⟨"body:120", "120", "1", 190, 0⟩, ⟨"body:120", "120", "3", 190, 13⟩, ⟨"body:120", "120", "1", 190, 0⟩, ⟨"body:120B", "216", "3/a", 358, 6⟩, ⟨"body:120B", "216", "3/g", 358, 9⟩, ⟨"body:121", "114", "3", 180, 28⟩, ⟨"body:121", "114", "4", 180, 34⟩, ⟨"body:121", "117", "3", 187, 2⟩, ⟨"body:121", "143", "", 228, 8⟩, ⟨"body:121", "144", "", 229, 5⟩, ⟨"body:121", "116", "", 185, 11⟩, ⟨"body:121", "177", "11", 288, 28⟩, ⟨"body:121", "177", "", 288, 40⟩, ⟨"body:121", "174", "", 281, 7⟩, ⟨"body:121", "114", "4", 180, 34⟩, ⟨"body:121", "114", "5", 180, 35⟩, ⟨"body:121", "121", "1", 193, 0⟩, ⟨"body:122A", "122A", "2", 195, 1⟩, ⟨"body:122A", "122A", "2", 195, 1⟩, ⟨"body:122D", "122", "9", 194, 23⟩, ⟨"body:122D", "122", "9", 194, 23⟩, ⟨"body:122D", "122D", "3/c", 198, 5⟩, ⟨"body:122E", "177", "", 288, 40⟩, ⟨"body:122E", "214C", "", 354, 5⟩, ⟨"body:122E", "111", "", 175, 22⟩, ⟨"body:122E", "221", "", 364, 5⟩, ⟨"body:122E", "177", "", 288, 40⟩, ⟨"body:122E", "176", "", 287, 13⟩, ⟨"body:122E", "227E", "", 377, 3⟩, ⟨"body:122E", "122E", "2", 199, 1⟩, ⟨"body:122E", "122E", "1", 199, 0⟩, ⟨"body:123", "121", "", 193, 16⟩, ⟨"body:123", "121", "", 193, 16⟩, ⟨"body:123", "122", "", 194, 25⟩, ⟨"body:124", "129", "", 208, 10⟩, ⟨"body:124", "132", "", 212, 17⟩, ⟨"body:124", "124", "2", 201, 1⟩, ⟨"body:124", "124", "2", 201, 1⟩, ⟨"body:124", "124", "1", 201, 0⟩, ⟨"body:124A", "124A", "1", 202, 0⟩, ⟨"body:127", "120", "2A", 190, 8⟩, ⟨"body:127", "121", "", 193, 16⟩, ⟨"body:127", "122", "", 194, 25⟩, ⟨"body:127", "143", "", 228, 8⟩, ⟨"body:127", "144", "", 229, 5⟩, ⟨"body:127", "161", "1", 261, 0⟩, ⟨"body:127", "172", "3/f", 279, 16⟩, ⟨"body:127", "221", "", 364, 5⟩, ⟨"body:127", "137", "1", 220, 0⟩, ⟨"body:127", "127", "1", 206, 0⟩, ⟨"body:127", "127", "1", 206, 0⟩, ⟨"body:127", "127", "1", 206, 0⟩, ⟨"body:127", "127", "4", 206, 10⟩, ⟨"body:127", "127", "5", 206, 17⟩, ⟨"body:127", "127", "5", 206, 17⟩, ⟨"body:129", "127", "", 206, 21⟩, ⟨"body:129", "122", "2", 194, 1⟩, ⟨"body:129A", "127", "", 206, 21⟩, ⟨"body:129A", "127", "", 206, 21⟩, ⟨"body:129A", "128", "", 207, 7⟩, ⟨"body:129A", "129", "", 208, 10⟩, ⟨"body:130", "237", "", 436, 17⟩, ⟨"body:130", "130", "3/a", 210, 4⟩, ⟨"body:130", "130", "3/13", 210, 14⟩, ⟨"body:130", "130", "3/c", 210, 8⟩, ⟨"body:130", "130", "3/c", 210, 8⟩, ⟨"body:130", "130", "3/d", 210, 9⟩, ⟨"body:130", "130", "2", 210, 2⟩, ⟨"body:130", "130", "2", 210, 2⟩, ⟨"body:130", "130", "2", 210, 2⟩, ⟨"body:131", "127", "1", 206, 0⟩, ⟨"body:131", "130", "2", 210, 2⟩, ⟨"body:131", "131", "1", 211, 0⟩, ⟨"body:131", "131", "3", 211, 7⟩, ⟨"body:131", "131", "2/d", 211, 6⟩, ⟨"body:132", "134A", "", 216, 38⟩, ⟨"body:132", "122", "2", 194, 1⟩, ⟨"body:132", "133", "", 213, 14⟩, ⟨"body:132", "132", "3", 212, 5⟩, ⟨"body:133", "133", "1", 213, 0⟩, ⟨"body:133", "133", "1", 213, 0⟩, ⟨"body:133", "133", "1", 213, 0⟩, ⟨"body:133", "133", "1", 213, 0⟩, ⟨"body:133A", "133", "", 213, 14⟩, ⟨"body:134A", "134A", "1/a", 216, 1⟩, ⟨"body:134A", "134A", "3/c", 216, 12⟩, ⟨"body:134A", "134A", "3/b", 216, 11⟩, ⟨"body:134A", "134A", "3/c", 216, 12⟩, ⟨"body:134A", "134A", "3", 216, 9⟩, ⟨"body:134A", "134A", "5", 216, 19⟩, ⟨"body:134A", "134A", "3", 216, 9⟩, ⟨"body:134A", "134A", "5", 216, 19⟩, ⟨"body:134A", "134A", "1", 216, 0⟩, ⟨"body:134A", "134A", "10", 216, 24⟩, ⟨"body:134A", "134A", "1", 216, 0⟩, ⟨"body:134A", "134A", "5", 216, 19⟩, ⟨"body:134A", "134A", "5", 216, 19⟩, ⟨"body:134A", "134A", "3", 216, 9⟩, ⟨"body:134A", "134A", "3", 216, 9⟩, ⟨"body:134A", "134A", "3/c", 216, 12⟩, ⟨"body:134A", "134A", "3", 216, 9⟩, ⟨"body:134A", "134A", "3", 216, 9⟩, ⟨"body:134A", "134A", "3", 216, 9⟩, ⟨"body:134A", "134A", "18/a", 216, 34⟩, ⟨"body:134A", "134A", "3", 216, 9⟩, ⟨"body:134B", "121", "", 193, 16⟩, ⟨"body:134B", "122", "", 194, 25⟩, ⟨"body:134B", "122E", "", 199, 4⟩, ⟨"body:134B", "114", "6", 180, 36⟩, ⟨"body:134B", "111", "", 175, 22⟩]
def instr_334_internalRefs_4 : List InternalRef :=
  [⟨"body:134B", "177", "6", 288, 14⟩, ⟨"body:134B", "122", "9", 194, 23⟩, ⟨"body:134B", "134B", "3", 217, 2⟩, ⟨"body:134B", "134B", "4", 217, 7⟩, ⟨"body:134B", "134B", "4", 217, 7⟩, ⟨"body:134B", "134B", "4", 217, 7⟩, ⟨"body:137", "147", "7", 236, 35⟩, ⟨"body:137", "147", "5B", 236, 25⟩, ⟨"body:137", "205", "", 338, 13⟩, ⟨"body:137", "137", "2", 220, 1⟩, ⟨"body:137", "137", "4", 220, 4⟩, ⟨"body:137", "137", "1", 220, 0⟩, ⟨"body:137", "137", "2", 220, 1⟩, ⟨"body:137", "137", "2", 220, 1⟩, ⟨"body:138", "138", "1", 221, 0⟩, ⟨"body:139", "139", "1", 224, 0⟩, ⟨"body:139", "139", "1", 224, 0⟩, ⟨"body:139", "139", "1/b", 224, 2⟩, ⟨"body:139", "139", "5", 224, 6⟩, ⟨"body:140", "127", "", 206, 21⟩, ⟨"body:140", "160", "", 260, 0⟩, ⟨"body:140", "161", "", 261, 8⟩, ⟨"body:140", "162", "", 262, 2⟩, ⟨"body:140", "163", "", 263, 0⟩, ⟨"body:140", "140", "3", 225, 9⟩, ⟨"body:140", "140", "1", 225, 0⟩, ⟨"body:140", "140", "1", 225, 0⟩, ⟨"body:140", "140", "1", 225, 0⟩, ⟨"body:140", "140", "1", 225, 0⟩, ⟨"body:141", "141", "1", 226, 0⟩, ⟨"body:141", "141", "2", 226, 5⟩, ⟨"body:141", "141", "2", 226, 5⟩, ⟨"body:141", "141", "4", 226, 7⟩, ⟨"body:141", "141", "2", 226, 5⟩, ⟨"body:141", "141", "2", 226, 5⟩, ⟨"body:141", "141", "4", 226, 7⟩, ⟨"body:141", "141", "5", 226, 11⟩, ⟨"body:143", "2", "6A", 1, 39⟩, ⟨"body:143", "7", "1", 12, 0⟩, ⟨"body:143", "7", "", 12, 5⟩, ⟨"body:143", "7", "", 12, 5⟩, ⟨"body:143", "7", "", 12, 5⟩, ⟨"body:143", "143", "1", 228, 0⟩, ⟨"body:143", "143", "2", 228, 3⟩, ⟨"body:143", "143", "1", 228, 0⟩, ⟨"body:144", "7", "", 12, 5⟩, ⟨"body:144", "7", "", 12, 5⟩, ⟨"body:144", "144", "1", 229, 0⟩, ⟨"body:144", "144", "2", 229, 1⟩, ⟨"body:144", "144", "3", 229, 2⟩, ⟨"body:144", "144", "4", 229, 3⟩, ⟨"body:145", "145", "1", 230, 0⟩, ⟨"body:145", "145", "1", 230, 0⟩, ⟨"body:145", "145", "2", 230, 1⟩, ⟨"body:145", "145", "2", 230, 1⟩, ⟨"body:146", "146", "1", 231, 0⟩, ⟨"body:146A", "138A", "", 222, 2⟩, ⟨"body:146A", "138A", "", 222, 2⟩, ⟨"body:146A", "146A", "2", 232, 1⟩, ⟨"body:146B", "237", "", 436, 17⟩, ⟨"body:146C", "138", "", 221, 12⟩, ⟨"body:146C", "138A", "", 222, 2⟩, ⟨"body:146C", "138B", "", 223, 2⟩, ⟨"body:146C", "139", "", 224, 9⟩, ⟨"body:146C", "140", "", 225, 21⟩, ⟨"body:146C", "141", "", 226, 15⟩, ⟨"body:146C", "142", "", 227, 3⟩, ⟨"body:146C", "143", "", 228, 8⟩, ⟨"body:146C", "144", "", 229, 5⟩, ⟨"body:146C", "145", "", 230, 5⟩, ⟨"body:146C", "146", "", 231, 7⟩, ⟨"body:146C", "146A", "", 232, 4⟩, ⟨"body:146C", "146B", "", 233, 2⟩, ⟨"body:147", "168", "3", 273, 6⟩, ⟨"body:147", "168", "", 273, 20⟩, ⟨"body:147", "113", "", 177, 17⟩, ⟨"body:147", "113C", "", 179, 18⟩, ⟨"body:147", "4", "3", 3, 2⟩, ⟨"body:147", "4", "3", 3, 2⟩, ⟨"body:147", "170", "", 275, 17⟩, ⟨"body:147", "147", "2", 236, 7⟩, ⟨"body:147", "147", "1", 236, 0⟩, ⟨"body:147", "147", "4", 236, 9⟩, ⟨"body:147", "147", "4", 236, 9⟩, ⟨"body:147", "147", "4", 236, 9⟩, ⟨"body:147", "147", "2", 236, 7⟩, ⟨"body:147", "147", "5", 236, 15⟩, ⟨"body:147", "147", "5A", 236, 20⟩, ⟨"body:147", "147", "7", 236, 35⟩, ⟨"body:147", "147", "8", 236, 37⟩, ⟨"body:147", "147", "9", 236, 38⟩, ⟨"body:147", "147", "10", 236, 39⟩, ⟨"body:147", "147", "1", 236, 0⟩, ⟨"body:147", "147", "1", 236, 0⟩, ⟨"body:147", "147", "1", 236, 0⟩, ⟨"body:147", "147", "4AA", 236, 13⟩, ⟨"body:147", "147", "6", 236, 29⟩, ⟨"body:147", "147", "4", 236, 9⟩, ⟨"body:147", "147", "4B", 236, 14⟩, ⟨"body:147A", "147", "", 236, 41⟩, ⟨"body:147A", "4", "3", 3, 2⟩, ⟨"body:147A", "4", "3", 3, 2⟩, ⟨"body:147A", "170", "", 275, 17⟩, ⟨"body:147A", "147A", "1", 237, 0⟩, ⟨"body:148", "153", "", 247, 56⟩, ⟨"body:148", "148", "2", 238, 2⟩, ⟨"body:148", "148", "6A", 238, 9⟩, ⟨"body:148", "148", "1", 238, 0⟩, ⟨"body:148", "148", "7", 238, 10⟩, ⟨"body:148", "148", "9/a", 238, 17⟩, ⟨"body:148", "148", "9/c", 238, 19⟩, ⟨"body:148", "148", "6A", 238, 9⟩, ⟨"body:149", "4AB", "", 4, 1⟩, ⟨"body:149", "61", "", 90, 14⟩, ⟨"body:149", "4AB", "", 4, 1⟩, ⟨"body:149", "149", "1", 239, 0⟩, ⟨"body:149", "149", "1", 239, 0⟩, ⟨"body:149", "149", "1", 239, 0⟩, ⟨"body:149", "149", "2", 239, 8⟩, ⟨"body:149", "149", "3", 239, 9⟩, ⟨"body:151", "80", "2/b/i", 123, 7⟩, ⟨"body:151", "80", "2/b/ii", 123, 8⟩, ⟨"body:151", "152", "2", 245, 17⟩, ⟨"body:151", "7B", "", 14, 5⟩, ⟨"body:151", "151", "1/a", 242, 1⟩, ⟨"body:151A", "151A", "1", 243, 0⟩, ⟨"body:151B", "151B", "1", 244, 0⟩, ⟨"body:151B", "151B", "1", 244, 0⟩, ⟨"body:152", "6", "", 10, 7⟩, ⟨"body:152", "6", "", 10, 7⟩, ⟨"body:152", "148", "", 238, 20⟩, ⟨"body:152", "149", "", 239, 11⟩, ⟨"body:152", "150", "", 240, 0⟩, ⟨"body:152", "172", "3", 279, 9⟩, ⟨"body:152", "2", "41/g/ii", 1, 255⟩, ⟨"body:152", "153", "7", 247, 26⟩, ⟨"body:152", "152", "1A", 245, 1⟩, ⟨"body:152", "152", "1AA", 245, 5⟩, ⟨"body:152", "152", "1AAA", 245, 6⟩, ⟨"body:152", "152", "1D", 245, 11⟩, ⟨"body:152", "152", "1DA", 245, 12⟩, ⟨"body:152", "152", "3", 245, 24⟩, ⟨"body:152", "152", "1", 245, 0⟩, ⟨"body:152", "152", "1A", 245, 1⟩, ⟨"body:152", "152", "1AA", 245, 5⟩, ⟨"body:152", "152", "1AA", 245, 5⟩, ⟨"body:152", "152", "2A", 245, 18⟩, ⟨"body:152", "152", "2A/a", 245, 19⟩, ⟨"body:152", "152", "2", 245, 17⟩, ⟨"body:152", "152", "3/c", 245, 27⟩, ⟨"body:152", "152", "1A", 245, 1⟩, ⟨"body:152", "152", "2A", 245, 18⟩, ⟨"body:152", "152", "1", 245, 0⟩, ⟨"body:152", "152", "2A", 245, 18⟩, ⟨"body:152", "152", "1A", 245, 1⟩, ⟨"body:152", "152", "6", 245, 37⟩, ⟨"body:152", "152", "5", 245, 32⟩, ⟨"body:152", "152", "2", 245, 17⟩, ⟨"body:152", "152", "5", 245, 32⟩, ⟨"body:152", "152", "7/a/i", 245, 40⟩, ⟨"body:153", "148", "", 238, 20⟩, ⟨"body:153", "153", "1/b", 247, 2⟩, ⟨"body:153", "153", "1", 247, 0⟩, ⟨"body:153", "153", "1", 247, 0⟩, ⟨"body:153", "153", "2", 247, 5⟩, ⟨"body:153", "153", "1/a", 247, 1⟩, ⟨"body:153", "153", "1/c", 247, 3⟩, ⟨"body:153", "153", "3", 247, 9⟩, ⟨"body:153", "153", "1", 247, 0⟩, ⟨"body:153", "153", "2", 247, 5⟩, ⟨"body:153", "153", "1", 247, 0⟩, ⟨"body:153", "153", "1", 247, 0⟩, ⟨"body:153", "153", "1", 247, 0⟩, ⟨"body:153", "153", "2", 247, 5⟩, ⟨"body:153", "153", "2A", 247, 6⟩, ⟨"body:153", "153", "2A", 247, 6⟩]
def instr_334_internalRefs_5 : List InternalRef :=
  [⟨"body:154A", "114", "", 180, 47⟩, ⟨"body:154A", "154A", "1/a", 251, 1⟩, ⟨"body:154A", "154A", "2", 251, 7⟩, ⟨"body:155", "16", "1", 29, 0⟩, ⟨"body:155", "16", "3", 29, 2⟩, ⟨"body:155", "155", "1", 253, 0⟩, ⟨"body:156", "156", "1", 254, 0⟩, ⟨"body:156", "156", "1", 254, 0⟩, ⟨"body:156A", "156A", "1", 255, 0⟩, ⟨"body:156A", "156A", "1", 255, 0⟩, ⟨"body:158", "151", "", 242, 10⟩, ⟨"body:159", "151", "1/c", 242, 3⟩, ⟨"body:159", "37", "1A", 53, 1⟩, ⟨"body:159", "236C", "", 410, 11⟩, ⟨"body:159", "116", "", 185, 11⟩, ⟨"body:159", "2", "36/c", 1, 222⟩, ⟨"body:159", "159", "1", 259, 0⟩, ⟨"body:159", "159", "1", 259, 0⟩, ⟨"body:159", "159", "1", 259, 0⟩, ⟨"body:159", "159", "1", 259, 0⟩, ⟨"body:159", "159", "3", 259, 13⟩, ⟨"body:159", "159", "4", 259, 14⟩, ⟨"body:159", "159", "5", 259, 15⟩, ⟨"body:161", "161", "1", 261, 0⟩, ⟨"body:161", "161", "1", 261, 0⟩, ⟨"body:161", "161", "1", 261, 0⟩, ⟨"body:161", "161", "1", 261, 0⟩, ⟨"body:162", "162", "1", 262, 0⟩, ⟨"body:164A", "164A", "2", 265, 1⟩, ⟨"body:165", "165A", "", 267, 10⟩, ⟨"body:165", "149", "", 239, 11⟩, ⟨"body:165", "165", "1", 266, 0⟩, ⟨"body:165", "165", "1", 266, 0⟩, ⟨"body:165", "165", "1", 266, 0⟩, ⟨"body:165", "165", "2", 266, 8⟩, ⟨"body:165", "165", "1", 266, 0⟩, ⟨"body:165", "165", "2", 266, 8⟩, ⟨"body:165", "165", "1", 266, 0⟩, ⟨"body:165", "165", "6", 266, 20⟩, ⟨"body:165", "165", "7", 266, 21⟩, ⟨"body:165A", "216", "", 358, 42⟩, ⟨"body:165A", "165A", "1", 267, 0⟩, ⟨"body:165C", "165", "", 266, 23⟩, ⟨"body:168", "92", "", 136, 6⟩, ⟨"body:168", "152", "1E", 245, 16⟩, ⟨"body:168", "152A", "2", 246, 0⟩, ⟨"body:168", "154A", "2", 251, 7⟩, ⟨"body:168", "156", "3", 254, 2⟩, ⟨"body:168", "156A", "2", 255, 1⟩, ⟨"body:168", "236Z", "7", 435, 6⟩, ⟨"body:168", "4", "3", 3, 2⟩, ⟨"body:168", "4", "3", 3, 2⟩, ⟨"body:168", "170", "", 275, 17⟩, ⟨"body:168", "168", "2A", 273, 4⟩, ⟨"body:168", "168", "2B", 273, 5⟩, ⟨"body:168", "168", "2A", 273, 4⟩, ⟨"body:169", "152", "1E", 245, 16⟩, ⟨"body:169", "152A", "", 246, 0⟩, ⟨"body:169", "154A", "2", 251, 7⟩, ⟨"body:169", "154B", "3/b", 252, 6⟩, ⟨"body:169", "156", "3", 254, 2⟩, ⟨"body:169", "156A", "", 255, 2⟩, ⟨"body:169", "236Z", "7", 435, 6⟩, ⟨"body:169", "162", "", 262, 2⟩, ⟨"body:169", "5", "", 7, 3⟩, ⟨"body:169", "6", "", 10, 7⟩, ⟨"body:169", "120", "", 190, 23⟩, ⟨"body:169", "120", "", 190, 23⟩, ⟨"body:169", "169", "2", 274, 3⟩, ⟨"body:169", "169", "1", 274, 0⟩, ⟨"body:170", "2", "19/e", 1, 103⟩, ⟨"body:170", "170", "1", 275, 0⟩, ⟨"body:170", "170", "1", 275, 0⟩, ⟨"body:170", "170", "4", 275, 12⟩, ⟨"body:170", "170", "4", 275, 12⟩, ⟨"body:170A", "170", "", 275, 17⟩, ⟨"body:171", "170", "1", 275, 0⟩, ⟨"body:171", "120", "", 190, 23⟩, ⟨"body:171A", "170", "", 275, 17⟩, ⟨"body:171A", "171", "", 277, 7⟩, ⟨"body:171A", "171A", "9", 278, 8⟩, ⟨"body:171A", "171A", "1", 278, 0⟩, ⟨"body:172", "172", "2", 279, 8⟩, ⟨"body:172", "172", "3", 279, 9⟩, ⟨"body:172", "172", "4", 279, 17⟩, ⟨"body:172", "172", "5", 279, 20⟩, ⟨"body:173", "173", "4", 280, 4⟩, ⟨"body:173", "173", "1", 280, 0⟩, ⟨"body:174", "111", "2/ii", 175, 10⟩, ⟨"body:175", "175", "1/a", 282, 1⟩, ⟨"body:175", "175", "1/a", 282, 1⟩, ⟨"body:175", "175", "1", 282, 0⟩, ⟨"body:175", "175", "1", 282, 0⟩, ⟨"body:175", "175", "1", 282, 0⟩, ⟨"body:175", "175", "1", 282, 0⟩, ⟨"body:175", "175", "1/a", 282, 1⟩, ⟨"body:175A", "216", "", 358, 42⟩, ⟨"body:175A", "175A", "1", 283, 0⟩, ⟨"body:175A", "175A", "1", 283, 0⟩, ⟨"body:175AA", "216", "", 358, 42⟩, ⟨"body:175B", "122", "", 194, 25⟩, ⟨"body:175B", "122", "4", 194, 5⟩, ⟨"body:175B", "175B", "2/ii/a", 285, 4⟩, ⟨"body:175B", "175B", "1", 285, 0⟩, ⟨"body:175B", "175B", "2", 285, 1⟩, ⟨"body:175B", "175B", "4", 285, 8⟩, ⟨"body:175B", "175B", "4", 285, 8⟩, ⟨"body:175B", "175B", "5", 285, 9⟩, ⟨"body:175B", "175B", "4", 285, 8⟩, ⟨"body:175B", "175B", "4", 285, 8⟩, ⟨"body:175B", "175B", "5", 285, 9⟩, ⟨"body:175B", "175B", "4", 285, 8⟩, ⟨"body:175B", "175B", "5", 285, 9⟩, ⟨"body:176", "177", "11", 288, 28⟩, ⟨"body:176", "176", "4", 287, 7⟩, ⟨"body:176", "176", "4", 287, 7⟩, ⟨"body:176", "176", "1", 287, 0⟩, ⟨"body:176", "176", "1", 287, 0⟩, ⟨"body:177", "122", "1", 194, 0⟩, ⟨"body:177", "122", "4", 194, 5⟩, ⟨"body:177", "122", "9", 194, 23⟩, ⟨"body:177", "175", "", 282, 14⟩, ⟨"body:177", "176", "", 287, 13⟩, ⟨"body:177", "174", "", 281, 7⟩, ⟨"body:177", "121", "", 193, 16⟩, ⟨"body:177", "214C", "", 354, 5⟩, ⟨"body:177", "214C", "", 354, 5⟩, ⟨"body:177", "175", "", 282, 14⟩, ⟨"body:177", "176", "", 287, 13⟩, ⟨"body:177", "174", "", 281, 7⟩, ⟨"body:177", "121", "", 193, 16⟩, ⟨"body:177", "177", "1", 288, 0⟩, ⟨"body:177", "177", "2", 288, 4⟩, ⟨"body:177", "177", "6B", 288, 16⟩, ⟨"body:177", "177", "8", 288, 25⟩, ⟨"body:177", "177", "2", 288, 4⟩, ⟨"body:177", "177", "6", 288, 14⟩, ⟨"body:177", "177", "8", 288, 25⟩, ⟨"body:177", "177", "1", 288, 0⟩, ⟨"body:177", "177", "11", 288, 28⟩, ⟨"body:177", "177", "2", 288, 4⟩, ⟨"body:177", "177", "6", 288, 14⟩, ⟨"body:177", "177", "11", 288, 28⟩, ⟨"body:179", "174", "", 281, 7⟩, ⟨"body:179", "175", "", 282, 14⟩, ⟨"body:179", "176", "", 287, 13⟩, ⟨"body:181AA", "181", "", 292, 5⟩, ⟨"body:181D", "181D", "1", 297, 0⟩, ⟨"body:181D", "181D", "1", 297, 0⟩]
def instr_334_internalRefs_6 : List InternalRef :=
  [⟨"body:182", "182", "1", 299, 0⟩, ⟨"body:182", "182", "2", 299, 1⟩, ⟨"body:182", "182", "1", 299, 0⟩, ⟨"body:182A", "114", "", 180, 47⟩, ⟨"body:182A", "118", "", 188, 12⟩, ⟨"body:182A", "214A", "", 352, 2⟩, ⟨"body:182A", "119", "", 189, 14⟩, ⟨"body:182A", "171", "", 277, 7⟩, ⟨"body:182A", "182A", "1", 300, 0⟩, ⟨"body:191", "114", "3", 180, 28⟩, ⟨"body:191", "114", "4", 180, 34⟩, ⟨"body:191", "116", "1", 185, 0⟩, ⟨"body:191", "147", "", 236, 41⟩, ⟨"body:191", "165", "1", 266, 0⟩, ⟨"body:191", "140", "", 225, 21⟩, ⟨"body:191", "176", "", 287, 13⟩, ⟨"body:191", "141", "", 226, 15⟩, ⟨"body:191", "175", "3", 282, 7⟩, ⟨"body:191", "191", "1/a", 309, 1⟩, ⟨"body:191B", "99B", "", 149, 0⟩, ⟨"body:192A", "111", "1", 175, 0⟩, ⟨"body:192A", "192A", "1", 313, 0⟩, ⟨"body:195", "182", "1", 299, 0⟩, ⟨"body:195", "195", "1", 317, 0⟩, ⟨"body:195A", "116A", "2", 186, 4⟩, ⟨"body:198", "107", "", 168, 10⟩, ⟨"body:198", "216", "", 358, 42⟩, ⟨"body:200", "200", "1", 324, 0⟩, ⟨"body:200", "200", "2", 324, 3⟩, ⟨"body:203", "203B", "", 329, 6⟩, ⟨"body:203", "203", "1", 327, 0⟩, ⟨"body:203", "203", "1", 327, 0⟩, ⟨"body:203", "203", "3", 327, 5⟩, ⟨"body:203B", "177", "8", 288, 25⟩, ⟨"body:203B", "214C", "", 354, 5⟩, ⟨"body:203B", "121", "", 193, 16⟩, ⟨"body:203B", "122", "", 194, 25⟩, ⟨"body:203B", "203B", "2", 329, 1⟩, ⟨"body:203B", "203B", "1", 329, 0⟩, ⟨"body:203C", "203B", "1", 329, 0⟩, ⟨"body:203C", "203B", "", 329, 6⟩, ⟨"body:203C", "203C", "1", 330, 0⟩, ⟨"body:203C", "203C", "2", 330, 1⟩, ⟨"body:203C", "203C", "2", 330, 1⟩, ⟨"body:203C", "203C", "3", 330, 2⟩, ⟨"body:203C", "203C", "4", 330, 4⟩, ⟨"body:203C", "203C", "10", 330, 10⟩, ⟨"body:203C", "203C", "6", 330, 6⟩, ⟨"body:203E", "203E", "1/a", 332, 1⟩, ⟨"body:203E", "203E", "1/c", 332, 3⟩, ⟨"body:203E", "203E", "3", 332, 5⟩, ⟨"body:203H", "203H", "1", 335, 0⟩, ⟨"body:205", "147", "", 236, 41⟩, ⟨"body:205", "140", "", 225, 21⟩, ⟨"body:205", "141", "", 226, 15⟩, ⟨"body:205", "129", "", 208, 10⟩, ⟨"body:205", "137", "2", 220, 1⟩, ⟨"body:205", "147", "", 236, 41⟩, ⟨"body:205", "147", "4A", 236, 12⟩, ⟨"body:205", "147", "6", 236, 29⟩, ⟨"body:205", "160", "", 260, 0⟩, ⟨"body:205", "129", "", 208, 10⟩, ⟨"body:205", "137", "2", 220, 1⟩, ⟨"body:205", "131", "", 211, 10⟩, ⟨"body:205", "161", "", 261, 8⟩, ⟨"body:205", "205", "1", 338, 0⟩, ⟨"body:205A", "205", "", 338, 13⟩, ⟨"body:207", "222", "", 365, 3⟩, ⟨"body:207", "207", "1", 342, 0⟩, ⟨"body:207", "207", "5", 342, 22⟩, ⟨"body:209", "209", "2", 344, 2⟩, ⟨"body:209", "209", "2", 344, 2⟩, ⟨"body:209B", "209", "", 344, 14⟩, ⟨"body:209B", "209", "", 344, 14⟩, ⟨"body:209B", "209", "", 344, 14⟩, ⟨"body:209B", "209", "", 344, 14⟩, ⟨"body:209B", "210", "", 347, 5⟩, ⟨"body:209B", "209B", "5", 346, 5⟩, ⟨"body:210", "122", "5A", 194, 13⟩, ⟨"body:210", "161", "3", 261, 6⟩, ⟨"body:210", "177", "11", 288, 28⟩, ⟨"body:210", "177", "", 288, 40⟩, ⟨"body:210", "210", "1A", 347, 1⟩, ⟨"body:210", "210", "1", 347, 0⟩, ⟨"body:210", "210", "1", 347, 0⟩, ⟨"body:211", "210", "", 347, 5⟩, ⟨"body:211", "177", "11", 288, 28⟩, ⟨"body:214", "214", "2", 351, 1⟩, ⟨"body:214A", "207", "", 342, 23⟩, ⟨"body:214C", "177", "", 288, 40⟩, ⟨"body:214C", "177", "", 288, 40⟩, ⟨"body:214C", "177", "", 288, 40⟩, ⟨"body:214C", "214C", "1", 354, 0⟩, ⟨"body:214E", "214D", "", 355, 0⟩, ⟨"body:214E", "214D", "2", 355, 0⟩, ⟨"body:214E", "214D", "", 355, 0⟩, ⟨"body:214E", "122", "", 194, 25⟩, ⟨"body:214E", "182", "1", 299, 0⟩, ⟨"body:214E", "169", "1", 274, 0⟩, ⟨"body:214E", "5", "", 7, 3⟩, ⟨"body:214E", "5AA", "", 9, 3⟩, ⟨"body:214E", "6", "", 10, 7⟩, ⟨"body:214E", "7", "", 12, 5⟩, ⟨"body:214E", "7A", "", 13, 6⟩, ⟨"body:214E", "7B", "", 14, 5⟩, ⟨"body:214E", "214D", "", 355, 0⟩, ⟨"body:214E", "177", "", 288, 40⟩, ⟨"body:214E", "214C", "", 354, 5⟩, ⟨"body:214E", "214D", "", 355, 0⟩, ⟨"body:214E", "214E", "1", 356, 0⟩, ⟨"body:214E", "214E", "2", 356, 6⟩, ⟨"body:215", "210", "", 347, 5⟩, ⟨"body:216", "207", "1/b", 342, 2⟩, ⟨"body:216", "207", "1/c", 342, 3⟩, ⟨"body:216", "207", "1/d", 342, 4⟩, ⟨"body:216", "207", "1/e", 342, 5⟩, ⟨"body:216", "207", "1/f", 342, 6⟩, ⟨"body:216", "207", "1/g", 342, 7⟩, ⟨"body:216", "165", "", 266, 23⟩, ⟨"body:216", "107", "", 168, 10⟩, ⟨"body:216", "216", "1", 358, 0⟩, ⟨"body:216", "216", "3/t", 358, 31⟩, ⟨"body:216", "216", "1", 358, 0⟩, ⟨"body:216", "216", "1", 358, 0⟩, ⟨"body:216", "216", "1", 358, 0⟩, ⟨"body:216", "216", "1", 358, 0⟩, ⟨"body:217", "217", "1", 360, 0⟩, ⟨"body:218", "117", "", 187, 4⟩, ⟨"body:218", "218", "1/b", 361, 2⟩, ⟨"body:218", "218", "2", 361, 5⟩, ⟨"body:218", "218", "1", 361, 0⟩, ⟨"body:221", "221", "1", 364, 0⟩, ⟨"body:221", "221", "1", 364, 0⟩, ⟨"body:221", "221", "1", 364, 0⟩]
def instr_334_internalRefs_7 : List InternalRef :=
  [⟨"body:223", "176", "", 287, 13⟩, ⟨"body:223", "172", "", 279, 21⟩, ⟨"body:223", "223", "3", 367, 8⟩, ⟨"body:223", "223", "1", 367, 0⟩, ⟨"body:223", "223", "1", 367, 0⟩, ⟨"body:223", "223", "1", 367, 0⟩, ⟨"body:223", "223", "1", 367, 0⟩, ⟨"body:223", "223", "1", 367, 0⟩, ⟨"body:223", "223", "1", 367, 0⟩, ⟨"body:223", "223", "4", 367, 14⟩, ⟨"body:223", "223", "1", 367, 0⟩, ⟨"body:223", "223", "3/e", 367, 13⟩, ⟨"body:223", "223", "5", 367, 15⟩, ⟨"body:223", "223", "3/e", 367, 13⟩, ⟨"body:223", "223", "5", 367, 15⟩, ⟨"body:223", "223", "7", 367, 17⟩, ⟨"body:223", "223", "3/e", 367, 13⟩, ⟨"body:223", "223", "5", 367, 15⟩, ⟨"body:223", "223", "7", 367, 17⟩, ⟨"body:227D", "207", "", 342, 23⟩, ⟨"body:227D", "227D", "2", 376, 1⟩, ⟨"body:228A", "207", "", 342, 23⟩, ⟨"body:230", "207", "", 342, 23⟩, ⟨"body:230D", "207", "", 342, 23⟩, ⟨"body:230D", "177", "", 288, 40⟩, ⟨"body:230D", "177", "", 288, 40⟩, ⟨"body:230D", "177", "", 288, 40⟩, ⟨"body:230D", "214C", "", 354, 5⟩, ⟨"body:230D", "122", "", 194, 25⟩, ⟨"body:230D", "230D", "3/d", 385, 9⟩, ⟨"body:230F", "111", "1", 175, 0⟩, ⟨"body:230F", "37", "", 53, 21⟩, ⟨"body:230F", "68", "", 110, 11⟩, ⟨"body:230F", "230F", "4", 386, 3⟩, ⟨"body:230F", "230F", "3", 386, 2⟩, ⟨"body:230F", "230F", "4", 386, 3⟩, ⟨"body:230F", "230F", "11", 386, 14⟩, ⟨"body:230F", "230F", "15", 386, 18⟩, ⟨"body:230F", "230F", "11", 386, 14⟩, ⟨"body:230F", "230F", "11", 386, 14⟩, ⟨"body:230F", "230F", "11", 386, 14⟩, ⟨"body:230G", "207", "", 342, 23⟩, ⟨"body:230H", "207", "", 342, 23⟩, ⟨"body:230I", "207", "", 342, 23⟩, ⟨"body:230J", "216", "7", 358, 40⟩, ⟨"body:230J", "230J", "8", 390, 7⟩, ⟨"body:230J", "230J", "8", 390, 7⟩, ⟨"body:230K", "207", "", 342, 23⟩, ⟨"body:230K", "207", "", 342, 23⟩, ⟨"body:230K", "208", "", 343, 3⟩, ⟨"body:230K", "207", "", 342, 23⟩, ⟨"body:230K", "208", "", 343, 3⟩, ⟨"body:231B", "148", "", 238, 20⟩, ⟨"body:231B", "231B", "6/a", 396, 14⟩, ⟨"body:231B", "231B", "6/b", 396, 15⟩, ⟨"body:231B", "231B", "6/c", 396, 16⟩, ⟨"body:231B", "231B", "1", 396, 0⟩, ⟨"body:231B", "231B", "3", 396, 5⟩, ⟨"body:233", "153", "1/b", 247, 2⟩, ⟨"body:233", "233", "1", 399, 0⟩, ⟨"body:233", "233", "2A", 399, 2⟩, ⟨"body:233", "233", "1", 399, 0⟩, ⟨"body:233", "233", "2B", 399, 3⟩, ⟨"body:233", "233", "3", 399, 4⟩, ⟨"body:233", "233", "1", 399, 0⟩, ⟨"body:233", "233", "2A", 399, 2⟩, ⟨"body:234", "231B", "7", 396, 18⟩, ⟨"body:234", "234", "1", 402, 0⟩, ⟨"body:234", "234", "2", 402, 1⟩, ⟨"body:235", "147", "", 236, 41⟩, ⟨"body:235", "235", "1", 404, 0⟩, ⟨"body:235", "235", "1", 404, 0⟩, ⟨"body:235", "235", "2", 404, 2⟩, ⟨"body:236", "236", "1", 407, 0⟩, ⟨"body:236", "236", "1", 407, 0⟩, ⟨"body:236", "236", "1", 407, 0⟩, ⟨"body:236A", "80", "2/b/vi", 123, 14⟩, ⟨"body:236A", "147", "", 236, 41⟩, ⟨"body:236A", "98B", "", 145, 2⟩, ⟨"body:236A", "145", "", 230, 5⟩, ⟨"body:236A", "236A", "1", 408, 0⟩, ⟨"body:236A", "236A", "2", 408, 4⟩, ⟨"body:236C", "37", "", 53, 21⟩, ⟨"body:236C", "7E", "", 1063, 7⟩, ⟨"body:236C", "236C", "2A", 410, 4⟩, ⟨"body:236C", "236C", "1", 410, 0⟩, ⟨"body:236C", "236C", "1", 410, 0⟩, ⟨"body:236C", "236C", "1", 410, 0⟩, ⟨"body:236CB", "236CB", "1", 412, 0⟩, ⟨"body:236CB", "236CB", "2", 412, 1⟩, ⟨"body:236G", "236G", "1", 415, 0⟩, ⟨"body:236H", "236H", "1", 416, 0⟩, ⟨"body:236K", "236K", "1", 420, 0⟩, ⟨"body:236Z", "236Z", "1", 435, 0⟩, ⟨"body:236Z", "236Z", "2", 435, 1⟩, ⟨"body:236Z", "236Z", "2", 435, 1⟩, ⟨"body:238", "1", "3", 0, 2⟩, ⟨"body:239", "151", "", 242, 10⟩, ⟨"body:239", "159", "", 259, 17⟩, ⟨"body:239", "239", "2", 441, 1⟩, ⟨"body:239", "239", "10", 441, 9⟩, ⟨"body:239", "239", "12", 441, 11⟩, ⟨"body:240", "240", "2", 444, 1⟩, ⟨"body:241", "230", "", 381, 4⟩, ⟨"sch1:partI/divisionIIB", "4C", "", 6, 12⟩, ⟨"sch1:partI/divisionIIB", "4C", "", 6, 12⟩, ⟨"sch1:partI/divisionIII", "5", "", 7, 3⟩, ⟨"sch1:partI/divisionIIIA", "7B", "", 14, 5⟩, ⟨"sch1:partI/divisionIIIA/b", "151", "1", 242, 0⟩, ⟨"sch1:partI/divisionIIIB", "5AA", "", 9, 3⟩, ⟨"sch1:partI/divisionIV", "6", "", 10, 7⟩, ⟨"sch1:partI/divisionIVA", "6A", "", 11, 4⟩, ⟨"sch1:partI/divisionV", "7", "", 12, 5⟩, ⟨"sch1:partI/divisionVII", "37A", "", 54, 17⟩, ⟨"sch1:partI/divisionVIII", "37", "1A", 53, 1⟩, ⟨"sch1:partI/divisionVIIIA", "7C", "", 15, 10⟩, ⟨"sch1:partI/divisionVIIIB", "7D", "", 16, 10⟩, ⟨"sch1:partI/divisionIX", "113", "", 177, 17⟩, ⟨"sch1:partI/divisionIX/3", "2", "38B", 1, 234⟩, ⟨"sch1:partII", "148", "", 238, 20⟩, ⟨"sch1:partIIB", "147", "5C", 236, 26⟩]
def instr_334_internalRefs_8 : List InternalRef :=
  [⟨"sch1:partIII/divisionI", "150", "", 240, 0⟩, ⟨"sch1:partIII/divisionIA", "151", "", 242, 10⟩, ⟨"sch1:partIII/divisionIA/b", "151", "1/c", 242, 3⟩, ⟨"sch1:partIII/divisionII/1", "152", "1A", 245, 1⟩, ⟨"sch1:partIII/divisionII/1A", "152", "1AA", 245, 5⟩, ⟨"sch1:partIII/divisionII/2", "152", "2", 245, 17⟩, ⟨"sch1:partIII/divisionII/3A", "152", "1D", 245, 11⟩, ⟨"sch1:partIII/divisionII/3A", "152", "1DA", 245, 12⟩, ⟨"sch1:partIII/divisionII/4", "152", "2A/a", 245, 19⟩, ⟨"sch1:partIII/divisionII/5", "152", "2A/b", 245, 20⟩, ⟨"sch1:partIII/divisionII/5", "2", "", 1, 376⟩, ⟨"sch1:partIII/divisionII/5", "2", "", 1, 376⟩, ⟨"sch1:partIII/divisionII/6", "152", "2A/c", 245, 21⟩, ⟨"sch1:partIII/divisionIII/1", "153", "1/a", 247, 1⟩, ⟨"sch1:partIII/divisionIII/2", "153", "1/b", 247, 2⟩, ⟨"sch1:partIII/divisionIII/2", "2", "", 1, 376⟩, ⟨"sch1:partIII/divisionIII/2", "2", "35B", 1, 216⟩, ⟨"sch1:partIII/divisionIII/2", "2", "", 1, 376⟩, ⟨"sch1:partIII/divisionIII/3", "153", "1/c", 247, 3⟩, ⟨"sch1:partIII/divisionIII/3A", "153", "2A", 247, 6⟩, ⟨"sch1:partIII/divisionIIIAA", "151A", "", 243, 3⟩, ⟨"sch1:partIII/divisionIIIAB", "154B", "", 252, 8⟩, ⟨"sch1:partIII/divisionIV/1", "154", "1", 250, 0⟩, ⟨"sch1:partIII/divisionIV/1", "154", "3", 250, 1⟩, ⟨"sch1:partIII/divisionIV/1", "154", "3A", 250, 2⟩, ⟨"sch1:partIII/divisionIV/1", "154", "3B", 250, 3⟩, ⟨"sch1:partIII/divisionIV/1", "154", "3C", 250, 4⟩, ⟨"sch1:partIII/divisionIV/3", "153", "2", 247, 5⟩, ⟨"sch1:partIII/divisionIVA", "154A", "", 251, 17⟩, ⟨"sch1:partIII/divisionV/a", "155", "", 253, 13⟩, ⟨"sch1:partIII/divisionV/4", "155", "", 253, 13⟩, ⟨"sch1:partIII/divisionVI/1", "156", "", 254, 3⟩, ⟨"sch1:partIII/divisionVI/2", "156", "", 254, 3⟩, ⟨"sch1:partIII/divisionVIA", "156A", "", 255, 2⟩, ⟨"sch1:partIV/divisionII", "233", "", 399, 6⟩, ⟨"sch1:partIV/divisionIII", "234", "", 402, 7⟩, ⟨"sch1:partIV/divisionV", "236", "", 407, 10⟩, ⟨"sch1:partIV/divisionV/a", "114B", "", 182, 14⟩, ⟨"sch1:partIV/divisionVII/1", "231B", "1", 396, 0⟩, ⟨"sch1:partIV/divisionVII/1", "231B", "3", 396, 5⟩, ⟨"sch1:partIV/divisionVII/2", "231B", "2", 396, 3⟩, ⟨"sch1:partIV/divisionVII/3", "231B", "2A", 396, 4⟩, ⟨"sch1:partIV/divisionVIII", "236A", "", 408, 7⟩, ⟨"sch1:partIV/divisionX", "236C", "", 410, 11⟩, ⟨"sch1:partIV/divisionXI", "236CB", "", 412, 6⟩, ⟨"sch1:partIV/divisionXIV", "236G", "", 415, 2⟩, ⟨"sch1:partIV/divisionXV", "236H", "", 416, 2⟩, ⟨"sch1:partIV/divisionXVIII", "236K", "", 420, 6⟩, ⟨"sch1:partIV/divisionXXVII", "236Y", "", 434, 2⟩, ⟨"sch2:partI/23A", "12", "6", 24, 26⟩, ⟨"sch2:partI/66", "100C", "", 156, 38⟩, ⟨"sch2:partI/103A", "59AA", "", 82, 6⟩, ⟨"sch2:partI/114B", "236C", "1", 410, 0⟩, ⟨"sch2:partII/5A", "152", "2", 245, 17⟩, ⟨"sch2:partII/5AA", "152", "2", 245, 17⟩, ⟨"sch2:partII/5AB", "151", "", 242, 10⟩, ⟨"sch2:partII/5AC", "152", "2", 245, 17⟩, ⟨"sch2:partII/5AC", "151", "", 242, 10⟩, ⟨"sch2:partII/9AA", "148", "", 238, 20⟩, ⟨"sch2:partII/9AB", "148", "", 238, 20⟩, ⟨"sch2:partII/9AD", "148", "", 238, 20⟩, ⟨"sch2:partII/24A", "153", "1/a", 247, 1⟩, ⟨"sch2:partII/24C", "153", "1/a", 247, 1⟩, ⟨"sch2:partII/24CB", "153", "1/b", 247, 2⟩, ⟨"sch2:partII/24CB", "153", "1/c", 247, 3⟩, ⟨"sch2:partII/24CB", "236A", "1", 408, 0⟩, ⟨"sch2:partII/24D", "113", "1", 177, 0⟩, ⟨"sch2:partII/28C", "2", "38B", 1, 234⟩, ⟨"sch2:partII/28D", "113", "", 177, 17⟩, ⟨"sch2:partII/28E", "113", "", 177, 17⟩, ⟨"sch2:partII/28F", "153", "1/b", 247, 2⟩, ⟨"sch2:partII/31", "153", "1/a", 247, 1⟩, ⟨"sch2:partIII/4", "148", "", 238, 20⟩, ⟨"sch2:partIII/4", "39", "1/c", 56, 3⟩, ⟨"sch2:partIV/1A", "46", "d", 64, 3⟩, ⟨"sch2:partIV/3", "61", "2", 90, 5⟩, ⟨"sch2:partIV/5", "111", "", 175, 22⟩, ⟨"sch2:partIV/9AA", "153", "1/a", 247, 1⟩, ⟨"sch2:partIV/11A", "113", "", 177, 17⟩, ⟨"sch2:partIV/11A", "49", "", 67, 5⟩, ⟨"sch2:partIV/11B", "150", "", 240, 0⟩, ⟨"sch2:partIV/11B", "59AA", "", 82, 6⟩, ⟨"sch2:partIV/11C", "151", "", 242, 10⟩, ⟨"sch2:partIV/11C", "59AA", "", 82, 6⟩, ⟨"sch2:partIV/11D", "113C", "", 179, 18⟩, ⟨"sch2:partIV/11E", "153", "1/b", 247, 2⟩, ⟨"sch2:partIV/11E", "21", "l", 34, 14⟩, ⟨"sch2:partIV/11E", "153", "1/a", 247, 1⟩, ⟨"sch2:partIV/11E", "153", "1/a", 247, 1⟩, ⟨"sch2:partIV/12A", "150", "", 240, 0⟩, ⟨"sch2:partIV/12B", "148", "", 238, 20⟩, ⟨"sch2:partIV/12BA", "148", "", 238, 20⟩, ⟨"sch2:partIV/12C", "148", "", 238, 20⟩, ⟨"sch2:partIV/12D", "148", "", 238, 20⟩, ⟨"sch2:partIV/12E", "148", "", 238, 20⟩, ⟨"sch2:partIV/12H", "148", "", 238, 20⟩, ⟨"sch2:partIV/12I", "148", "", 238, 20⟩, ⟨"sch2:partIV/12K", "148", "", 238, 20⟩, ⟨"sch2:partIV/12L", "148", "", 238, 20⟩, ⟨"sch2:partIV/12L", "153", "", 247, 56⟩, ⟨"sch2:partIV/12M", "148", "", 238, 20⟩, ⟨"sch2:partIV/12N", "148", "", 238, 20⟩, ⟨"sch2:partIV/122", "154", "", 250, 7⟩, ⟨"sch2:partIV/107", "148", "", 238, 20⟩, ⟨"sch2:partIV/12O", "148", "", 238, 20⟩, ⟨"sch2:partIV/12P", "148", "", 238, 20⟩, ⟨"sch2:partIV/19", "113", "", 177, 17⟩, ⟨"sch2:partIV/36A", "151", "1/a", 242, 1⟩, ⟨"sch2:partIV/36B", "151", "", 242, 10⟩, ⟨"sch2:partIV/36C", "151", "", 242, 10⟩, ⟨"sch2:partIV/36D", "150", "", 240, 0⟩, ⟨"sch2:partIV/36D", "151", "", 242, 10⟩, ⟨"sch2:partIV/36E", "151", "", 242, 10⟩, ⟨"sch2:partIV/38", "151", "", 242, 10⟩, ⟨"sch2:partIV/38A", "150", "", 240, 0⟩, ⟨"sch2:partIV/38A", "151", "", 242, 10⟩, ⟨"sch2:partIV/38A", "233", "", 399, 6⟩, ⟨"sch2:partIV/38AA", "150", "", 240, 0⟩, ⟨"sch2:partIV/38AAA", "152", "", 245, 44⟩, ⟨"sch2:partIV/38D", "151", "", 242, 10⟩, ⟨"sch2:partIV/38D", "153", "", 247, 56⟩, ⟨"sch2:partIV/42", "153", "3", 247, 9⟩, ⟨"sch2:partIV/43A", "153", "1", 247, 0⟩, ⟨"sch2:partIV/43B", "153", "1", 247, 0⟩, ⟨"sch2:partIV/43C", "153", "1/a", 247, 1⟩, ⟨"sch2:partIV/43D", "153", "1/a", 247, 1⟩, ⟨"sch2:partIV/43D", "153", "1/b", 247, 2⟩, ⟨"sch2:partIV/43E", "153", "1/a", 247, 1⟩, ⟨"sch2:partIV/43E", "153", "1/b", 247, 2⟩, ⟨"sch2:partIV/43F", "153", "", 247, 56⟩, ⟨"sch2:partIV/43F", "2", "62A", 1, 338⟩, ⟨"sch2:partIV/43G", "153", "", 247, 56⟩, ⟨"sch2:partIV/43H", "153", "1/b", 247, 2⟩, ⟨"sch2:partIV/45", "153", "1", 247, 0⟩, ⟨"sch2:partIV/45A", "153", "1/a", 247, 1⟩, ⟨"sch2:partIV/45A", "153", "1/b", 247, 2⟩, ⟨"sch2:partIV/45A", "153", "1/a", 247, 1⟩, ⟨"sch2:partIV/45A", "153", "1/b", 247, 2⟩, ⟨"sch2:partIV/45A", "153", "1/a", 247, 1⟩, ⟨"sch2:partIV/45A", "153", "1/b", 247, 2⟩, ⟨"sch2:partIV/45B", "153", "", 247, 56⟩, ⟨"sch2:partIV/46", "153", "1", 247, 0⟩, ⟨"sch2:partIV/46AA", "153", "", 247, 56⟩, ⟨"sch2:partIV/46AA", "181", "", 292, 5⟩, ⟨"sch2:partIV/47A", "153", "", 247, 56⟩, ⟨"sch2:partIV/47A", "148", "", 238, 20⟩, ⟨"sch2:partIV/47B", "150", "", 240, 0⟩, ⟨"sch2:partIV/47B", "151", "", 242, 10⟩, ⟨"sch2:partIV/47C", "154", "1", 250, 0⟩, ⟨"sch2:partIV/47C", "148", "", 238, 20⟩, ⟨"sch2:partIV/47D", "153", "3/a", 247, 10⟩]
def instr_334_internalRefs_9 : List InternalRef :=
  [⟨"sch2:partIV/56", "148", "", 238, 20⟩, ⟨"sch2:partIV/56F", "156A", "2", 255, 1⟩, ⟨"sch2:partIV/56F", "169", "1/a", 274, 1⟩, ⟨"sch2:partIV/59", "151", "", 242, 10⟩, ⟨"sch2:partIV/60", "148", "", 238, 20⟩, ⟨"sch2:partIV/60", "153", "", 247, 56⟩, ⟨"sch2:partIV/60A", "148", "", 238, 20⟩, ⟨"sch2:partIV/60B", "148", "", 238, 20⟩, ⟨"sch2:partIV/60C", "148", "", 238, 20⟩, ⟨"sch2:partIV/60D", "148", "", 238, 20⟩, ⟨"sch2:partIV/60DA", "148", "", 238, 20⟩, ⟨"sch2:partIV/60E", "148", "", 238, 20⟩, ⟨"sch2:partIV/62", "97", "", 141, 17⟩, ⟨"sch2:partIV/66", "235", "", 404, 9⟩, ⟨"sch2:partIV/67", "150", "", 240, 0⟩, ⟨"sch2:partIV/67", "151", "", 242, 10⟩, ⟨"sch2:partIV/67", "152", "", 245, 44⟩, ⟨"sch2:partIV/67", "153", "", 247, 56⟩, ⟨"sch2:partIV/67", "233", "", 399, 6⟩, ⟨"sch2:partIV/67A", "100B", "", 154, 8⟩, ⟨"sch2:partIV/68", "151", "", 242, 10⟩, ⟨"sch2:partIV/68", "153", "", 247, 56⟩, ⟨"sch2:partIV/68", "155", "", 253, 13⟩, ⟨"sch2:partIV/69", "150", "", 240, 0⟩, ⟨"sch2:partIV/69", "151", "", 242, 10⟩, ⟨"sch2:partIV/69", "152", "", 245, 44⟩, ⟨"sch2:partIV/69", "153", "", 247, 56⟩, ⟨"sch2:partIV/69", "233", "", 399, 6⟩, ⟨"sch2:partIV/70", "148", "", 238, 20⟩, ⟨"sch2:partIV/72", "150", "", 240, 0⟩, ⟨"sch2:partIV/72", "151", "", 242, 10⟩, ⟨"sch2:partIV/72", "152", "", 245, 44⟩, ⟨"sch2:partIV/72", "153", "", 247, 56⟩, ⟨"sch2:partIV/72", "233", "", 399, 6⟩, ⟨"sch2:partIV/72AA", "152", "", 245, 44⟩, ⟨"sch2:partIV/74", "22", "8", 35, 11⟩, ⟨"sch2:partIV/75", "22", "15", 35, 24⟩, ⟨"sch2:partIV/77", "148", "", 238, 20⟩, ⟨"sch2:partIV/77", "153", "", 247, 56⟩, ⟨"sch2:partIV/78", "150", "", 240, 0⟩, ⟨"sch2:partIV/79A", "153", "1/b", 247, 2⟩, ⟨"sch2:partIV/91", "148", "", 238, 20⟩, ⟨"sch2:partIV/92", "148", "", 238, 20⟩, ⟨"sch2:partIV/93", "154", "1", 250, 0⟩, ⟨"sch2:partIV/95", "147", "", 236, 41⟩, ⟨"sch2:partIV/95", "151", "", 242, 10⟩, ⟨"sch2:partIV/95", "152", "", 245, 44⟩, ⟨"sch2:partIV/95", "236A", "", 408, 7⟩, ⟨"sch2:partIV/95", "236K", "", 420, 6⟩, ⟨"sch2:partIV/95A", "236A", "", 408, 7⟩, ⟨"sch2:partIV/96", "151", "", 242, 10⟩, ⟨"sch2:partIV/96", "153", "", 247, 56⟩, ⟨"sch2:partIV/96", "155", "", 253, 13⟩, ⟨"sch2:partIV/96", "236C", "", 410, 11⟩, ⟨"sch2:partIV/97", "236C", "", 410, 11⟩, ⟨"sch2:partIV/97A", "37", "", 53, 21⟩, ⟨"sch2:partIV/97A", "236C", "", 410, 11⟩, ⟨"sch2:partIV/97A", "236K", "", 420, 6⟩, ⟨"sch2:partIV/98", "148", "", 238, 20⟩, ⟨"sch2:partIV/98", "148", "", 238, 20⟩, ⟨"sch2:partIV/99", "148", "", 238, 20⟩, ⟨"sch2:partIV/102", "231B", "1A", 396, 2⟩, ⟨"sch2:partIV/102A", "233", "", 399, 6⟩, ⟨"sch2:partIV/103", "7B", "", 14, 5⟩, ⟨"sch2:partIV/104", "5A", "", 8, 5⟩, ⟨"sch2:partIV/104A", "4C", "", 6, 12⟩, ⟨"sch2:partIV/104A", "116", "", 185, 11⟩, ⟨"sch2:partIV/104B", "4C", "", 6, 12⟩, ⟨"sch2:partIV/105A", "177", "", 288, 40⟩, ⟨"sch2:partIV/105A", "214C", "", 354, 5⟩, ⟨"sch2:partIV/105A", "177", "", 288, 40⟩, ⟨"sch2:partIV/107", "111", "", 175, 22⟩, ⟨"sch2:partIV/111", "48", "", 66, 0⟩, ⟨"sch2:partIV/111A", "100BA", "", 155, 2⟩, ⟨"sch2:partIV/111AB", "100BA", "", 155, 2⟩, ⟨"sch2:partIV/111AC", "100BA", "", 155, 2⟩, ⟨"sch2:partIV/113", "147", "5B", 236, 25⟩, ⟨"sch2:partIV/114A", "114", "1/ae", 180, 5⟩, ⟨"sch2:partIV/114A", "181", "", 292, 5⟩, ⟨"sch2:partIV/115", "153", "", 247, 56⟩, ⟨"sch2:partIV/116", "151", "", 242, 10⟩, ⟨"sch2:partIV/119", "153", "1/a", 247, 1⟩, ⟨"sch2:partIV/121", "151", "", 242, 10⟩, ⟨"sch2:partIV/122", "236", "", 407, 10⟩, ⟨"sch2:partIV/123", "148", "", 238, 20⟩, ⟨"sch2:partIV/124", "148", "", 238, 20⟩, ⟨"sch3:partI", "22", "", 35, 28⟩, ⟨"sch3:partI", "22", "", 35, 28⟩, ⟨"sch3:partII", "23", "", 36, 10⟩, ⟨"sch3:partII/1", "23", "", 36, 10⟩, ⟨"sch3:partII/2", "23B", "", 38, 2⟩, ⟨"sch3:partIII", "25", "", 40, 5⟩, ⟨"sch3:partIII", "25", "", 40, 5⟩, ⟨"sch4:6D", "4B", "", 5, 10⟩, ⟨"sch4:6DA", "4C", "", 6, 12⟩, ⟨"sch4:6DA", "99D", "", 151, 8⟩, ⟨"sch5:partI/5", "22", "", 35, 28⟩, ⟨"sch5:partI/5", "24", "", 39, 17⟩, ⟨"sch5:partI/5", "22", "", 35, 28⟩, ⟨"sch5:partI/5", "23", "", 36, 10⟩, ⟨"sch5:partI/5", "24", "", 39, 17⟩, ⟨"sch5:partI/5", "22", "", 35, 28⟩, ⟨"sch5:partI/6", "57", "", 77, 9⟩, ⟨"sch5:partI/8", "22", "", 35, 28⟩, ⟨"sch5:partI/8", "23", "", 36, 10⟩, ⟨"sch5:partI/4AA", "4B", "", 5, 10⟩, ⟨"sch5:partI/4AB", "4C", "", 6, 12⟩, ⟨"sch5:partI/4AC", "99D", "", 151, 8⟩, ⟨"sch5:partII/2", "22", "", 35, 28⟩, ⟨"sch5:partII/2A", "4B", "", 5, 10⟩, ⟨"sch6:partI", "2", "", 1, 376⟩, ⟨"sch6:partII/6", "165", "", 266, 23⟩, ⟨"sch6:partII/6", "165", "", 266, 23⟩, ⟨"sch6:partIII", "2", "4", 1, 27⟩, ⟨"sch6:partIII", "21", "e", 34, 6⟩, ⟨"sch7:1", "22", "", 35, 28⟩, ⟨"sch7:1", "23", "", 36, 10⟩, ⟨"sch7:1", "24", "", 39, 17⟩, ⟨"sch7:1", "22", "8", 35, 11⟩, ⟨"sch7:1", "177", "", 288, 40⟩, ⟨"sch7:4", "105", "3", 165, 12⟩, ⟨"sch7:4", "105", "4", 165, 17⟩, ⟨"sch7:5", "147", "", 236, 41⟩, ⟨"sch7:5", "147", "", 236, 41⟩, ⟨"sch7:7A", "113", "", 177, 17⟩, ⟨"sch7:7A", "4B", "", 5, 10⟩, ⟨"sch7:7A", "4B", "", 5, 10⟩, ⟨"sch7:7A", "4C", "", 6, 12⟩, ⟨"sch7:7A", "4C", "", 6, 12⟩, ⟨"sch7:7A", "99D", "", 151, 8⟩, ⟨"sch7:7F", "80", "", 123, 21⟩, ⟨"sch7:8", "59B", "", 83, 18⟩, ⟨"sch7:8", "59AA", "", 82, 6⟩, ⟨"sch7:8A", "29", "", 44, 10⟩, ⟨"sch7:8A", "29A", "", 45, 3⟩, ⟨"sch8:1", "37A", "", 54, 17⟩, ⟨"sch8:1", "100B", "", 154, 8⟩, ⟨"sch8:1", "100B", "", 154, 8⟩, ⟨"sch8:1", "37A", "", 54, 17⟩, ⟨"sch8:1", "100B", "", 154, 8⟩, ⟨"sch8:1", "4B", "", 5, 10⟩, ⟨"sch8:2", "118", "", 188, 12⟩, ⟨"sch8:2", "118", "", 188, 12⟩, ⟨"sch8:4A", "4C", "", 6, 12⟩, ⟨"sch8:4A", "4C", "", 6, 12⟩, ⟨"sch8:6", "209", "", 344, 14⟩, ⟨"sch9:partI/1", "99A", "1", 148, 0⟩, ⟨"sch9:partI/5", "2", "28A", 1, 160⟩, ⟨"sch9:partI/5", "111", "", 175, 22⟩, ⟨"sch9:partII/1", "99A", "2", 148, 1⟩, ⟨"sch9:partII/5", "114", "6/ba", 180, 39⟩, ⟨"sch9:partII/6", "2", "28A", 1, 160⟩, ⟨"sch9:partIII/2", "177", "", 288, 40⟩, ⟨"sch9:partIII/2", "214C", "", 354, 5⟩, ⟨"sch9:partIII/10", "153", "", 247, 56⟩, ⟨"sch9:partIII/13", "116", "2", 185, 7⟩, ⟨"sch9:partIII/14", "122", "", 194, 25⟩, ⟨"sch9:partIII/14", "122", "8", 194, 22⟩, ⟨"sch9:partIII/15", "118", "2/b", 188, 3⟩, ⟨"sch9:partIII/15", "113", "3/a", 177, 13⟩, ⟨"sch10:1", "231B", "", 396, 22⟩, ⟨"sch10:1", "236K", "", 420, 6⟩, ⟨"sch10:1", "236C", "", 410, 11⟩, ⟨"sch10:1", "236G", "", 415, 2⟩, ⟨"sch10:1", "236H", "", 416, 2⟩, ⟨"sch10:2", "114", "", 180, 47⟩, ⟨"sch10:3", "118", "", 188, 12⟩, ⟨"sch10:3", "114", "3", 180, 28⟩, ⟨"sch10:3", "114", "4", 180, 34⟩, ⟨"sch10:3", "118", "", 188, 12⟩, ⟨"sch10:3", "111", "1/d", 175, 4⟩, ⟨"sch10:3", "111", "", 175, 22⟩, ⟨"sch10:3", "116", "1", 185, 0⟩, ⟨"sch10:3", "111", "", 175, 22⟩, ⟨"sch10:3", "177", "", 288, 40⟩, ⟨"sch10:3", "214C", "", 354, 5⟩, ⟨"sch10:4", "120", "1", 190, 0⟩, ⟨"sch10:5", "182", "", 299, 6⟩, ⟨"sch10:7", "182", "", 299, 6⟩, ⟨"sch10:7", "191", "", 309, 12⟩, ⟨"sch10:7", "165", "", 266, 23⟩, ⟨"sch10:10", "149", "", 239, 11⟩, ⟨"sch10:10", "151B", "", 244, 7⟩, ⟨"sch10:10", "152", "", 245, 44⟩, ⟨"sch10:10", "152", "", 245, 44⟩, ⟨"sch10:10", "152", "2", 245, 17⟩, ⟨"sch10:10", "152", "2", 245, 17⟩]
def instr_334_internalRefs_10 : List InternalRef :=
  [⟨"sch10:10", "154", "", 250, 7⟩, ⟨"sch10:10", "154A", "", 251, 17⟩, ⟨"sch10:10", "231AB", "", 395, 2⟩, ⟨"sch10:10", "234", "", 402, 7⟩, ⟨"sch10:10", "236", "", 407, 10⟩, ⟨"sch11:1", "100D", "", 157, 61⟩, ⟨"sch11:3", "100D", "3", 157, 14⟩, ⟨"sch11:5", "147", "", 236, 41⟩, ⟨"sch11:6", "100D", "", 157, 61⟩, ⟨"sch11:7", "150", "", 240, 0⟩, ⟨"sch11:7", "153", "", 247, 56⟩, ⟨"sch11:7", "153", "", 247, 56⟩, ⟨"sch11:7", "150", "", 240, 0⟩, ⟨"sch11:7", "100D", "7", 157, 43⟩, ⟨"sch11:8", "111", "", 175, 22⟩, ⟨"sch11:8", "100D", "3", 157, 14⟩, ⟨"sch11:8", "100D", "3", 157, 14⟩, ⟨"sch11:10", "100D", "", 157, 61⟩, ⟨"sch14:2", "177", "", 288, 40⟩, ⟨"sch14:2", "214C", "", 354, 5⟩, ⟨"sch14:8", "153", "1/a", 247, 1⟩, ⟨"sch14:9", "114C", "", 183, 17⟩]
def instr_334_internalRefs : List InternalRef :=
  instr_334_internalRefs_0 ++ (instr_334_internalRefs_1 ++ (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))))))
def instr_334_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 113), ("body:2", "Insurance Ordinance, 2000", 962), ("body:2", "Non-Banking Finance Companies and Notified Entities Regulations, 2007", 962), ("body:2", "ORD-LVII-1962", 49), ("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-2007", 243), ("body:2", "ACT-IV-2007", 243), ("body:2", "ACT-VII-1925", 811), ("body:2", "Real Estate Investment Trust Regulations, 2015", 962), ("body:2", "ACT-XIX-2017", 113), ("body:2", "ORD-LI-2002", 200), ("body:2", "ACT-XIX-2017", 113), ("body:2", "ACT-XIX-2017", 113), ("body:2", "House Building Finance Corporation Act, 1952", 962), ("body:2", "Non- Banking Finance Companies and Notified Entities Regulation, 2007", 962), ("body:2", "ACT-VII-1990", 796), ("body:2", "Khyber Pakhtunkhwa Local Government Act, 2013", 962), ("body:2", "Sindh Local Government Act, 2013", 962), ("body:2", "ACT-X-2015", 370), ("body:2", "Punjab Local Government Act, 2019", 962), ("body:2", "ORD-XXXI-1980", 473), ("body:2", "ORD-XXXI-1980", 473), ("body:2", "ACT-XIX-2017", 113), ("body:2", "Insurance Ordinance, 2000", 962), ("body:2", "ACT-XIX-2017", 113), ("body:2", "ACT-II-1882", 882), ("body:2", "Real Estate Investment Trust Regulations, 2015", 962), ("body:2", "Real Estate Investment Trust Regulations, 2015", 962), ("body:2", "Income Tax Ordinance, 1979", 962), ("body:2", "ACT-XIX-2017", 113), ("body:21", "ACT-VII-1990", 796), ("body:28", "House Building Finance Corporation Act, 1952", 962), ("body:28", "House Building Finance Corporation (Issue and Redemption of Certificates) Regulations, 1982", 962), ("body:28", "ORD-XXXI-1980", 473), ("body:31", "ACT-XIX-2017", 113), ("body:40", "ORD-XVIII-1980", 961), ("body:42", "ACT-IX-1972", 175), ("body:42", "ACT-XX-1948", 885), ("body:44A", "ACT-XXXV-2022", 277), ("body:49", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:53", "Finance Act, 2015", 962), ("body:56A", "ACT-XIX-2017", 113), ("body:59AA", "ACT-XIX-2017", 113), ("body:59AA", "ACT-XIX-2017", 113), ("body:59B", "ACT-XIX-2017", 113), ("body:60", "ORD-XVIII-1980", 961), ("body:60A", "ORD-XXXVI-1971", 957), ("body:60B", "ACT-XII-1968", 114), ("body:64B", "ACT-XIX-2017", 113), ("body:64D", "ACT-VII-1990", 796), ("body:64D", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:80", "ACT-XIX-2017", 113), ("body:92", "ORD-X-1961", 87), ("body:92", "ACT-XIV-1966", 133), ("body:97A", "ACT-XIX-2017", 113), ("body:97A", "ACT-XIX-2017", 113), ("body:97A", "ACT-XIX-2017", 113), ("body:97A", "ORD-LVII-1962", 49), ("body:97A", "ACT-XIX-2017", 113), ("body:97A", "ACT-XIX-2017", 113), ("body:97A", "ACT-XIX-2017", 113), ("body:97A", "ORD-LVII-1962", 49), ("body:97A", "ACT-XIX-2017", 113), ("body:97A", "ACT-XIX-2017", 113), ("body:97A", "ACT-XIX-2017", 113), ("body:97A", "ORD-LVII-1962", 49), ("body:99A", "ACT-VII-1990", 796), ("body:100C", "ACT-XIX-2017", 113), ("body:100C", "Mussalman Waqf Validating Act, 1913", 962), ("body:100D", "Tax Laws (Amendment) Ordinance, 2020", 962), ("body:100D", "Tax Law (Amendment) Ordinance, 2020", 962), ("body:100D", "Tax Laws (Amendment) Ordinance, 2020", 962), ("body:100D", "ACT-XIX-2017", 113), ("body:100D", "ACT-XV-2017", 432), ("body:100D", "ACT-IX-1932", 674), ("body:100D", "Tax Laws (Amendment) Ordinance, 2020", 962), ("body:100D", "Tax Laws (Amendment) Ordinance, 2020", 962), ("body:100D", "ACT-XXX-2018-2", 894), ("body:100D", "ACT-V-2017", 53)]
def instr_334_externalRefs_1 : List (String × String × Nat) :=
  [("body:100D", "Tax Laws (Amendment) Ordinance, 2020", 962), ("body:100D", "Tax Laws (Amendment) Ordinance, 2020", 962), ("body:107", "Freedom of Information Ordinance, 2002", 962), ("body:108B", "ACT-VII-1990", 796), ("body:108B", "ACT-VII-1990", 796), ("body:120B", "ACT-V-2019", 42), ("body:120B", "ACT-V-2019", 42), ("body:130", "Tax Laws (Amendment) Act, 2024", 962), ("body:130", "ORD-XLV-1977", 257), ("body:130", "ORD-X-1961", 87), ("body:130", "ORD-X-1961", 87), ("body:130", "ACT-XIV-1966", 133), ("body:132", "Tax Laws (Amendment) Act, 2024", 962), ("body:133", "ACT-V-1908", 108), ("body:133", "ACT-IX-1908", 431), ("body:133A", "ACT-IX-1908", 431), ("body:133A", "Finance Act, 2026", 962), ("body:134A", "ACT-VII-2023", 836), ("body:134A", "ORD-X-1961", 87), ("body:134A", "ACT-XIV-1966", 133), ("body:134A", "Income Tax (Amendment) Act, 2026", 962), ("body:134A", "Income Tax (Amendment) Act, 2026", 962), ("body:134A", "(Amendment) Act, 2026", 962), ("body:134A", "Income Tax (Amendment) Act, 2026", 962), ("body:134A", "Income Tax (Amendment) Act, 2026", 962), ("body:134A", "Income Tax (Amendment) Act, 2026", 962), ("body:134A", "Income Tax (Amendment) Act, 2026", 962), ("body:134A", "ACT-X-1897", 287), ("body:134A", "Income Tax (Amendment) Act, 2026", 962), ("body:138", "ACT-VII-1990", 796), ("body:138", "ACT-V-1908", 108), ("body:138A", "ACT-V-1908", 108), ("body:139", "ACT-XIX-2017", 113), ("body:148", "ACT-IV-1969", 150), ("body:148", "ACT-IV-1969", 150), ("body:148", "ACT-VII-1990", 796), ("body:148", "ACT-IV-1969", 150), ("body:151", "ORD-XVIII-1980", 961), ("body:153", "ACT-VII-1990", 796), ("body:154", "Export Processing Zone Authority Ordinance, 1980", 962), ("body:165", "ACT-XII-1992", 730), ("body:165", "ORD-LVII-1962", 49), ("body:165", "ACT-VII-1947", 276), ("body:165", "ACT-XXXIII-1956", 833), ("body:165A", "ORD-LVII-1962", 49), ("body:165A", "ACT-XII-1992", 730), ("body:165A", "ACT-VII-1947", 276), ("body:165A", "ACT-XXXIII-1956", 833), ("body:165AB", "ORD-LVII-1962", 49), ("body:165AB", "ACT-XXXIII-1956", 833), ("body:165AB", "ACT-XII-1992", 730), ("body:165B", "ORD-LVII-1962", 49), ("body:165B", "ACT-VII-1947", 276), ("body:171A", "ACT-III-2015", 800), ("body:172", "ACT-VI-1913", 481), ("body:175A", "ORD-VIII-2000", 502), ("body:175A", "ORD-XVIII-1979", 202), ("body:175AA", "ORD-LVII-1962", 49), ("body:176", "ACT-XIV-1966", 133), ("body:176", "ACT-V-1908", 108), ("body:177", "ORD-X-1961", 87), ("body:177", "ACT-XIV-1966", 133), ("body:177", "ACT-XIV-1966", 133), ("body:177", "ORD-X-1961", 87), ("body:177", "ACT-XIV-1966", 133), ("body:203", "ACT-IV-1969", 150), ("body:203", "ACT-V-1898", 109), ("body:203A", "ACT-V-1898", 109), ("body:203B", "ACT-V-1898", 109), ("body:203C", "ACT-V-1898", 109), ("body:203C", "ACT-V-1898", 109), ("body:203E", "ACT-V-1898", 109), ("body:203F", "ACT-V-1898", 109), ("body:203G", "ACT-V-1898", 109), ("body:203G", "ACT-V-1898", 109), ("body:204", "ACT-XLV-1860", 652), ("body:216", "PO-X-1984", 755), ("body:216", "ORD-XVIII-1999", 484), ("body:216", "ACT-VIII-1975", 251), ("body:216", "ACT-XXXIV-2017", 784), ("body:216", "ACT-XXX-2018-2", 894), ("body:216", "ACT-XXX-2018", 271), ("body:216", "ACT-V-2019", 42), ("body:216", "the Constitution", 962), ("body:216", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:216", "ACT-VII-1990", 796), ("body:216", "Wealth Tax Act, 1963", 962)]
def instr_334_externalRefs_2 : List (String × String × Nat) :=
  [("body:216", "ACT-IV-1969", 150), ("body:216", "ACT-II-1899", 829), ("body:216", "ACT-VII-1947", 276), ("body:216", "Securities and Exchange Ordinance, 1969", 962), ("body:216", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970", 962), ("body:216", "ACT-XIX-2017", 113), ("body:216", "ACT-XLII-1997", 801), ("body:216", "ACT-XLV-1860", 652), ("body:216", "ORD-XLV-1977", 257), ("body:216", "ORD-XXXV-2000", 220), ("body:216", "ACT-VII-2010", 27), ("body:216", "ORD-XVIII-1999", 484), ("body:216", "National Accountability Bureau Ordinance, 1999", 962), ("body:218", "ACT-V-1908", 108), ("body:218", "ACT-V-1908", 108), ("body:223", "ORD-X-1961", 87), ("body:223", "ACT-XIV-1966", 133), ("body:224", "ACT-XLV-1860", 652), ("body:224", "ACT-XLV-1860", 652), ("body:224", "ACT-XLV-1860", 652), ("body:225", "ACT-XIX-2017", 113), ("body:238", "Income Tax Ordinance, 1979", 962), ("body:239", "Tax Laws (Amendment) Act, 2024", 962), ("body:239A", "ACT-IV-2007", 243), ("body:241", "Finance Act, 2017", 962), ("body:242", "Tax Laws (Second Amendment) Ordinance, 2021", 962), ("sch1:partI/divisionIII/c", "Real Estate Investment Trust Regulations, 2015", 962), ("sch1:partI/divisionIX/2", "ACT-VII-1990", 796), ("sch1:partI/divisionIX/3", "ACT-VII-1990", 796), ("sch1:partIII/divisionI/c", "Real Estate Investment Trust Regulations, 2015", 962), ("sch1:partIV/divisionXIV/2", "ACT-VII-1990", 796), ("sch2:partI/22", "ACT-XIX-1925", 734), ("sch2:partI/24", "Central Employee Benevolent Fund and Group Insurance Act, 1969", 962), ("sch2:partI/26", "ACT-XII-1968", 114), ("sch2:partI/40", "ACT-LVIII-1973", 551), ("sch2:partI/2", "ACT-XIX-2017", 113), ("sch2:partI/3", "ACT-XIX-1925", 734), ("sch2:partI/3", "ACT-XIV-1976", 204), ("sch2:partI/3", "Punjab Pension Fund Act, 2007", 962), ("sch2:partI/3", "Sindh Province Pension Fund Ordinance, 2002", 962), ("sch2:partI/3", "Punjab General Provident Investment Fund Act, 2009", 962), ("sch2:partI/1", "ACT-XXXI-1958", 671), ("sch2:partI/1", "ACT-XXXVII-2016", 167), ("sch2:partI/1", "ACT-XXVIII-1956", 354), ("sch2:partI/1", "ORD-IX-1971", 41), ("sch2:partI/65A", "ORD-XVIII-1979", 202), ("sch2:partI/99", "Real Estate Investment Trust Regulations, 2015", 962), ("sch2:partI/99A", "Real Estate Investment Trust Regulations, 2015", 962), ("sch2:partI/99C", "Private Funds Regulations, 2015", 962), ("sch2:partI/103D", "ACT-XVII-2021", 825), ("sch2:partI/126D", "ORD-IV-1980", 236), ("sch2:partI/126E", "ACT-XX-2012", 823), ("sch2:partI/126EA", "ACT-XVII-2021", 825), ("sch2:partI/126EA", "ACT-XVII-2021", 825), ("sch2:partI/126EA", "ACT-XVII-2021", 825), ("sch2:partI/126M", "ACT-XIX-2017", 113), ("sch2:partI/132", "ACT-XIX-2017", 113), ("sch2:partI/145A", "Constitution (Twenty-fifth Amendment) Act, 2018", 962), ("sch2:partI/145A", "the Constitution", 962), ("sch2:partII/5AA", "ACT-XVIII-1944", 742), ("sch2:partII/5AB", "ACT-XVIII-1944", 742), ("sch2:partII/24C", "ACT-VII-1990", 796), ("sch2:partII/24C", "ACT-VII-1990", 796), ("sch2:partII/24D", "ACT-VII-1990", 796), ("sch2:partIII/9", "ACT-XIX-2017", 113), ("sch2:partIII/18", "Finance Act, 2018", 962), ("sch2:partIV/11A", "ACT-XXXVII-2016", 167)]
def instr_334_externalRefs_3 : List (String × String × Nat) :=
  [("sch2:partIV/5", "ACT-IV-1969", 150), ("sch2:partIV/5", "ACT-VII-1990", 796), ("sch2:partIV/5", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/13", "ACT-IV-1969", 150), ("sch2:partIV/13", "ACT-VII-1990", 796), ("sch2:partIV/13", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/19", "ACT-VII-1990", 796), ("sch2:partIV/19", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/23", "ACT-IV-1969", 150), ("sch2:partIV/23", "ACT-VII-1990", 796), ("sch2:partIV/23", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/60", "ACT-IV-1969", 150), ("sch2:partIV/60", "ACT-VII-1990", 796), ("sch2:partIV/60", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/62", "ACT-IV-1969", 150), ("sch2:partIV/62", "ACT-VII-1990", 796), ("sch2:partIV/62", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/63", "ACT-IV-1969", 150), ("sch2:partIV/63", "ACT-VII-1990", 796), ("sch2:partIV/63", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/69", "ACT-IV-1969", 150), ("sch2:partIV/69", "ACT-VII-1990", 796), ("sch2:partIV/69", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/75", "ACT-IV-1969", 150), ("sch2:partIV/75", "ACT-VII-1990", 796), ("sch2:partIV/75", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/78", "ACT-IV-1969", 150), ("sch2:partIV/78", "ACT-VII-1990", 796), ("sch2:partIV/78", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/87", "ACT-IV-1969", 150), ("sch2:partIV/87", "ACT-VII-1990", 796), ("sch2:partIV/87", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/96", "ACT-IV-1969", 150), ("sch2:partIV/96", "ACT-VII-1990", 796), ("sch2:partIV/96", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/110", "ACT-IV-1969", 150), ("sch2:partIV/110", "ACT-VII-1990", 796), ("sch2:partIV/110", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/113", "ACT-IV-1969", 150), ("sch2:partIV/113", "ACT-VII-1990", 796), ("sch2:partIV/113", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/122", "ACT-IV-1969", 150), ("sch2:partIV/122", "ACT-VII-1990", 796), ("sch2:partIV/122", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/14", "ACT-IV-1969", 150), ("sch2:partIV/14", "ACT-VII-1990", 796), ("sch2:partIV/14", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/43", "ACT-IV-1969", 150), ("sch2:partIV/43", "ACT-VII-1990", 796), ("sch2:partIV/43", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/45", "ACT-IV-1969", 150), ("sch2:partIV/45", "ACT-VII-1990", 796), ("sch2:partIV/45", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/49", "ACT-IV-1969", 150), ("sch2:partIV/49", "ACT-VII-1990", 796), ("sch2:partIV/49", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/52", "ACT-IV-1969", 150), ("sch2:partIV/52", "ACT-VII-1990", 796), ("sch2:partIV/52", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/68", "ACT-IV-1969", 150), ("sch2:partIV/68", "ACT-VII-1990", 796), ("sch2:partIV/68", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/75", "ACT-IV-1969", 150), ("sch2:partIV/75", "ACT-VII-1990", 796), ("sch2:partIV/75", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/91", "ACT-IV-1969", 150), ("sch2:partIV/91", "ACT-VII-1990", 796), ("sch2:partIV/91", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/107", "ACT-IV-1969", 150), ("sch2:partIV/107", "ACT-VII-1990", 796), ("sch2:partIV/107", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partIV/12P", "ACT-IV-1969", 150), ("sch2:partIV/19", "ACT-XIX-2017", 113), ("sch2:partIV/43C", "ACT-VII-1990", 796), ("sch2:partIV/43G", "ACT-XIV-2016", 284), ("sch2:partIV/47B", "Real Estate Investment Trust Regulations, 2015", 962), ("sch2:partIV/56", "ACT-IV-1969", 150), ("sch2:partIV/59", "ACT-XIX-2017", 113), ("sch2:partIV/60DA", "ACT-XVII-2021", 825), ("sch2:partIV/60DA", "ACT-XVII-2021", 825), ("sch2:partIV/60DA", "ACT-XVII-2021", 825), ("sch2:partIV/60DA", "ACT-XVII-2021", 825), ("sch2:partIV/67", "ACT-XXVIII-1956", 354), ("sch2:partIV/67A", "ACT-XXVIII-1956", 354), ("sch2:partIV/69", "ORD-IX-1971", 41), ("sch2:partIV/79A", "ACT-XVII-1996", 665), ("sch2:partIV/109A", "Constitution (Twenty-fifth Amendment) Act, 2018", 962), ("sch2:partIV/109A", "the Constitution", 962), ("sch2:partIV/110", "Constitution (Twenty-fifth Amendment) Act, 2018", 962), ("sch2:partIV/110", "the Constitution", 962)]
def instr_334_externalRefs_4 : List (String × String × Nat) :=
  [("sch4:1", "Insurance Ordinance, 2000", 962), ("sch4:2", "Insurance Ordinance, 2000", 962), ("sch4:2", "Insurance Ordinance, 2000", 962), ("sch4:2", "Insurance Ordinance, 2000", 962), ("sch4:2", "Insurance Ordinance, 2000", 962), ("sch4:5", "Insurance Ordinance, 2000", 962), ("sch4:5", "Insurance Ordinance, 2000", 962), ("sch4:7", "Insurance Ordinance, 2000", 962), ("sch4:7", "ACT-XLII-1997", 801), ("sch6:partI/15", "ACT-XIX-1925", 734), ("sch8:6", "ACT-XIX-2017", 113), ("sch9:partIII/16", "ACT-XXV-1997", 124), ("sch9:partIII/16", "ACT-XXVII-1997", 25), ("sch9:partIII/16", "ACT-VII-2010", 27), ("sch10:10", "Tax Laws (Second Amendment) Ordinance, 2022", 962)]
def instr_334_externalRefs : List (String × String × Nat) :=
  instr_334_externalRefs_0 ++ (instr_334_externalRefs_1 ++ (instr_334_externalRefs_2 ++ (instr_334_externalRefs_3 ++ (instr_334_externalRefs_4))))
def instr_334_defRefs : List (String × String × Nat) :=
  []
def instr_334 : Instr :=
  { code := "ORD-XLIX-2001",
    title := "Income Tax Ordinance, 2001 (Same as on the official website of FBR dated 31-06-2026)",
    year := 2001,
    sections := instr_334_sections,
    defs := instr_334_defs,
    internalRefs := instr_334_internalRefs,
    externalRefs := instr_334_externalRefs,
    defRefs := instr_334_defRefs }
def instr_334_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_334_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_0, [], []⟩ = instr_334_missing_sec_expected_0 := by decide +kernel
def instr_334_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_334_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_1, [], []⟩ = instr_334_missing_sec_expected_1 := by decide +kernel
def instr_334_missing_sec_expected_2 : List (String × String) :=
  []
theorem instr_334_missing_sec_2 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_2, [], []⟩ = instr_334_missing_sec_expected_2 := by decide +kernel
def instr_334_missing_sec_expected_3 : List (String × String) :=
  []
theorem instr_334_missing_sec_3 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_3, [], []⟩ = instr_334_missing_sec_expected_3 := by decide +kernel
def instr_334_missing_sec_expected_4 : List (String × String) :=
  []
theorem instr_334_missing_sec_4 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_4, [], []⟩ = instr_334_missing_sec_expected_4 := by decide +kernel
def instr_334_missing_sec_expected_5 : List (String × String) :=
  []
theorem instr_334_missing_sec_5 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_5, [], []⟩ = instr_334_missing_sec_expected_5 := by decide +kernel
def instr_334_missing_sec_expected_6 : List (String × String) :=
  []
theorem instr_334_missing_sec_6 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_6, [], []⟩ = instr_334_missing_sec_expected_6 := by decide +kernel
def instr_334_missing_sec_expected_7 : List (String × String) :=
  []
theorem instr_334_missing_sec_7 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_7, [], []⟩ = instr_334_missing_sec_expected_7 := by decide +kernel
def instr_334_missing_sec_expected_8 : List (String × String) :=
  []
theorem instr_334_missing_sec_8 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_8, [], []⟩ = instr_334_missing_sec_expected_8 := by decide +kernel
def instr_334_missing_sec_expected_9 : List (String × String) :=
  []
theorem instr_334_missing_sec_9 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_9, [], []⟩ = instr_334_missing_sec_expected_9 := by decide +kernel
def instr_334_missing_sec_expected_10 : List (String × String) :=
  []
theorem instr_334_missing_sec_10 : internalMissingSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_10, [], []⟩ = instr_334_missing_sec_expected_10 := by decide +kernel
theorem instr_334_missing_sec : internalMissingSectionFaults instr_334 = instr_334_missing_sec_expected_0 ++ (instr_334_missing_sec_expected_1 ++ (instr_334_missing_sec_expected_2 ++ (instr_334_missing_sec_expected_3 ++ (instr_334_missing_sec_expected_4 ++ (instr_334_missing_sec_expected_5 ++ (instr_334_missing_sec_expected_6 ++ (instr_334_missing_sec_expected_7 ++ (instr_334_missing_sec_expected_8 ++ (instr_334_missing_sec_expected_9 ++ (instr_334_missing_sec_expected_10)))))))))) :=
  ((splitMissingSection instr_334 instr_334_sections instr_334_internalRefs_0 (instr_334_internalRefs_1 ++ (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))))) rfl rfl).trans
    (appEq instr_334_missing_sec_0 ((splitMissingSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_1 ++ (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))))), [], []⟩) instr_334_sections instr_334_internalRefs_1 (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))))) rfl rfl).trans
    (appEq instr_334_missing_sec_1 ((splitMissingSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))), [], []⟩) instr_334_sections instr_334_internalRefs_2 (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))) rfl rfl).trans
    (appEq instr_334_missing_sec_2 ((splitMissingSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))), [], []⟩) instr_334_sections instr_334_internalRefs_3 (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))) rfl rfl).trans
    (appEq instr_334_missing_sec_3 ((splitMissingSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))), [], []⟩) instr_334_sections instr_334_internalRefs_4 (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))) rfl rfl).trans
    (appEq instr_334_missing_sec_4 ((splitMissingSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))), [], []⟩) instr_334_sections instr_334_internalRefs_5 (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))) rfl rfl).trans
    (appEq instr_334_missing_sec_5 ((splitMissingSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))), [], []⟩) instr_334_sections instr_334_internalRefs_6 (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))) rfl rfl).trans
    (appEq instr_334_missing_sec_6 ((splitMissingSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))), [], []⟩) instr_334_sections instr_334_internalRefs_7 (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))) rfl rfl).trans
    (appEq instr_334_missing_sec_7 ((splitMissingSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)), [], []⟩) instr_334_sections instr_334_internalRefs_8 (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)) rfl rfl).trans
    (appEq instr_334_missing_sec_8 ((splitMissingSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_9 ++ (instr_334_internalRefs_10), [], []⟩) instr_334_sections instr_334_internalRefs_9 (instr_334_internalRefs_10) rfl rfl).trans
    (appEq instr_334_missing_sec_9 instr_334_missing_sec_10))))))))))))))))))))
def instr_334_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_334_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_0, [], []⟩ = instr_334_omitted_sec_expected_0 := by decide +kernel
def instr_334_omitted_sec_expected_1 : List (String × String) :=
  [("body:65", "65D")]
theorem instr_334_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_1, [], []⟩ = instr_334_omitted_sec_expected_1 := by decide +kernel
def instr_334_omitted_sec_expected_2 : List (String × String) :=
  [("body:113C", "65D")]
theorem instr_334_omitted_sec_2 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_2, [], []⟩ = instr_334_omitted_sec_expected_2 := by decide +kernel
def instr_334_omitted_sec_expected_3 : List (String × String) :=
  []
theorem instr_334_omitted_sec_3 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_3, [], []⟩ = instr_334_omitted_sec_expected_3 := by decide +kernel
def instr_334_omitted_sec_expected_4 : List (String × String) :=
  []
theorem instr_334_omitted_sec_4 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_4, [], []⟩ = instr_334_omitted_sec_expected_4 := by decide +kernel
def instr_334_omitted_sec_expected_5 : List (String × String) :=
  [("body:168", "152A"), ("body:169", "152A")]
theorem instr_334_omitted_sec_5 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_5, [], []⟩ = instr_334_omitted_sec_expected_5 := by decide +kernel
def instr_334_omitted_sec_expected_6 : List (String × String) :=
  [("body:214E", "214D"), ("body:214E", "214D"), ("body:214E", "214D"), ("body:214E", "214D"), ("body:214E", "214D")]
theorem instr_334_omitted_sec_6 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_6, [], []⟩ = instr_334_omitted_sec_expected_6 := by decide +kernel
def instr_334_omitted_sec_expected_7 : List (String × String) :=
  []
theorem instr_334_omitted_sec_7 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_7, [], []⟩ = instr_334_omitted_sec_expected_7 := by decide +kernel
def instr_334_omitted_sec_expected_8 : List (String × String) :=
  []
theorem instr_334_omitted_sec_8 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_8, [], []⟩ = instr_334_omitted_sec_expected_8 := by decide +kernel
def instr_334_omitted_sec_expected_9 : List (String × String) :=
  []
theorem instr_334_omitted_sec_9 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_9, [], []⟩ = instr_334_omitted_sec_expected_9 := by decide +kernel
def instr_334_omitted_sec_expected_10 : List (String × String) :=
  []
theorem instr_334_omitted_sec_10 : internalOmittedSectionFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_10, [], []⟩ = instr_334_omitted_sec_expected_10 := by decide +kernel
theorem instr_334_omitted_sec : internalOmittedSectionFaults instr_334 = instr_334_omitted_sec_expected_0 ++ (instr_334_omitted_sec_expected_1 ++ (instr_334_omitted_sec_expected_2 ++ (instr_334_omitted_sec_expected_3 ++ (instr_334_omitted_sec_expected_4 ++ (instr_334_omitted_sec_expected_5 ++ (instr_334_omitted_sec_expected_6 ++ (instr_334_omitted_sec_expected_7 ++ (instr_334_omitted_sec_expected_8 ++ (instr_334_omitted_sec_expected_9 ++ (instr_334_omitted_sec_expected_10)))))))))) :=
  ((splitOmittedSection instr_334 instr_334_sections instr_334_internalRefs_0 (instr_334_internalRefs_1 ++ (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))))) rfl rfl).trans
    (appEq instr_334_omitted_sec_0 ((splitOmittedSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_1 ++ (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))))), [], []⟩) instr_334_sections instr_334_internalRefs_1 (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))))) rfl rfl).trans
    (appEq instr_334_omitted_sec_1 ((splitOmittedSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))), [], []⟩) instr_334_sections instr_334_internalRefs_2 (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))) rfl rfl).trans
    (appEq instr_334_omitted_sec_2 ((splitOmittedSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))), [], []⟩) instr_334_sections instr_334_internalRefs_3 (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))) rfl rfl).trans
    (appEq instr_334_omitted_sec_3 ((splitOmittedSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))), [], []⟩) instr_334_sections instr_334_internalRefs_4 (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))) rfl rfl).trans
    (appEq instr_334_omitted_sec_4 ((splitOmittedSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))), [], []⟩) instr_334_sections instr_334_internalRefs_5 (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))) rfl rfl).trans
    (appEq instr_334_omitted_sec_5 ((splitOmittedSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))), [], []⟩) instr_334_sections instr_334_internalRefs_6 (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))) rfl rfl).trans
    (appEq instr_334_omitted_sec_6 ((splitOmittedSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))), [], []⟩) instr_334_sections instr_334_internalRefs_7 (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))) rfl rfl).trans
    (appEq instr_334_omitted_sec_7 ((splitOmittedSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)), [], []⟩) instr_334_sections instr_334_internalRefs_8 (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)) rfl rfl).trans
    (appEq instr_334_omitted_sec_8 ((splitOmittedSection (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_9 ++ (instr_334_internalRefs_10), [], []⟩) instr_334_sections instr_334_internalRefs_9 (instr_334_internalRefs_10) rfl rfl).trans
    (appEq instr_334_omitted_sec_9 instr_334_omitted_sec_10))))))))))))))))))))
def instr_334_missing_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_334_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_0, [], []⟩ = instr_334_missing_sub_expected_0 := by decide +kernel
def instr_334_missing_sub_expected_1 : List (String × String × String) :=
  [("body:65", "64", "2"), ("body:65", "64", "2")]
theorem instr_334_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_1, [], []⟩ = instr_334_missing_sub_expected_1 := by decide +kernel
def instr_334_missing_sub_expected_2 : List (String × String × String) :=
  []
theorem instr_334_missing_sub_2 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_2, [], []⟩ = instr_334_missing_sub_expected_2 := by decide +kernel
def instr_334_missing_sub_expected_3 : List (String × String × String) :=
  [("body:130", "130", "3/13")]
theorem instr_334_missing_sub_3 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_3, [], []⟩ = instr_334_missing_sub_expected_3 := by decide +kernel
def instr_334_missing_sub_expected_4 : List (String × String × String) :=
  []
theorem instr_334_missing_sub_4 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_4, [], []⟩ = instr_334_missing_sub_expected_4 := by decide +kernel
def instr_334_missing_sub_expected_5 : List (String × String × String) :=
  []
theorem instr_334_missing_sub_5 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_5, [], []⟩ = instr_334_missing_sub_expected_5 := by decide +kernel
def instr_334_missing_sub_expected_6 : List (String × String × String) :=
  []
theorem instr_334_missing_sub_6 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_6, [], []⟩ = instr_334_missing_sub_expected_6 := by decide +kernel
def instr_334_missing_sub_expected_7 : List (String × String × String) :=
  []
theorem instr_334_missing_sub_7 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_7, [], []⟩ = instr_334_missing_sub_expected_7 := by decide +kernel
def instr_334_missing_sub_expected_8 : List (String × String × String) :=
  []
theorem instr_334_missing_sub_8 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_8, [], []⟩ = instr_334_missing_sub_expected_8 := by decide +kernel
def instr_334_missing_sub_expected_9 : List (String × String × String) :=
  []
theorem instr_334_missing_sub_9 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_9, [], []⟩ = instr_334_missing_sub_expected_9 := by decide +kernel
def instr_334_missing_sub_expected_10 : List (String × String × String) :=
  []
theorem instr_334_missing_sub_10 : internalMissingSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_10, [], []⟩ = instr_334_missing_sub_expected_10 := by decide +kernel
theorem instr_334_missing_sub : internalMissingSubFaults instr_334 = instr_334_missing_sub_expected_0 ++ (instr_334_missing_sub_expected_1 ++ (instr_334_missing_sub_expected_2 ++ (instr_334_missing_sub_expected_3 ++ (instr_334_missing_sub_expected_4 ++ (instr_334_missing_sub_expected_5 ++ (instr_334_missing_sub_expected_6 ++ (instr_334_missing_sub_expected_7 ++ (instr_334_missing_sub_expected_8 ++ (instr_334_missing_sub_expected_9 ++ (instr_334_missing_sub_expected_10)))))))))) :=
  ((splitMissingSub instr_334 instr_334_sections instr_334_internalRefs_0 (instr_334_internalRefs_1 ++ (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))))) rfl rfl).trans
    (appEq instr_334_missing_sub_0 ((splitMissingSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_1 ++ (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))))), [], []⟩) instr_334_sections instr_334_internalRefs_1 (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))))) rfl rfl).trans
    (appEq instr_334_missing_sub_1 ((splitMissingSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))), [], []⟩) instr_334_sections instr_334_internalRefs_2 (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))) rfl rfl).trans
    (appEq instr_334_missing_sub_2 ((splitMissingSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))), [], []⟩) instr_334_sections instr_334_internalRefs_3 (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))) rfl rfl).trans
    (appEq instr_334_missing_sub_3 ((splitMissingSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))), [], []⟩) instr_334_sections instr_334_internalRefs_4 (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))) rfl rfl).trans
    (appEq instr_334_missing_sub_4 ((splitMissingSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))), [], []⟩) instr_334_sections instr_334_internalRefs_5 (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))) rfl rfl).trans
    (appEq instr_334_missing_sub_5 ((splitMissingSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))), [], []⟩) instr_334_sections instr_334_internalRefs_6 (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))) rfl rfl).trans
    (appEq instr_334_missing_sub_6 ((splitMissingSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))), [], []⟩) instr_334_sections instr_334_internalRefs_7 (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))) rfl rfl).trans
    (appEq instr_334_missing_sub_7 ((splitMissingSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)), [], []⟩) instr_334_sections instr_334_internalRefs_8 (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)) rfl rfl).trans
    (appEq instr_334_missing_sub_8 ((splitMissingSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_9 ++ (instr_334_internalRefs_10), [], []⟩) instr_334_sections instr_334_internalRefs_9 (instr_334_internalRefs_10) rfl rfl).trans
    (appEq instr_334_missing_sub_9 instr_334_missing_sub_10))))))))))))))))))))
def instr_334_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_334_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_0, [], []⟩ = instr_334_omitted_sub_expected_0 := by decide +kernel
def instr_334_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_334_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_1, [], []⟩ = instr_334_omitted_sub_expected_1 := by decide +kernel
def instr_334_omitted_sub_expected_2 : List (String × String × String) :=
  [("body:114", "114", "1/ad")]
theorem instr_334_omitted_sub_2 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_2, [], []⟩ = instr_334_omitted_sub_expected_2 := by decide +kernel
def instr_334_omitted_sub_expected_3 : List (String × String × String) :=
  []
theorem instr_334_omitted_sub_3 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_3, [], []⟩ = instr_334_omitted_sub_expected_3 := by decide +kernel
def instr_334_omitted_sub_expected_4 : List (String × String × String) :=
  [("body:148", "148", "2")]
theorem instr_334_omitted_sub_4 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_4, [], []⟩ = instr_334_omitted_sub_expected_4 := by decide +kernel
def instr_334_omitted_sub_expected_5 : List (String × String × String) :=
  [("body:159", "159", "3"), ("body:159", "159", "4"), ("body:159", "159", "5")]
theorem instr_334_omitted_sub_5 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_5, [], []⟩ = instr_334_omitted_sub_expected_5 := by decide +kernel
def instr_334_omitted_sub_expected_6 : List (String × String × String) :=
  []
theorem instr_334_omitted_sub_6 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_6, [], []⟩ = instr_334_omitted_sub_expected_6 := by decide +kernel
def instr_334_omitted_sub_expected_7 : List (String × String × String) :=
  [("body:231B", "231B", "6/c"), ("body:240", "240", "2")]
theorem instr_334_omitted_sub_7 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_7, [], []⟩ = instr_334_omitted_sub_expected_7 := by decide +kernel
def instr_334_omitted_sub_expected_8 : List (String × String × String) :=
  []
theorem instr_334_omitted_sub_8 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_8, [], []⟩ = instr_334_omitted_sub_expected_8 := by decide +kernel
def instr_334_omitted_sub_expected_9 : List (String × String × String) :=
  [("sch2:partIV/56F", "169", "1/a")]
theorem instr_334_omitted_sub_9 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_9, [], []⟩ = instr_334_omitted_sub_expected_9 := by decide +kernel
def instr_334_omitted_sub_expected_10 : List (String × String × String) :=
  []
theorem instr_334_omitted_sub_10 : internalOmittedSubFaults ⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_10, [], []⟩ = instr_334_omitted_sub_expected_10 := by decide +kernel
theorem instr_334_omitted_sub : internalOmittedSubFaults instr_334 = instr_334_omitted_sub_expected_0 ++ (instr_334_omitted_sub_expected_1 ++ (instr_334_omitted_sub_expected_2 ++ (instr_334_omitted_sub_expected_3 ++ (instr_334_omitted_sub_expected_4 ++ (instr_334_omitted_sub_expected_5 ++ (instr_334_omitted_sub_expected_6 ++ (instr_334_omitted_sub_expected_7 ++ (instr_334_omitted_sub_expected_8 ++ (instr_334_omitted_sub_expected_9 ++ (instr_334_omitted_sub_expected_10)))))))))) :=
  ((splitOmittedSub instr_334 instr_334_sections instr_334_internalRefs_0 (instr_334_internalRefs_1 ++ (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))))) rfl rfl).trans
    (appEq instr_334_omitted_sub_0 ((splitOmittedSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_1 ++ (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))))), [], []⟩) instr_334_sections instr_334_internalRefs_1 (instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))))) rfl rfl).trans
    (appEq instr_334_omitted_sub_1 ((splitOmittedSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_2 ++ (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))), [], []⟩) instr_334_sections instr_334_internalRefs_2 (instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))))) rfl rfl).trans
    (appEq instr_334_omitted_sub_2 ((splitOmittedSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_3 ++ (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))), [], []⟩) instr_334_sections instr_334_internalRefs_3 (instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))))) rfl rfl).trans
    (appEq instr_334_omitted_sub_3 ((splitOmittedSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_4 ++ (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))), [], []⟩) instr_334_sections instr_334_internalRefs_4 (instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))))) rfl rfl).trans
    (appEq instr_334_omitted_sub_4 ((splitOmittedSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_5 ++ (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))), [], []⟩) instr_334_sections instr_334_internalRefs_5 (instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))))) rfl rfl).trans
    (appEq instr_334_omitted_sub_5 ((splitOmittedSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_6 ++ (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))), [], []⟩) instr_334_sections instr_334_internalRefs_6 (instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)))) rfl rfl).trans
    (appEq instr_334_omitted_sub_6 ((splitOmittedSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_7 ++ (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))), [], []⟩) instr_334_sections instr_334_internalRefs_7 (instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10))) rfl rfl).trans
    (appEq instr_334_omitted_sub_7 ((splitOmittedSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_8 ++ (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)), [], []⟩) instr_334_sections instr_334_internalRefs_8 (instr_334_internalRefs_9 ++ (instr_334_internalRefs_10)) rfl rfl).trans
    (appEq instr_334_omitted_sub_8 ((splitOmittedSub (⟨"", "", 0, instr_334_sections, [], instr_334_internalRefs_9 ++ (instr_334_internalRefs_10), [], []⟩) instr_334_sections instr_334_internalRefs_9 (instr_334_internalRefs_10) rfl rfl).trans
    (appEq instr_334_omitted_sub_9 instr_334_omitted_sub_10))))))))))))))))))))
def instr_334_external_expected_0 : List (String × String) :=
  [("body:2", "Insurance Ordinance, 2000"), ("body:2", "Non-Banking Finance Companies and Notified Entities Regulations, 2007"), ("body:2", "Central Board of Revenue Act, 1924"), ("body:2", "Real Estate Investment Trust Regulations, 2015"), ("body:2", "House Building Finance Corporation Act, 1952"), ("body:2", "Non- Banking Finance Companies and Notified Entities Regulation, 2007"), ("body:2", "Khyber Pakhtunkhwa Local Government Act, 2013"), ("body:2", "Sindh Local Government Act, 2013"), ("body:2", "Punjab Local Government Act, 2019"), ("body:2", "Insurance Ordinance, 2000"), ("body:2", "Real Estate Investment Trust Regulations, 2015"), ("body:2", "Real Estate Investment Trust Regulations, 2015"), ("body:2", "Income Tax Ordinance, 1979"), ("body:28", "House Building Finance Corporation Act, 1952"), ("body:28", "House Building Finance Corporation (Issue and Redemption of Certificates) Regulations, 1982"), ("body:49", "the Constitution of the Islamic Republic of Pakistan"), ("body:53", "Finance Act, 2015"), ("body:100C", "Mussalman Waqf Validating Act, 1913"), ("body:100D", "Tax Laws (Amendment) Ordinance, 2020"), ("body:100D", "Tax Law (Amendment) Ordinance, 2020"), ("body:100D", "Tax Laws (Amendment) Ordinance, 2020"), ("body:100D", "Tax Laws (Amendment) Ordinance, 2020"), ("body:100D", "Tax Laws (Amendment) Ordinance, 2020")]
theorem instr_334_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_334_externalRefs_0, []⟩ = instr_334_external_expected_0 := by decide +kernel
def instr_334_external_expected_1 : List (String × String) :=
  [("body:100D", "Tax Laws (Amendment) Ordinance, 2020"), ("body:100D", "Tax Laws (Amendment) Ordinance, 2020"), ("body:107", "Freedom of Information Ordinance, 2002"), ("body:130", "Tax Laws (Amendment) Act, 2024"), ("body:132", "Tax Laws (Amendment) Act, 2024"), ("body:133A", "Finance Act, 2026"), ("body:134A", "Income Tax (Amendment) Act, 2026"), ("body:134A", "Income Tax (Amendment) Act, 2026"), ("body:134A", "(Amendment) Act, 2026"), ("body:134A", "Income Tax (Amendment) Act, 2026"), ("body:134A", "Income Tax (Amendment) Act, 2026"), ("body:134A", "Income Tax (Amendment) Act, 2026"), ("body:134A", "Income Tax (Amendment) Act, 2026"), ("body:134A", "Income Tax (Amendment) Act, 2026"), ("body:154", "Export Processing Zone Authority Ordinance, 1980"), ("body:216", "the Constitution"), ("body:216", "Wealth Tax Act, 1963")]
theorem instr_334_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_334_externalRefs_1, []⟩ = instr_334_external_expected_1 := by decide +kernel
def instr_334_external_expected_2 : List (String × String) :=
  [("body:216", "Securities and Exchange Ordinance, 1969"), ("body:216", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970"), ("body:216", "National Accountability Bureau Ordinance, 1999"), ("body:238", "Income Tax Ordinance, 1979"), ("body:239", "Tax Laws (Amendment) Act, 2024"), ("body:241", "Finance Act, 2017"), ("body:242", "Tax Laws (Second Amendment) Ordinance, 2021"), ("sch1:partI/divisionIII/c", "Real Estate Investment Trust Regulations, 2015"), ("sch1:partIII/divisionI/c", "Real Estate Investment Trust Regulations, 2015"), ("sch2:partI/24", "Central Employee Benevolent Fund and Group Insurance Act, 1969"), ("sch2:partI/3", "Punjab Pension Fund Act, 2007"), ("sch2:partI/3", "Sindh Province Pension Fund Ordinance, 2002"), ("sch2:partI/3", "Punjab General Provident Investment Fund Act, 2009"), ("sch2:partI/99", "Real Estate Investment Trust Regulations, 2015"), ("sch2:partI/99A", "Real Estate Investment Trust Regulations, 2015"), ("sch2:partI/99C", "Private Funds Regulations, 2015"), ("sch2:partI/145A", "Constitution (Twenty-fifth Amendment) Act, 2018"), ("sch2:partI/145A", "the Constitution"), ("sch2:partIII/18", "Finance Act, 2018")]
theorem instr_334_external_2 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_334_externalRefs_2, []⟩ = instr_334_external_expected_2 := by decide +kernel
def instr_334_external_expected_3 : List (String × String) :=
  [("sch2:partIV/47B", "Real Estate Investment Trust Regulations, 2015"), ("sch2:partIV/109A", "Constitution (Twenty-fifth Amendment) Act, 2018"), ("sch2:partIV/109A", "the Constitution"), ("sch2:partIV/110", "Constitution (Twenty-fifth Amendment) Act, 2018"), ("sch2:partIV/110", "the Constitution")]
theorem instr_334_external_3 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_334_externalRefs_3, []⟩ = instr_334_external_expected_3 := by decide +kernel
def instr_334_external_expected_4 : List (String × String) :=
  [("sch4:1", "Insurance Ordinance, 2000"), ("sch4:2", "Insurance Ordinance, 2000"), ("sch4:2", "Insurance Ordinance, 2000"), ("sch4:2", "Insurance Ordinance, 2000"), ("sch4:2", "Insurance Ordinance, 2000"), ("sch4:5", "Insurance Ordinance, 2000"), ("sch4:5", "Insurance Ordinance, 2000"), ("sch4:7", "Insurance Ordinance, 2000"), ("sch10:10", "Tax Laws (Second Amendment) Ordinance, 2022")]
theorem instr_334_external_4 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_334_externalRefs_4, []⟩ = instr_334_external_expected_4 := by decide +kernel
theorem instr_334_external : externalFaults statuteIndex statuteIndexTree instr_334 = instr_334_external_expected_0 ++ (instr_334_external_expected_1 ++ (instr_334_external_expected_2 ++ (instr_334_external_expected_3 ++ (instr_334_external_expected_4)))) :=
  ((splitExternal statuteIndex statuteIndexTree instr_334 instr_334_externalRefs_0 (instr_334_externalRefs_1 ++ (instr_334_externalRefs_2 ++ (instr_334_externalRefs_3 ++ (instr_334_externalRefs_4)))) rfl).trans
    (appEq instr_334_external_0 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_334_externalRefs_1 ++ (instr_334_externalRefs_2 ++ (instr_334_externalRefs_3 ++ (instr_334_externalRefs_4))), []⟩) instr_334_externalRefs_1 (instr_334_externalRefs_2 ++ (instr_334_externalRefs_3 ++ (instr_334_externalRefs_4))) rfl).trans
    (appEq instr_334_external_1 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_334_externalRefs_2 ++ (instr_334_externalRefs_3 ++ (instr_334_externalRefs_4)), []⟩) instr_334_externalRefs_2 (instr_334_externalRefs_3 ++ (instr_334_externalRefs_4)) rfl).trans
    (appEq instr_334_external_2 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_334_externalRefs_3 ++ (instr_334_externalRefs_4), []⟩) instr_334_externalRefs_3 (instr_334_externalRefs_4) rfl).trans
    (appEq instr_334_external_3 instr_334_external_4))))))))
theorem instr_334_defrefs : defRefFaults instr_334 = [] := by decide +kernel
theorem instr_334_dup_secs : duplicateSectionKeys instr_334 = ["sch1:partI/divisionI/1", "sch1:partI/divisionI/1", "sch1:partI/divisionI/2", "sch1:partI/divisionI/1", "sch1:partI/divisionI/1", "sch1:partI/divisionI/2", "sch1:partI/divisionI/3", "sch1:partI/divisionI/4", "sch1:partI/divisionI/5", "sch1:partI/divisionI/6", "sch1:partI/divisionI/1", "sch1:partI/divisionI/1", "sch1:partI/divisionI/2", "sch1:partI/divisionIIA/1", "sch1:partI/divisionVII/1", "sch1:partI/divisionVIII/1", "sch1:partI/divisionIX/1", "sch1:partII/1", "sch1:partII/1", "sch1:partIII/divisionIA/a", "sch1:partIII/divisionIII/1", "sch1:partIII/divisionIVA/1", "sch1:partIII/divisionV/1", "sch1:partIII/divisionV/1", "sch1:partIV/divisionII/1", "sch1:partIV/divisionIII/1", "sch1:partIV/divisionIII/1", "sch1:partIV/divisionIII/1", "sch1:partIV/divisionIII/1", "sch1:partIV/divisionIII/1", "sch1:partIV/divisionIII/1", "sch1:partIV/divisionVII/1", "sch1:partIV/divisionVII/1", "sch1:partIV/divisionVII/1", "sch1:partIV/divisionVII/1", "sch1:partIV/divisionVII/9", "sch1:partIV/divisionVII/1", "sch1:partIV/divisionVII/1", "sch1:partIV/divisionXIV/1", "sch2:partI/3", "sch2:partI/2", "sch2:partI/3", "sch2:partI/1", "sch2:partI/1", "sch2:partI/2", "sch2:partII/1", "sch2:partIV/1", "sch2:partIV/3", "sch2:partIV/1", "sch2:partIV/1", "sch2:partIV/1", "sch2:partIV/1", "sch2:partIV/2", "sch2:partIV/3", "sch2:partIV/5", "sch2:partIV/1", "sch2:partIV/3", "sch2:partIV/14", "sch2:partIV/52", "sch2:partIV/75", "sch2:partIV/19", "sch2:partIV/45", "sch2:partIV/56", "sch2:partIV/60", "sch2:partIV/62", "sch2:partIV/68", "sch2:partIV/69", "sch2:partIV/75", "sch2:partIV/78", "sch2:partIV/91", "sch2:partIV/93", "sch2:partIV/96", "sch2:partIV/103", "sch2:partIV/107", "sch2:partIV/110", "sch2:partIV/111", "sch2:partIV/113", "sch2:partIV/114", "sch2:partIV/115", "sch2:partIV/116", "sch2:partIV/119", "sch2:partIV/120", "sch2:partIV/122", "sch5:partI/3", "sch5:partI/4", "sch5:partI/5", "sch5:partI/6", "sch5:partI/1", "sch5:partI/2", "sch5:partI/3", "sch5:partI/4", "sch5:partI/5", "sch5:partI/6", "sch5:partI/7", "sch5:partI/8", "sch5:partII/1", "sch5:partII/2", "sch6:partI/2", "sch6:partI/3", "sch6:partI/4", "sch6:partI/2", "sch6:partI/5", "sch6:partI/2", "sch6:partI/3", "sch6:partI/4", "sch6:partI/5", "sch6:partI/2", "sch6:partI/2", "sch6:partI/2", "sch6:partI/3", "sch6:partII/2", "sch6:partII/3", "sch6:partII/2", "sch6:partII/2", "sch6:partII/3", "sch6:partIII/2", "sch6:partIII/3", "sch6:partIII/2", "sch6:partIII/2", "sch6:partIII/3", "sch9:partI/1", "sch9:partIII/1", "sch9:partIII/1", "sch9:partIII/2", "sch9:partIII/3", "sch9:partIII/4", "sch9:partIII/5", "sch9:partIII/6", "sch14:1", "sch14:2", "sch14:1", "sch14:2"] := by decide +kernel
def instr_334_dup_subs_expected_0 : List (String × String) := []
theorem instr_334_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_0, [], [], [], []⟩ = instr_334_dup_subs_expected_0 := by decide +kernel
def instr_334_dup_subs_expected_1 : List (String × String) := []
theorem instr_334_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_1, [], [], [], []⟩ = instr_334_dup_subs_expected_1 := by decide +kernel
def instr_334_dup_subs_expected_2 : List (String × String) := []
theorem instr_334_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_2, [], [], [], []⟩ = instr_334_dup_subs_expected_2 := by decide +kernel
def instr_334_dup_subs_expected_3 : List (String × String) := []
theorem instr_334_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_3, [], [], [], []⟩ = instr_334_dup_subs_expected_3 := by decide +kernel
def instr_334_dup_subs_expected_4 : List (String × String) := []
theorem instr_334_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_4, [], [], [], []⟩ = instr_334_dup_subs_expected_4 := by decide +kernel
def instr_334_dup_subs_expected_5 : List (String × String) := []
theorem instr_334_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_5, [], [], [], []⟩ = instr_334_dup_subs_expected_5 := by decide +kernel
def instr_334_dup_subs_expected_6 : List (String × String) := []
theorem instr_334_dup_subs_6 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_6, [], [], [], []⟩ = instr_334_dup_subs_expected_6 := by decide +kernel
def instr_334_dup_subs_expected_7 : List (String × String) := []
theorem instr_334_dup_subs_7 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_7, [], [], [], []⟩ = instr_334_dup_subs_expected_7 := by decide +kernel
def instr_334_dup_subs_expected_8 : List (String × String) := []
theorem instr_334_dup_subs_8 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_8, [], [], [], []⟩ = instr_334_dup_subs_expected_8 := by decide +kernel
def instr_334_dup_subs_expected_9 : List (String × String) := []
theorem instr_334_dup_subs_9 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_9, [], [], [], []⟩ = instr_334_dup_subs_expected_9 := by decide +kernel
def instr_334_dup_subs_expected_10 : List (String × String) := []
theorem instr_334_dup_subs_10 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_10, [], [], [], []⟩ = instr_334_dup_subs_expected_10 := by decide +kernel
def instr_334_dup_subs_expected_11 : List (String × String) := []
theorem instr_334_dup_subs_11 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_11, [], [], [], []⟩ = instr_334_dup_subs_expected_11 := by decide +kernel
def instr_334_dup_subs_expected_12 : List (String × String) := []
theorem instr_334_dup_subs_12 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_12, [], [], [], []⟩ = instr_334_dup_subs_expected_12 := by decide +kernel
def instr_334_dup_subs_expected_13 : List (String × String) := []
theorem instr_334_dup_subs_13 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_13, [], [], [], []⟩ = instr_334_dup_subs_expected_13 := by decide +kernel
def instr_334_dup_subs_expected_14 : List (String × String) := []
theorem instr_334_dup_subs_14 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_14, [], [], [], []⟩ = instr_334_dup_subs_expected_14 := by decide +kernel
def instr_334_dup_subs_expected_15 : List (String × String) := []
theorem instr_334_dup_subs_15 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_15, [], [], [], []⟩ = instr_334_dup_subs_expected_15 := by decide +kernel
def instr_334_dup_subs_expected_16 : List (String × String) := []
theorem instr_334_dup_subs_16 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_16, [], [], [], []⟩ = instr_334_dup_subs_expected_16 := by decide +kernel
def instr_334_dup_subs_expected_17 : List (String × String) := []
theorem instr_334_dup_subs_17 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_17, [], [], [], []⟩ = instr_334_dup_subs_expected_17 := by decide +kernel
def instr_334_dup_subs_expected_18 : List (String × String) := []
theorem instr_334_dup_subs_18 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_18, [], [], [], []⟩ = instr_334_dup_subs_expected_18 := by decide +kernel
def instr_334_dup_subs_expected_19 : List (String × String) := []
theorem instr_334_dup_subs_19 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_19, [], [], [], []⟩ = instr_334_dup_subs_expected_19 := by decide +kernel
def instr_334_dup_subs_expected_20 : List (String × String) := []
theorem instr_334_dup_subs_20 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_20, [], [], [], []⟩ = instr_334_dup_subs_expected_20 := by decide +kernel
def instr_334_dup_subs_expected_21 : List (String × String) := []
theorem instr_334_dup_subs_21 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_21, [], [], [], []⟩ = instr_334_dup_subs_expected_21 := by decide +kernel
def instr_334_dup_subs_expected_22 : List (String × String) := []
theorem instr_334_dup_subs_22 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_22, [], [], [], []⟩ = instr_334_dup_subs_expected_22 := by decide +kernel
def instr_334_dup_subs_expected_23 : List (String × String) := []
theorem instr_334_dup_subs_23 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_23, [], [], [], []⟩ = instr_334_dup_subs_expected_23 := by decide +kernel
def instr_334_dup_subs_expected_24 : List (String × String) := []
theorem instr_334_dup_subs_24 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_24, [], [], [], []⟩ = instr_334_dup_subs_expected_24 := by decide +kernel
def instr_334_dup_subs_expected_25 : List (String × String) := []
theorem instr_334_dup_subs_25 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_25, [], [], [], []⟩ = instr_334_dup_subs_expected_25 := by decide +kernel
def instr_334_dup_subs_expected_26 : List (String × String) := []
theorem instr_334_dup_subs_26 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_26, [], [], [], []⟩ = instr_334_dup_subs_expected_26 := by decide +kernel
def instr_334_dup_subs_expected_27 : List (String × String) := []
theorem instr_334_dup_subs_27 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_27, [], [], [], []⟩ = instr_334_dup_subs_expected_27 := by decide +kernel
def instr_334_dup_subs_expected_28 : List (String × String) := []
theorem instr_334_dup_subs_28 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_28, [], [], [], []⟩ = instr_334_dup_subs_expected_28 := by decide +kernel
def instr_334_dup_subs_expected_29 : List (String × String) := []
theorem instr_334_dup_subs_29 : duplicateSubPaths ⟨"", "", 0, instr_334_sections_29, [], [], [], []⟩ = instr_334_dup_subs_expected_29 := by decide +kernel
theorem instr_334_dup_subs : duplicateSubPaths instr_334 = instr_334_dup_subs_expected_0 ++ (instr_334_dup_subs_expected_1 ++ (instr_334_dup_subs_expected_2 ++ (instr_334_dup_subs_expected_3 ++ (instr_334_dup_subs_expected_4 ++ (instr_334_dup_subs_expected_5 ++ (instr_334_dup_subs_expected_6 ++ (instr_334_dup_subs_expected_7 ++ (instr_334_dup_subs_expected_8 ++ (instr_334_dup_subs_expected_9 ++ (instr_334_dup_subs_expected_10 ++ (instr_334_dup_subs_expected_11 ++ (instr_334_dup_subs_expected_12 ++ (instr_334_dup_subs_expected_13 ++ (instr_334_dup_subs_expected_14 ++ (instr_334_dup_subs_expected_15 ++ (instr_334_dup_subs_expected_16 ++ (instr_334_dup_subs_expected_17 ++ (instr_334_dup_subs_expected_18 ++ (instr_334_dup_subs_expected_19 ++ (instr_334_dup_subs_expected_20 ++ (instr_334_dup_subs_expected_21 ++ (instr_334_dup_subs_expected_22 ++ (instr_334_dup_subs_expected_23 ++ (instr_334_dup_subs_expected_24 ++ (instr_334_dup_subs_expected_25 ++ (instr_334_dup_subs_expected_26 ++ (instr_334_dup_subs_expected_27 ++ (instr_334_dup_subs_expected_28 ++ (instr_334_dup_subs_expected_29))))))))))))))))))))))))))))) := ((splitDupSub instr_334_sections_0 (instr_334_sections_1 ++ (instr_334_sections_2 ++ (instr_334_sections_3 ++ (instr_334_sections_4 ++ (instr_334_sections_5 ++ (instr_334_sections_6 ++ (instr_334_sections_7 ++ (instr_334_sections_8 ++ (instr_334_sections_9 ++ (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))))))))))))))))))))).trans (appEq instr_334_dup_subs_0 ((splitDupSub instr_334_sections_1 (instr_334_sections_2 ++ (instr_334_sections_3 ++ (instr_334_sections_4 ++ (instr_334_sections_5 ++ (instr_334_sections_6 ++ (instr_334_sections_7 ++ (instr_334_sections_8 ++ (instr_334_sections_9 ++ (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))))))))))))))))))))))).trans (appEq instr_334_dup_subs_1 ((splitDupSub instr_334_sections_2 (instr_334_sections_3 ++ (instr_334_sections_4 ++ (instr_334_sections_5 ++ (instr_334_sections_6 ++ (instr_334_sections_7 ++ (instr_334_sections_8 ++ (instr_334_sections_9 ++ (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))))))))))))))))))).trans (appEq instr_334_dup_subs_2 ((splitDupSub instr_334_sections_3 (instr_334_sections_4 ++ (instr_334_sections_5 ++ (instr_334_sections_6 ++ (instr_334_sections_7 ++ (instr_334_sections_8 ++ (instr_334_sections_9 ++ (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))))))))))))))))))))).trans (appEq instr_334_dup_subs_3 ((splitDupSub instr_334_sections_4 (instr_334_sections_5 ++ (instr_334_sections_6 ++ (instr_334_sections_7 ++ (instr_334_sections_8 ++ (instr_334_sections_9 ++ (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))))))))))))))))).trans (appEq instr_334_dup_subs_4 ((splitDupSub instr_334_sections_5 (instr_334_sections_6 ++ (instr_334_sections_7 ++ (instr_334_sections_8 ++ (instr_334_sections_9 ++ (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))))))))))))))))))).trans (appEq instr_334_dup_subs_5 ((splitDupSub instr_334_sections_6 (instr_334_sections_7 ++ (instr_334_sections_8 ++ (instr_334_sections_9 ++ (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))))))))))))))).trans (appEq instr_334_dup_subs_6 ((splitDupSub instr_334_sections_7 (instr_334_sections_8 ++ (instr_334_sections_9 ++ (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))))))))))))))))).trans (appEq instr_334_dup_subs_7 ((splitDupSub instr_334_sections_8 (instr_334_sections_9 ++ (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))))))))))))).trans (appEq instr_334_dup_subs_8 ((splitDupSub instr_334_sections_9 (instr_334_sections_10 ++ (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))))))))))))))).trans (appEq instr_334_dup_subs_9 ((splitDupSub instr_334_sections_10 (instr_334_sections_11 ++ (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))))))))))).trans (appEq instr_334_dup_subs_10 ((splitDupSub instr_334_sections_11 (instr_334_sections_12 ++ (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))))))))))))).trans (appEq instr_334_dup_subs_11 ((splitDupSub instr_334_sections_12 (instr_334_sections_13 ++ (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))))))))).trans (appEq instr_334_dup_subs_12 ((splitDupSub instr_334_sections_13 (instr_334_sections_14 ++ (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))))))))))).trans (appEq instr_334_dup_subs_13 ((splitDupSub instr_334_sections_14 (instr_334_sections_15 ++ (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))))))).trans (appEq instr_334_dup_subs_14 ((splitDupSub instr_334_sections_15 (instr_334_sections_16 ++ (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))))))))).trans (appEq instr_334_dup_subs_15 ((splitDupSub instr_334_sections_16 (instr_334_sections_17 ++ (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))))).trans (appEq instr_334_dup_subs_16 ((splitDupSub instr_334_sections_17 (instr_334_sections_18 ++ (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))))))).trans (appEq instr_334_dup_subs_17 ((splitDupSub instr_334_sections_18 (instr_334_sections_19 ++ (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))))).trans (appEq instr_334_dup_subs_18 ((splitDupSub instr_334_sections_19 (instr_334_sections_20 ++ (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))))).trans (appEq instr_334_dup_subs_19 ((splitDupSub instr_334_sections_20 (instr_334_sections_21 ++ (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))))).trans (appEq instr_334_dup_subs_20 ((splitDupSub instr_334_sections_21 (instr_334_sections_22 ++ (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))))).trans (appEq instr_334_dup_subs_21 ((splitDupSub instr_334_sections_22 (instr_334_sections_23 ++ (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))))).trans (appEq instr_334_dup_subs_22 ((splitDupSub instr_334_sections_23 (instr_334_sections_24 ++ (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))))).trans (appEq instr_334_dup_subs_23 ((splitDupSub instr_334_sections_24 (instr_334_sections_25 ++ (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))))).trans (appEq instr_334_dup_subs_24 ((splitDupSub instr_334_sections_25 (instr_334_sections_26 ++ (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29))))).trans (appEq instr_334_dup_subs_25 ((splitDupSub instr_334_sections_26 (instr_334_sections_27 ++ (instr_334_sections_28 ++ (instr_334_sections_29)))).trans (appEq instr_334_dup_subs_26 ((splitDupSub instr_334_sections_27 (instr_334_sections_28 ++ (instr_334_sections_29))).trans (appEq instr_334_dup_subs_27 ((splitDupSub instr_334_sections_28 (instr_334_sections_29)).trans (appEq instr_334_dup_subs_28 instr_334_dup_subs_29))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem instr_334_body_gaps : bodySectionGaps instr_334 = [] := by decide +kernel

end PkLaw.Gen
