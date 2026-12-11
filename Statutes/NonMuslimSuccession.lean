import Statutes.Source
import Statutes.Succession

/-! # Succession Act, 1925 (XXXIX of 1925), Part V

These are allocation rules for Chapters II and III. Inputs describe legally
eligible survivors, groups, or branches after applying Part V's scope and the
stated conditions of the particular section. This file does not determine
intestacy, construct a pedigree, or decide the applicable chapter. For Chapter II
the widow-share rules can also be used for a surviving husband under section 35. -/

namespace Statutes.NonMuslimSuccession

open Statutes.Succession

private def successionPdf : String :=
  "pdfs/administrator4a6efe2b68e892d437aea98367cf6687-87bc70ab79b1.pdf"

private def successionAct : String := "Succession Act, 1925 (XXXIX of 1925)"

private def oneThird : Frac := ⟨1, 3, by decide⟩
private def twoThirds : Frac := ⟨2, 3, by decide⟩
private def oneHalf : Frac := ⟨1, 2, by decide⟩

private def equalShares (pool : Frac) (n : Nat) (hn : 0 < n) : List Frac :=
  List.replicate n (Frac.divPos pool n hn)

private theorem equal_shares_sum (pool : Frac) (n : Nat) (hn : 0 < n) :
    Frac.eq (Frac.sum (equalShares pool n hn)) pool := by
  apply Frac.eq_trans (Frac.sum_replicate n (Frac.divPos pool n hn))
  dsimp only [Frac.eq, Frac.scaleNum, Frac.divPos]
  rw [Nat.mul_comm n pool.num, z_mul_assoc, Nat.mul_comm n pool.den]

/-! ## Chapter II — Intestates other than Parsis -/

def sec33Text : StatutoryText :=
  { act := successionAct
    citation := "Section 33(a)–(c)"
    pdfFile := successionPdf
    pdfPage := 28
    verbatim := "(a) if he has also left any lineal descendants, one-third of his property shall belong to his widow, and the remaining two-thirds shall go to his lineal descendants, according to the rules hereinafter contained; (b) save as provided by section 33A, if he has left no lineal descendant, but has left persons who are of kindred to him, one-half of his property shall belong to his widow, and the other half shall go to those who are kindred to him, in the order and according to the rules hereinafter contained; (c) if he has left none who are of kindred to him, the whole of his property shall belong to his widow." }

/-- The widow's share and family residue, respectively. Apply to the post-charge
residue, rather than the full property, when section 33A(2)–(3) applies. A
surviving lineal descendant takes precedence over the `hasOtherKindred` flag. -/
def generalWidowDivision (hasLinealDescendants hasOtherKindred : Bool) : Frac × Frac :=
  if hasLinealDescendants then (oneThird, twoThirds)
  else if hasOtherKindred then (oneHalf, oneHalf)
  else (Frac.one, Frac.zero)

theorem general_widow_division_conserves (lineal kindred : Bool) :
    Frac.eq (Frac.add (generalWidowDivision lineal kindred).1
      (generalWidowDivision lineal kindred).2) Frac.one := by
  cases lineal <;> cases kindred <;> decide +kernel

def sec33AFirstPageText : StatutoryText :=
  { act := successionAct
    citation := "Section 33A(1)–(3)"
    pdfFile := successionPdf
    pdfPage := 28
    verbatim := "(1) Where the intestate has left a widow but no lineal descendants and the nett value of his property does not exceed five thousand rupees, the whole of his property shall belong to the widow. (2) Where the nett value of the property exceeds the sum of five thousand rupees, the widow shall be entitled to five thousand rupees thereof and shall have a charge upon the whole of such property for such sum of five thousand rupees, with interest thereon from the date of the death of the intestate at 4 per cent per annum until payment. (3) The provision for the widow made by this section shall be in addition and without prejudice to her interest and share in the residue of the estate of such intestate remaining after payment of the said sum of five thousand rupees with interest as aforesaid, and such residue shall be distributed in accordance with the provisions of section 33 as if it were the whole of such intestate’ s property." }

/-- A charge states the principal plus accrued interest in rupees, and the
section 33 fractions that apply to what remains after payment. It does not
assume that the net estate suffices to pay the charge plus interest. -/
inductive WidowProvision where
  | wholeEstate
  | charge (amountRupees widowResidueShare kindredResidueShare : Frac)

/-- For an eligible widow with no lineal descendants. `netRupees` is the net
value under section 33A(4), and `elapsedYears` is measured from death to payment. -/
def widowProvision (netRupees elapsedYears : Frac) (hasKindred : Bool) : WidowProvision :=
  if netRupees.num ≤ 5000 * netRupees.den then .wholeEstate
  else
    let residue := generalWidowDivision false hasKindred
    .charge (Frac.add ⟨5000, 1, by decide⟩ (Frac.scaleNum 200 elapsedYears))
      residue.1 residue.2

theorem widow_provision_includes_exact_threshold (elapsedYears : Frac) (hasKindred : Bool) :
    widowProvision ⟨5000, 1, by decide⟩ elapsedYears hasKindred = .wholeEstate := by
  unfold widowProvision
  rw [if_pos (by decide +kernel)]

theorem widow_provision_charges_4_percent_for_one_year :
    widowProvision ⟨10000, 1, by decide⟩ Frac.one true =
      .charge ⟨5200, 1, by decide⟩ oneHalf oneHalf := by
  rfl

def sec33ASecondPageText : StatutoryText :=
  { act := successionAct
    citation := "Section 33A(4)–(5)"
    pdfFile := successionPdf
    pdfPage := 29
    verbatim := "(4) The nett value of the property shall be ascertained by deducting from the gross value thereof all debts, and all funeral and administration expenses of the intestate, and all other lawful liabilities and charges to which the property shall be subject. (5) This section shall not apply___ (a) to the property of― (i) any Pakistan Christian, (ii) any child or grandchild of any male person who is or was at the time of his death a Pakistan Christian, or (iii) any person professing the Hindu, Buddhist, Sikh or Jaina religion the succession to whose property is, under section 24 of the Special Marriage Act, 1872 (III of 1872), regulated by the provisions of this Act; (b) unless the deceased dies intestate in respect of all his property." }

/-- The excluded religious and family categories are those of subsection (5),
not every person whose estate falls within Chapter II. -/
def widowProvisionApplies (hasWidow hasLinealDescendants whollyIntestate
    pakistanChristian childOrGrandchildOfPakistanChristianMan specialMarriageActClass : Bool) :
    Bool :=
  hasWidow && !hasLinealDescendants && whollyIntestate && !pakistanChristian &&
    !childOrGrandchildOfPakistanChristianMan && !specialMarriageActClass

theorem widow_provision_excludes_pakistan_christians (widow lineal whole family special : Bool) :
    widowProvisionApplies widow lineal whole true family special = false := by
  cases widow <;> cases lineal <;> cases whole <;> rfl

def sec36Text : StatutoryText :=
  { act := successionAct
    citation := "Section 36"
    pdfFile := successionPdf
    pdfPage := 29
    verbatim := "The rules for the distribution of the intestate’s property (after deducting the widow’s share, if he has left a widow) amongst his lineal descendants shall be those contained in sections 37 to 40." }

def generalLinealPool (hasWidow : Bool) : Frac :=
  if hasWidow then (generalWidowDivision true false).2 else Frac.one

def sec37Text : StatutoryText :=
  { act := successionAct
    citation := "Section 37"
    pdfFile := successionPdf
    pdfPage := 29
    verbatim := "Where the intestate has left surviving him a child or children, but no more remote lineal descendant through a deceased child, the property shall belong to his surviving child, if there is only one, or shall be equally divided among all his surviving children." }

/-- There is at least one living child and no surviving branch of a deceased child. -/
def generalChildShare (hasWidow : Bool) (n : Nat) (hn : 0 < n) : Frac :=
  Frac.divPos (generalLinealPool hasWidow) n hn

theorem widow_and_children_conserve (n : Nat) (hn : 0 < n) :
    Frac.eq (Frac.add (generalWidowDivision true false).1
      (Frac.sum (List.replicate n (generalChildShare true n hn)))) Frac.one := by
  apply Frac.eq_trans (Frac.add_congr (Frac.eq_refl _) (equal_shares_sum _ n hn))
  exact general_widow_division_conserves true false

theorem children_without_widow_conserve (n : Nat) (hn : 0 < n) :
    Frac.eq (Frac.sum (List.replicate n (generalChildShare false n hn))) Frac.one :=
  equal_shares_sum Frac.one n hn

def sec38Text : StatutoryText :=
  { act := successionAct
    citation := "Section 38"
    pdfFile := successionPdf
    pdfPage := 29
    verbatim := "Where the intestate has not left surviving him any child, but has left a grandchild or grandchildren and no more remote descendant through a deceased grandchild, the property shall belong to his surviving grandchild if there is only one, or shall be equally divided among all his surviving grandchildren." }

def generalGrandchildShare (hasWidow : Bool) (n : Nat) (hn : 0 < n) : Frac :=
  Frac.divPos (generalLinealPool hasWidow) n hn

def sec39Text : StatutoryText :=
  { act := successionAct
    citation := "Section 39"
    pdfFile := successionPdf
    pdfPage := 30
    verbatim := "In like manner the property shall go to the surviving lineal descendants who are nearest in degree to the intestate, where they are all in the degree of great-grandchildren to him, or are all in a more remote degree." }

/-- `n` counts the surviving lineal descendants in the same nearest degree. -/
def generalSameDegreeLinealShare (hasWidow : Bool) (n : Nat) (hn : 0 < n) : Frac :=
  Frac.divPos (generalLinealPool hasWidow) n hn

def sec40Text : StatutoryText :=
  { act := successionAct
    citation := "Section 40(1)–(2)"
    pdfFile := successionPdf
    pdfPage := 30
    verbatim := "the property shall be divided into such a number of equal shares as may correspond with the number of the lineal descendants of the intestate who either stood in the nearest degree of kindred to him at his decease, or, having been of the like degree of kindred to him, died before him, leaving lineal descendants who survived him. (2) One of such shares shall be allotted to each of the lineal descendants who stood in the nearest degree of kindred to the intestate at his decease; and one of such shares shall be allotted in respect of each of such deceased lineal descendants; and the share allotted in respect of each of such deceased lineal descendants shall belong to his surviving child or children or more remote lineal descendants, as the case may be;" }

/-- Divide the current pool among living members of the nearest degree and
represented branches at that degree. At the top level of s. 40, `living > 0`
(if no member of the nearest degree survives, ss. 38–39 divide per capita
among the next degree instead); inside a deceased member's branch (s. 40(2)),
`living` may be `0`. -/
def generalLinealBranchShare (pool : Frac) (living represented : Nat)
    (h : 0 < living + represented) : Frac :=
  Frac.divPos pool (living + represented) h

def sec41Text : StatutoryText :=
  { act := successionAct
    citation := "Section 41"
    pdfFile := successionPdf
    pdfPage := 31
    verbatim := "Where an intestate has left no lineal descendants, the rules for the distribution of his property (after deducting the widow’s share, if he has left a widow) shall be those contained in sections 42 to 48." }

/-- A section 42–48 pool has eligible kindred but no lineal descendants. When
section 33A applies, the fractions here refer to the post-charge residue. -/
def generalKindredPool (hasWidow : Bool) : Frac :=
  if hasWidow then (generalWidowDivision false true).2 else Frac.one

def sec42Text : StatutoryText :=
  { act := successionAct
    citation := "Section 42"
    pdfFile := successionPdf
    pdfPage := 31
    verbatim := "If the intestate’s father is living, he shall succeed to the property." }

def generalFatherShare (hasWidow : Bool) : Frac :=
  generalKindredPool hasWidow

theorem father_and_widow_conserve :
    Frac.eq (Frac.add (generalWidowDivision false true).1 (generalFatherShare true))
      Frac.one := general_widow_division_conserves false true

theorem father_without_widow_conserves :
    Frac.eq (generalFatherShare false) Frac.one := rfl

def sec43Text : StatutoryText :=
  { act := successionAct
    citation := "Section 43"
    pdfFile := successionPdf
    pdfPage := 31
    verbatim := "If the intestate’s father is dead, but the intestate’s mother is living and there are also brothers or sisters of the intestate living, and there is no child living of any deceased brother or sister, the mother and each living brother or sister shall succeed to the property in equal shares." }

/-- For a living mother, at least one living sibling, and no children of
deceased siblings. The father has died. -/
def generalMotherOrSiblingShare (hasWidow : Bool) (livingSiblings : Nat)
    (_h : 0 < livingSiblings) : Frac :=
  Frac.divPos (generalKindredPool hasWidow) (livingSiblings + 1) (Nat.zero_lt_succ _)

theorem widow_mother_and_siblings_conserve (n : Nat) (hn : 0 < n) :
    Frac.eq (Frac.add (generalWidowDivision false true).1
      (Frac.sum (generalMotherOrSiblingShare true n hn ::
        List.replicate n (generalMotherOrSiblingShare true n hn)))) Frac.one := by
  apply Frac.eq_trans (Frac.add_congr (Frac.eq_refl _) (equal_shares_sum _ (n + 1) _))
  exact general_widow_division_conserves false true

theorem mother_and_siblings_without_widow_conserve (n : Nat) (hn : 0 < n) :
    Frac.eq (Frac.sum (generalMotherOrSiblingShare false n hn ::
      List.replicate n (generalMotherOrSiblingShare false n hn))) Frac.one :=
  equal_shares_sum Frac.one (n + 1) (Nat.zero_lt_succ n)

def sec44Text : StatutoryText :=
  { act := successionAct
    citation := "Section 44"
    pdfFile := successionPdf
    pdfPage := 31
    verbatim := "If the intestate’s father is dead, but the intestate’s mother is living, and if any brother or sister and the child or children of any brother or sister who may have died in the intestate’s lifetime are also living then the mother and each living brother or sister, and the living child or children of each deceased brother or sister, shall be entitled to the property in equal shares, such children (if more than one) taking in equal shares only the shares which their respective parents would have taken if living at the intestate’s death." }

/-- Every living sibling, each represented sibling, and the mother have one
unit. A represented sibling's unit is then split among that sibling's children. -/
def generalMotherAndSiblingBranchShare (hasWidow : Bool) (living represented : Nat)
    (_hl : 0 < living) (_hr : 0 < represented) : Frac :=
  Frac.divPos (generalKindredPool hasWidow) (living + represented + 1) (Nat.zero_lt_succ _)

def sec45Text : StatutoryText :=
  { act := successionAct
    citation := "Section 45"
    pdfFile := successionPdf
    pdfPage := 31
    verbatim := "If the intestate’s father is dead, but the intestate’s mother is living, and the brothers and sisters are all dead, but all or any of them have left children who survived the intestate, the mother and the child or children of each deceased brother or sister shall be entitled to the property in equal shares, such children (if more than one) taking in equal shares only the shares which their respective parents would have taken if living at the intestate’s death." }

def generalMotherAndDeceasedSiblingBranchShare (hasWidow : Bool) (represented : Nat)
    (_h : 0 < represented) : Frac :=
  Frac.divPos (generalKindredPool hasWidow) (represented + 1) (Nat.zero_lt_succ _)

def sec46Text : StatutoryText :=
  { act := successionAct
    citation := "Section 46"
    pdfFile := successionPdf
    pdfPage := 32
    verbatim := "If the intestate’s father is dead, but the intestate’s mother is living, and there is neither brother, nor sister, nor child of any brother or sister of the intestate, the property shall belong to the mother." }

def generalMotherOnlyShare (hasWidow : Bool) : Frac :=
  generalKindredPool hasWidow

def sec47Text : StatutoryText :=
  { act := successionAct
    citation := "Section 47"
    pdfFile := successionPdf
    pdfPage := 32
    verbatim := "Where the intestate has left neither lineal descendant, nor father, nor mother, the property shall be divided equally between his brothers and sisters and the child or children of such of them as may have died before him, such children (if more than one) taking in equal shares only the shares which their respective parents would have taken if living at the intestate’s death." }

/-- Under s. 47, at least one brother or sister survives (`0 < living`); if no
brother or sister survives, s. 48 applies instead and nephews/nieces take equally
per capita rather than per branch. -/
def generalSiblingBranchShare (hasWidow : Bool) (living represented : Nat)
    (hl : 0 < living) : Frac :=
  Frac.divPos (generalKindredPool hasWidow) (living + represented)
    (Nat.lt_of_lt_of_le hl (Nat.le_add_right living represented))

/-- Under sections 44, 45 and 47 this splits one represented sibling's share,
not the whole pool, among that sibling's surviving children. -/
def generalRepresentedSiblingChildShare (branchShare : Frac) (n : Nat) (hn : 0 < n) : Frac :=
  Frac.divPos branchShare n hn

def sec48Text : StatutoryText :=
  { act := successionAct
    citation := "Section 48"
    pdfFile := successionPdf
    pdfPage := 32
    verbatim := "Where the intestate has left neither lineal descendant, nor parent, nor brother, nor sister, his property shall be divided equally among those of his relatives who are in the nearest degree of kindred to him." }

/-- `n` counts relatives in the nearest eligible degree, when section 48 applies. -/
def generalNearestKindredShare (hasWidow : Bool) (n : Nat) (hn : 0 < n) : Frac :=
  Frac.divPos (generalKindredPool hasWidow) n hn

/-! ## Chapter III — Parsi intestates -/

private def totalUnits : List Nat → Nat
  | [] => 0
  | w :: ws => w + totalUnits ws

private def unitShare (pool : Frac) (units : Nat) (h : 0 < units) (weight : Nat) : Frac :=
  Frac.scaleNum weight (Frac.divPos pool units h)

private theorem grouped_unit_sum (f : Frac) (weights : List Nat) :
    Frac.eq (Frac.sum (weights.map (fun w => Frac.scaleNum w f)))
      (Frac.scaleNum (totalUnits weights) f) := by
  induction weights with
  | nil =>
    dsimp only [List.map, Frac.sum, Frac.eq, Frac.zero, Frac.scaleNum, totalUnits]
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | cons w ws ih =>
    dsimp only [List.map, Frac.sum, totalUnits]
    apply Frac.eq_trans (Frac.add_congr (Frac.eq_refl _) ih)
    dsimp only [Frac.eq, Frac.add, Frac.scaleNum]
    rw [← z_add_mul, ← z_add_mul, ← z_mul_assoc]

private theorem weighted_shares_sum (pool : Frac) (weights : List Nat)
    (h : 0 < totalUnits weights) :
    Frac.eq (Frac.sum (weights.map (unitShare pool (totalUnits weights) h))) pool := by
  apply Frac.eq_trans (grouped_unit_sum (Frac.divPos pool (totalUnits weights) h) weights)
  dsimp only [Frac.eq, Frac.scaleNum, Frac.divPos]
  rw [Nat.mul_comm (totalUnits weights) pool.num, z_mul_assoc,
    Nat.mul_comm (totalUnits weights) pool.den]

private theorem pos_units_of_head (w : Nat) (ws : List Nat) (hw : 0 < w) :
    0 < totalUnits (w :: ws) :=
  Nat.lt_of_lt_of_le hw (Nat.le_add_right w (totalUnits ws))

private def optionalUnit (present : Bool) (weight : Nat) : List Nat :=
  if present then [weight] else []

def sec50Text : StatutoryText :=
  { act := successionAct
    citation := "Section 50(a)–(c)"
    pdfFile := successionPdf
    pdfPage := 33
    verbatim := "(a) there is no distinction between those who were actually born in the lifetime of a person deceased and those who at the date of his death were only conceived in the womb, but who have been subsequently born alive; (b) a lineal descendant of an intestate who has died in the lifetime of the intestate without leaving a widow or widower or any lineal descendant or a widow of any lineal descendent shall not be taken into account in determining the manner in which the property of which the intestate has died intestate shall be divided; and (c) where a widow of any relative of an intestate has married again in the lifetime of the intestate, she shall not be entitled to receive any share of the property of which the intestate has died intestate, and she shall be deemed not to be existing at the intestate’s death." }

def parsiBirthQualifies (bornInLifetime conceivedAtDeath laterBornAlive : Bool) : Bool :=
  bornInLifetime || (conceivedAtDeath && laterBornAlive)

def parsiPredeceasedBranchQualifies (hasWidowOrWidower hasLinealDescendant
    hasWidowOfLinealDescendant : Bool) : Bool :=
  hasWidowOrWidower || hasLinealDescendant || hasWidowOfLinealDescendant

def parsiRelativeWidowQualifies (remarriedInIntestateLifetime : Bool) : Bool :=
  !remarriedInIntestateLifetime

def sec51Text : StatutoryText :=
  { act := successionAct
    citation := "Section 51(1)–(2)"
    pdfFile := successionPdf
    pdfPage := 33
    verbatim := "(a) where he dies leaving a widow and children, among the widow and children, so that the share of each son and of the widow shall be double the share of each daughter, or (b) where he dies leaving children but no widow, among the children, so that the share of each son shall be double the share of each daughter. (2) Where a male Parsi dies leaving one or both parents in addition to children or a widow and children, the property of which he dies intestate shall be divided so that the father shall receive a share equal to half the share of a son and the mother shall receive a share equal to half the share of a daughter." }

inductive ParsiMaleHeir where
  | son | daughter | widow | father | mother

private def maleHeirUnits : ParsiMaleHeir → Nat
  | .son | .widow => 4
  | .daughter | .father => 2
  | .mother => 1

private def parsiMaleWeights (sons daughters : Nat) (widow father mother : Bool) : List Nat :=
  List.replicate sons (maleHeirUnits .son) ++
  List.replicate daughters (maleHeirUnits .daughter) ++
  optionalUnit widow (maleHeirUnits .widow) ++
  optionalUnit father (maleHeirUnits .father) ++
  optionalUnit mother (maleHeirUnits .mother)

private theorem parsi_male_units_pos (sons daughters : Nat) (widow father mother : Bool)
    (h : 0 < sons + daughters) : 0 < totalUnits (parsiMaleWeights sons daughters widow father mother) := by
  cases sons with
  | zero =>
    cases daughters with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ _ => exact pos_units_of_head 2 _ (by decide)
  | succ _ => exact pos_units_of_head 4 _ (by decide)

/-- The rate of an eligible individual. The weights are in half-daughter
units, so section 51(2) can be applied without fractional weights. -/
def parsiMaleShare (sons daughters : Nat) (widow father mother : Bool)
    (h : 0 < sons + daughters) (heir : ParsiMaleHeir) : Frac :=
  unitShare Frac.one (totalUnits (parsiMaleWeights sons daughters widow father mother))
    (parsi_male_units_pos sons daughters widow father mother h) (maleHeirUnits heir)

/-- Allocations for the surviving sons, daughters, widow, father and mother,
in that order, omitting absent heirs. -/
def parsiMaleDivision (sons daughters : Nat) (widow father mother : Bool)
    (h : 0 < sons + daughters) : List Frac :=
  let weights := parsiMaleWeights sons daughters widow father mother
  weights.map (unitShare Frac.one (totalUnits weights)
    (parsi_male_units_pos sons daughters widow father mother h))

theorem parsi_male_division_conserves (sons daughters : Nat) (widow father mother : Bool)
    (h : 0 < sons + daughters) :
    Frac.eq (Frac.sum (parsiMaleDivision sons daughters widow father mother h)) Frac.one :=
  weighted_shares_sum Frac.one (parsiMaleWeights sons daughters widow father mother)
    (parsi_male_units_pos sons daughters widow father mother h)

theorem parsi_male_statutory_ratios (sons daughters : Nat) (widow father mother : Bool)
    (h : 0 < sons + daughters) :
    let share := parsiMaleShare sons daughters widow father mother h
    Frac.eq (share .son) (Frac.scaleNum 2 (share .daughter)) ∧
    Frac.eq (share .widow) (Frac.scaleNum 2 (share .daughter)) ∧
    Frac.eq (Frac.scaleNum 2 (share .father)) (share .son) ∧
    Frac.eq (Frac.scaleNum 2 (share .mother)) (share .daughter) :=
  ⟨rfl, rfl, rfl, rfl⟩

def sec52Text : StatutoryText :=
  { act := successionAct
    citation := "Section 52(a)–(b)"
    pdfFile := successionPdf
    pdfPage := 33
    verbatim := "(a) where she dies leaving a widower and children among the widower and children so that the widower and each child receive equal shares, or (b) where she dies leaving children but no widower, among the children in equal shares." }

private def parsiFemaleCount (sons daughters : Nat) (widower : Bool) : Nat :=
  if widower then sons + daughters + 1 else sons + daughters

private theorem parsi_female_count_pos (sons daughters : Nat) (widower : Bool)
    (h : 0 < sons + daughters) : 0 < parsiFemaleCount sons daughters widower := by
  cases widower
  · exact h
  · exact Nat.zero_lt_succ _

/-- The same fraction for every surviving child (son or daughter) and the
widower, when present. -/
def parsiFemaleShare (sons daughters : Nat) (widower : Bool)
    (h : 0 < sons + daughters) : Frac :=
  Frac.divPos Frac.one (parsiFemaleCount sons daughters widower)
    (parsi_female_count_pos sons daughters widower h)

def parsiFemaleDivision (sons daughters : Nat) (widower : Bool)
    (h : 0 < sons + daughters) : List Frac :=
  List.replicate (parsiFemaleCount sons daughters widower)
    (parsiFemaleShare sons daughters widower h)

theorem parsi_female_division_conserves (sons daughters : Nat) (widower : Bool)
    (h : 0 < sons + daughters) :
    Frac.eq (Frac.sum (parsiFemaleDivision sons daughters widower h)) Frac.one :=
  equal_shares_sum Frac.one (parsiFemaleCount sons daughters widower)
    (parsi_female_count_pos sons daughters widower h)

/-- With the same children and a surviving spouse in both estates, the son's
and daughter's rates are in the ratio 2:1 under section 51, and 1:1 under
section 52. The section 51 ratio is unchanged if either parent survives. -/
theorem parsi_child_share_asymmetry (sons daughters : Nat) (father mother : Bool)
    (hs : 0 < sons) (_hd : 0 < daughters) :
    let h := Nat.lt_of_lt_of_le hs (Nat.le_add_right sons daughters)
    let maleSon := parsiMaleShare sons daughters true father mother h .son
    let maleDaughter := parsiMaleShare sons daughters true father mother h .daughter
    let femaleSon := parsiFemaleShare sons daughters true h
    let femaleDaughter := parsiFemaleShare sons daughters true h
    Frac.eq maleSon (Frac.scaleNum 2 maleDaughter) ∧
    ¬ Frac.eq maleSon maleDaughter ∧ Frac.eq femaleSon femaleDaughter := by
  intro h maleSon maleDaughter femaleSon femaleDaughter
  refine ⟨rfl, ?_, rfl⟩
  change ¬ 4 * maleDaughter.den = 2 * maleDaughter.den
  exact Nat.ne_of_gt (Nat.mul_lt_mul_of_pos_right (by decide) maleDaughter.denPos)

/-- With one son, one daughter and one spouse, and without surviving parents,
section 51 gives the son and the widow `2/5` each and the daughter `1/5`;
section 52 gives the son, daughter and widower `1/3` each. -/
theorem parsi_one_son_one_daughter_spouse_comparison :
    let maleShare := parsiMaleShare 1 1 true false false (by decide)
    Frac.eq (maleShare .son) ⟨2, 5, by decide⟩ ∧
    Frac.eq (maleShare .widow) ⟨2, 5, by decide⟩ ∧
    Frac.eq (maleShare .daughter) ⟨1, 5, by decide⟩ ∧
    Frac.eq (parsiFemaleShare 1 1 true (by decide)) oneThird := by
  decide +kernel

def sec53FirstPageText : StatutoryText :=
  { act := successionAct
    citation := "Section 53 (opening words)"
    pdfFile := successionPdf
    pdfPage := 33
    verbatim := "In all cases where a Parsi dies leaving any lineal descendant, if any child of such intestate has died in the lifetime of the intestate, the division of the share of the property of which the intestate has died intestate which such child would have taken if living at the intestate’s death shall be in accordance with the following rules, namely:―" }

def sec53SecondPageText : StatutoryText :=
  { act := successionAct
    citation := "Section 53(a)–(d)"
    pdfFile := successionPdf
    pdfPage := 34
    verbatim := "(a) If such deceased child was a son his widow and children shall take shares in accordance with the provisions of this Chapter as if he had died immediately after the intestate’s death: Provided that where such deceased son has left a widow or a widow of a lineal descendant but no lineal descendant, the residue of his share after such distribution has been made shall be divided in accordance with the provisions of this Chapter as property of which the intestate has died intestate, and in making the division of such residue the said deceased son of the intestate shall not be taken into account. (b) If such deceased child was a daughter, her share shall be divided equally among her children. (c) If any child of such deceased child has also died during the lifetime of the intestate, the share which he or she would have taken if living at the intestate’s death shall be divided in like manner in accordance with clause (a) or clause (b) as the case may be. (d) Where a remoter lineal descendant of the intestate has died during the lifetime of the intestate, the provisions of clause (c) shall apply mutatis mutandis to the division of any share to which he or she would have been entitled if living at the intestate’s death by reason of the pre deceased of all the intestate’s lineal descendants directly between him or her and the intestate." }

/-- Allocate the hypothetical share of a predeceased son to his children and
eligible widow as in section 51(1). A represented child occupies a child slot;
its share is divided again under section 53(c)–(d). -/
def parsiPredeceasedSonDivision (branchShare : Frac) (sons daughters : Nat)
    (widow : Bool) (h : 0 < sons + daughters) : List Frac :=
  let weights := parsiMaleWeights sons daughters widow false false
  weights.map (unitShare branchShare (totalUnits weights)
    (parsi_male_units_pos sons daughters widow false false h))

/-- The hypothetical share of a predeceased daughter is split among her
children only. Apply the same local rules to any represented child slots. -/
def parsiPredeceasedDaughterDivision (branchShare : Frac) (n : Nat) (hn : 0 < n) : List Frac :=
  equalShares branchShare n hn

theorem parsi_predeceased_son_branch_conserves (pool : Frac) (sons daughters : Nat)
    (widow : Bool) (h : 0 < sons + daughters) :
    Frac.eq (Frac.sum (parsiPredeceasedSonDivision pool sons daughters widow h)) pool :=
  weighted_shares_sum pool _ (parsi_male_units_pos sons daughters widow false false h)

theorem parsi_predeceased_daughter_branch_conserves (pool : Frac) (n : Nat) (hn : 0 < n) :
    Frac.eq (Frac.sum (parsiPredeceasedDaughterDivision pool n hn)) pool :=
  equal_shares_sum pool n hn

def sec54FirstPageText : StatutoryText :=
  { act := successionAct
    citation := "Section 54(a)–(d) (page 34)"
    pdfFile := successionPdf
    pdfPage := 34
    verbatim := "(a) If the intestate leaves a widow or widower but no widow of a lineal descendant, the widow or widower shall take half the said property. (b) If the intestate leaves a widow or widower and also a widow of any lineal descendant, his widow or her widower shall receive one-third of the said property, and the widow of any lineal descendant shall receive another one-third, or if there is more than one such widow, the last mentioned one-third shall be divided equally among them. (c) If the intestate leaves no widow or widower but one widow of a lineal descendant, she shall receive one-third of the said property or, if the intestate leaves no widow or widower but more than one widow of a lineal descendant, two-thirds of the said property shall be divided among such widows in equal shares. (d) The residue after the division specified in clause (a), (b) or (c) has been made shall be distributed among the relatives of the intestate in the order specified in Part I of Schedule II. The next-of-kin standing first in Part I of that Schedule shall be preferred to those standing second, the second to the third, and so on in succession, provided that the property shall be so distributed that each male" }

inductive ParsiWidowClass where
  | spouse
  | spouseAndDescendantWidows (n : Nat) (hn : 0 < n)
  | oneDescendantWidow
  | multipleDescendantWidows (n : Nat) (hn : 1 < n)

/-- Shares of the spouse and descendant widows, followed by the residue as
a separate output. For the section 53(a) proviso, apply these fractions to
the predeceased son's share and route the residue back to the intestate's
estate, excluding the predeceased son, instead of to the son's kin. -/
def parsiWidowsAndResidue : ParsiWidowClass → List Frac × Frac
  | .spouse => ([oneHalf], oneHalf)
  | .spouseAndDescendantWidows n hn => (oneThird :: equalShares oneThird n hn, oneThird)
  | .oneDescendantWidow => ([oneThird], twoThirds)
  | .multipleDescendantWidows n hn => (equalShares twoThirds n (Nat.lt_trans Nat.zero_lt_one hn), oneThird)

theorem parsi_widows_and_residue_conserve (heirs : ParsiWidowClass) :
    Frac.eq (Frac.add (Frac.sum (parsiWidowsAndResidue heirs).1)
      (parsiWidowsAndResidue heirs).2) Frac.one := by
  cases heirs with
  | spouse => decide +kernel
  | oneDescendantWidow => decide +kernel
  | spouseAndDescendantWidows n hn =>
    apply Frac.eq_trans (Frac.add_congr
      (Frac.add_congr (Frac.eq_refl oneThird) (equal_shares_sum oneThird n hn)) (Frac.eq_refl oneThird))
    decide +kernel
  | multipleDescendantWidows n hn =>
    apply Frac.eq_trans (Frac.add_congr
      (equal_shares_sum twoThirds n (Nat.lt_trans Nat.zero_lt_one hn)) (Frac.eq_refl oneThird))
    decide +kernel

def sec54SecondPageText : StatutoryText :=
  { act := successionAct
    citation := "Section 54(d)–(e) (page 35)"
    pdfFile := successionPdf
    pdfPage := 35
    verbatim := "shall take double the shore of each female standing in the same degree of propinquity. (e) If there are no relatives entitled to the residue under clause (d), the whole of the residue shall be distributed in proportion to the share specified among the persons entitled to receive shares under this section." }

/-- Under section 54(e), when no Schedule II Part I relative qualifies,
allocate the whole estate to the initial takers in their original proportions. -/
def parsiWidowsWithoutKindred : ParsiWidowClass → List Frac
  | .spouse => [Frac.one]
  | .spouseAndDescendantWidows n hn => oneHalf :: equalShares oneHalf n hn
  | .oneDescendantWidow => [Frac.one]
  | .multipleDescendantWidows n hn => equalShares Frac.one n (Nat.lt_trans Nat.zero_lt_one hn)

theorem parsi_widows_without_kindred_conserve (heirs : ParsiWidowClass) :
    Frac.eq (Frac.sum (parsiWidowsWithoutKindred heirs)) Frac.one := by
  cases heirs with
  | spouse => decide +kernel
  | oneDescendantWidow => decide +kernel
  | spouseAndDescendantWidows n hn =>
    apply Frac.eq_trans (Frac.add_congr (Frac.eq_refl oneHalf) (equal_shares_sum oneHalf n hn))
    decide +kernel
  | multipleDescendantWidows n hn =>
    exact equal_shares_sum Frac.one n (Nat.lt_trans Nat.zero_lt_one hn)

def sec55Text : StatutoryText :=
  { act := successionAct
    citation := "Section 55"
    pdfFile := successionPdf
    pdfPage := 35
    verbatim := "When a Parsi dies leaving neither lineal descendants nor a widow or widower nor a widow of any lineal descendant, his or her next-of-kin, in the order set forth in Part II of Schedule II, shall be entitled to succeed to the whole of the property of which he or she dies intestate. The next-of-kin standing first in Part II of that Schedule shall be preferred to those standing second, the second to the third, and so on in succession, provided that the property shall be so distributed that each male shall take double the share of each female standing in the same degree of propinquity." }

/-- Find the first eligible class in Schedule II priority order. Supply the
classes of Part I for section 54(d), or the classes of Part II for section 55. -/
def parsiFirstScheduleClass {α : Type} : List (List α) → Option (List α)
  | [] => none
  | [] :: rest => parsiFirstScheduleClass rest
  | (first :: others) :: _ => some (first :: others)

private def parsiKindredWeights (males females : Nat) : List Nat :=
  List.replicate males 2 ++ List.replicate females 1

private theorem parsi_kindred_units_pos (males females : Nat) (h : 0 < males + females) :
    0 < totalUnits (parsiKindredWeights males females) := by
  cases males with
  | zero =>
    cases females with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ _ => exact pos_units_of_head 1 _ (by decide)
  | succ _ => exact pos_units_of_head 2 _ (by decide)

/-- Within an entitled group of the same degree of propinquity, males take
twice the share of females. `pool` is the fraction allocated to this group:
all of the section 55 estate or section 54(d) residue when the entire
winning class stands in the same degree. -/
def parsiSameDegreeKindredDivision (pool : Frac) (males females : Nat)
    (h : 0 < males + females) : List Frac :=
  let weights := parsiKindredWeights males females
  weights.map (unitShare pool (totalUnits weights) (parsi_kindred_units_pos males females h))

theorem parsi_same_degree_kindred_conserves (pool : Frac) (males females : Nat)
    (h : 0 < males + females) :
    Frac.eq (Frac.sum (parsiSameDegreeKindredDivision pool males females h)) pool :=
  weighted_shares_sum pool _ (parsi_kindred_units_pos males females h)

/-- When all kindred entitled to the section 54(d) residue stand in the same
degree, their weighted shares and all the initial shares total the whole estate. -/
theorem parsi_widows_and_same_degree_kindred_conserve (widows : ParsiWidowClass)
    (males females : Nat) (h : 0 < males + females) :
    let division := parsiWidowsAndResidue widows
    Frac.eq (Frac.add (Frac.sum division.1)
      (Frac.sum (parsiSameDegreeKindredDivision division.2 males females h))) Frac.one := by
  apply Frac.eq_trans (Frac.add_congr (Frac.eq_refl _)
    (parsi_same_degree_kindred_conserves _ males females h))
  exact parsi_widows_and_residue_conserve widows

def sec56Text : StatutoryText :=
  { act := successionAct
    citation := "Section 56"
    pdfFile := successionPdf
    pdfPage := 35
    verbatim := "Where there is no relative entitled to succeed under the other provisions of this Chapter to the property of which a Parsi has died intestate, the said property shall be divided equally among those of the intestate’s relatives who are in the nearest degree of kindred to him." }

/-- These are the surviving relatives of the nearest degree when no other
rule in Chapter III entitles a relative to succeed. -/
def parsiFallbackNearestKindredDivision (n : Nat) (hn : 0 < n) : List Frac :=
  equalShares Frac.one n hn

theorem parsi_fallback_nearest_kindred_conserves (n : Nat) (hn : 0 < n) :
    Frac.eq (Frac.sum (parsiFallbackNearestKindredDivision n hn)) Frac.one :=
  equal_shares_sum Frac.one n hn

end Statutes.NonMuslimSuccession
