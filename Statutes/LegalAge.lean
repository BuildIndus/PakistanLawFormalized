import Statutes.Source

/-! # Statutory age thresholds
The Majority Act, child-marriage statutes, Contract Act and Penal Code use age
for different purposes. Ages are completed years except where reading the Penal
Code's literal wording ("under ten" vs. "above ten") distinguishes an exact
tenth birthday from any age strictly past it. The child-marriage comparison is
between the two printed definitions (noting CMRA 1929 footnote 3 attributes the
"sixteen" substitution to MFLO 1961 s. 12 for Muslim citizens): section 13(1) of
the 2025 Act repeals the 1929 Act to the extent of Islamabad Capital Territory.
A classification here does not determine marriage validity, nor does the absence
of a Penal Code age exception establish criminal liability. -/

namespace Statutes.LegalAge

private def majorityPdf : String :=
  "pdfs/administrator48b083e7f2c44e28f6eb0a73477e8297-c2b1a24b5ffa.pdf"

private def cmra1929Pdf : String :=
  "pdfs/administrator0cb12b901d4304d7e5463da076d88639-4c60bbec289b.pdf"

private def ict2025Pdf : String :=
  "pdfs/administratorecc8e12e1de9dfa4925e655c9cd5a385-400d2a9f50bd.pdf"

private def contractPdf : String :=
  "pdfs/administrator8332a6df32386960ac7d81a5cf7aade2-5b90edf6a807.pdf"

private def ppcPdf : String :=
  "pdfs/administratord5622ea3f15bfa00b17d2cf7770a8434-2e8ffbdbe21c.pdf"

inductive CapacityMatter where
  | marriage
  | dower
  | divorce
  | adoption
  | other
  deriving DecidableEq, Repr

inductive Sex where
  | male
  | female
  deriving DecidableEq, Repr

/-- Only the Penal Code comparison needs information finer than completed years.
`pastLastBirthday` is false at the exact birthday and true strictly after it. -/
structure AgeAtAct where
  completedYears : Nat
  pastLastBirthday : Bool
  deriving DecidableEq, Repr

/-! ## Majority Act, 1875 -/

def majoritySec3FirstText : StatutoryText :=
  { act := "Majority Act, 1875 (IX of 1875)"
    citation := "Section 3, first paragraph"
    pdfFile := majorityPdf
    pdfPage := 2
    verbatim := "Subject as aforesaid, every minor of whose person or property or both a guardian, other than a guardian for a suit within the meaning of Order XXXII of the First Schedule to the Code of Civil Procedure, 1908 (Act V of 1908), has been or shall be appointed or declared by any Court of Justice before the minor has attained the age of eighteen years, and every minor of whose property the superintendence has been or shall be assumed by any Court of Wards before the minor has attained that age shall, notwithstanding anything contained in. the Succession Act, 1925 (XXXIX of 1925) or in any other enactment, be deemed to have attained his majority when he shall have completed his age of twenty-one years and not before." }

def majoritySec3SecondText : StatutoryText :=
  { act := "Majority Act, 1875 (IX of 1875)"
    citation := "Section 3, second paragraph"
    pdfFile := majorityPdf
    pdfPage := 3
    verbatim := "Subject as aforesaid, every other person domiciled Pakistan shall be deemed to have attained his majority when he shall have completed his age of eighteen years and not before." }

/-- Section 3's threshold for a person domiciled in Pakistan, subject to the
Act's savings. The Boolean records whether, before age 18, a court appointed
or declared a guardian of person or property (not a guardian for a suit),
or a Court of Wards assumed superintendence of the person's property. -/
def majorityAge (qualifyingCourtOversight : Bool) : Nat :=
  if qualifyingCourtOversight then 21 else 18

def majoritySec2aText : StatutoryText :=
  { act := "Majority Act, 1875 (IX of 1875)"
    citation := "Section 2(a)"
    pdfFile := majorityPdf
    pdfPage := 2
    verbatim := "Nothing herein contained shall affect— (a) the capacity of any person to act in the following matters (namely), marriage, dower, divorce and adoption;" }

/-- `none` means that the Majority Act supplies no capacity threshold for
the matter under section 2(a), not that the person has capacity. -/
def majorityAgeSubjectToSec2a
    (matter : CapacityMatter) (qualifyingCourtOversight : Bool) : Option Nat :=
  match matter with
  | .marriage | .dower | .divorce | .adoption => none
  | .other => some (majorityAge qualifyingCourtOversight)

/-! ## Child Marriage Restraint Acts: 1929 and ICT 2025 -/

def cmra1929Sec2aText : StatutoryText :=
  { act := "Child Marriage Restraint Act, 1929 (XIX of 1929)"
    citation := "Section 2(a)"
    pdfFile := cmra1929Pdf
    pdfPage := 2
    verbatim := "(a) “child” means a person who, if a male, is under eighteen years of age, and if a female, is under sixteen years of age;" }

def cmra1929Child (sex : Sex) (age : Nat) : Prop :=
  match sex with
  | .male => age < 18
  | .female => age < 16

def cmra1929Sec2bText : StatutoryText :=
  { act := "Child Marriage Restraint Act, 1929 (XIX of 1929)"
    citation := "Section 2(b)"
    pdfFile := cmra1929Pdf
    pdfPage := 2
    verbatim := "(b) “child marriage” means a marriage to which either of the contracting parties is a child;" }

def cmra1929ChildMarriage (sex₁ : Sex) (age₁ : Nat) (sex₂ : Sex) (age₂ : Nat) : Prop :=
  cmra1929Child sex₁ age₁ ∨ cmra1929Child sex₂ age₂

def ict2025Sec2aText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Marriage Restraint Act, 2025 (XI of 2025)"
    citation := "Section 2(a)"
    pdfFile := ict2025Pdf
    pdfPage := 2
    verbatim := "(a) “child” means a person male or female who is under eighteen years of age;" }

def ict2025Child (age : Nat) : Prop :=
  age < 18

def ict2025Sec2eText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Marriage Restraint Act, 2025 (XI of 2025)"
    citation := "Section 2(e)"
    pdfFile := ict2025Pdf
    pdfPage := 2
    verbatim := "(e) “child marriage” means an act of solemnizing marriage or Nikah where both or either of the contracting party to the marriage is a child;" }

/-- Age classification assuming an act of solemnizing marriage or Nikah. -/
def ict2025ChildMarriage (age₁ age₂ : Nat) : Prop :=
  ict2025Child age₁ ∨ ict2025Child age₂

/-! ## Contract Act, 1872 -/

def contractSec11Text : StatutoryText :=
  { act := "Contract Act, 1872 (IX of 1872)"
    citation := "Section 11"
    pdfFile := contractPdf
    pdfPage := 14
    verbatim := "Every person is competent to contract who is of the age of majority according to the law to which he is subject, and who is of sound mind, and is not disqualified from contracting by any law to which he is subject." }

/-- Section 11 imports majority from the applicable law; it does not set an
independent age or make age alone sufficient. -/
def competentToContract
    (age applicableMajorityAge : Nat) (soundMind legallyDisqualified : Prop) : Prop :=
  applicableMajorityAge ≤ age ∧ soundMind ∧ ¬ legallyDisqualified

/-! ## Pakistan Penal Code, 1860 -/

def ppcSec82Text : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (XLV of 1860)"
    citation := "Section 82"
    pdfFile := ppcPdf
    pdfPage := 45
    verbatim := "Nothing is an offence which is done by a child under ten years of age." }

def ppc82AgeException (age : AgeAtAct) : Prop :=
  age.completedYears < 10

def ppcSec83Text : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (XLV of 1860)"
    citation := "Section 83"
    pdfFile := ppcPdf
    pdfPage := 45
    verbatim := "Nothing is an offence which is done by a child above ten years of age and under fourteen, who has not attained sufficient maturity of understanding to judge of the nature and consequences of his conduct on that occasion." }

/-- The lower bound follows the printed word “above”; the maturity inquiry
concerns understanding the nature and consequences of the conduct on that occasion. -/
def ppc83AgeException (age : AgeAtAct) (sufficientMaturityOnOccasion : Prop) : Prop :=
  (10 < age.completedYears ∨ (age.completedYears = 10 ∧ age.pastLastBirthday = true)) ∧
    age.completedYears < 14 ∧ ¬ sufficientMaturityOnOccasion

/-! ## Constructive consequences of the printed rules -/

/-- The two civil majority thresholds differ exactly from age 18 until age 21. -/
theorem majority_s3_guardian_gap_iff (age : Nat) :
    (majorityAge false ≤ age ∧ ¬ majorityAge true ≤ age) ↔ (18 ≤ age ∧ age < 21) := by
  change (18 ≤ age ∧ ¬ 21 ≤ age) ↔ (18 ≤ age ∧ age < 21)
  exact ⟨fun h => ⟨h.1, Nat.lt_of_not_ge h.2⟩, fun h => ⟨h.1, Nat.not_le_of_gt h.2⟩⟩

theorem majority_s2a_four_saved_matters (qualifyingCourtOversight : Bool) :
    majorityAgeSubjectToSec2a .marriage qualifyingCourtOversight = none ∧
    majorityAgeSubjectToSec2a .dower qualifyingCourtOversight = none ∧
    majorityAgeSubjectToSec2a .divorce qualifyingCourtOversight = none ∧
    majorityAgeSubjectToSec2a .adoption qualifyingCourtOversight = none :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cmra_male_child_status_agrees (age : Nat) :
    cmra1929Child .male age ↔ ict2025Child age :=
  Iff.rfl

theorem cmra_1929_child_implies_ict_child (sex : Sex) (age : Nat) :
    cmra1929Child sex age → ict2025Child age := by
  cases sex with
  | male => exact fun h => h
  | female =>
    change age < 16 → age < 18
    exact fun h => Nat.lt_trans h (by decide +kernel)

/-- The printed definitions classify females differently exactly at ages 16 and 17. -/
theorem cmra_female_definition_changes_iff (age : Nat) :
    (ict2025Child age ∧ ¬ cmra1929Child .female age) ↔ (16 ≤ age ∧ age < 18) := by
  change (age < 18 ∧ ¬ age < 16) ↔ (16 ≤ age ∧ age < 18)
  exact ⟨fun h => ⟨Nat.le_of_not_gt h.2, h.1⟩, fun h => ⟨h.2, Nat.not_lt_of_ge h.1⟩⟩

theorem cmra_1929_child_marriage_implies_ict_child_marriage
    (sex₁ sex₂ : Sex) (age₁ age₂ : Nat) :
    cmra1929ChildMarriage sex₁ age₁ sex₂ age₂ → ict2025ChildMarriage age₁ age₂ := by
  intro h
  cases h with
  | inl h₁ => exact Or.inl (cmra_1929_child_implies_ict_child sex₁ age₁ h₁)
  | inr h₂ => exact Or.inr (cmra_1929_child_implies_ict_child sex₂ age₂ h₂)

/-- A female aged 16 and a male aged 18 witness the difference at marriage level. -/
theorem cmra_marriage_classification_differs_at_sixteen :
    ¬ cmra1929ChildMarriage .female 16 .male 18 ∧ ict2025ChildMarriage 16 18 := by
  change ¬ (16 < 16 ∨ 18 < 18) ∧ (16 < 18 ∨ 18 < 18)
  decide +kernel

/-- From ages 18 through 20, someone in the first paragraph of section 3 is
still under the civil majority age but is no longer a child under the ICT definition.
Section 2(a) does not apply the civil majority threshold to marriage. -/
theorem ict_nonchild_and_marriage_carveout_before_civil_majority (age : Nat)
    (hAge : 18 ≤ age ∧ age < 21) :
    ¬ ict2025Child age ∧ ¬ majorityAge true ≤ age ∧
      majorityAgeSubjectToSec2a .marriage true = none :=
  ⟨Nat.not_lt_of_ge hAge.1, Nat.not_le_of_gt hAge.2, rfl⟩

theorem contract_majority_act_fails_below_eighteen (age : Nat) (qualifyingCourtOversight : Bool)
    (soundMind legallyDisqualified : Prop) (hAge : age < 18) :
    ¬ competentToContract age (majorityAge qualifyingCourtOversight) soundMind legallyDisqualified := by
  intro h
  have hThreshold : 18 ≤ majorityAge qualifyingCourtOversight := by
    cases qualifyingCourtOversight <;> decide +kernel
  exact Nat.not_le_of_gt hAge (Nat.le_trans hThreshold h.1)

/-- For otherwise qualified persons governed by the Majority Act, the
qualifying court oversight changes contract competence at 18. -/
theorem contract_majority_act_qualifying_oversight_differs_at_eighteen :
    competentToContract 18 (majorityAge false) True False ∧
      ¬ competentToContract 18 (majorityAge true) True False := by
  change (18 ≤ 18 ∧ True ∧ ¬ False) ∧ ¬ (21 ≤ 18 ∧ True ∧ ¬ False)
  decide +kernel

theorem ppc82_and_ppc83_disjoint (age : AgeAtAct) (sufficientMaturityOnOccasion : Prop)
    (h82 : ppc82AgeException age) :
    ¬ ppc83AgeException age sufficientMaturityOnOccasion := by
  intro h83
  change age.completedYears < 10 at h82
  cases h83.1 with
  | inl h => exact Nat.lt_asymm h82 h
  | inr h => exact Nat.ne_of_lt h82 h.1

/-- Taken literally, neither provision covers the exact ten-year boundary.
After that instant, even before age 11, section 83 turns on maturity. -/
theorem ppc83_exact_ten_boundary (sufficientMaturityOnOccasion : Prop) :
    ¬ ppc82AgeException ⟨10, false⟩ ∧
      ¬ ppc83AgeException ⟨10, false⟩ sufficientMaturityOnOccasion ∧
      (ppc83AgeException ⟨10, true⟩ sufficientMaturityOnOccasion ↔
        ¬ sufficientMaturityOnOccasion) := by
  refine ⟨?_, ?_, ⟨fun h => h.2.2, fun h => ⟨Or.inr ⟨rfl, rfl⟩, ?_, h⟩⟩⟩
  · change ¬ 10 < 10
    decide +kernel
  · intro h
    cases h.1 with
    | inl hlt =>
      have hNotLt : ¬ 10 < 10 := by decide +kernel
      exact hNotLt hlt
    | inr hEq =>
      have hNotEq : (false : Bool) ≠ true := by decide +kernel
      exact hNotEq hEq.2
  · change 10 < 14
    decide +kernel

/-- Anyone covered by either age exception is below the contract age threshold
when the Majority Act governs, regardless of its court-oversight branch. -/
theorem ppc_age_exception_never_contract_competent
    (age : AgeAtAct) (qualifyingCourtOversight : Bool)
    (sufficientMaturityOnOccasion soundMind legallyDisqualified : Prop)
    (h : ppc82AgeException age ∨ ppc83AgeException age sufficientMaturityOnOccasion) :
    ¬ competentToContract age.completedYears (majorityAge qualifyingCourtOversight)
      soundMind legallyDisqualified := by
  apply contract_majority_act_fails_below_eighteen
  cases h with
  | inl h82 => exact Nat.lt_trans h82 (by decide +kernel)
  | inr h83 => exact Nat.lt_trans h83.2.1 (by decide +kernel)

/-- At ages 14 through 17 neither of these criminal-law exceptions applies,
although even the lower civil majority age has not been reached. -/
theorem ppc_age_exceptions_end_before_contract_capacity
    (age : AgeAtAct) (qualifyingCourtOversight : Bool)
    (sufficientMaturityOnOccasion soundMind legallyDisqualified : Prop)
    (hLo : 14 ≤ age.completedYears) (hHi : age.completedYears < 18) :
    ¬ ppc82AgeException age ∧ ¬ ppc83AgeException age sufficientMaturityOnOccasion ∧
      ¬ competentToContract age.completedYears (majorityAge qualifyingCourtOversight)
        soundMind legallyDisqualified := by
  refine ⟨?_, ?_, contract_majority_act_fails_below_eighteen
    age.completedYears qualifyingCourtOversight soundMind legallyDisqualified hHi⟩
  · exact Nat.not_lt_of_ge (Nat.le_trans (by decide +kernel : 10 ≤ 14) hLo)
  · exact fun h => Nat.not_lt_of_ge hLo h.2.1

end Statutes.LegalAge
