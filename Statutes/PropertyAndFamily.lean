import Statutes.Source

/-! # Property & Family Law — Deadlines, Multipliers, Percentages, Waiting Periods
Formalization of exact numerical rules from four federal statutes, each read directly from
its official Pakistan Code PDF in `src-data/pdfs/`:

1. **Registration Act, 1908 (XVI of 1908)** — s. 23 four-month presentation window (and
   decree-copy proviso), s. 25(1) further four-month condonation on a fine of up to ten times
   the registration fee, s. 27 wills at any time, s. 34(1) proviso cumulative appearance fine.
2. **Land Acquisition Act, 1894 (I of 1894)** — s. 18(2) reference deadlines (six weeks /
   six months, whichever first expires), s. 23(2) solatium (15% public purpose / 25% Company),
   ss. 28 & 34 compound interest at eight per centum per annum.
3. **Islamabad Rent Restriction Ordinance, 2001 (IV of 2001)** — s. 10 automatic ten-percent
   annual rent increase (as substituted by Act XLVII of 2021), s. 17(2)(i) fifteen/sixty-day
   non-payment eviction ground, s. 19 thirty-day safe harbour on transfer of ownership.
4. **Dissolution of Muslim Marriages Act, 1939 (VIII of 1939)** — s. 2 waiting periods and
   age thresholds for grounds (i)–(iv), (vi), (vii) and provisos (a)–(c).

Every formalized rule sits beside its verbatim `StatutoryText`. All theorems are
kernel-checked with zero axioms. -/

namespace Statutes.PropertyAndFamily

private def registrationPdf : String :=
  "pdfs/administrator0f29bc9f1e3dfed37c0034eed1e29d53-75e3776dd15c.pdf"

private def landAcquisitionPdf : String :=
  "pdfs/administrator306e16e98dc7d50afe4d3cc18892888b-2996ceb218b9.pdf"

private def islamabadRentPdf : String :=
  "pdfs/administratorf55c8364472e13dc098d52c71def1f58-96c8998f3477.pdf"

private def dissolutionPdf : String :=
  "pdfs/administratorfb32d6015ae887e6d6b85018961842ea-a94942a7fd76.pdf"

/-! ## 1. Registration Act, 1908 — Time of Presentation (Part IV) -/

def regSec23Text : StatutoryText :=
  { act := "Registration Act, 1908 (XVI of 1908)"
    citation := "Section 23 and proviso"
    pdfFile := registrationPdf
    pdfPage := 13
    verbatim := "23. Time for presenting documents.— Subject to the provisions contained in sections 24, 25 and 26, no document other than a will shall be accepted for registration unless presented for that purpose to the proper officer within four months from the date of its execution: Provided that a copy of a decree or order may be presented within four months from the day on which the decree or order was made, or, where it is appealable, within four months from the day on which it becomes final." }

def regSec25Text : StatutoryText :=
  { act := "Registration Act, 1908 (XVI of 1908)"
    citation := "Section 25(1)"
    pdfFile := registrationPdf
    pdfPage := 13
    verbatim := "25. Provision where delay in presentation is unavoidable.-(1) If, owing to urgent necessity or unavoidable accident, any document executed, or copy of a decree or order made, in Pakistan is not presented for registration till after the expiration of the time hereinbefore prescribed in that behalf, the Registrar, in cases where the delay in presentation does not exceed four months, may direct that, on payment of a fine not exceeding ten times the amount of the proper registration‑fee, such document shall be accepted for registration." }

def regSec27Text : StatutoryText :=
  { act := "Registration Act, 1908 (XVI of 1908)"
    citation := "Section 27"
    pdfFile := registrationPdf
    pdfPage := 14
    verbatim := "27. Wills may be presented or deposited at any time. — A will may at any time be presented for registration or deposited in manner hereinafter provided." }

/-- Instruments governed by Part IV of the Registration Act. -/
inductive RegistrableInstrument where
  /-- A will (s. 27: no time limit). -/
  | will
  /-- Any other document executed in Pakistan (s. 23 main limb). -/
  | executedDocument
  /-- A copy of a decree or order made in Pakistan (s. 23 proviso). -/
  | decreeOrOrderCopy
  deriving DecidableEq, Repr

/-- Registration status of a presentation under ss. 23, 25 and 27. -/
inductive PresentationOutcome where
  /-- s. 27: a will may be presented at any time. -/
  | acceptedAnyTime
  /-- s. 23: presented within the four-month window. -/
  | acceptedWithinTime
  /-- s. 25(1): the Registrar *may* direct acceptance on a fine of at most
  `maxFineMultipleOfFee ×` the proper registration fee. -/
  | registrarMayAcceptOnFine (maxFineMultipleOfFee : Nat)
  /-- Neither s. 23 nor s. 25 permits acceptance. -/
  | timeBarred
  deriving DecidableEq, Repr

/-- s. 23: four months from the anchor date. -/
def presentationWindowMonths : Nat := 4

/-- s. 25(1): the delay beyond the s. 23 window may "not exceed four months". -/
def maxCondonableDelayMonths : Nat := 4

/-- s. 25(1): "a fine not exceeding ten times the amount of the proper registration-fee". -/
def s25FineMultiple : Nat := 10

/-- s. 23 proviso: the anchor for a decree/order copy is the day it was made, or — where it
is appealable — the day it becomes final. -/
def decreeCopyAnchorDay (madeDay finalDay : Nat) (appealable : Bool) : Nat :=
  if appealable then finalDay else madeDay

/-- Outcome of presenting `inst` for registration `monthsElapsed` calendar months after its
statutory anchor (date of execution; or, for a decree/order copy, `decreeCopyAnchorDay`).
Any part-month is counted as a full month, so `monthsElapsed ≤ 4` means "within four
months". The s. 25 condonation window ends at `4 + 4 = 8` months. -/
def presentationOutcome (inst : RegistrableInstrument) (monthsElapsed : Nat)
    (urgentNecessityOrUnavoidableAccident : Bool) : PresentationOutcome :=
  match inst with
  | .will => .acceptedAnyTime
  | _ =>
    if monthsElapsed ≤ 4 then
      .acceptedWithinTime
    else if (urgentNecessityOrUnavoidableAccident && decide (monthsElapsed ≤ 8)) = true then
      .registrarMayAcceptOnFine 10
    else
      .timeBarred

theorem reg_window_constants :
    presentationWindowMonths = 4 ∧ maxCondonableDelayMonths = 4 ∧ s25FineMultiple = 10 ∧
    presentationWindowMonths + maxCondonableDelayMonths = 8 := by
  decide +kernel

/-- **Section 27:** a will is never time-barred, however late and whatever the reason. -/
theorem s27_will_never_time_barred (monthsElapsed : Nat) (urgent : Bool) :
    presentationOutcome .will monthsElapsed urgent = .acceptedAnyTime := rfl

/-- **Section 23 proviso:** for an appealable decree, the four months run from finality,
not from the day the decree was made. -/
theorem s23_appealable_decree_runs_from_finality (madeDay finalDay : Nat) :
    decreeCopyAnchorDay madeDay finalDay true = finalDay ∧
    decreeCopyAnchorDay madeDay finalDay false = madeDay :=
  ⟨rfl, rfl⟩

/-- **Section 23:** any non-will instrument presented within four months is accepted as of
right (no fine, no showing of urgency). -/
theorem s23_within_four_months_accepted (inst : RegistrableInstrument) (hinst : inst ≠ .will)
    (monthsElapsed : Nat) (urgent : Bool) (h : monthsElapsed ≤ 4) :
    presentationOutcome inst monthsElapsed urgent = .acceptedWithinTime := by
  cases inst with
  | will => exact absurd rfl hinst
  | executedDocument => dsimp only [presentationOutcome]; rw [if_pos h]
  | decreeOrOrderCopy => dsimp only [presentationOutcome]; rw [if_pos h]

/-- **Section 25(1) condonation window:** in months 5–8 after the anchor, and only on urgent
necessity or unavoidable accident, the Registrar may accept on a fine of up to `10×` the fee. -/
theorem s25_condonable_window (inst : RegistrableInstrument) (hinst : inst ≠ .will)
    (monthsElapsed : Nat) (hlate : 4 < monthsElapsed) (hcap : monthsElapsed ≤ 8) :
    presentationOutcome inst monthsElapsed true = .registrarMayAcceptOnFine 10 := by
  cases inst with
  | will => exact absurd rfl hinst
  | executedDocument =>
    dsimp only [presentationOutcome]
    rw [if_neg (Nat.not_le_of_gt hlate), decide_eq_true hcap]
    rfl
  | decreeOrOrderCopy =>
    dsimp only [presentationOutcome]
    rw [if_neg (Nat.not_le_of_gt hlate), decide_eq_true hcap]
    rfl

/-- **No condonation without cause:** a late non-will instrument is time-barred unless
urgent necessity or unavoidable accident is shown. -/
theorem s25_late_without_cause_time_barred (inst : RegistrableInstrument) (hinst : inst ≠ .will)
    (monthsElapsed : Nat) (hlate : 4 < monthsElapsed) :
    presentationOutcome inst monthsElapsed false = .timeBarred := by
  cases inst with
  | will => exact absurd rfl hinst
  | executedDocument =>
    dsimp only [presentationOutcome]; rw [if_neg (Nat.not_le_of_gt hlate)]; rfl
  | decreeOrOrderCopy =>
    dsimp only [presentationOutcome]; rw [if_neg (Nat.not_le_of_gt hlate)]; rfl

/-- **Absolute eight-month bar:** beyond `4 + 4 = 8` months, no non-will instrument can be
registered under ss. 23/25, even on urgent necessity. `monthsElapsed` is measured from the
relevant execution date (s. 24 permits 4 months from each executant's execution for documents
with several executants; s. 23A separately covers re-registration). -/
theorem s25_absolute_bar_after_eight_months (inst : RegistrableInstrument) (hinst : inst ≠ .will)
    (monthsElapsed : Nat) (hover : 8 < monthsElapsed) (urgent : Bool) :
    presentationOutcome inst monthsElapsed urgent = .timeBarred := by
  have hlate : ¬ monthsElapsed ≤ 4 :=
    Nat.not_le_of_gt (Nat.lt_trans (by decide : 4 < 8) hover)
  have hcap : decide (monthsElapsed ≤ 8) = false := decide_eq_false (Nat.not_le_of_gt hover)
  cases inst with
  | will => exact absurd rfl hinst
  | executedDocument =>
    dsimp only [presentationOutcome]; rw [if_neg hlate, hcap]
    cases urgent <;> rfl
  | decreeOrOrderCopy =>
    dsimp only [presentationOutcome]; rw [if_neg hlate, hcap]
    cases urgent <;> rfl

def regSec34ProvisoText : StatutoryText :=
  { act := "Registration Act, 1908 (XVI of 1908)"
    citation := "Section 34(1) proviso"
    pdfFile := registrationPdf
    pdfPage := 17
    verbatim := "Provided that, if owing to urgent necessity or unavoidable accident all such persons do not so appear, the Registrar, in cases where the delay in appearing does not exceed four months, may direct that on payment of a fine not exceeding ten times the amount of the proper registration fee, in addition to the fine, if any, payable under section 25, the document may be registered." }

/-- **Cumulative fine cap (ss. 25(1) + 34(1) proviso):** a document both presented late and
with executants appearing late can attract at most `20×` the proper registration fee. -/
theorem s25_s34_combined_fine_cap (fee fine25 fine34 : Nat)
    (h25 : fine25 ≤ 10 * fee) (h34 : fine34 ≤ 10 * fee) :
    fine25 + fine34 ≤ 20 * fee := by
  have h := Nat.add_le_add h25 h34
  rw [← z_add_mul] at h
  exact h

/-! ## 2. Land Acquisition Act, 1894 — Reference, Solatium, Interest -/

def laaSec18Text : StatutoryText :=
  { act := "Land Acquisition Act, 1894 (I of 1894)"
    citation := "Section 18(2) proviso and 18(3)"
    pdfFile := landAcquisitionPdf
    pdfPage := 13
    verbatim := "(2) The application shall state the grounds on which objection to the award is taken: Provided that every such application shall be made,___ (a) if the person making it was present or represented before the Collector at the time when he made his award, within six weeks from the date of the Collector’s award; (b) in other cases, within six weeks of the receipt of the notice from the Collector under section 12, sub-section (2) or within six months from the date of the Collector’s award, whichever period shall first expire | (3) Notwithstanding anything to the contrary contained in section 21, the Provincial Government may, if it has not accepted the award, refer the matter to the Court within a period of six months from the date of announcement of the award; provided that the Court shall not entertain the reference unless in its opinion there is a prima facie case for inquiry into and determination of the objection against the award." }

/-- Facts fixing the s. 18(2) deadline. Days are counted on a common day-number scale;
`sixMonthsAfterAwardDay` is the calendar date six months after the award (computed from the
calendar, since months have unequal lengths). -/
structure ReferenceFacts where
  presentOrRepresentedAtAward : Bool
  awardDay : Nat
  noticeReceiptDay : Nat
  sixMonthsAfterAwardDay : Nat
  deriving DecidableEq, Repr

/-- "six weeks" = `6 × 7` days. -/
def sixWeeksInDays : Nat := 6 * 7

/-- Last day for a s. 18 reference application. -/
def referenceLastDay (f : ReferenceFacts) : Nat :=
  if f.presentOrRepresentedAtAward = true then
    f.awardDay + sixWeeksInDays
  else
    min (f.noticeReceiptDay + sixWeeksInDays) f.sixMonthsAfterAwardDay

def referenceTimely (f : ReferenceFacts) (filedDay : Nat) : Bool :=
  decide (filedDay ≤ referenceLastDay f)

theorem s18_six_weeks_is_42_days : sixWeeksInDays = 42 := rfl

/-- **Section 18(2)(a):** a claimant present or represented at the award has exactly
six weeks (42 days) from the award. -/
theorem s18_present_claimant_deadline (f : ReferenceFacts)
    (h : f.presentOrRepresentedAtAward = true) :
    referenceLastDay f = f.awardDay + 42 := by
  dsimp only [referenceLastDay]
  rw [if_pos h]
  rfl

/-- **Section 18(2)(b) six-month long-stop:** however late the s. 12(2) notice is received,
an absent claimant can never file later than six months from the award. -/
theorem s18_absent_claimant_six_month_long_stop (f : ReferenceFacts)
    (h : f.presentOrRepresentedAtAward = false) :
    referenceLastDay f ≤ f.sixMonthsAfterAwardDay := by
  dsimp only [referenceLastDay]
  rw [h]
  exact z_min_le_right _ _

/-- **Section 18(2)(b) six-week limb:** an absent claimant also never has more than six weeks
from receiving the notice. -/
theorem s18_absent_claimant_six_weeks_from_notice (f : ReferenceFacts)
    (h : f.presentOrRepresentedAtAward = false) :
    referenceLastDay f ≤ f.noticeReceiptDay + 42 := by
  dsimp only [referenceLastDay]
  rw [h]
  exact z_min_le_left _ _

/-- **"Whichever period shall first expire":** the absent claimant's deadline is exactly one
of the two statutory periods. -/
theorem s18_absent_claimant_whichever_first (f : ReferenceFacts)
    (h : f.presentOrRepresentedAtAward = false) :
    referenceLastDay f = f.noticeReceiptDay + 42 ∨
    referenceLastDay f = f.sixMonthsAfterAwardDay := by
  dsimp only [referenceLastDay]
  rw [h]
  show min (f.noticeReceiptDay + 42) f.sixMonthsAfterAwardDay = f.noticeReceiptDay + 42 ∨
    min (f.noticeReceiptDay + 42) f.sixMonthsAfterAwardDay = f.sixMonthsAfterAwardDay
  rw [Nat.min_def]
  by_cases hle : f.noticeReceiptDay + 42 ≤ f.sixMonthsAfterAwardDay
  · rw [if_pos hle]; exact Or.inl rfl
  · rw [if_neg hle]; exact Or.inr rfl

theorem s18_timeliness_boundary :
    let f : ReferenceFacts :=
      { presentOrRepresentedAtAward := true, awardDay := 100,
        noticeReceiptDay := 100, sixMonthsAfterAwardDay := 282 }
    referenceTimely f 142 = true ∧ referenceTimely f 143 = false := by
  decide +kernel

def laaSec23SolatiumText : StatutoryText :=
  { act := "Land Acquisition Act, 1894 (I of 1894)"
    citation := "Section 23(2) (substituted by Ord. XLIX of 1969)"
    pdfFile := landAcquisitionPdf
    pdfPage := 15
    verbatim := "(2) In addition to the market-value of the land as above provided, the Court shall award a sum of fifteen per centum on such market-value, in consideration of the compulsory nature of the acquisition, if the acquisition has been made for a public purpose and a sum of twenty-five per centum on such market-value if the acquisition has been made for a Company." }

inductive AcquisitionPurpose where
  | publicPurpose
  | company
  deriving DecidableEq, Repr

/-- s. 23(2) solatium rate in percent of market value. -/
def solatiumPercent : AcquisitionPurpose → Nat
  | .publicPurpose => 15
  | .company       => 25

/-- Solatium in **paisa** for a market value in rupees (`1 rupee = 100 paisa`): exact, with
no rounding, since `mv × pct / 100` rupees `= mv × pct` paisa. -/
def solatiumPaisa (marketValueRupees : Nat) (p : AcquisitionPurpose) : Nat :=
  marketValueRupees * solatiumPercent p

/-- Market value plus s. 23(2) solatium, in paisa. -/
def marketValuePlusSolatiumPaisa (marketValueRupees : Nat) (p : AcquisitionPurpose) : Nat :=
  marketValueRupees * (100 + solatiumPercent p)

/-- **Award decomposition:** the s. 23(2) total equals market value (in paisa) plus solatium. -/
theorem s23_2_award_decomposition (mv : Nat) (p : AcquisitionPurpose) :
    marketValuePlusSolatiumPaisa mv p = 100 * mv + solatiumPaisa mv p := by
  dsimp only [marketValuePlusSolatiumPaisa, solatiumPaisa]
  rw [Nat.mul_add, Nat.mul_comm mv 100]

/-- **Company premium:** acquisition for a Company carries exactly ten extra percentage points
of market value over a public-purpose acquisition (`25% = 15% + 10%`). -/
theorem s23_2_company_premium_ten_points (mv : Nat) :
    solatiumPaisa mv .company = solatiumPaisa mv .publicPurpose + mv * 10 := by
  dsimp only [solatiumPaisa, solatiumPercent]
  exact Nat.mul_add mv 15 10

/-- **Worked example:** land worth Rs 1,000,000 → Rs 1,150,000 (public purpose) or
Rs 1,250,000 (Company), expressed in paisa. -/
theorem s23_2_one_million_example :
    marketValuePlusSolatiumPaisa 1000000 .publicPurpose = 115000000 ∧
    marketValuePlusSolatiumPaisa 1000000 .company = 125000000 := by
  decide +kernel

def laaSec28Text : StatutoryText :=
  { act := "Land Acquisition Act, 1894 (I of 1894)"
    citation := "Section 28 (as amended by Act III of 1969)"
    pdfFile := landAcquisitionPdf
    pdfPage := 16
    verbatim := "28. Collector may be directed to pay interest on excess compensation. If the sum which in the opinion of the Court, the Collector ought to have awarded as compensation is in excess of the sum which the Collector did award as compensation, the award of the Court may direct that the Collector shall pay compound interest on such excess at the rate of eight per centum per annum from the date on which he took possession of the land to the date of payment of such excess into Court." }

def laaSec34Text : StatutoryText :=
  { act := "Land Acquisition Act, 1894 (I of 1894)"
    citation := "Section 34 (continued) and proviso"
    pdfFile := landAcquisitionPdf
    pdfPage := 19
    verbatim := "compound interest at the rate of eight per centum per annum from the time of so taking possession until it shall have been so paid or deposited | Provided that any waiver of the above right by the land owner shall be void and he shall be entitled to the said interest notwithstanding any agreement to the contrary." }

/-- ss. 28 & 34: compound interest at eight per centum per annum. -/
def compoundInterestPercent : Nat := 8

/-- Principal plus `years` of annual compound interest at 8%, scaled by `100 ^ years`
(exact: `principal × 1.08^years = compoundedScaled principal years / 100^years`). -/
def compoundedScaled (principal years : Nat) : Nat :=
  principal * (100 + compoundInterestPercent) ^ years

/-- **Doubling time under ss. 28/34:** at 8% compounded annually, the unpaid sum has not yet
doubled after 9 full years (`1.08⁹ ≈ 1.999`) but has more than doubled after 10
(`1.08¹⁰ ≈ 2.159`). -/
theorem s28_s34_compound_interest_doubles_in_tenth_year :
    compoundedScaled 1 9 < 2 * 100 ^ 9 ∧ 2 * 100 ^ 10 < compoundedScaled 1 10 := by
  decide +kernel

/-- s. 34 proviso: a waiver of the interest right by the land owner is void. -/
def s34InterestPayable (_landOwnerWaived : Bool) : Bool := true

theorem s34_waiver_void (waived : Bool) : s34InterestPayable waived = true := rfl

/-! ## 3. Islamabad Rent Restriction Ordinance, 2001 -/

def ictSec10Text : StatutoryText :=
  { act := "Islamabad Rent Restriction Ordinance, 2001 (IV of 2001)"
    citation := "Section 10 (substituted by Act XLVII of 2021)"
    pdfFile := islamabadRentPdf
    pdfPage := 6
    verbatim := "10. Increase of rent of residential and non-residential buildings. ⸺The rent of residential as well as non-residential building shall stand automatically increased at the end of every one year of its tenancy by ten percent of the rent already being paid by the tenant. (2) Nothing in sub-section (1) shall apply if a landlord and a tenant agree to increase or not to increase rent by agreement in writing." }

/-- Whether s. 10(2) displaces the automatic increase. Note: s. 9(1) (PDF pp. 5–6) separately
restricts rent increases during the subsistence of a residential tenancy agreement shorter than
3 years where the rent was fixed by agreement; that restriction is not modelled here. -/
inductive RentIncreaseTerm where
  /-- No written agreement on increase: s. 10(1) applies. -/
  | noWrittenAgreement
  /-- Written agreement to increase (or not to increase) to `agreedNextRent`: s. 10(2). -/
  | writtenAgreement (agreedNextRent : Nat)
  deriving DecidableEq, Repr

/-- Rent for the next tenancy year, in whole rupees (any fractional rupee of the 10% increase
is dropped). -/
def rentForNextYear : RentIncreaseTerm → Nat → Nat
  | .noWrittenAgreement, r => r + r / 10
  | .writtenAgreement agreed, _ => agreed

/-- Rent after `years` completed tenancy years under the automatic s. 10(1) increase. -/
def statutoryRentAfterYears (initialRent : Nat) : Nat → Nat
  | 0 => initialRent
  | n + 1 => rentForNextYear .noWrittenAgreement (statutoryRentAfterYears initialRent n)

/-- **Section 10(2):** a written agreement fixes the rent, including a written freeze. -/
theorem s10_written_agreement_overrides (agreed currentRent : Nat) :
    rentForNextYear (.writtenAgreement agreed) currentRent = agreed ∧
    rentForNextYear (.writtenAgreement currentRent) currentRent = currentRent :=
  ⟨rfl, rfl⟩

/-- **Section 10(1):** absent a written agreement, rent never decreases year-on-year. -/
theorem s10_rent_nondecreasing (initialRent n : Nat) :
    statutoryRentAfterYears initialRent n ≤ statutoryRentAfterYears initialRent (n + 1) :=
  Nat.le_add_right _ _

/-- **Worked examples:** Rs 100,000 → Rs 110,000 after one year and Rs 133,100 after three. -/
theorem s10_examples :
    statutoryRentAfterYears 100000 1 = 110000 ∧
    statutoryRentAfterYears 100000 2 = 121000 ∧
    statutoryRentAfterYears 100000 3 = 133100 := by
  decide +kernel

/-- **Three-year compounding exceeds 25%:** three automatic 10% steps compound to 33.1%
(`1.1³ = 1.331 > 1.25`), so s. 10 is strictly steeper than a "25% every three years" rule. -/
theorem s10_three_years_exceed_25_percent :
    11 ^ 3 = 1331 ∧ 10 ^ 3 = 1000 ∧ 4 * 11 ^ 3 > 5 * 10 ^ 3 := by
  decide +kernel

/-- **Doubling time under s. 10:** rent has not doubled after 7 years (`1.1⁷ ≈ 1.949`) but
has more than doubled after 8 (`1.1⁸ ≈ 2.144`), both exactly and in the whole-rupee model. -/
theorem s10_rent_doubles_in_eighth_year :
    11 ^ 7 < 2 * 10 ^ 7 ∧ 2 * 10 ^ 8 < 11 ^ 8 ∧
    statutoryRentAfterYears 100000 7 < 200000 ∧
    200000 < statutoryRentAfterYears 100000 8 := by
  decide +kernel

def ictSec17Text : StatutoryText :=
  { act := "Islamabad Rent Restriction Ordinance, 2001 (IV of 2001)"
    citation := "Section 17(2)(i)"
    pdfFile := islamabadRentPdf
    pdfPage := 8
    verbatim := "(2) A landlord who seeks to evict his tenant shall apply to the Controller for a direction in that behalf. If the Controller, after giving the tenant a reasonable opportunity of showing cause against the application, is satisfied that- (i) the tenant has not paid or tendered rent due by him in respect of the building or rented land, within fifteen days after the expiry of the time fixed in the agreement of tenancy with his landlord, or in the absence of any such agreement within sixty days from the period for which the rent is payable; or" }

/-- How the rent due date is fixed for s. 17(2)(i). -/
inductive RentDueTerm where
  /-- The tenancy agreement fixes the time for payment (day `dueDay`). -/
  | agreedDueDay (dueDay : Nat)
  /-- No such agreement; `periodDay` is the day the rent period becomes payable. -/
  | noAgreement (periodDay : Nat)
  deriving DecidableEq, Repr

def rentGraceDays : RentDueTerm → Nat
  | .agreedDueDay _ => 15
  | .noAgreement _  => 60

/-- Last day on which payment or tender avoids the s. 17(2)(i) ground. -/
def lastDayToPayRent : RentDueTerm → Nat
  | .agreedDueDay d => d + 15
  | .noAgreement p  => p + 60

def ictSec19Text : StatutoryText :=
  { act := "Islamabad Rent Restriction Ordinance, 2001 (IV of 2001)"
    citation := "Section 19"
    pdfFile := islamabadRentPdf
    pdfPage := 12
    verbatim := "19. Tenant to be informed in case of transfer of ownership. Where the ownership of a building or rented land in the possession of a tenant has been transferred by way of sale, gift, inheritance or in any other mode or manner whatsoever, the new owner shall send an intimation of such transfer in writing by registered post to the tenant of such building or rented land and the tenant shall not be deemed to have defaulted in the payment of rent for the purposes of clause (i) of sub-section (2) of section 17 if the rent due is paid within thirty days from the date when the intimation should, in the normal course, have reached the tenant." }

/-- Whether the non-payment eviction ground of s. 17(2)(i) is made out for rent paid or
tendered on `paidDay`. `intimationDueDay` is `some d` when ownership was transferred and the
s. 19 intimation should, in the normal course, have reached the tenant on day `d`. -/
def nonPaymentEvictionGround (term : RentDueTerm) (paidDay : Nat)
    (intimationDueDay : Option Nat) : Bool :=
  match intimationDueDay with
  | none   => decide (lastDayToPayRent term < paidDay)
  | some d => decide (lastDayToPayRent term < paidDay) && decide (d + 30 < paidDay)

theorem s17_grace_periods :
    rentGraceDays (.agreedDueDay 0) = 15 ∧ rentGraceDays (.noAgreement 0) = 60 := by
  decide +kernel

/-- **Section 17(2)(i), agreed due date:** paying on day 15 after the agreed time is safe;
day 16 makes out the eviction ground. -/
theorem s17_agreed_due_date_boundary (dueDay : Nat) :
    nonPaymentEvictionGround (.agreedDueDay dueDay) (dueDay + 15) none = false ∧
    nonPaymentEvictionGround (.agreedDueDay dueDay) (dueDay + 16) none = true :=
  ⟨decide_eq_false (Nat.lt_irrefl _), decide_eq_true (Nat.lt_succ_self (dueDay + 15))⟩

/-- **Section 17(2)(i), no agreement:** sixty days are allowed; day 61 is default. -/
theorem s17_no_agreement_boundary (periodDay : Nat) :
    nonPaymentEvictionGround (.noAgreement periodDay) (periodDay + 60) none = false ∧
    nonPaymentEvictionGround (.noAgreement periodDay) (periodDay + 61) none = true :=
  ⟨decide_eq_false (Nat.lt_irrefl _), decide_eq_true (Nat.lt_succ_self (periodDay + 60))⟩

/-- **Section 19 safe harbour:** after a transfer of ownership, rent paid within thirty days of
the date the intimation should have reached the tenant is never a s. 17(2)(i) default — even
if the ordinary 15/60-day grace has already run out. -/
theorem s19_transfer_safe_harbour (term : RentDueTerm) (paidDay intimationDay : Nat)
    (h : paidDay ≤ intimationDay + 30) :
    nonPaymentEvictionGround term paidDay (some intimationDay) = false := by
  dsimp only [nonPaymentEvictionGround]
  rw [decide_eq_false (Nat.not_lt_of_ge h)]
  exact Bool.and_false _

/-! ## 4. Dissolution of Muslim Marriages Act, 1939 — Section 2 -/

def dmmaSec2GroundsText : StatutoryText :=
  { act := "Dissolution of Muslim Marriages Act, 1939 (VIII of 1939)"
    citation := "Section 2(i)–(vi)"
    pdfFile := dissolutionPdf
    pdfPage := 2
    verbatim := "2. Grounds for decree for dissolution of marriage. A woman married under Muslim Law shall be entitled to obtain a decree for the dissolution of her marriage on any one or more of the following grounds, namely:__ (i) that the whereabouts of the husband have not been known for a period of four years; (ii) that the husband has neglected or has failed to provide for her maintenance for a period of two years; (iia) that the husband has taken an additional wife in contravention of the provisions of the Muslim Family Laws Ordinance, 1961; (iii) that the husband has been sentenced to imprisonment for a period of seven years or upwards; (iv) that the husband has failed to perform, without reasonable cause, his marital obligations for a period of three years; (v) that the husband was impotant at the time of the marriage and continues to be so; (vi) that the husband has been insane for a period of two years or is suffering from leprosy or a virulent venereal disease;" }

def dmmaSec2PubertyAndProvisosText : StatutoryText :=
  { act := "Dissolution of Muslim Marriages Act, 1939 (VIII of 1939)"
    citation := "Section 2(vii) and provisos (a)–(b)"
    pdfFile := dissolutionPdf
    pdfPage := 3
    verbatim := "(vii) that she, having been given in marriage by her father or other guardian before she attained the age of sixteen years, repudiated the marriage before attaining the age of eighteen years: Provided that the marriage has not been consummated; | Provided that- (a) no decree shall be passed on ground (iii) until the sentence has become final; (b) a decree passed on ground (i) shall not take effect for a period of six months from the date of such decree, and if the husband appears either in person or through an authorised agent within that period and satisfies the Court that he is prepared to perform his conjugal duties, the Court shall set aside the said decree; and" }

def dmmaSec2ProvisoCText : StatutoryText :=
  { act := "Dissolution of Muslim Marriages Act, 1939 (VIII of 1939)"
    citation := "Section 2 proviso (c)"
    pdfFile := dissolutionPdf
    pdfPage := 4
    verbatim := "(c) before passing a decree on ground (v) the Court shall, on application by the husband, make an order requiring the husband to satisfy the Court within a period of one year from the date of such order that he has ceased to be impotent, and if the husband so satisfies the Court within such period, no decree shall be passed on the said ground." }

/-- s. 2(i): whereabouts unknown for four years. -/
def missingHusbandYears : Nat := 4
/-- s. 2(ii): failure to maintain for two years. -/
def nonMaintenanceYears : Nat := 2
/-- s. 2(iii): sentence of seven years or upwards. -/
def imprisonmentSentenceYears : Nat := 7
/-- s. 2(iv): failure to perform marital obligations for three years. -/
def maritalObligationsYears : Nat := 3
/-- s. 2(vi): insanity for two years. -/
def insanityYears : Nat := 2
/-- s. 2(vii): given in marriage before age sixteen. -/
def pubertyMarriageAgeLimit : Nat := 16
/-- s. 2(vii): repudiated before age eighteen. -/
def pubertyRepudiationAgeLimit : Nat := 18
/-- s. 2 proviso (b): six-month suspension of a decree on ground (i). -/
def missingHusbandDecreeSuspensionMonths : Nat := 6
/-- s. 2 proviso (c): one-year opportunity to prove cure of impotence. -/
def impotenceProbationYears : Nat := 1

/-- The numerically conditioned grounds of s. 2. Durations are completed years; ages are
completed years (so "before she attained the age of sixteen" is `age < 16`). -/
inductive DissolutionGround where
  /-- (i) whereabouts of the husband unknown for `years`. -/
  | whereaboutsUnknown (years : Nat)
  /-- (ii) neglect or failure to maintain for `years`. -/
  | failureToMaintain (years : Nat)
  /-- (iii) sentence of `sentenceYears`; proviso (a) requires the sentence to be final. -/
  | imprisonment (sentenceYears : Nat) (sentenceFinal : Bool)
  /-- (iv) failure to perform marital obligations for `years`, with or without reasonable cause. -/
  | maritalObligationsFailure (years : Nat) (reasonableCause : Bool)
  /-- (v) impotence; proviso (c): did the husband apply and prove cure within one year? -/
  | impotence (husbandProvedCureWithinOneYear : Bool)
  /-- (vi) insanity for `years`. -/
  | insanity (years : Nat)
  /-- (vii) option of puberty; `givenByGuardian`: she was "given in marriage by her father or
  other guardian". -/
  | optionOfPuberty (ageAtMarriage ageAtRepudiation : Nat) (consummated givenByGuardian : Bool)
  deriving DecidableEq, Repr

/-- Whether the Court may pass a decree for dissolution on the given ground. -/
def decreeAvailable : DissolutionGround → Bool
  | .whereaboutsUnknown y            => decide (missingHusbandYears ≤ y)
  | .failureToMaintain y             => decide (nonMaintenanceYears ≤ y)
  | .imprisonment s final            => final && decide (imprisonmentSentenceYears ≤ s)
  | .maritalObligationsFailure y rc  => !rc && decide (maritalObligationsYears ≤ y)
  | .impotence cured                 => !cured
  | .insanity y                      => decide (insanityYears ≤ y)
  | .optionOfPuberty m r consummated guardian =>
      guardian && !consummated && (decide (m < pubertyMarriageAgeLimit) && decide (r < pubertyRepudiationAgeLimit))

/-- **Section 2 statutory waiting periods (in years):**
maintenance `2` = insanity `2` < marital obligations `3` < missing husband `4` < sentence `7`. -/
theorem s2_waiting_period_constants :
    nonMaintenanceYears = 2 ∧ insanityYears = 2 ∧ maritalObligationsYears = 3 ∧
    missingHusbandYears = 4 ∧ imprisonmentSentenceYears = 7 ∧
    pubertyMarriageAgeLimit = 16 ∧ pubertyRepudiationAgeLimit = 18 ∧
    missingHusbandDecreeSuspensionMonths = 6 ∧ impotenceProbationYears = 1 ∧
    nonMaintenanceYears < maritalObligationsYears ∧
    maritalObligationsYears < missingHusbandYears ∧
    missingHusbandYears < imprisonmentSentenceYears := by
  decide +kernel

theorem s2i_whereabouts_unknown_iff (years : Nat) :
    decreeAvailable (.whereaboutsUnknown years) = true ↔ 4 ≤ years :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem s2ii_failure_to_maintain_iff (years : Nat) :
    decreeAvailable (.failureToMaintain years) = true ↔ 2 ≤ years :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- **Section 2(iii) + proviso (a):** a final sentence of seven years or more suffices. -/
theorem s2iii_final_sentence_iff (sentenceYears : Nat) :
    decreeAvailable (.imprisonment sentenceYears true) = true ↔ 7 ≤ sentenceYears :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- **Section 2 proviso (a):** no decree on ground (iii), however long the sentence, until it
has become final. -/
theorem s2iii_non_final_sentence_bars (sentenceYears : Nat) :
    decreeAvailable (.imprisonment sentenceYears false) = false := rfl

theorem s2iv_marital_obligations_iff (years : Nat) :
    decreeAvailable (.maritalObligationsFailure years false) = true ↔ 3 ≤ years :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- **Section 2(iv):** reasonable cause defeats the ground regardless of duration. -/
theorem s2iv_reasonable_cause_bars (years : Nat) :
    decreeAvailable (.maritalObligationsFailure years true) = false := rfl

theorem s2vi_insanity_iff (years : Nat) :
    decreeAvailable (.insanity years) = true ↔ 2 ≤ years :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- **Section 2 proviso (c):** proof of cure within the one-year period bars a decree on
ground (v). -/
theorem s2v_cure_within_one_year_bars :
    decreeAvailable (.impotence true) = false ∧ decreeAvailable (.impotence false) = true :=
  ⟨rfl, rfl⟩

/-- **Section 2(vii) option of puberty:** for an unconsummated marriage given by her father or
other guardian, a decree is available iff she was married before 16 and repudiated before 18. -/
theorem s2vii_option_of_puberty_iff (ageAtMarriage ageAtRepudiation : Nat) :
    decreeAvailable (.optionOfPuberty ageAtMarriage ageAtRepudiation false true) = true ↔
    ageAtMarriage < 16 ∧ ageAtRepudiation < 18 := by
  show (true && !false && (decide (ageAtMarriage < 16) && decide (ageAtRepudiation < 18))) = true ↔ _
  simp only [Bool.true_and, Bool.not_false]
  constructor
  · intro h
    by_cases hm : ageAtMarriage < 16
    · by_cases hr : ageAtRepudiation < 18
      · exact ⟨hm, hr⟩
      · rw [decide_eq_false hr, Bool.and_false] at h
        exact Bool.noConfusion h
    · rw [decide_eq_false hm] at h
      exact Bool.noConfusion h
  · intro ⟨hm, hr⟩
    rw [decide_eq_true hm, decide_eq_true hr]
    rfl

/-- **Section 2(vii) proviso:** consummation extinguishes the option of puberty at any age. -/
theorem s2vii_consummation_bars (ageAtMarriage ageAtRepudiation : Nat) :
    ∀ g, decreeAvailable (.optionOfPuberty ageAtMarriage ageAtRepudiation true g) = false := by
  intro g; cases g <;> rfl

/-- **Section 2(vii):** the ground requires that she was given in marriage by her father or
other guardian. -/
theorem s2vii_requires_guardian (ageAtMarriage ageAtRepudiation : Nat) (c : Bool) :
    decreeAvailable (.optionOfPuberty ageAtMarriage ageAtRepudiation c false) = false := by
  cases c <;> rfl

theorem s2vii_age_boundaries :
    decreeAvailable (.optionOfPuberty 15 17 false true) = true ∧
    decreeAvailable (.optionOfPuberty 16 17 false true) = false ∧
    decreeAvailable (.optionOfPuberty 15 18 false true) = false ∧
    decreeAvailable (.optionOfPuberty 15 17 false false) = false := by
  decide +kernel

/-- s. 2 proviso (b): whether a decree on ground (i) has taken effect `monthsSinceDecree`
months after it was passed. -/
def missingHusbandDecreeEffective (monthsSinceDecree : Nat)
    (husbandAppearedAndSatisfiedCourtWithinSixMonths : Bool) : Bool :=
  !husbandAppearedAndSatisfiedCourtWithinSixMonths && decide (6 ≤ monthsSinceDecree)

/-- **Proviso (b) suspension:** a decree on ground (i) has no effect during the first six
months, whatever happens. -/
theorem s2b_decree_dormant_first_six_months (months : Nat) (hm : months < 6)
    (appeared : Bool) :
    missingHusbandDecreeEffective months appeared = false := by
  cases appeared with
  | true => rfl
  | false => exact decide_eq_false (Nat.not_le_of_gt hm)

/-- **Proviso (b) set-aside:** if the husband appears within six months and satisfies the
Court, the decree never takes effect. -/
theorem s2b_husband_return_sets_aside (months : Nat) :
    missingHusbandDecreeEffective months true = false := rfl

theorem s2b_decree_effective_after_six_months (months : Nat) (hm : 6 ≤ months) :
    missingHusbandDecreeEffective months false = true :=
  decide_eq_true hm

/-- **Earliest effective dissolution on ground (i):** four years' absence plus the six-month
suspension — at least `4 × 12 + 6 = 54` months after the husband's whereabouts became unknown. -/
theorem s2i_earliest_effective_months :
    missingHusbandYears * 12 + missingHusbandDecreeSuspensionMonths = 54 := by
  decide +kernel

end Statutes.PropertyAndFamily
