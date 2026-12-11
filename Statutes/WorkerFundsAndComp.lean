import Statutes.Source

/-! # Workers' funds and workmen's compensation

These rules transcribe the supplied federal Pakistan Code PDFs. They are not a statement
about the applicability of later amendments, provincial enactments, or judicial decisions.
Income and wage inputs are nonnegative. An `ExactRatio` preserves fractional paise instead of
implying a statutory rounding rule. The Scheme expressly specifies two decimal places for
units but does not specify the rounding direction: the exact entitlement and the conditions
on a two-decimal award are separate below.
-/

namespace Statutes.WorkerFundsAndComp

private def welfarePdf : String :=
  "pdfs/administrator8b34b071116ce718a2770908b43282a9-68ea45b5f865.pdf"

private def participationPdf : String :=
  "pdfs/administrator82a1ef468ce026f7dc3a1a0e19759e2e-f1ebadc0f11a.pdf"

private def compensationPdf : String :=
  "pdfs/administratorc0a301ae45df31b6a4b3828a5cd57fde-154c26a59e80.pdf"

/-- An exact nonnegative fraction, not necessarily in lowest terms. Monetary fractions are in
paise unless the name of the rule says otherwise. -/
structure ExactRatio where
  numerator : Nat
  denominator : Nat
  denominator_pos : 0 < denominator

namespace ExactRatio

def whole (n : Nat) : ExactRatio := ⟨n, 1, Nat.le_refl 1⟩

private def scale (a : ExactRatio) (n d : Nat) (hd : 0 < d) : ExactRatio :=
  ⟨a.numerator * n, a.denominator * d, Nat.mul_pos a.denominator_pos hd⟩

private def add (a b : ExactRatio) : ExactRatio :=
  ⟨a.numerator * b.denominator + b.numerator * a.denominator,
    a.denominator * b.denominator, Nat.mul_pos a.denominator_pos b.denominator_pos⟩

private def sub (a b : ExactRatio) : ExactRatio :=
  ⟨a.numerator * b.denominator - b.numerator * a.denominator,
    a.denominator * b.denominator, Nat.mul_pos a.denominator_pos b.denominator_pos⟩

def AtMost (a : ExactRatio) (bound : Nat) : Prop :=
  a.numerator ≤ bound * a.denominator

private def cap (a : ExactRatio) (bound : Nat) : ExactRatio :=
  if a.numerator ≤ bound * a.denominator then a else whole bound

end ExactRatio

/-! ## Workers' Welfare Fund Ordinance, 1971 -/

def welfareTotalIncomeText : StatutoryText := {
  act := "Workers' Welfare Fund Ordinance, 1971"
  citation := "s. 2(i)"
  pdfFile := welfarePdf
  pdfPage := 4
  verbatim := "where Return of Income is required to be filed under this Ordinance, the profit (before taxation or provision for taxation) as per accounts or the declared income as per the return of income, whichever is higher; and | where return of Income is not required to be filed, the profit (before taxation or provision for taxation) as per accounts or four per cent of the receipt as per the statement filed under section 115 of the Ordinance, whichever is higher."
}
/-- `reportedPaise` is declared income if a return is required, otherwise receipts in the
section 115 statement. `bookProfitPaise` is profit before tax or provision for tax. -/
def welfareTotalIncome (returnRequired : Bool) (bookProfitPaise reportedPaise : Nat) :
    ExactRatio :=
  if returnRequired then ExactRatio.whole (max bookProfitPaise reportedPaise)
  else ⟨max (bookProfitPaise * 100) (reportedPaise * 4), 100, by decide⟩

def welfareContributionText : StatutoryText := {
  act := "Workers' Welfare Fund Ordinance, 1971"
  citation := "s. 4(1)"
  pdfFile := welfarePdf
  pdfPage := 5
  verbatim := "in any year of account commencing on or after the date | in the official Gazette in this behalf is not less than five lakh of rupees shall pay to the Fund in respect of that year a sum equal to two per cent * * *if its total income"
}
/-- For an industrial establishment in a covered accounting year. Read the source's printed
“if its total income” as “of its total income”; nothing in the clause deducts the threshold.
Equality triggers the contribution. -/
def welfareContribution (totalIncome : ExactRatio) : ExactRatio :=
  if (500000 * 100) * totalIncome.denominator ≤ totalIncome.numerator then
    totalIncome.scale 2 100 (by decide)
  else ExactRatio.whole 0

def welfareIncomeAfterContributionText : StatutoryText := {
  act := "Workers' Welfare Fund Ordinance, 1971"
  citation := "s. 4(1) (arithmetic consequence)"
  pdfFile := welfarePdf
  pdfPage := 5
  verbatim := "a sum equal to two per cent * * *if its total income"
}
/-- Total income less the s. 4(1) contribution alone, not after taxes or other charges. -/
def welfareIncomeAfterContribution (totalIncome : ExactRatio) : ExactRatio :=
  if (500000 * 100) * totalIncome.denominator ≤ totalIncome.numerator then
    totalIncome.scale (100 - 2) 100 (by decide)
  else totalIncome

theorem welfareContribution_below {income : ExactRatio}
    (h : income.numerator < (500000 * 100) * income.denominator) :
    welfareContribution income = ExactRatio.whole 0 := by
  unfold welfareContribution
  exact if_neg (fun hge => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hge))

theorem welfareContribution_whole_base {income : ExactRatio}
    (h : (500000 * 100) * income.denominator ≤ income.numerator) :
    (welfareContribution income).numerator = 2 * income.numerator ∧
    (welfareContribution income).denominator = 100 * income.denominator := by
  unfold welfareContribution
  rw [if_pos h]
  exact ⟨Nat.mul_comm _ _, Nat.mul_comm _ _⟩

/-- Amounts just below, at, and just above the trigger, expressed with exact cross-products.
The fall at the inclusive cutoff is Rs. 9,999; the next rupee increases net income by Rs. 0.98. -/
theorem welfare_net_income_cliff_and_recovery :
    let below := welfareIncomeAfterContribution (ExactRatio.whole (499999 * 100))
    let atCutoff := welfareIncomeAfterContribution (ExactRatio.whole (500000 * 100))
    let above := welfareIncomeAfterContribution (ExactRatio.whole (500001 * 100))
    below.numerator = (499999 * 100) * below.denominator ∧
    atCutoff.numerator = (490000 * 100) * atCutoff.denominator ∧
    above.numerator = 49000098 * above.denominator ∧
    atCutoff.numerator * below.denominator < below.numerator * atCutoff.denominator ∧
    atCutoff.numerator * above.denominator < above.numerator * atCutoff.denominator := by
  decide

/-! ## Companies Profits (Workers Participation) Act, 1968 -/

def participationSchemeAppliesText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "Schedule, Scheme para. 1"
  pdfFile := participationPdf
  pdfPage := 6
  verbatim := "engaged in industrial undertakings which satisfy any one of the following conditions, and to such other companies as the Federal Government may, by notification in the official Gazette, specify in this behalf | at any time during a year is 50 or more. | The paid-up capital of the company as on the last day of its accounting year is Rs.20 lakhs or more. | The value of the fixed assets of the company (at cost) as on the last day of the accounting year is Rs. 40 lakhs or more | for the companies established on or after 1st day of July 2006 | clause (ii) shall have effect as if for the figure and word “20 lacs” the figure and word “5 million” were substituted; and | clause (iii) shall have effect as if for the figure and word “40 lakhs” the figure and word “20 million” were substituted."
}
/-- The date fields are from the company's valid civil date of establishment. The worker count
is the maximum at any time during the year; capital and fixed assets (at cost) are at year end.
Notification naming the company independently suffices, not just notification declaring an
undertaking industrial. -/
def participationSchemeApplies (notifiedCompany industrial : Bool)
    (establishmentYear establishmentMonth peakWorkers paidUpPaise assetsAtCostPaise : Nat) : Bool :=
  let newThresholds := decide
    (2006 < establishmentYear ∨ establishmentYear = 2006 ∧ 7 ≤ establishmentMonth)
  notifiedCompany || (industrial && decide
    (50 ≤ peakWorkers ∨
      (if newThresholds then 5000000 else 2000000) * 100 ≤ paidUpPaise ∨
      (if newThresholds then 20000000 else 4000000) * 100 ≤ assetsAtCostPaise))

theorem participation_scope_boundaries :
    participationSchemeApplies false true 2006 6 49 (2000000 * 100) 0 = true ∧
    participationSchemeApplies false true 2006 6 49 0 (4000000 * 100) = true ∧
    participationSchemeApplies false true 2006 7 49 (5000000 * 100 - 1)
      (20000000 * 100 - 1) = false ∧
    participationSchemeApplies false true 2006 7 49 (5000000 * 100) 0 = true ∧
    participationSchemeApplies false true 2006 7 49 0 (20000000 * 100) = true ∧
    participationSchemeApplies false true 2006 7 50 0 0 = true ∧
    participationSchemeApplies false false 2006 7 50 0 0 = false ∧
    participationSchemeApplies true false 2006 7 0 0 0 = true := by
  decide

def participationAnnualAllocationText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "s. 3(1)(b)"
  pdfFile := participationPdf
  pdfPage := 3
  verbatim := "subject to adjustments, if any, pay every year to the Fund not later than nine months after the close of that year five percent of its profits during such year"
}
/-- Gross annual allocation, before adjustments, from an applicable company's statutory
profits (s. 2(d): attributable to operations in Pakistan). -/
def participationAnnualAllocation (annualProfitPaise : Nat) : ExactRatio :=
  ⟨annualProfitPaise * 5, 100, by decide⟩

theorem participation_annual_rate (profitPaise : Nat) :
    (participationAnnualAllocation profitPaise).numerator = profitPaise * 5 ∧
    (participationAnnualAllocation profitPaise).denominator = 100 :=
  ⟨rfl, rfl⟩

def participationWorkerEligibleText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "Schedule, Scheme para. 3"
  pdfFile := participationPdf
  pdfPage := 8
  verbatim := "a worker not completing six months of employment with the company during a year of account shall not participate in the Fund in respect of that year"
}
/-- Tests the accounting-year condition for a person already within s. 2(f). -/
def participationWorkerEligible (monthsEmployedInYear : Nat) : Bool :=
  decide (6 ≤ monthsEmployedInYear)

def participationAverageMonthlyWagesText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "Schedule, Scheme para. 4 Explanations"
  pdfFile := participationPdf
  pdfPage := 9
  verbatim := "“average monthly wages” means total wages drawn during the year of account divided by 12, or by the number of months a worker actually worked during a year in respect of which he is entitled to the benefit under the scheme, as the case may be | but does not include any overtime allowance or bonus"
}
/-- Inputs use qualifying wages excluding overtime allowance and bonus; pass 12 for a full
year, otherwise pass the number of months actually worked. -/
def participationAverageMonthlyWages (wagesPaise monthsWorked : Nat)
    (positive : 0 < monthsWorked) : ExactRatio :=
  ⟨wagesPaise, monthsWorked, positive⟩

def participationRoundMonthlyWagesText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "Schedule, Scheme para. 4(b)"
  pdfFile := participationPdf
  pdfPage := 8
  verbatim := "The average monthly wages shall be rounded up to the nearest Rs.10."
}
/-- Ceiling to a whole Rs. 10 block, calculated before applying the wage bands. -/
def participationRoundMonthlyWages (averageWages : ExactRatio) : Nat :=
  let block := averageWages.denominator * 1000
  ((averageWages.numerator + block - 1) / block) * 10

inductive ParticipationBand where
  | lower | middle | upper
  deriving DecidableEq, Repr

def participationBandText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "Schedule, Scheme para. 4(a), categories"
  pdfFile := participationPdf
  pdfPage := 8
  verbatim := "1. Workers drawing average monthly wages not exceeding seven thousand five hundred rupees. 2. Workers drawing average monthly wages exceeding seven thousand five hundred rupees but not exceeding fifteen thousand. 3. Workers drawing average monthly wages exceeding fifteen thousand rupees."
}
def participationBand (averageWages : ExactRatio) : ParticipationBand :=
  let roundedRupees := participationRoundMonthlyWages averageWages
  if roundedRupees ≤ 7500 then .lower
  else if roundedRupees ≤ 15000 then .middle
  else .upper

def participationWeightText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "Schedule, Scheme para. 4(a), (c)"
  pdfFile := participationPdf
  pdfPage := 8
  verbatim := "a worker in the first of those categories gets four units for each two units that a worker in the second of those categories gets or for each one unit that a worker in the last of those categories gets. | The number of units available to each category of workers shall be divided equally among all the workers in that category"
}
def participationWeight : ParticipationBand → Nat
  | .lower => 4
  | .middle => 2
  | .upper => 1

theorem participation_wage_band_boundaries :
    participationBand (ExactRatio.whole 750000) = .lower ∧
    participationBand (ExactRatio.whole 750001) = .middle ∧
    participationBand (ExactRatio.whole 1500000) = .middle ∧
    participationBand (ExactRatio.whole 1500001) = .upper ∧
    participationWorkerEligible 5 = false ∧ participationWorkerEligible 6 = true := by
  decide

private def weightedHeadcount (low middle high : Nat) : Nat :=
  low * participationWeight .lower + middle * participationWeight .middle +
    high * participationWeight .upper

def participationGrossUnitsText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "Schedule, Scheme para. 4 opening, (a), (c)"
  pdfFile := participationPdf
  pdfPage := 8
  verbatim := "the annual allocation to the Fund shall be expressed in units or fractions of units (worked out to two places of decimal) of the face value of Rs.10 | a worker in the first of those categories gets four units for each two units that a worker in the second of those categories gets or for each one unit that a worker in the last of those categories gets. | divided equally among all the workers in that category"
}
/-- Per-worker share, expressed in **hundredths of a unit**, before quantization and cap.
The three headcounts count only eligible workers. No share is defined for an empty band. -/
def participationGrossUnits (allocation : ExactRatio) (low middle high : Nat)
    (band : ParticipationBand) : Option ExactRatio := by
  let bandCount := match band with | .lower => low | .middle => middle | .upper => high
  let weight := weightedHeadcount low middle high
  exact if bandCount = 0 then none else
    if h : 0 < 10 * weight then
      some (allocation.scale (participationWeight band) (10 * weight) h)
    else none

def participationMaximumWorkerValueText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "Schedule, Scheme para. 4(d) (cap)"
  pdfFile := participationPdf
  pdfPage := 8
  verbatim := "no worker shall, in any one year, be entitled out of the annual allocation to units exceeding rupees the amount of four times of the minimum wages for unskilled workers as given in the schedule of Minimum Wages for unskilled Workers Ordinance, 1969 (W.P. Ord. XX of 1969) in value"
}
def participationMaximumWorkerValue (scheduledMinimumWagesPaise : Nat) : Nat :=
  4 * scheduledMinimumWagesPaise

def participationValidAwardText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "Schedule, Scheme para. 4 opening and (d) (precision and cap)"
  pdfFile := participationPdf
  pdfPage := 8
  verbatim := "fractions of units (worked out to two places of decimal) of the face value of Rs.10 | no worker shall, in any one year, be entitled out of the annual allocation to units exceeding rupees the amount of four times of the minimum wages for unskilled workers"
}
/-- The statutory precision and cap for an eligible worker's allotment. `award` is in hundredths
of a unit (each worth 10 paise). If precision matters, either adjacent hundredth is admitted
because the PDF specifies no rounding direction; it never permits exceeding the cap. -/
def participationValidAward (grossHundredths : ExactRatio)
    (scheduledMinimumWagesPaise award : Nat) : Prop :=
  let limit := participationMaximumWorkerValue scheduledMinimumWagesPaise / 10
  let down := grossHundredths.numerator / grossHundredths.denominator
  let up := (grossHundredths.numerator + grossHundredths.denominator - 1) /
    grossHundredths.denominator
  award = min down limit ∨ award = min up limit

theorem participation_award_cannot_exceed_cap (grossHundredths : ExactRatio)
    (minimumPaise award : Nat)
    (valid : participationValidAward grossHundredths minimumPaise award) :
    award ≤ participationMaximumWorkerValue minimumPaise / 10 := by
  cases valid with
  | inl h => rw [h]; exact z_min_le_right _ _
  | inr h => rw [h]; exact z_min_le_right _ _

def participationAllocationBalanceText : StatutoryText := {
  act := "Companies Profits (Workers Participation) Act, 1968"
  citation := "Schedule, Scheme para. 4(d) (remaining allocation)"
  pdfFile := participationPdf
  pdfPage := 8
  verbatim := "Any amount left out of annual allocation after the units have been so allocated shall be transferred to the Fund constituted under section 3 of the Workers Welfare Fund Ordinance, 1971 (XXXIV of 1971)."
}
/-- `awards` is the list of assigned hundredths of a unit, one entry per eligible worker.
Reject an over-allocation rather than silently reporting a zero transfer. An empty list
leaves the entire allocation for the Workers' Welfare Fund. The quoted Roman numeral
“XXXIV” is as printed in this Act; the Welfare Fund Ordinance's own PDF says “XXXVI”. -/
def participationAllocationBalance (allocation : ExactRatio) (awards : List Nat) :
    Option ExactRatio :=
  let awarded := awards.sum * 10 * allocation.denominator
  if awarded ≤ allocation.numerator then
    some ⟨allocation.numerator - awarded, allocation.denominator, allocation.denominator_pos⟩
  else none

theorem participation_equal_headcounts_get_four_two_one :
    (participationGrossUnits (ExactRatio.whole 7000) 1 1 1 .lower).map ExactRatio.numerator =
      some 28000 ∧
    (participationGrossUnits (ExactRatio.whole 7000) 1 1 1 .middle).map ExactRatio.numerator =
      some 14000 ∧
    (participationGrossUnits (ExactRatio.whole 7000) 1 1 1 .upper).map ExactRatio.numerator =
      some 7000 ∧
    (participationGrossUnits (ExactRatio.whole 7000) 1 1 1 .lower).map ExactRatio.denominator =
      some 70 := by
  decide

theorem participation_capped_allocation_example :
    participationValidAward (ExactRatio.whole 400) 750 300 ∧
    participationValidAward (ExactRatio.whole 200) 750 200 ∧
    participationValidAward (ExactRatio.whole 100) 750 100 ∧
    (participationAllocationBalance (ExactRatio.whole 7000) [300, 200, 100]).map
      ExactRatio.numerator = some 1000 ∧
    (participationAllocationBalance (ExactRatio.whole 7000) [701]).isNone = true := by
  unfold participationValidAward
  decide

/-! ## Workmen's Compensation Act, 1923 -/

def disablementDurationTestText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 3(1), proviso (a)"
  pdfFile := compensationPdf
  pdfPage := 6
  verbatim := "in respect of any injury which does not result in the total or partial disablement of the workman for a period exceeding four days ;"
}
/-- The liability proviso tests whether disablement strictly exceeds four days. This is
only the duration test, not a finding of liability under the rest of s. 3. -/
def disablementDurationTest (wholeDays : Nat) (hasFractionalDay : Bool) : Bool :=
  decide (4 < wholeDays) || (decide (wholeDays = 4) && hasFractionalDay)

inductive LumpSumKind where
  | death | permanentTotalDisablement

def scheduleIVLumpSumRupeesText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "Schedule IV, columns 2 and 3 (s. 4(1)A and B)"
  pdfFile := compensationPdf
  pdfPage := 35
  verbatim := "Death Permanent Total disablement | Rs. Rs. 2,00,000 2,00,000 | First Column Omitted by Act IV of 2007, s. 2 (w.e.f. 1-7-2007)."
}
/-- The supplied Schedule IV omits its former monthly-wage column; both lump sums are fixed. -/
def scheduleIVLumpSumRupees : LumpSumKind → Nat
  | .death => 200000
  | .permanentTotalDisablement => 200000

theorem scheduleIV_lump_sums :
    scheduleIVLumpSumRupees .death = 200000 ∧
    scheduleIVLumpSumRupees .permanentTotalDisablement = 200000 :=
  ⟨rfl, rfl⟩

def scheduleITotalLossPercentText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "Schedule I, permanent total disablement, items 1–6"
  pdfFile := compensationPdf
  pdfPage := 27
  verbatim := "LIST OF INJURIES DEEMED TO RESULT IN PERMANENT TOTAL DISABLEMENT. | 1. Loss of both hands or amputation at higher sites .. 100 | 2. Loss of a hand and a foot .. .. .. .. 100 | 3. Double amputation through leg or thigh, or amputation through leg or thigh on one side and loss of other foot .. 100 | 4. Loss of sight to such an extent as to render the claimant unable to perform any work for which eye‑sight is essential. 100 | 5. Very sever facial disfigurement .. .. .. 100 | 6. Absolute deafness .. .. .. .. .. 100"
}
/-- Lookup by the printed one-based item number in the permanent-total list. -/
def scheduleITotalLossPercent (item : Nat) : Option Nat :=
  match item with
  | 0 => none
  | n + 1 => ([100, 100, 100, 100, 100, 100] : List Nat)[n]?

def scheduleIPartial01to10Text : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "Schedule I, permanent partial disablement, items 1–10"
  pdfFile := compensationPdf
  pdfPage := 27
  verbatim := "Amputation cases‑Upper limbs (either arm) | 1. Amputation through shoulder joint .. .. .. 90 | 2. Amputation below shoulder with stump less than 8 from tip of acromion .. .. .. .. 80 | 3. Amputation from 8 from tip of acromion to less than 4‑1/2\" below tip of olecranon .. .. .. .. .. 70 | 4. Loss of a hand or of the thumb and four fingers of one hand or amputation from 4‑1/2\" below tip of olecranon .. .. .. 60 | 5. Loss of thumb .. .. .. .. .. .. .. .. 30 | 6. Loss of thumb and its metacarpal bone .. .. .. .. 40 | 7. Loss of four fingers of one hand .. .. .. .. .. 50 | 8. Loss of three fingers of one hand .. .. .. .. .. 30 | 9. Loss of two fingers of one hand .. .. .. .. 20 | 10. Loss of terminal phalanx of thumb .. .. .. .. .. 20"
}
private def scheduleIPartial01to10 : List Nat :=
  [90, 80, 70, 60, 30, 40, 50, 30, 20, 20]

def scheduleIPartial11to26Text : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "Schedule I, permanent partial disablement, items 11–26"
  pdfFile := compensationPdf
  pdfPage := 28
  verbatim := "11. Amputation of both feet resulting in end‑bearing stumps .. .. 90 | 12. Amputation through both feet proximal to the metatarsophalangeal joint .. .. .. .. .. .. .. .. .. 80 | 13. Loss of all toes of both feet through the metatarsophalangeal joint .. 40 | 14. Loss of all toes of both feet proximal to the proximal interphalangeal joint .. .. .. .. .. .. .. .. .. 30 | 15. Loss of all toes of both feet distal to the proximal inter phalangeal joint .. .. .. .. .. .. .. .. .. 20 | 16. Amputation at hip .. .. .. .. .. .. .. 90 | 17. Amputation below hip with stump not exceeding 5” in length measures from tip of great trochanter .. .. .. .. .. .. 80 | 18. Amputation below hip with stump exceeding 5\" in length measured from tip of great trochanter but not beyond middle high. .. .. 70 | 19. Amputation below middle thigh to 3‑1/2\" below knee 60 | 20. Amputation below knee with stump exceeding 3‑1/2in. but not exceeding 5in .. .. .. .. 50 | 21. Amputation below knee with stump exceeding 5in. .. 40 | 22. Amputation of one foot resulting in end‑bearing .. 30 | 23. Amputation through one foot proximal to the metatarso-phalangeal joint .. .. .. 30 | 24. Loss of all toes of one foot through the metatarso-phalangeal joint .. .. .. 20 | 25. Loss of one eye, without complications, the other being normal 40 | 26. Loss of vision of one eye without complication or disfigurement of eyeball, the other being normal .. .. .. .. .. .. 30"
}
private def scheduleIPartial11to26 : List Nat :=
  [90, 80, 40, 30, 20, 90, 80, 70, 60, 50, 40, 30, 30, 20, 40, 30]

def scheduleIPartial27to45Text : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "Schedule I, permanent partial disablement, items 27–45"
  pdfFile := compensationPdf
  pdfPage := 29
  verbatim := "Fingers of right/left hand index finger | 27. Whole .. .. .. .. .. .. .. .. 14 | 28. Two phalanges .. .. .. .. .. .. .. 11 | 29. One phalanx .. .. .. .. .. .. .. 9 | 30. Guillotine amputation of tip without loss of bone .. .. .. 5 | Middle finger | 31. Whole .. .. .. .. .. .. .. .. 12 | 32. Two phalanges .. .. .. .. .. .. .. 9 | 33. One phalanx .. .. .. .. .. .. .. 7 | 34. Guillotine amputation of tip without loss of bone .. .. .. 4 | Ring or little finger | 35. Whole .. .. .. .. .. .. .. .. 7 | 36. Two phalanxes .. .. .. .. .. .. .. 6 | 37. One phalanx .. .. .. .. .. .. .. 5 | 38. Guillotine amputation of tip without loss of bone .. .. .. 2 | Toes of right or left foot great toe | 39. Through metatarsophalangeal joint .. .. .. .. .. 14 | 40. Part, with some loss of bone .. .. .. .. .. 3 | Any other toe | 41. Through metatarsophalangeal joint .. .. .. .. 3 | 42. Part, with some loss of bone .. .. .. .. .. .. 1 | Two toes of one foot, excluding great toe | 43. Through metatarso‑phalangeal joint .. .. .. .. .. 5 | 44. Part, with some loss of bone .. .. .. .. .. .. 2 | Three toes of one foot, excluding great toe | 45. Through metatarso‑phalangeal joint .. .. .. .. .. 6"
}
private def scheduleIPartial27to45 : List Nat :=
  [14, 11, 9, 5, 12, 9, 7, 4, 7, 6, 5, 2, 14, 3, 3, 1, 5, 2, 6]

def scheduleIPartial46to48Text : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "Schedule I, permanent partial disablement, items 46–48"
  pdfFile := compensationPdf
  pdfPage := 30
  verbatim := "46. Part, with some loss of bone .. .. .. .. .. .. 3 | Four toes of one foot, excluding great toe | 47. Through metatarso‑phalangeal joint .. .. .. .. .. 9 | 48. Part, with some loss of bore .. .. .. .. .. .. 3"
}
private def scheduleIPartial46to48 : List Nat :=
  [3, 9, 3]

def scheduleIPartialLossPercentText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "Schedule I, permanent partial disablement list (continues on pp. 28–30)"
  pdfFile := compensationPdf
  pdfPage := 27
  verbatim := "LIST OF INJURIES DEEMED TO RESULT IN PERMANENT PARTIAL DISABLEMENT"
}
/-- Lookup by the printed one-based number in the permanent-partial list (pp. 27–30). -/
def scheduleIPartialLossPercent (item : Nat) : Option Nat :=
  match item with
  | 0 => none
  | n + 1 => (scheduleIPartial01to10 ++ scheduleIPartial11to26 ++ scheduleIPartial27to45 ++
              scheduleIPartial46to48)[n]?

theorem scheduleI_total_rows :
    ([1, 2, 3, 4, 5, 6] : List Nat).map scheduleITotalLossPercent =
      [some 100, some 100, some 100, some 100, some 100, some 100] ∧
    scheduleITotalLossPercent 0 = none ∧ scheduleITotalLossPercent 7 = none := by
  decide

theorem scheduleI_partial_rows :
    (List.range 48).map (fun i => scheduleIPartialLossPercent (i + 1)) =
      ([90, 80, 70, 60, 30, 40, 50, 30, 20, 20, 90, 80, 40, 30, 20, 90, 80, 70, 60, 50,
        40, 30, 30, 20, 40, 30, 14, 11, 9, 5, 12, 9, 7, 4, 7, 6, 5, 2, 14, 3, 3, 1,
        5, 2, 6, 3, 9, 3] : List Nat).map some ∧
    scheduleIPartialLossPercent 0 = none ∧ scheduleIPartialLossPercent 49 = none := by
  decide

def deemedPermanentTotalDisablementText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 2(1)(l), proviso"
  pdfFile := compensationPdf
  pdfPage := 5
  verbatim := "permanent total disablement shall be deemed to result from the permanent total loss of the sight of both eyes or from any combination of injuries specified in Schedule I where the aggregate percentage of the loss of earning capacity, as specified in that Schedule against those injuries, amounts to one hundred per cent"
}
/-- Only this proviso's deeming tests, not the general definition of total disablement.
Any combination of Schedule I injuries whose percentages reach or exceed 100% satisfies
the aggregate-percentage branch. -/
def deemedPermanentTotalDisablement (permanentTotalSightLossBothEyes : Bool)
    (scheduleILossPercents : List Nat) : Bool :=
  permanentTotalSightLossBothEyes || decide (100 ≤ scheduleILossPercents.sum)

theorem deemed_permanent_total_at_or_above_100 :
    deemedPermanentTotalDisablement false [60, 40] = true ∧
    deemedPermanentTotalDisablement false [90, 90] = true ∧
    deemedPermanentTotalDisablement false [100, 30] = true ∧
    deemedPermanentTotalDisablement false [99] = false :=
  ⟨rfl, rfl, rfl, rfl⟩

def partialScheduledAmountText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 4(1)C(i)"
  pdfFile := compensationPdf
  pdfPage := 8
  verbatim := "in the case of an injury specified in Schedule I, such percentage of the compensation which would have been payable in the case of permanent total disablement as is specified therein as being the percentage of the loss of earning capacity caused by that injury"
}
def partialScheduledAmount (item : Nat) : Option ExactRatio :=
  (scheduleIPartialLossPercent item).map fun percent =>
    ExactRatio.scale (ExactRatio.whole (scheduleIVLumpSumRupees .permanentTotalDisablement * 100))
      percent 100 (by decide)

def partialUnscheduledAmountText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 4(1)C(ii)"
  pdfFile := compensationPdf
  pdfPage := 8
  verbatim := "in the case of an injury not specified in Schedule I, such percentage of the compensation payable in the case of permanent total disablement as is proportionate to the loss of earning capacity permanently caused by the injury"
}
/-- Supply the assessed fraction of earning capacity permanently lost (which need not
be a whole percentage) and a proof that it is at most one. -/
def partialUnscheduledAmount (loss : ExactRatio) (_validLoss : loss.AtMost 1) : ExactRatio :=
  loss.scale (scheduleIVLumpSumRupees .permanentTotalDisablement * 100) 1 (by decide)

def partialAggregateAmountText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 4(1)C, Explanation"
  pdfFile := compensationPdf
  pdfPage := 8
  verbatim := "Where more injuries than one are caused by the same accident, the amount of compensation payable under this head shall be aggregated but not so in any case as to exceed the amount which would have been payable if permanent total disablement had resulted from the injuries"
}
/-- Aggregate scheduled and assessed partial awards from one accident before deductions. -/
def partialAggregateAmount (awards : List ExactRatio) : ExactRatio :=
  (awards.foldl ExactRatio.add (ExactRatio.whole 0)).cap
    (scheduleIVLumpSumRupees .permanentTotalDisablement * 100)

theorem partial_aggregate_capped (awards : List ExactRatio) :
    (partialAggregateAmount awards).AtMost
      (scheduleIVLumpSumRupees .permanentTotalDisablement * 100) := by
  unfold partialAggregateAmount ExactRatio.cap
  split
  · rename_i h
    exact h
  · change 20000000 ≤ 20000000 * 1
    exact Nat.le_refl _

theorem partial_scheduled_thumb_and_index_finger :
    (partialScheduledAmount 5).map ExactRatio.numerator = some (60000 * 100 * 100) ∧
    (partialScheduledAmount 27).map ExactRatio.numerator = some (28000 * 100 * 100) ∧
    (partialScheduledAmount 5).map ExactRatio.denominator = some 100 ∧
    (partialScheduledAmount 27).map ExactRatio.denominator = some 100 := by
  decide

def temporaryFirstDueDayOffsetText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 4(1)D"
  pdfFile := compensationPdf
  pdfPage := 8
  verbatim := "a half‑monthly payment payable on the sixteenth day after the expiry of a waiting period of four days from the date of the disablement"
}
/-- Elapsed days from the date of disablement to the initial half-monthly due date. -/
def temporaryFirstDueDayOffset : Nat :=
  4 + 16

def temporaryPaymentWindowText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 4(1)D"
  pdfFile := compensationPdf
  pdfPage := 8
  verbatim := "and thereafter half‑monthly during the disablement or during a period of five years, whichever period is shorter"
}
/-- Whether the recurring half-monthly payment period is still open. Section 4(1)D says
“during the disablement or during a period of five years, whichever period is shorter”
without specifying whether the five-year limit runs from disablement or from first payment,
so measuring from disablement here is an explicit modeling choice (the Schedule IV
wage-rate clock below expressly runs from the date of injury). The actual due dates after
`temporaryFirstDueDayOffset` fall half-monthly. -/
def temporaryPaymentWindow (completedMonthsFromDisablement : Nat)
    (stillDisabled : Bool) : Bool :=
  stillDisabled && decide (completedMonthsFromDisablement < 5 * 12)

def scheduleIVTemporaryHalfMonthlyText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "Schedule IV, column 4 (s. 4(1)D(i))"
  pdfFile := compensationPdf
  pdfPage := 35
  verbatim := "1/2 of the monthly wages during the period of disablement or a period of one year, reckoned from the date of injury, which ever is less and thereafter only in cases of chronic lung diseases 1/3 of the monthly wages during the period of disablement or for a period of 5 years, reckoned from the date of injury, whichever is less."
}
/-- Gross Schedule IV amount for a full half-month at the applicable injury-date rate,
before s. 4's timing, wage-loss ceiling, other provisos and proration. The rate is zero
outside disability; where necessary use s. 4(2) for the last partial half-month. -/
def scheduleIVTemporaryHalfMonthly (monthlyWagesPaise completedMonthsFromInjury : Nat)
    (stillDisabled chronicLungDisease : Bool) : ExactRatio :=
  if !stillDisabled then ExactRatio.whole 0
  else if completedMonthsFromInjury < 12 then ⟨monthlyWagesPaise, 2, by decide⟩
  else if chronicLungDisease && decide (completedMonthsFromInjury < 5 * 12) then
    ⟨monthlyWagesPaise, 3, by decide⟩
  else ExactRatio.whole 0

theorem compensation_waiting_period_boundaries :
    disablementDurationTest 3 true = false ∧
    disablementDurationTest 4 false = false ∧
    disablementDurationTest 4 true = true ∧
    disablementDurationTest 5 false = true ∧
    temporaryFirstDueDayOffset = 20 ∧
    temporaryPaymentWindow 59 true = true ∧
    temporaryPaymentWindow 60 true = false ∧
    temporaryPaymentWindow 1 false = false := by
  decide

theorem scheduleIV_temporary_rate_boundaries :
    (scheduleIVTemporaryHalfMonthly 601 11 true false).denominator = 2 ∧
    (scheduleIVTemporaryHalfMonthly 601 11 true false).numerator = 601 ∧
    (scheduleIVTemporaryHalfMonthly 601 12 true false).numerator = 0 ∧
    (scheduleIVTemporaryHalfMonthly 601 12 true true).denominator = 3 ∧
    (scheduleIVTemporaryHalfMonthly 601 59 true true).numerator = 601 ∧
    (scheduleIVTemporaryHalfMonthly 601 60 true true).numerator = 0 ∧
    (scheduleIVTemporaryHalfMonthly 601 0 false true).numerator = 0 := by
  decide

def priorCompensationDeductibleText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 4(1), proviso (a) (exclusions)"
  pdfFile := compensationPdf
  pdfPage := 9
  verbatim := "except payments made to the worker during the period of his convalescence towards medical treatment and the half ‑monthly payments made for the first four months of disablement"
}
/-- Tests the exceptions for payments received from the employer by way of compensation before
the lump sum or first half-monthly payment. `monthsFromDisablement` locates the period to
which the prior half-monthly payment relates. -/
def priorCompensationDeductible (convalescentMedical halfMonthly : Bool)
    (monthsFromDisablement : Nat) : Bool :=
  !(convalescentMedical || (halfMonthly && decide (monthsFromDisablement < 4)))

def compensationAfterPriorPaymentsText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 4(1), proviso (a) (deduction)"
  pdfFile := compensationPdf
  pdfPage := 8
  verbatim := "there shall be deducted from any lump sum or half‑monthly payments to which the workman is entitled the amount of any payment or allowance which the workman has received from the employer by way of compensation"
}
/-- Subtract prior payments that qualify for the deduction. The outstanding award cannot be
negative; this rule does not determine whether any overpayment is recoverable. -/
def compensationAfterPriorPayments (gross : ExactRatio)
    (deductiblePriorPayments : List ExactRatio) : ExactRatio :=
  gross.sub (deductiblePriorPayments.foldl ExactRatio.add (ExactRatio.whole 0))

def temporaryWageLossCeilingText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 4(1), proviso (b)"
  pdfFile := compensationPdf
  pdfPage := 9
  verbatim := "no half‑monthly payment shall in any case exceed the amount, if any, by which half the amount of the monthly wages of the workman before the accident exceeds half the amount of such wages which he is earning after the accident"
}
def temporaryWageLossCeiling (beforePaise afterPaise : Nat) : ExactRatio :=
  ⟨beforePaise - afterPaise, 2, by decide⟩

def temporaryLesserWageFloorText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 4(1), proviso (c)"
  pdfFile := compensationPdf
  pdfPage := 9
  verbatim := "the amount of half‑monthly payments to which a workman is entitled shall in no case be less than the amount of half monthly payments to which a workman drawing lesser monthly wages than such workman is entitled."
}
/-- Apply to each entitled comparator of lesser monthly wages, not a fabricated flat floor. -/
def temporaryLesserWageFloor (workerWages comparatorWages : Nat)
    (workerPayment comparatorPayment : ExactRatio) : Prop :=
  comparatorWages < workerWages →
    comparatorPayment.numerator * workerPayment.denominator ≤
      workerPayment.numerator * comparatorPayment.denominator

def temporaryProratedPaymentText : StatutoryText := {
  act := "Workmen's Compensation Act, 1923"
  citation := "s. 4(2)"
  pdfFile := compensationPdf
  pdfPage := 9
  verbatim := "On the ceasing of the disablement before the date on which any half‑monthly payment falls due, there shall be payable in respect of that half‑month a sum proportionate to the duration of the disablement in that half‑month."
}
/-- Use the same time unit for disabled time and the whole half-month; no fixed day-count
convention for a half-month is imposed. -/
def temporaryProratedPayment (fullPayment : ExactRatio) (disabledTime periodTime : Nat)
    (periodPositive : 0 < periodTime) (_disabledWithinPeriod : disabledTime ≤ periodTime) :
    ExactRatio :=
  fullPayment.scale disabledTime periodTime periodPositive

theorem compensation_deductions_and_proration_example :
    priorCompensationDeductible true false 8 = false ∧
    priorCompensationDeductible false true 3 = false ∧
    priorCompensationDeductible false true 4 = true ∧
    (compensationAfterPriorPayments (ExactRatio.whole 4000)
      [ExactRatio.whole 1000, ExactRatio.whole 700]).numerator = 2300 ∧
    (temporaryWageLossCeiling 4000 1000).numerator = 3000 ∧
    (temporaryWageLossCeiling 4000 1000).denominator = 2 ∧
    (temporaryProratedPayment (ExactRatio.whole 1500) 3 15 (by decide) (by decide)).numerator =
      300 * (temporaryProratedPayment (ExactRatio.whole 1500) 3 15 (by decide)
        (by decide)).denominator := by
  decide

end Statutes.WorkerFundsAndComp
