import Statutes.Source

/-! # Federal indirect tax and trade remedies

The Federal Excise text is consolidated through 30 June 2026, and the Customs
text through 30 June 2025. The clocks use their own statutory triggering
events. Day counts are elapsed days; months and years are calendar periods,
not fixed multiples of days. The module does not resolve calendar computation,
case eligibility, discretionary decisions, or the sufficiency of evidence.

Ratios are compared by cross multiplication without rounding. For the
import-volume rules, `otherCountryVolumes` supplies one entry per other country
in the statutory comparison group, not one entry per consignment. All volumes
are in the same unit, and `total` includes all imports in the statutory
denominator.
-/

namespace Statutes.IndirectTaxAndTrade

private def antiDumpingPdf : String :=
  "pdfs/administrator618e7144f8d97a4f6c4ac9c8714ccca1-e669a5dbcec2.pdf"

private def countervailingPdf : String :=
  "pdfs/administrator5bdcf5976dae66379d617a6714d044b9-ad94857cc31b.pdf"

private def excisePdf : String :=
  "pdfs/administrator06f0200ef997b50983df81ea052e8011-a1fa21496b26.pdf"

private def customsPdf : String :=
  "pdfs/administrator6d344e569c576550c200d66afb7b28f6-c745eb4f90ea.pdf"

private def belowPercent (part total percent : Nat) : Prop :=
  100 * part < percent * total

private def belowPercentVolume (total percent : Nat) (countryVolumes : List Nat) : Nat :=
  (countryVolumes.filter fun volume => decide (100 * volume < percent * total)).sum

private def countryVolumeIsNegligible
    (individualCutoff aggregateCutoff individual total : Nat)
    (otherCountryVolumes : List Nat) : Prop :=
  belowPercent individual total individualCutoff ∧
    100 * (individual + belowPercentVolume total individualCutoff otherCountryVolumes) ≤
      aggregateCutoff * total

-- `stayOrAdrDays` and `petitionerDays` count non-overlapping periods excluded
-- by the statute. `extensionDays` is the period actually granted on the
-- statutory grounds (zero if none), not the maximum potentially available.
private def withinExtendedDays
    (base maximum elapsed extensionDays stayOrAdrDays petitionerDays : Nat) : Prop :=
  extensionDays ≤ maximum ∧
    elapsed ≤ base + extensionDays + stayOrAdrDays + min petitionerDays 30

/-! ## Anti-Dumping Duties Act, 2015 -/

def antiDumpingExpressedSupportText : StatutoryText :=
  { act := "Anti-Dumping Duties Act, 2015 (XIV of 2015)"
    citation := "Section 24(1)"
    pdfFile := antiDumpingPdf
    pdfPage := 17
    verbatim := "supported by those domestic producers whose collective output constitutes more than fifty per cent of the total production of a domestic like product produced by that portion of the domestic industry expressing either support for or opposition to the application." }

def antiDumpingExpressedSupport (support opposition : Nat) : Prop :=
  50 * (support + opposition) < 100 * support

def antiDumpingIndustrySupportText : StatutoryText :=
  { act := "Anti-Dumping Duties Act, 2015 (XIV of 2015)"
    citation := "Section 24(2)"
    pdfFile := antiDumpingPdf
    pdfPage := 18
    verbatim := "For the purposes of section 23, no investigation shall be initiated when domestic producers expressly supporting an application account for less than twenty-five percent of the total production of a domestic like product produced by domestic industry." }

/-- The two quantitative standing conditions for an application, not the
conditions for Commission self-initiation under section 25. -/
def antiDumpingIndustrySupport (support opposition total : Nat) : Prop :=
  antiDumpingExpressedSupport support opposition ∧ 25 * total ≤ 100 * support

theorem antiDumping_quarter_support_and_strict_majority :
    antiDumpingIndustrySupport 25 24 100 ∧
      ¬ antiDumpingIndustrySupport 25 25 100 ∧
      ¬ antiDumpingIndustrySupport 24 0 100 := by
  unfold antiDumpingIndustrySupport antiDumpingExpressedSupport
  decide

def antiDumpingPreliminaryTimelyText : StatutoryText :=
  { act := "Anti-Dumping Duties Act, 2015 (XIV of 2015)"
    citation := "Section 37(1)"
    pdfFile := antiDumpingPdf
    pdfPage := 22
    verbatim := "The Commission shall make a preliminary determination of dumping and injury, if any, not earlier than sixty days and not later than one hundred and eighty days, after initiation of an investigation." }

def antiDumpingPreliminaryTimely (daysAfterInitiation : Nat) : Prop :=
  60 ≤ daysAfterInitiation ∧ daysAfterInitiation ≤ 180

theorem antiDumping_preliminary_includes_both_endpoints :
    ¬ antiDumpingPreliminaryTimely 59 ∧ antiDumpingPreliminaryTimely 60 ∧
      antiDumpingPreliminaryTimely 180 ∧ ¬ antiDumpingPreliminaryTimely 181 := by
  unfold antiDumpingPreliminaryTimely
  decide

def antiDumpingDeMinimisText : StatutoryText :=
  { act := "Anti-Dumping Duties Act, 2015 (XIV of 2015)"
    citation := "Section 41(3)(a)"
    pdfFile := antiDumpingPdf
    pdfPage := 23
    verbatim := "dumping margin shall be considered to be negligible if it is less than two per cent, expressed as a percentage of the export price" }

def antiDumpingDeMinimis (dumpingMargin exportPrice : Nat) : Prop :=
  belowPercent dumpingMargin exportPrice 2

theorem antiDumping_exactly_two_percent_not_de_minimis (priceUnit : Nat) :
    ¬ antiDumpingDeMinimis (2 * priceUnit) (100 * priceUnit) := by
  change ¬ 100 * (2 * priceUnit) < 2 * (100 * priceUnit)
  rw [← z_mul_assoc, ← z_mul_assoc]
  exact Nat.lt_irrefl _

def antiDumpingNormallyNegligibleText : StatutoryText :=
  { act := "Anti-Dumping Duties Act, 2015 (XIV of 2015)"
    citation := "Section 41(3)(b)"
    pdfFile := antiDumpingPdf
    pdfPage := 23
    verbatim := "volume of dumped imports shall normally be regarded as negligible if the volume of dumped imports of an investigated product is found to account for less than three per cent of total imports of a like product unless imports of the investigated product from all countries under investigation which individually account for less than three per cent of the total imports of a like product collectively account for more than seven per cent of imports of a like product." }

/-- `otherCountryVolumes` covers other countries under investigation. The
individual share must be below 3%; the sub-3% cohort includes this country and
must not exceed 7%. This is the normal volume test, not a test for injury. -/
def antiDumpingNormallyNegligible (individual total : Nat) (otherCountryVolumes : List Nat) :
    Prop :=
  countryVolumeIsNegligible 3 7 individual total otherCountryVolumes

theorem antiDumping_three_is_excluded_and_seven_is_included :
    antiDumpingNormallyNegligible 2 100 [2, 2, 1, 3] ∧
      ¬ antiDumpingNormallyNegligible 2 100 [2, 2, 2] ∧
      ¬ antiDumpingNormallyNegligible 3 100 [] := by
  unfold antiDumpingNormallyNegligible countryVolumeIsNegligible belowPercent
  decide

def antiDumpingProvisionalEarliestDaysText : StatutoryText :=
  { act := "Anti-Dumping Duties Act, 2015 (XIV of 2015)"
    citation := "Section 43(1), first proviso"
    pdfFile := antiDumpingPdf
    pdfPage := 24
    verbatim := "Provided that provisional measures shall not be applied sooner than sixty days from the date of initiation of the investigation:" }

def antiDumpingProvisionalEarliestDays : Nat := 60

def antiDumpingProvisionalCapMonthsText : StatutoryText :=
  { act := "Anti-Dumping Duties Act, 2015 (XIV of 2015)"
    citation := "Section 45"
    pdfFile := antiDumpingPdf
    pdfPage := 24
    verbatim := "Provisional measures shall be applied for a period not exceeding four months: Provided that the Commission may, upon request by exporters which the Commission considers to be representing a significant percentage of the trade involved, extend the period of application of provisional measures to a period not exceeding six months." }

/-- `extensionGranted` means the Commission has extended the measure on a
qualifying exporter request. The extended cap is six months total. -/
def antiDumpingProvisionalCapMonths (extensionGranted : Bool) : Nat :=
  if extensionGranted then 6 else 4

theorem antiDumping_provisional_caps_and_earliest_start :
    antiDumpingProvisionalEarliestDays = 60 ∧
      antiDumpingProvisionalCapMonths false = 4 ∧
      antiDumpingProvisionalCapMonths true = 6 :=
  ⟨rfl, rfl, rfl⟩

def antiDumpingDefinitiveSunsetYearsText : StatutoryText :=
  { act := "Anti-Dumping Duties Act, 2015 (XIV of 2015)"
    citation := "Section 58(1), (3)"
    pdfFile := antiDumpingPdf
    pdfPage := 30
    verbatim := "Any definitive anti-dumping duty imposed under this Act shall be terminated on a date not later than five years from the date of its imposition or from the date of the most recent review under section 59, if such review has covered both dumping and injury. | that the expiry of such anti-dumping duty would be likely to lead to continuation or recurrence of dumping and injury and such anti-dumping duty shall remain in force pending the outcome of such a review." }

/-- Ordinary latest termination: five years after imposition or the most
recent section 59 review if that review covered both dumping and injury.
Section 58(3) displaces this sunset while a timely expiry review is pending
and if the Commission makes the requisite likelihood determination. -/
def antiDumpingDefinitiveSunsetYears : Nat := 5

/-! ## Countervailing Duties Act, 2015 -/

def countervailingIndustrySupportText : StatutoryText :=
  { act := "Countervailing Duties Act, 2015 (XIII of 2015)"
    citation := "Section 11(8) and proviso"
    pdfFile := countervailingPdf
    pdfPage := 15
    verbatim := "An application shall be considered to have been made by or on behalf of domestic industry if it is supported by those domestic producers whose collective output constitutes more than fifty percent of the total production of a like product produced by that portion of domestic industry expressing either support for or opposition to the application: Provided that no investigation shall be initiated by the Commission when domestic producers expressly supporting an application account for less than twenty-five percent of the total production of a like product produced by domestic industry." }

def countervailingIndustrySupport (support opposition total : Nat) : Prop :=
  50 * (support + opposition) < 100 * support ∧ 25 * total ≤ 100 * support

theorem countervailing_standing_matches_anti_dumping (support opposition total : Nat) :
    countervailingIndustrySupport support opposition total ↔
      antiDumpingIndustrySupport support opposition total :=
  Iff.rfl

def countervailingProvisionalImpositionTimelyText : StatutoryText :=
  { act := "Countervailing Duties Act, 2015 (XIII of 2015)"
    citation := "Section 13(2)"
    pdfFile := countervailingPdf
    pdfPage := 18
    verbatim := "A provisional countervailing duty shall not be imposed earlier than sixty days from initiation of an investigation but no later than nine months from initiation of the investigation" }

/-- Dates are ordered day numbers. The caller supplies calendar-month
arithmetic: `addCalendarMonths date n` gives the date n calendar months later. -/
def countervailingProvisionalImpositionTimely
    (addCalendarMonths : Nat → Nat → Nat) (initiation imposition : Nat) : Prop :=
  initiation + 60 ≤ imposition ∧ imposition ≤ addCalendarMonths initiation 9

theorem countervailing_imposition_latest_is_nine_month_anniversary
    (addCalendarMonths : Nat → Nat → Nat) (initiation imposition : Nat)
    (timely : countervailingProvisionalImpositionTimely addCalendarMonths initiation imposition) :
    imposition ≤ addCalendarMonths initiation 9 :=
  timely.2

def countervailingProvisionalCapMonthsText : StatutoryText :=
  { act := "Countervailing Duties Act, 2015 (XIII of 2015)"
    citation := "Section 13(4)"
    pdfFile := countervailingPdf
    pdfPage := 18
    verbatim := "A provisional countervailing duty shall be imposed for a period not exceeding four months." }

def countervailingProvisionalCapMonths : Nat := 4

def countervailingDeMinimisText : StatutoryText :=
  { act := "Countervailing Duties Act, 2015 (XIII of 2015)"
    citation := "Section 15(3)"
    pdfFile := countervailingPdf
    pdfPage := 20
    verbatim := "The amount of countervailable subsidies shall be considered to be negligible if such amount is less than one per cent ad valorem, except that in the case of investigations concerning imports from developing countries the negligible subsidy threshold shall be two per cent ad valorem." }

def countervailingDeMinimis (developingCountry : Bool) (subsidy value : Nat) : Prop :=
  belowPercent subsidy value (if developingCountry then 2 else 1)

theorem countervailing_de_minimis_is_strict_at_both_cutoffs :
    countervailingDeMinimis false 99 10000 ∧
      ¬ countervailingDeMinimis false 1 100 ∧
      countervailingDeMinimis true 199 10000 ∧
      ¬ countervailingDeMinimis true 2 100 := by
  unfold countervailingDeMinimis belowPercent
  decide

def countervailingDevelopingNegligibleText : StatutoryText :=
  { act := "Countervailing Duties Act, 2015 (XIII of 2015)"
    citation := "Section 15(5)"
    pdfFile := countervailingPdf
    pdfPage := 20
    verbatim := "In the case of an investigation concerning imports from developing countries, the volume of subsidised imports shall be considered negligible if it represents less than four per cent of the total imports of a like product in Pakistan, unless imports from developing countries whose individual shares of total imports represent less than four per cent collectively account for more than nine per cent of the total imports of a like product in Pakistan." }

/-- Supply the volumes for the other developing countries. -/
def countervailingDevelopingNegligible (individual total : Nat) (otherCountryVolumes : List Nat) :
    Prop :=
  countryVolumeIsNegligible 4 9 individual total otherCountryVolumes

def countervailingOtherNegligibleText : StatutoryText :=
  { act := "Countervailing Duties Act, 2015 (XIII of 2015)"
    citation := "Section 15(6)"
    pdfFile := countervailingPdf
    pdfPage := 20
    verbatim := "In the case of an investigation concerning imports from countries other than developing countries, the volume of subsidised imports shall be considered negligible if it represents less than three per cent of the total imports of a like product in Pakistan, unless imports from such countries under investigation which individually account for less than three per cent of the total imports of a like product in Pakistan collectively account for more than seven per cent of imports of the like product in Pakistan." }

/-- Supply the volumes for other countries under investigation that are not
developing countries. -/
def countervailingOtherNegligible (individual total : Nat) (otherCountryVolumes : List Nat) :
    Prop :=
  countryVolumeIsNegligible 3 7 individual total otherCountryVolumes

theorem countervailing_developing_four_is_excluded_and_nine_is_included :
    countervailingDevelopingNegligible 3 100 [3, 3, 4] ∧
      ¬ countervailingDevelopingNegligible 3 100 [3, 3, 1] ∧
      ¬ countervailingDevelopingNegligible 4 100 [] := by
  unfold countervailingDevelopingNegligible countryVolumeIsNegligible belowPercent
  decide

theorem countervailing_other_uses_same_cutoffs_as_anti_dumping
    (individual total : Nat) (otherCountryVolumes : List Nat) :
    countervailingOtherNegligible individual total otherCountryVolumes ↔
      antiDumpingNormallyNegligible individual total otherCountryVolumes :=
  Iff.rfl

def countervailingDefinitiveSunsetYearsText : StatutoryText :=
  { act := "Countervailing Duties Act, 2015 (XIII of 2015)"
    citation := "Section 19(1)"
    pdfFile := countervailingPdf
    pdfPage := 22
    verbatim := "A definitive countervailing duty shall expire after five years from its imposition or five years from the date of the most recent review which has covered both subsidisation and injury, unless it is determined in a review that the expiry would be likely to lead to a continuation or recurrence of subsidisation and injury. Such an expiry review may be initiated, on an initiative of the Commission or, upon a request made by or on behalf of domestic producers, and the measure in question shall remain in force pending the outcome of such review." }

/-- Ordinary expiry from imposition or the most recent review covering both
subsidisation and injury. A measure remains in force pending an expiry review
and does not expire if the review makes the requisite likelihood finding. -/
def countervailingDefinitiveSunsetYears : Nat := 5

theorem trade_remedy_ordinary_definitive_sunsets_and_countervailing_provisional_cap :
    antiDumpingDefinitiveSunsetYears = 5 ∧ countervailingDefinitiveSunsetYears = 5 ∧
      countervailingProvisionalCapMonths = 4 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Federal Excise Act, 2005 -/

def exciseSurchargeAnnualRateBpsText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 8"
    pdfFile := excisePdf
    pdfPage := 18
    verbatim := "pay default surcharge at the rate of twelve percent per annum or KIBOR plus three percent per annum, whichever is higher, of the duty due, refund of duty or drawback." }

/-- Annual rate in basis points (one per cent is 100 bps). This is a rate, not
an assumed day-count denominator, compounding rule, or rounding convention. -/
def exciseSurchargeAnnualRateBps (kiborBps : Nat) : Nat :=
  max 1200 (kiborBps + 300)

def exciseKiborObservationText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 2(15a)"
    pdfFile := excisePdf
    pdfPage := 8
    verbatim := "“KIBOR” means Karachi Inter Bank Offered Rate prevalent on first day of each quarter of the financial year;" }

/-- The input is an annual rate lookup indexed by financial-quarter start.
Choose the applicable quarter before applying section 8. -/
def exciseKiborObservation (rateOnDay : Nat → Nat) (quarterStart : Nat) : Nat :=
  rateOnDay quarterStart

def exciseUnpaidDutyDefaultDayText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 8, Explanation (a)"
    pdfFile := excisePdf
    pdfPage := 18
    verbatim := "the period of default shall be reckoned from the date following the due date on which the duty was payable to the preceding day on which the duty is actually paid;" }

def exciseUnpaidDutyDefaultDay (due paid day : Nat) : Prop :=
  due < day ∧ day < paid

def exciseInadmissibleDefaultStartText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 8, Explanation (b)"
    pdfFile := excisePdf
    pdfPage := 18
    verbatim := "in case of inadmissible adjustment or refund of duty or drawback, the period of default shall be reckoned from the date of such adjustment or as the case may be, refund of duty or drawback is received." }

/-- For inadmissible adjustment, refund, or drawback the event day itself
starts the clock. This clause specifies no terminal date. -/
def exciseInadmissibleDefaultStart (adjustmentOrReceiptDay : Nat) : Nat :=
  adjustmentOrReceiptDay

theorem excise_surcharge_floor_and_kibor_premium (kiborBps : Nat) :
    1200 ≤ exciseSurchargeAnnualRateBps kiborBps ∧
      kiborBps + 300 ≤ exciseSurchargeAnnualRateBps kiborBps :=
  ⟨z_le_max_left _ _, z_le_max_right _ _⟩

theorem excise_default_excludes_due_and_payment_dates (due paid : Nat) :
    (¬ exciseUnpaidDutyDefaultDay due paid due) ∧
      ¬ exciseUnpaidDutyDefaultDay due paid paid :=
  ⟨fun h => Nat.lt_irrefl _ h.1, fun h => Nat.lt_irrefl _ h.2⟩

def exciseRecoveryNoticeLimitYearsText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 14(1)"
    pdfFile := excisePdf
    pdfPage := 21
    verbatim := "requiring him to show cause for payment of such duty provided that such notice shall be issued within five years from the relevant date." }

/-- The explanation in section 14 identifies the relevant date as the date
payment was due, or the date of the erroneous refund. -/
def exciseRecoveryNoticeLimitYears : Nat := 5

def exciseAdjudicationTimelyText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 14(2), provisos"
    pdfFile := excisePdf
    pdfPage := 22
    verbatim := "Provided that an order under this section shall be made within one hundred and twenty days of issuance of show cause notice or within such extended period as the Commissioner may, for reasons to be recorded in writing, fix, provided that such extended period shall in no case exceed sixty days: Provided further that any period during which the proceedings are adjourned on account of a stay order or Alternative Dispute Resolution proceedings or the time taken through adjournment by the petitioner not exceeding thirty days shall be excluded from the computation of the periods specified in the first proviso." }

def exciseAdjudicationTimely (daysAfterNoticeIssue extensionDays stayOrAdrDays petitionerDays :
    Nat) : Prop :=
  withinExtendedDays 120 60 daysAfterNoticeIssue extensionDays stayOrAdrDays petitionerDays

theorem excise_adjudication_180_day_cap_without_exclusions (elapsed extensionDays : Nat)
    (h : exciseAdjudicationTimely elapsed extensionDays 0 0) : elapsed ≤ 180 := by
  change extensionDays ≤ 60 ∧ elapsed ≤ 120 + extensionDays at h
  exact Nat.le_trans h.2 (Nat.add_le_add_left h.1 120)

theorem excise_adjudication_caps_petitioner_exclusion :
    exciseAdjudicationTimely 217 60 7 35 ∧ ¬ exciseAdjudicationTimely 218 60 7 35 := by
  unfold exciseAdjudicationTimely withinExtendedDays
  decide

def exciseCommissionerAppealTimelyText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 33(1)"
    pdfFile := excisePdf
    pdfPage := 46
    verbatim := "may within thirty days of receipt of such decision or order prefer appeal there from to the Commissioner (Appeals)." }

def exciseCommissionerAppealTimely (daysAfterReceipt : Nat) : Prop :=
  daysAfterReceipt ≤ 30

def exciseCommissionerAppealDecisionBaseDaysText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 33(2), first proviso"
    pdfFile := excisePdf
    pdfPage := 47
    verbatim := "Provided that such order shall be passed not later than one hundred and twenty days from the date of filing of appeal or within such" }

def exciseCommissionerAppealDecisionBaseDays : Nat := 120

def exciseCommissionerAppealDecisionTimelyText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 33(2), provisos (continued)"
    pdfFile := excisePdf
    pdfPage := 48
    verbatim := "extended period, not exceeding sixty days, as the Commissioner (Appeals) may, for reasons to be recorded in writing, extend. Provided further that any period during which the proceeding are adjourned on account of stay order or Alternative Dispute Resolution proceedings or the time taken through adjournment by the petitioner not exceeding thirty days shall be excluded for the computation of these period." }

def exciseCommissionerAppealDecisionTimely
    (daysAfterFiling extensionDays stayOrAdrDays petitionerDays : Nat) : Prop :=
  withinExtendedDays exciseCommissionerAppealDecisionBaseDays 60
    daysAfterFiling extensionDays stayOrAdrDays petitionerDays

def exciseTribunalAppealTimelyText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 34(1)"
    pdfFile := excisePdf
    pdfPage := 48
    verbatim := "thereunder may, within thirty days of the receipt of such order, prefer an appeal to the Appellate Tribunal:" }

def exciseTribunalAppealTimely (daysAfterReceipt : Nat) : Prop :=
  daysAfterReceipt ≤ 30

def exciseHighCourtReferenceTimelyText : StatutoryText :=
  { act := "Federal Excise Act, 2005"
    citation := "Section 34A(1)"
    pdfFile := excisePdf
    pdfPage := 49
    verbatim := "Within sixty days of | the order of the Appellate Tribunal, the aggrieved person or the Commissioner may make a reference in the prescribed form" }

def exciseHighCourtReferenceTimely (daysAfterTribunalOrder : Nat) : Prop :=
  daysAfterTribunalOrder ≤ 60

theorem excise_appeal_and_reference_boundaries :
    exciseCommissionerAppealTimely 30 ∧ ¬ exciseCommissionerAppealTimely 31 ∧
      exciseTribunalAppealTimely 30 ∧ ¬ exciseTribunalAppealTimely 31 ∧
      exciseHighCourtReferenceTimely 60 ∧ ¬ exciseHighCourtReferenceTimely 61 := by
  unfold exciseCommissionerAppealTimely exciseTribunalAppealTimely exciseHighCourtReferenceTimely
  decide

/-! ## Customs Act, 1969 -/

def customsFalseStatementOrCollusionNoticeYearsText : StatutoryText :=
  { act := "Customs Act, 1969"
    citation := "Section 32(2)"
    pdfFile := customsPdf
    pdfPage := 66
    verbatim := "that account shall be served with a notice within five years of the relevant date, requiring him to show cause why he should not pay the amount specified in the notice." }

/-- Cases arising from the statements or documents described in section
32(1), or from collusion. The relevant date is governed by section 32(5). -/
def customsFalseStatementOrCollusionNoticeYears : Nat := 5

def customsInadvertenceNoticeYearsText : StatutoryText :=
  { act := "Customs Act, 1969"
    citation := "Section 32(3)"
    pdfFile := customsPdf
    pdfPage := 66
    verbatim := "Where, by reason of any inadvertence, error or misconstruction | served with a notice within three years of the relevant date requiring him to show cause why he should not pay the amount specified in the notice" }

/-- Inadvertence, error or misconstruction, subject to section 32(3A) and
the provisos to section 32(3). -/
def customsInadvertenceNoticeYears : Nat := 3

def customsAuditDiscoveryNoticeYearsText : StatutoryText :=
  { act := "Customs Act, 1969"
    citation := "Section 32(3A)"
    pdfFile := customsPdf
    pdfPage := 66
    verbatim := "Notwithstanding anything contained in sub-section (3) | this is discovered as a result of an audit or examination of an importer’s | served with a notice within five years of the relevant date requiring him to show cause why he should not pay the amount specified in the notice" }

/-- The special clock covers discovery through an audit, examination of the
importer's or exporter's accounts, or other means besides examination of the
documents provided when the goods were imported or exported. -/
def customsAuditDiscoveryNoticeYears : Nat := 5

theorem federal_excise_and_customs_notice_year_limits :
    exciseRecoveryNoticeLimitYears = 5 ∧ customsFalseStatementOrCollusionNoticeYears = 5 ∧
      customsInadvertenceNoticeYears = 3 ∧ customsAuditDiscoveryNoticeYears = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

def customsOrdinaryAdjudicationTimelyText : StatutoryText :=
  { act := "Customs Act, 1969"
    citation := "Section 179(3), opening clause and adjournment proviso"
    pdfFile := customsPdf
    pdfPage := 216
    verbatim := "The cases shall be decided within | ninety days of the issuance of show cause | reasons shall be recorded in writing, but such extended period shall in no case exceed sixty days: | any period during which the proceedings are adjourned on account of a stay order or alternative dispute resolution proceedings or the time taken through adjournment by the petitioner not exceeding thirty days, shall be excluded for the computation of aforesaid periods:" }

/-- Ordinary section 179(3) clock with a Collector extension; section 179(4)
separately provides for Board extensions on written reasons. -/
def customsOrdinaryAdjudicationTimely
    (daysAfterNoticeIssue extensionDays stayOrAdrDays petitionerDays : Nat) : Prop :=
  withinExtendedDays 90 60 daysAfterNoticeIssue extensionDays stayOrAdrDays petitionerDays

def customsSection2sAdjudicationTimelyText : StatutoryText :=
  { act := "Customs Act, 1969"
    citation := "Section 179(3), first and second provisos"
    pdfFile := customsPdf
    pdfPage := 216
    verbatim := "Provided that in cases, wherein the provisions of clause (s) of section 2 have been invoked, such cases shall be decided within a period of forty-five days of the issuance of show cause notice extendable for fifteen days by the Collector Adjudication: | any period during which the proceedings are adjourned on account of a stay order or alternative dispute resolution proceedings or the time taken through adjournment by the petitioner not exceeding thirty days, shall be excluded for the computation of aforesaid periods:" }

def customsSection2sAdjudicationTimely
    (daysAfterNoticeIssue extensionDays stayOrAdrDays petitionerDays : Nat) : Prop :=
  withinExtendedDays 45 15 daysAfterNoticeIssue extensionDays stayOrAdrDays petitionerDays

def customsPortAdjudicationTimelyText : StatutoryText :=
  { act := "Customs Act, 1969"
    citation := "Section 179(3), further proviso on goods at port"
    pdfFile := customsPdf
    pdfPage := 216
    verbatim := "Provided further that in cases where in goods are lying at sea-port, airport or dryport, these shall be decided within forty-five days of the issuance of show cause notice which can be extended by another fifteen days by Collector of Customs, if required so." }

/-- The exclusion proviso precedes this port proviso and speaks of "aforesaid periods",
so the port clock models the unexcluded statutory window. -/
def customsPortAdjudicationTimely (daysAfterNoticeIssue extensionDays : Nat) : Prop :=
  extensionDays ≤ 15 ∧ daysAfterNoticeIssue ≤ 45 + extensionDays

theorem customs_collector_adjudication_150_day_cap_without_exclusions
    (elapsed extensionDays : Nat)
    (h : customsOrdinaryAdjudicationTimely elapsed extensionDays 0 0) : elapsed ≤ 150 := by
  change extensionDays ≤ 60 ∧ elapsed ≤ 90 + extensionDays at h
  exact Nat.le_trans h.2 (Nat.add_le_add_left h.1 90)

theorem customs_special_clocks_include_60_with_maximum_extension :
    customsSection2sAdjudicationTimely 60 15 0 0 ∧
      ¬ customsSection2sAdjudicationTimely 61 15 0 0 ∧
      customsPortAdjudicationTimely 60 15 ∧ ¬ customsPortAdjudicationTimely 61 15 := by
  unfold customsSection2sAdjudicationTimely withinExtendedDays customsPortAdjudicationTimely
  decide

def customsCollectorAppealTimelyText : StatutoryText :=
  { act := "Customs Act, 1969"
    citation := "Section 193(1) and proviso"
    pdfFile := customsPdf
    pdfPage := 231
    verbatim := "Any person including an officer of Customs aggrieved by any decision or order passed under sections 33, 79, 80 | 131 | 179 and 195 by an officer of Customs below the rank of Additional Collector may prefer appeal to the Collector (Appeals) within thirty days of the date of communication to him of such decision or order: Provided that an appeal preferred after the expiry of thirty days may be admitted by the Collector (Appeals) if he is satisfied that the appellant has sufficient cause for not preferring the appeal within that period." }

/-- The ordinary filing clock, without discretionary late admission. -/
def customsCollectorAppealTimely (daysAfterCommunication : Nat) : Prop :=
  daysAfterCommunication ≤ 30

def customsTribunalAppealTimelyText : StatutoryText :=
  { act := "Customs Act, 1969"
    citation := "Section 194A(2), (4)"
    pdfFile := customsPdf
    pdfPage := 234
    verbatim := "forty-five days from the date on which the decision or order sought to be appealed against is communicated to the Board or the Collector of Customs, or as the case may be, the other party preferring the appeal. | The Appellate Tribunal may, upon application in writing, admit an appeal after the expiration of the period specified in sub-section (2) if it is satisfied that there was sufficient cause for not presenting it within that period." }

/-- The ordinary filing clock, without discretionary late admission. -/
def customsTribunalAppealTimely (daysAfterCommunication : Nat) : Prop :=
  daysAfterCommunication ≤ 45

def customsHighCourtReferenceTimelyText : StatutoryText :=
  { act := "Customs Act, 1969"
    citation := "Section 196(1)"
    pdfFile := customsPdf
    pdfPage := 241
    verbatim := "Within thirty days of the date of receipt of the order of the Appellate Tribunal" }

def customsHighCourtReferenceTimely (daysAfterReceiptOfTribunalOrder : Nat) : Prop :=
  daysAfterReceiptOfTribunalOrder ≤ 30

def customsHighCourtReferenceRecordTimelyText : StatutoryText :=
  { act := "Customs Act, 1969"
    citation := "Section 196(1), proviso"
    pdfFile := customsPdf
    pdfPage := 241
    verbatim := "Provided that the applicant shall also file complete record of the Appellate tribunal within fifteen days of preferring an application under this section." }

def customsHighCourtReferenceRecordTimely (daysAfterReferenceFiled : Nat) : Prop :=
  daysAfterReferenceFiled ≤ 15

theorem customs_appeal_and_reference_boundaries :
    customsCollectorAppealTimely 30 ∧ ¬ customsCollectorAppealTimely 31 ∧
      customsTribunalAppealTimely 45 ∧ ¬ customsTribunalAppealTimely 46 ∧
      customsHighCourtReferenceTimely 30 ∧ ¬ customsHighCourtReferenceTimely 31 ∧
      customsHighCourtReferenceRecordTimely 15 ∧ ¬ customsHighCourtReferenceRecordTimely 16 := by
  unfold customsCollectorAppealTimely customsTribunalAppealTimely customsHighCourtReferenceTimely
    customsHighCourtReferenceRecordTimely
  decide

end Statutes.IndirectTaxAndTrade
