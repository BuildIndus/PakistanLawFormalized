import Statutes.Source

/-!
# Fiscal, banking, securities, and aviation limits

This module models the numerical rules in the cited PDF editions, not a complete
compliance determination. GDP and shareholding ratios are compared without rounding.
Day counts use the named statutory trigger; for months and years, the caller supplies
calendar anniversary arithmetic, not a conversion to a fixed number of days.
-/

namespace Statutes.FiscalAndBanking

private def fiscalPdf : String :=
  "pdfs/administratorc730e5d2d9b3d51426e3b491e4b9db37-ae70a7f684b6.pdf"

private def bankingPdf : String :=
  "pdfs/administratorcf20efcd7f792c08850503359c31ce76-b7ac5b61852b.pdf"

private def securitiesPdf : String :=
  "pdfs/administratorbefe371f44334c699795e0346e82aa98-3556642f271f.pdf"

private def airPdf : String :=
  "pdfs/administratorf07a3276c12f92588fcbdf9ef7810857-11c214e4721c.pdf"

/-! ## Fiscal Responsibility and Debt Limitation Act, 2005

Years identify the start of the financial year: `2017` means FY 2017–18.
One percent is 100 basis points. These are the ordinary s. 3(3) rules;
s. 3(4) permits temporary departures on unforeseen demands as determined
by the National Assembly, subject to the Minister's reporting requirements.
-/

def fiscalDeficitCeilingText : StatutoryText :=
  { act := "Fiscal Responsibility and Debt Limitation Act, 2005 (VI of 2005)"
    citation := "Section 3(3)(a)"
    pdfFile := fiscalPdf
    pdfPage := 5
    verbatim := "limiting the Federal fiscal deficit excluding foreign grants to four percent of gross domestic product during the three years, beginning from the financial year 2017-18 and maintaining it at a maximum of three and a half percent of the gross domestic product thereafter;" }

def fiscalDeficitCeilingBps (fyStart : Nat) : Option Nat :=
  if fyStart < 2017 then none else if fyStart < 2020 then some 400 else some 350

def initialDebtTargetText : StatutoryText :=
  { act := "Fiscal Responsibility and Debt Limitation Act, 2005 (VI of 2005)"
    citation := "Section 3(3)(b)"
    pdfFile := fiscalPdf
    pdfPage := 5
    verbatim := "ensuring that within a period of two financial years, beginning from the financial year 2016-17, the total public debt shall be reduced to sixty percent of the estimated gross domestic product;" }

/-- The starting financial year of the two-year window, its final financial year,
and the debt-to-estimated-GDP target in basis points. This is not a permanent 60% cap. -/
def initialDebtTarget : Nat × Nat × Nat := (2016, 2017, 6000)

def annualDebtReductionText : StatutoryText :=
  { act := "Fiscal Responsibility and Debt Limitation Act, 2005 (VI of 2005)"
    citation := "Section 3(3)(c)"
    pdfFile := fiscalPdf
    pdfPage := 5
    verbatim := "ensuring that within a period of five financial years, beginning from the financial year 2018-19 total public debt shall be reduced by 0.5 percent every year and from 2023-24 and going up to financial year 2032-33 a reduction of 0.75 percent every year to reduce the total public debt to fifty percent of the estimated gross domestic product and thereafter maintaining it to fifty percent or less of the estimated gross domestic product;" }

/-- Annual decrement in the debt-to-estimated-GDP ratio, measured in basis points.
The second component records the 50% endpoint and the ceiling thereafter. -/
def annualDebtReduction (fyStart : Nat) : Option Nat × Option Nat :=
  (if fyStart < 2018 then none
   else if fyStart < 2023 then some 50
   else if fyStart ≤ 2032 then some 75
   else none,
   if 2032 ≤ fyStart then some 5000 else none)

def guaranteeCeilingsText : StatutoryText :=
  { act := "Fiscal Responsibility and Debt Limitation Act, 2005 (VI of 2005)"
    citation := "Section 3(3)(d) and provisos and explanation"
    pdfFile := fiscalPdf
    pdfPage := 5
    verbatim := "not issuing new guarantees, including those for rupee lending, bonds, rates of return, output purchase agreements and all other claims and commitments that may be prescribed, from time to time, for any amount exceeding two per cent of the estimated gross domestic product in any financial year: Provided that the renewal of existing guarantees shall be considered as issuing a new guarantee : Provided further that the total stock of outstanding guarantees shall not exceed ten percent of estimated GDP. Explanation.— For the purpose of this clause, each guarantee shall be valued at its risk-weighted value in accordance with a valuation methodology to be prescribed." }

/-- Inputs are annual issuance including renewals, the stock outstanding, and GDP, all in
the same units. The guarantee amounts are already valued using the prescribed risk weights. -/
def withinGuaranteeCeilings (annualIssued outstanding estimatedGDP : Nat) : Bool :=
  decide (0 < estimatedGDP ∧
    10_000 * annualIssued ≤ 200 * estimatedGDP ∧
    10_000 * outstanding ≤ 1000 * estimatedGDP)

/-- Test a nonnegative fiscal amount against a basis-point ceiling, without rounding. -/
def withinGdpCeiling (amount gdp ceilingBps : Nat) : Bool :=
  decide (0 < gdp ∧ 10_000 * amount ≤ ceilingBps * gdp)

/-- Compare year-end debt ratios using each year's own GDP. Both denominators must
be positive. The inequality expresses a fall of at least `reductionBps` basis points. -/
def debtRatioFallsBy
    (previousDebt previousGDP currentDebt currentGDP reductionBps : Nat) : Bool :=
  decide (0 < previousGDP ∧ 0 < currentGDP ∧
    10_000 * currentDebt * previousGDP + reductionBps * currentGDP * previousGDP ≤
      10_000 * previousDebt * currentGDP)

theorem fiscalDeficit_phase_boundaries :
    fiscalDeficitCeilingBps 2016 = none ∧
    fiscalDeficitCeilingBps 2017 = some 400 ∧
    fiscalDeficitCeilingBps 2019 = some 400 ∧
    fiscalDeficitCeilingBps 2020 = some 350 ∧
    withinGdpCeiling 350 10_000 350 = true ∧
    withinGdpCeiling 351 10_000 350 = false := by
  decide +kernel

theorem debtSchedule_phase_boundaries :
    initialDebtTarget = (2016, 2017, 6000) ∧
    annualDebtReduction 2017 = (none, none) ∧
    annualDebtReduction 2018 = (some 50, none) ∧
    annualDebtReduction 2022 = (some 50, none) ∧
    annualDebtReduction 2023 = (some 75, none) ∧
    annualDebtReduction 2031 = (some 75, none) ∧
    annualDebtReduction 2032 = (some 75, some 5000) ∧
    annualDebtReduction 2033 = (none, some 5000) := by
  decide +kernel

theorem debtReduction_uses_both_years_gdp :
    debtRatioFallsBy 6000 10_000 11_900 20_000 50 = true ∧
    debtRatioFallsBy 6000 10_000 11_901 20_000 50 = false := by
  decide +kernel

theorem guaranteeCeilings_are_independent :
    withinGuaranteeCeilings 200 1000 10_000 = true ∧
    withinGuaranteeCeilings 201 1000 10_000 = false ∧
    withinGuaranteeCeilings 200 1001 10_000 = false := by
  decide +kernel

/-! ## Financial Institutions (Recovery of Finances) Ordinance, 2001 -/

inductive BankingForum where
  | section5Court
  | highCourt
  deriving DecidableEq, Repr

def bankingForumText : StatutoryText :=
  { act := "Financial Institutions (Recovery of Finances) Ordinance, 2001 (XLVI of 2001)"
    citation := "Section 2(b)(i)–(ii)"
    pdfFile := bankingPdf
    pdfPage := 4
    verbatim := "in respect of a case in which the claim does not exceed hundred million rupees or for the trial of offences under this Ordinance, the Court established under section 5; and (ii) in respect of any other case, the High Court." }

/-- The section 5 court also hears trials of offences under this Ordinance. -/
def bankingForum (claimRupees : Nat) (trialOfOffenceUnderOrdinance : Bool) : BankingForum :=
  if trialOfOffenceUnderOrdinance || decide (claimRupees ≤ 100_000_000) then
    .section5Court
  else
    .highCourt

def leaveToDefendText : StatutoryText :=
  { act := "Financial Institutions (Recovery of Finances) Ordinance, 2001 (XLVI of 2001)"
    citation := "Section 10(2)"
    pdfFile := bankingPdf
    pdfPage := 9
    verbatim := "The defendant shall file the application for leave to defend within thirty days of the date of first service by any one of the modes laid down in sub-section (5) of section 9: Provided that where service has been validly effected only through publication in the newspapers, the Banking Court may extend the time for filing an application for leave to defend if satisfied that the defendant did not have knowledge thereof." }

/-- Nominal 30-day statutory window; a publication-only extension granted by the court is not
modeled, and FIRO s. 24 read with Limitation Act, 1908 ss. 4, 12, and 29 may affect final dates. -/
def leaveToDefendTimely (daysSinceFirstService : Nat) : Bool :=
  decide (daysSinceFirstService ≤ 30)

def replicationPeriodText : StatutoryText :=
  { act := "Financial Institutions (Recovery of Finances) Ordinance, 2001 (XLVI of 2001)"
    citation := "Section 10(8), renumbered from section 10(6)"
    pdfFile := bankingPdf
    pdfPage := 10
    verbatim := "The plaintiff shall be given an opportunity of filing a reply to the application for leave to defend, in the form of a replication." }

/-- This subsection gives an opportunity to reply but does not prescribe a fixed number
of days. This does not prevent a court or other law from setting a deadline. -/
def replicationDaysInSection10 : Option Nat := none

def transitionalAmendedLeaveText : StatutoryText :=
  { act := "Financial Institutions (Recovery of Finances) Ordinance, 2001 (XLVI of 2001)"
    citation := "Section 10(13)"
    pdfFile := bankingPdf
    pdfPage := 10
    verbatim := "Where an application for leave to defend has been filed before the coming into force of this Ordinance, the defendant shall be allowed a period of twenty-one days from the date of coming into force of this Ordinance, or from the date of first hearing thereafter, whichever is later, for filing an amended application for leave to defend in accordance with the provisions of this Ordinance." }

/-- Only for leave applications filed before the Ordinance came into force. -/
def transitionalAmendedLeaveDeadline (commencementDay firstHearingDay : Nat) : Nat :=
  max commencementDay firstHearingDay + 21

def setAsideDefaultDecreeText : StatutoryText :=
  { act := "Financial Institutions (Recovery of Finances) Ordinance, 2001 (XLVI of 2001)"
    citation := "Section 12 (application to set aside a section 10(1) decree)"
    pdfFile := bankingPdf
    pdfPage := 11
    verbatim := "In any case in which a decree is passed against a defendant under sub-section (1) of section 10 he may, within twenty-one days of the date of the decree, or where the summons was not duly served when he has knowledge of the decree, apply to the Banking Court for an order to set it aside;" }

/-- Nominal 21-day statutory window (if summons was not duly served, use the date the defendant
learned of the decree); FIRO s. 24 read with Limitation Act, 1908 ss. 4, 12, and 29 may affect
final dates. -/
def setAsideDefaultDecreeTimely (daysSinceDecreeOrKnowledge : Nat) : Bool :=
  decide (daysSinceDecreeOrKnowledge ≤ 21)

def suitDisposalText : StatutoryText :=
  { act := "Financial Institutions (Recovery of Finances) Ordinance, 2001 (XLVI of 2001)"
    citation := "Section 13(1)–(2)"
    pdfFile := bankingPdf
    pdfPage := 11
    verbatim := "A suit in which leave to defend has been granted to the defendant shall be disposed of within ninety days from the day on which leave was granted, and in case proceedings continue beyond the said period the defendant may be required to furnish security in such amount as the Banking Court deems fit, and on the failure of the defendant to furnish such security, the Banking Court shall pass an interim or final decree in such amount as it may deem appropriate. | The requirement of furnishing security under sub-section (1) shall be dispensed with if, in the opinion of the Banking Court, the delay is not attributable to the conduct of the defendant." }

/-- The 90-day direction is not a bar to continued proceedings. -/
def suitDisposalWithinPeriod (daysSinceLeaveGranted : Nat) : Bool :=
  decide (daysSinceLeaveGranted ≤ 90)

def bankingAppealText : StatutoryText :=
  { act := "Financial Institutions (Recovery of Finances) Ordinance, 2001 (XLVI of 2001)"
    citation := "Section 22(1)"
    pdfFile := bankingPdf
    pdfPage := 23
    verbatim := "Subject to sub-section (2), any person aggrieved by any judgment, decree, sentence, or final order passed by a Banking Court may, within thirty days of such judgment, decree, sentence or final order prefer an appeal to the High Court." }

/-- Nominal 30-day statutory window; FIRO s. 24 read with Limitation Act, 1908 ss. 4, 12, and 29
(e.g., court closure or time requisite for certified copies) may affect final dates. -/
def bankingAppealTimely (daysSinceJudgmentDecreeSentenceOrFinalOrder : Nat) : Bool :=
  decide (daysSinceJudgmentDecreeSentenceOrFinalOrder ≤ 30)

def bankingAppealDisposalText : StatutoryText :=
  { act := "Financial Institutions (Recovery of Finances) Ordinance, 2001 (XLVI of 2001)"
    citation := "Section 22(4)"
    pdfFile := bankingPdf
    pdfPage := 23
    verbatim := "in case the appeal is admitted, it shall be decided within 90 days from the date of admission." }

def bankingAppealDisposalWithinPeriod (daysSinceAppealAdmission : Nat) : Bool :=
  decide (daysSinceAppealAdmission ≤ 90)

theorem bankingForum_pecuniary_boundary :
    bankingForum 100_000_000 false = .section5Court ∧
    bankingForum 100_000_001 false = .highCourt ∧
    bankingForum 100_000_001 true = .section5Court := by
  decide +kernel

theorem bankingClocks_last_days :
    leaveToDefendTimely 30 = true ∧ leaveToDefendTimely 31 = false ∧
    replicationDaysInSection10 = none ∧
    transitionalAmendedLeaveDeadline 100 107 = 128 ∧
    setAsideDefaultDecreeTimely 21 = true ∧ setAsideDefaultDecreeTimely 22 = false ∧
    suitDisposalWithinPeriod 90 = true ∧ suitDisposalWithinPeriod 91 = false ∧
    bankingAppealTimely 30 = true ∧ bankingAppealTimely 31 = false ∧
    bankingAppealDisposalWithinPeriod 90 = true ∧
    bankingAppealDisposalWithinPeriod 91 = false := by
  decide +kernel

/-! ## Securities Act, 2015 -/

def substantialShareholderText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 2(lxii)"
    pdfFile := securitiesPdf
    pdfPage := 15
    verbatim := "“substantial shareholder”, in relation to a company, means a person who has an interest in shares of a company — (a) the nominal value of which is equal to or more than ten per cent of the issued share capital of the company; or (b) which enables the person to exercise or control the exercise of ten per cent or more of the voting power at a general meeting of the company;" }

def isSubstantialShareholder (nominalValue issuedCapital votesControlled totalVotes : Nat) : Bool :=
  decide ((0 < issuedCapital ∧ 10 * issuedCapital ≤ 100 * nominalValue) ∨
    (0 < totalVotes ∧ 10 * totalVotes ≤ 100 * votesControlled))

def companyShareholdingDisclosureText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 101(1)–(3)"
    pdfFile := securitiesPdf
    pdfPage := 69
    verbatim := "Every person who becomes a director, executive officer, or substantial shareholder of a listed company shall give notice in writing to the company | The reporting requirement imposed by sub-sections (1) and (2) shall be fulfilled before the expiration of a period of seven days beginning with the day on which the requirement first arises." }

/-- In the seven-day period beginning with the trigger day, that day has index zero. -/
def companyShareholdingDisclosureTimely (daysSinceRequirementArose : Nat) : Bool :=
  decide (daysSinceRequirementArose < 7)

def shortSwingTradeText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 104 (trade interval and report to the Commission)"
    pdfFile := securitiesPdf
    pdfPage := 70
    verbatim := "Where any director, executive officer or substantial shareholder of a listed company irrespective of any intention makes any gain computed in the prescribed manner, by the purchase and sale, or the sale and purchase, of any beneficially owned listed equity securities of same class, or any other nature of securities as may be prescribed by the Commission, within period of less than six months, such director, executive officer or substantial shareholder shall make a report to the Commission in the prescribed form before the expiration of a period of seven days beginning with the day on which the gain accrues:" }

/-- Timing only: whether the two trades are less than six calendar months apart,
and whether reporting to the Commission occurs in the seven days beginning with accrual.
The caller establishes the covered parties, securities, and non-exempt gain. -/
def shortSwingTradeAndReport
    (firstTradeDay secondTradeDay daysSinceGainAccrual : Nat)
    (addCalendarMonths : Nat → Nat → Nat) : Bool × Bool :=
  (decide (firstTradeDay ≤ secondTradeDay ∧ secondTradeDay < addCalendarMonths firstTradeDay 6),
   decide (daysSinceGainAccrual < 7))

def shortSwingTenderText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 105 (tender of section 104 gain)"
    pdfFile := securitiesPdf
    pdfPage := 70
    verbatim := "Where director, executive officer or substantial shareholder makes any gain mentioned in section 104, such director, executive officer or substantial shareholder shall tender the amount of such gain to the Commission within the period of six months of the accrual of gain and the Commission shall credit the amount of such gain to the Federal Consolidated Fund." }

/-- Tender is to the Commission for credit to the Federal Consolidated Fund, not the company. -/
def shortSwingTenderDeadline (gainAccrualDay : Nat) (addCalendarMonths : Nat → Nat → Nat) :
    Nat :=
  addCalendarMonths gainAccrualDay 6

def takeoverDisclosureText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 110(1)–(2)"
    pdfFile := securitiesPdf
    pdfPage := 74
    verbatim := "Any acquirer who acquires voting shares, which, taken together with voting shares, if any, held by the acquirer, would entitle the acquirer to more than ten per cent voting shares in a listed company, shall disclose the aggregate of his shareholding in that company to the said company, the securities exchange on which the voting shares of the said company are listed and the Commission as provided in sub-section (2). | The disclosure mentioned in sub-section (1) shall be made within two working days of — (a) the receipt of intimation of allotment of voting shares; or (b) the acquisition of voting shares, as the case may be." }

/-- The threshold is strict, unlike substantial shareholder status. The second component
checks the deadline in working days since allotment intimation or acquisition, as applicable.
Part IX exemptions under section 109 are not modeled and must be ruled out separately. -/
def takeoverDisclosure
    (held acquired totalVotes workingDaysSinceTrigger : Nat) : Bool × Bool :=
  (decide (0 < acquired ∧ 0 < totalVotes ∧ 10 * totalVotes < 100 * (held + acquired)),
   decide (workingDaysSinceTrigger ≤ 2))

def repeatDisclosureExceptionText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 110(3)"
    pdfFile := securitiesPdf
    pdfPage := 74
    verbatim := "An acquirer may acquire additional voting shares within a period of twelve months after acquisition of voting shares pursuant to sub-section (1) without making disclosure as required by sub-section (1) in case the total acquisition does not exceed an aggregate of thirty per cent." }

/-- The earlier acquisition must be one under section 110(1); Part IX exemptions under
section 109 are not modeled and apply independently. -/
def repeatDisclosureException
    (priorAcquisitionDay additionalAcquisitionDay held acquired totalVotes : Nat)
    (addCalendarMonths : Nat → Nat → Nat) : Bool :=
  decide (priorAcquisitionDay ≤ additionalAcquisitionDay ∧
    additionalAcquisitionDay ≤ addCalendarMonths priorAcquisitionDay 12 ∧
    0 < acquired ∧ 0 < totalVotes ∧ 100 * (held + acquired) ≤ 30 * totalVotes)

def takeoverOfferShareThresholdText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 111(a), read with the concluding public-offer requirement"
    pdfFile := securitiesPdf
    pdfPage := 74
    verbatim := "acquire voting shares, which (taken together with voting shares, if any, held by such person) would entitle such person to more than thirty per cent voting shares in a listed company;" }

def takeoverOfferShareThresholdMet (held acquired totalVotes : Nat) : Bool :=
  decide (0 < acquired ∧ 0 < totalVotes ∧ 30 * totalVotes < 100 * (held + acquired))

def creepingAcquisitionText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 111(b) and proviso"
    pdfFile := securitiesPdf
    pdfPage := 74
    verbatim := "acquire additional voting shares in case the acquirer already holds more than thirty per cent but less than fifty-one per cent of the voting shares of a listed company: Provided that such acquirer shall not be required to make a fresh public offer within a period of twelve months from the date of the previous public offer;" }

/-- The pre-acquisition holding must be strictly between 30% and 51%. The proviso
concerns a fresh public offer; it is not a percentage cap on the additional purchase.
This models clause (b), not the interaction of clauses (a) and (b) or Part IX exemptions. -/
def creepingAcquisitionFreshOfferRequired
    (held acquired totalVotes acquisitionDay : Nat) (previousPublicOfferDay : Option Nat)
    (addCalendarMonths : Nat → Nat → Nat) : Bool :=
  let freshOfferWindow := match previousPublicOfferDay with
    | none => false
    | some previous =>
      decide (previous ≤ acquisitionDay ∧ acquisitionDay ≤ addCalendarMonths previous 12)
  decide (0 < acquired ∧ 0 < totalVotes ∧
    30 * totalVotes < 100 * held ∧ 100 * held < 51 * totalVotes) && !freshOfferWindow

def takeoverControlThresholdText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 111(c) and concluding public-offer requirement"
    pdfFile := securitiesPdf
    pdfPage := 74
    verbatim := "acquire control of a listed company," }

def takeoverPublicOfferText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 111 (concluding text)"
    pdfFile := securitiesPdf
    pdfPage := 75
    verbatim := "unless such person makes a public offer to acquire voting shares of the listed company in accordance with this Part." }

/-- Control independently triggers clause (c), without a fixed share percentage.
The caller establishes statutory control, applicability of Part IX, and whether the
offer was made in accordance with that Part. -/
def controlAcquisitionSatisfiesPublicOfferRule (acquiredControl qualifyingOfferMade : Bool) :
    Bool :=
  !acquiredControl || qualifyingOfferMade

theorem securitiesDisclosure_inclusive_status_strict_acquisition :
    isSubstantialShareholder 10 100 0 100 = true ∧
    isSubstantialShareholder 0 100 10 100 = true ∧
    isSubstantialShareholder 9 100 9 100 = false ∧
    companyShareholdingDisclosureTimely 6 = true ∧
    companyShareholdingDisclosureTimely 7 = false ∧
    takeoverDisclosure 9 1 100 2 = (false, true) ∧
    takeoverDisclosure 9 2 100 2 = (true, true) ∧
    takeoverDisclosure 9 2 100 3 = (true, false) := by
  decide +kernel

theorem shortSwingTrade_and_tender_boundaries
    (addCalendarMonths : Nat → Nat → Nat) (tradeDay accrualDay : Nat)
    (beforeAnniversary : tradeDay ≤ addCalendarMonths tradeDay 6 - 1)
    (positiveAnniversary : 0 < addCalendarMonths tradeDay 6) :
    shortSwingTradeAndReport tradeDay (addCalendarMonths tradeDay 6) 7 addCalendarMonths =
      (false, false) ∧
    shortSwingTradeAndReport tradeDay (addCalendarMonths tradeDay 6 - 1) 6 addCalendarMonths =
      (true, true) ∧
    shortSwingTenderDeadline accrualDay addCalendarMonths = addCalendarMonths accrualDay 6 := by
  have h : addCalendarMonths tradeDay 6 - 1 < addCalendarMonths tradeDay 6 :=
    Nat.sub_lt positiveAnniversary (by decide)
  change (decide (_ ∧ _), decide (7 < 7)) = _ ∧
    (decide (_ ∧ _), decide (6 < 7)) = _ ∧ _
  rw [decide_eq_false (fun h' => Nat.lt_irrefl _ h'.2),
    decide_eq_true (And.intro beforeAnniversary h)]
  exact ⟨rfl, rfl, rfl⟩

theorem takeoverOffer_exact_share_boundaries (calendar : Nat → Nat → Nat) :
    takeoverOfferShareThresholdMet 29 1 100 = false ∧
    takeoverOfferShareThresholdMet 30 1 100 = true ∧
    creepingAcquisitionFreshOfferRequired 30 1 100 0 none calendar = false ∧
    creepingAcquisitionFreshOfferRequired 31 1 100 0 none calendar = true ∧
    creepingAcquisitionFreshOfferRequired 50 1 100 0 none calendar = true ∧
    creepingAcquisitionFreshOfferRequired 51 1 100 0 none calendar = false ∧
    controlAcquisitionSatisfiesPublicOfferRule true false = false ∧
    controlAcquisitionSatisfiesPublicOfferRule true true = true := by
  dsimp only [creepingAcquisitionFreshOfferRequired]
  decide +kernel

theorem takeoverOffer_recent_offer_and_repeat_disclosure :
    let calendar := fun (day months : Nat) => if day = 10 ∧ months = 12 then 375 else 0
    repeatDisclosureException 10 375 29 1 100 calendar = true ∧
    repeatDisclosureException 10 376 29 1 100 calendar = false ∧
    repeatDisclosureException 10 375 30 1 100 calendar = false ∧
    creepingAcquisitionFreshOfferRequired 31 1 100 375 (some 10) calendar = false ∧
    creepingAcquisitionFreshOfferRequired 31 1 100 376 (some 10) calendar = true := by
  decide +kernel

/-! ## Carriage by Air Act, 2012

Section 3(4) gives force of law to the Montreal Convention in the Fourth Schedule.
Section 5 governs non-international carriage under the Fifth Schedule. The schedules'
different monetary units and different complaint clocks must not be interchanged.
Under Fourth Schedule (Montreal) rule 25 and Fifth Schedule (domestic) rule 24, a carrier
may contractually stipulate higher limits of liability than those printed below or no
limits of liability whatsoever.
-/

inductive AirComplaintKind where
  | checkedBaggageDamage
  | cargoDamage
  | baggageOrCargoDelay
  deriving DecidableEq, Repr

def montrealPassengerInjuryTierText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fourth Schedule, rule 21(1)–(2)"
    pdfFile := airPdf
    pdfPage := 31
    verbatim := "For damages arising under paragraph 1 of rule 17 not exceeding 151,880 Special Drawing Rights for each passenger, the carrier shall not be able to exclude or limit its liability. | The carrier shall not be liable for damages arising under paragraph 1 of rule 17 to the extend that they exceed for each passenger 151,880 Special Drawing Rights if the carrier proves that:" }

/-- Per passenger; an initial tier, not an overall cap. Rule 20 on claimant fault still applies. -/
def montrealPassengerInjuryTierSdr : Nat := 151_880

def montrealPassengerDelayText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fourth Schedule, rule 22(1)"
    pdfFile := airPdf
    pdfPage := 32
    verbatim := "In the case of damage caused by delay as specified in rule 19 in the carriage of persons, the liability of the carrier for each passenger is limited to 6303 Special Drawing Rights." }

/-- Ordinary per-passenger cap, subject in particular to the rule 22(5) exception and to
higher or uncapped contractual limits stipulated under Fourth Schedule rule 25. -/
def montrealPassengerDelayCapSdr : Nat := 6303

def montrealBaggageText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fourth Schedule, rule 22(2)"
    pdfFile := airPdf
    pdfPage := 32
    verbatim := "In the carriage of baggage, the liability of the carrier in the case of destruction, loss, damage or delay is limited to 1519 Special Drawing Rights for each passenger unless the passenger has made, at the time when the checked baggage was handed over to the carrier, a special declaration of interest in delivery at destination and has paid a supplementary sum if the case so requires." }

/-- Ordinary per-passenger cap, without a special declaration, a rule 22(5) exception, or
higher/uncapped contractual limits stipulated under Fourth Schedule rule 25. -/
def montrealBaggageCapSdr : Nat := 1519

def montrealCargoText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fourth Schedule, rule 22(3)"
    pdfFile := airPdf
    pdfPage := 32
    verbatim := "In the carriage of cargo, the liability of the carrier in the case of destruction, loss, damage or delay is limited to a sum of 26 Special Drawing Rights per kilogramme, unless the consignor has made, at the time when the package was handed over to the carrier, a special declaration of interest in delivery at destination and has paid a supplementary sum if the case so requires." }

/-- Ordinary rate applied to weight determined by rule 22(4), without a special declaration
or higher/uncapped contractual limits stipulated under Fourth Schedule rule 25. -/
def montrealCargoCapSdrPerKg : Nat := 26

def montrealComplaintText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fourth Schedule, rule 31(2)–(4)"
    pdfFile := airPdf
    pdfPage := 35
    verbatim := "In the case of damage, the person entitled to delivery must complain to the carrier forthwith after the discovery of the damage, and, at the latest, within seven days from the date of receipt in the case of checked baggage and fourteen days from the date of receipt in the case of cargo. In the case of delay, the complaint must be made at the latest within twenty-one days from the date on which the baggage or cargo have been placed at his or her disposal. | Every complaint must be made in writing and given or dispatched within the times aforesaid. | If no complaint is made within the times aforesaid, no action shall lie against the carrier, save in the case of fraud on its part." }

/-- Outer limit for giving or dispatching the written complaint: from receipt for damage
and from placement at the complainant's disposal for delay. Damage also requires a complaint
forthwith on discovery. Fraud is an exception to the bar on action, not to this day count. -/
def montrealWrittenComplaintDayLimit : AirComplaintKind → Nat
  | .checkedBaggageDamage => 7
  | .cargoDamage => 14
  | .baggageOrCargoDelay => 21

private def notBroughtWithin (lastDay asOfDay : Nat) (filingDay : Option Nat) : Bool :=
  decide (lastDay < asOfDay) &&
    match filingDay with
    | none => true
    | some filed => decide (lastDay < filed)

def montrealExtinguishmentText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fourth Schedule, rule 35"
    pdfFile := airPdf
    pdfPage := 36
    verbatim := "The right to damages shall be extinguished if an action is not brought within a period of two years, reckoned from the date of arrival at the destination, or from the date on which the aircraft ought to have arrived, or from the date on which the carriage stopped." }

/-- `anchorDay` is arrival, scheduled arrival, or stoppage of carriage, as applicable.
`filingDay` is absent if no action had been brought by `asOfDay`. -/
def montrealDamagesRightExtinguished
    (anchorDay asOfDay : Nat) (filingDay : Option Nat)
    (addCalendarYears : Nat → Nat → Nat) : Bool :=
  notBroughtWithin (addCalendarYears anchorDay 2) asOfDay filingDay

def domesticPassengerInjuryTierText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fifth Schedule, rule 21(1) as substituted by Act XL of 2026"
    pdfFile := airPdf
    pdfPage := 46
    verbatim := "For damages arising under paragraph (l) of rule 17 not exceeding Rs. 20,000,000/- for each passenger, the carrier shall not be able to exclude or limit its liability." }

/-- The expressly substituted rule 21 on page 46 uses Rs. 20 million per passenger.
The PDF repeats the older paragraph (2) on the next page; this is the amended first tier. -/
def domesticPassengerInjuryTierRupees : Nat := 20_000_000

def domesticDelayText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fifth Schedule, rule 22(1)"
    pdfFile := airPdf
    pdfPage := 47
    verbatim := "The carrier is liable for damage occasioned by delay in the carriage by air of passengers, baggage or cargo to the extent of the amount of any such damage which may be proved to have been sustained by reason of such delay or of an amount representing double the sum paid for the carriage, whichever amount may be smaller:" }

/-- Ordinary rule, subject to the written-contract proviso, rule 22(5), and higher or
uncapped contractual limits stipulated under Fifth Schedule rule 24. -/
def domesticDelayLimitRupees (provedDelayDamage carriagePrice : Nat) : Nat :=
  min provedDelayDamage (2 * carriagePrice)

def domesticBaggageText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fifth Schedule, rule 22(2)"
    pdfFile := airPdf
    pdfPage := 47
    verbatim := "In the carriage of baggage, the liability of the carrier in the case of destruction, loss, or damage is limited to Rs. 5000 per kilogramme for each passenger unless the passenger has made, at the time when the checked baggage was handed over to the carrier, a special declaration of interest in delivery at destination and has paid a supplementary sum if the case so requires." }

/-- Ordinary rate for baggage destruction, loss or damage (not delay), subject to a special
declaration or higher/uncapped contractual limits stipulated under Fifth Schedule rule 24. -/
def domesticBaggageCapRupeesPerKg : Nat := 5000

def domesticCargoText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fifth Schedule, rule 22(3)"
    pdfFile := airPdf
    pdfPage := 47
    verbatim := "In the carriage of cargo, the liability of the carrier in the case of destruction, loss, or damage is limited to a sum of Rs. 5000 per kilogramme, unless the consignor has made, at the time when the package was handed over to the carrier, a special declaration of interest in delivery at destination and has paid a supplementary sum if the case so requires." }

/-- Ordinary rate for cargo destruction, loss or damage (not delay), subject to a special
declaration or higher/uncapped contractual limits stipulated under Fifth Schedule rule 24. -/
def domesticCargoCapRupeesPerKg : Nat := 5000

def domesticComplaintText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fifth Schedule, rule 30(2)–(4)"
    pdfFile := airPdf
    pdfPage := 49
    verbatim := "In the case of damage, the person entitled to delivery must complain to the carrier forthwith after the discovery of the damage, and, at the latest, within three days from the date of receipt in the case of checked baggage and seven days from the date of receipt in the case of cargo. In the case of delay, the complaint must be made at the latest within fourteen days from the date on which the baggage or cargo have been placed at his or her disposal. | Every complaint must be made in writing and given or dispatched within the times aforesaid. | If no complaint is made within the times aforesaid, no action shall lie against the carrier, save in the case of fraud on its part." }

/-- The same triggers and writing requirement as in Montreal rule 31, with shorter
outer limits. Damage also requires a complaint forthwith on discovery. -/
def domesticWrittenComplaintDayLimit : AirComplaintKind → Nat
  | .checkedBaggageDamage => 3
  | .cargoDamage => 7
  | .baggageOrCargoDelay => 14

def domesticExtinguishmentText : StatutoryText :=
  { act := "Carriage by Air Act, 2012 (IV of 2012)"
    citation := "Fifth Schedule, rule 33"
    pdfFile := airPdf
    pdfPage := 50
    verbatim := "The right to damages shall be extinguished if an action is not brought within a period of two years, reckoned from the date of arrival at the destination, or from the date on which the aircraft ought to have arrived, or from the date on which the carriage stopped." }

/-- The domestic rule uses the same anchors and two-year period. -/
def domesticDamagesRightExtinguished
    (anchorDay asOfDay : Nat) (filingDay : Option Nat)
    (addCalendarYears : Nat → Nat → Nat) : Bool :=
  notBroughtWithin (addCalendarYears anchorDay 2) asOfDay filingDay

theorem montrealLiability_exact_sdr_values :
    montrealPassengerInjuryTierSdr = 151_880 ∧ montrealPassengerDelayCapSdr = 6303 ∧
    montrealBaggageCapSdr = 1519 ∧ montrealCargoCapSdrPerKg = 26 := by
  decide +kernel

theorem domesticLiability_exact_rupee_values :
    domesticPassengerInjuryTierRupees = 20_000_000 ∧
    domesticDelayLimitRupees 100 60 = 100 ∧ domesticDelayLimitRupees 140 60 = 120 ∧
    domesticBaggageCapRupeesPerKg = 5000 ∧ domesticCargoCapRupeesPerKg = 5000 := by
  decide +kernel

theorem domesticComplaintPeriods_strictly_shorter (kind : AirComplaintKind) :
    domesticWrittenComplaintDayLimit kind < montrealWrittenComplaintDayLimit kind := by
  cases kind <;> decide +kernel

theorem aviationComplaintPeriods_exact_days :
    montrealWrittenComplaintDayLimit .checkedBaggageDamage = 7 ∧
    montrealWrittenComplaintDayLimit .cargoDamage = 14 ∧
    montrealWrittenComplaintDayLimit .baggageOrCargoDelay = 21 ∧
    domesticWrittenComplaintDayLimit .checkedBaggageDamage = 3 ∧
    domesticWrittenComplaintDayLimit .cargoDamage = 7 ∧
    domesticWrittenComplaintDayLimit .baggageOrCargoDelay = 14 := by
  decide +kernel

theorem aviationDamagesExtinguishment_two_calendar_years
    (anchorDay : Nat) (calendar : Nat → Nat → Nat) :
    let deadline := calendar anchorDay 2
    montrealDamagesRightExtinguished anchorDay deadline none calendar = false ∧
    montrealDamagesRightExtinguished anchorDay (deadline + 1) none calendar = true ∧
    montrealDamagesRightExtinguished anchorDay (deadline + 1) (some deadline) calendar =
      false ∧
    montrealDamagesRightExtinguished anchorDay (deadline + 1) (some (deadline + 1)) calendar =
      true ∧
    ∀ asOfDay filingDay,
      domesticDamagesRightExtinguished anchorDay asOfDay filingDay calendar =
      montrealDamagesRightExtinguished anchorDay asOfDay filingDay calendar := by
  let deadline := calendar anchorDay 2
  change
    notBroughtWithin deadline deadline none = false ∧
    notBroughtWithin deadline (deadline + 1) none = true ∧
    notBroughtWithin deadline (deadline + 1) (some deadline) = false ∧
    notBroughtWithin deadline (deadline + 1) (some (deadline + 1)) = true ∧ _
  dsimp only [notBroughtWithin]
  rw [decide_eq_false (Nat.lt_irrefl deadline), decide_eq_true (Nat.lt_succ_self deadline)]
  exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

end Statutes.FiscalAndBanking
