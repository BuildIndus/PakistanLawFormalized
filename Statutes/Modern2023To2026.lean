import Statutes.Source

/-! # Selected numerical rules in eight federal Acts (2020–2026)
The sources are the cited official PDF editions. Calendar days, months and years
are kept in their statutory units; elapsed-time predicates do not implement a
calendar or general rules on the computation of legal time. -/

namespace Statutes.Modern2023To2026

private def digitalPdf : String :=
  "pdfs/administrator81386499c4a3f5fe61fd6c72506e0699-628bec6d0da6.pdf"
private def vehiclesPdf : String :=
  "pdfs/administrator13c2e20b2b6ffc94e5461cd89461aaff-71d4576b271a.pdf"
private def captivePdf : String :=
  "pdfs/administrator8be55c7b0dea23a6661e9c4af575d7ce-13cfe47d4295.pdf"
private def giftsPdf : String :=
  "pdfs/administratora8345e25818a8c555cf5f09167f92099-15973cd07589.pdf"
private def maritimePdf : String :=
  "pdfs/administrator7f6e4de84e1f4d36f5ad024254aeb906-3907a61b6111.pdf"
private def supremePdf : String :=
  "pdfs/administrator032fd909161c765fc557d9ffa832803f-fa055ac587f0.pdf"
private def virtualPdf : String :=
  "pdfs/administratorecf7449c490a80991651ebb42d9b0ad2-830c28b0d8b9.pdf"
private def giPdf : String :=
  "pdfs/administrator57e45a2b3e53789c95c5ab000ca0188b-e2d03879cd24.pdf"

/-! ## Digital Presence Proceeds Tax Act, 2025 -/

inductive DigitalPayment where
  | services | onlineAdvertising | goods

def digitalRateText : StatutoryText :=
  { act := "Digital Presence Proceeds Tax Act, 2025"
    citation := "Schedule, rows 1–2; see §3(2)"
    pdfFile := digitalPdf
    pdfPage := 8
    verbatim := "5% of the payment including of advertisement on social media platforms | 5% of the payment made to foreign provider" }

def digitalRatePercent : DigitalPayment → Nat
  | .services | .onlineAdvertising | .goods => 5

/-- The exact scheduled amount is this numerator over 100, not rounded to rupees. -/
def digitalTaxNumerator (payment : DigitalPayment) (gross : Nat) : Nat :=
  gross * digitalRatePercent payment

theorem digital_same_rate (gross : Nat) (payment : DigitalPayment) :
    digitalTaxNumerator payment gross = gross * 5 := by
  cases payment <;> rfl

def digitalSignificantPresenceText : StatutoryText :=
  { act := "Digital Presence Proceeds Tax Act, 2025"
    citation := "Section 4"
    pdfFile := digitalPdf
    pdfPage := 5
    verbatim := "where the foreign vendor supplies digitally ordered services and goods from outside Pakistan to any user in Pakistan, if the aggregate amount exceeds one million rupees in a financial year along with one of the following additional factors | existence of a user base and the associated data input; | billing or collection in local currency or with a local form of payment; | responsibility for the final delivery of goods and services to Pakistani consumers; | responsibility for the provision by the foreign vendors of other support services (aftersales services, repairs and maintenance); and | continued marketing and sales promotion activities, online or not, to attract customers." }

/-- Takes the financial-year aggregate in rupees of the qualifying cross-border supplies. -/
def digitalSignificantPresence (annualRupees : Nat)
    (userBase localPayment finalDelivery supportServices continuedMarketing : Prop) : Prop :=
  1000000 < annualRupees ∧
    (userBase ∨ localPayment ∨ finalDelivery ∨ supportServices ∨ continuedMarketing)

theorem digital_at_threshold_not_significant (a b c d e : Prop) :
    ¬ digitalSignificantPresence 1000000 a b c d e :=
  fun h => Nat.lt_irrefl _ h.1

theorem digital_above_threshold_needs_factor (a b c d e : Prop) :
    digitalSignificantPresence 1000001 a b c d e ↔ (a ∨ b ∨ c ∨ d ∨ e) :=
  ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

def digitalDepositOnTimeText : StatutoryText :=
  { act := "Digital Presence Proceeds Tax Act, 2025"
    citation := "Sections 5(3), 6(2)"
    pdfFile := digitalPdf
    pdfPage := 6
    verbatim := "Every payment intermediary who has deducted the tax under this section in a month is required to deposit the deducted amount in the government treasury before the 7th of immediately succeeding month. | Every foreign vendor who has deducted the tax under this section in a month is required to deposit the deducted amount in the government treasury before the 7th of immediately succeeding month." }

/-- For deposit in the immediately succeeding month; the 7th itself is too late. -/
def digitalDepositOnTime (dayOfNextMonth : Nat) : Prop :=
  1 ≤ dayOfNextMonth ∧ dayOfNextMonth < 7

theorem digital_deposit_boundary :
    digitalDepositOnTime 6 ∧ ¬ digitalDepositOnTime 7 := by
  unfold digitalDepositOnTime
  decide

def digitalDefaultSurchargeText : StatutoryText :=
  { act := "Digital Presence Proceeds Tax Act, 2025"
    citation := "Section 7(1)(d)"
    pdfFile := digitalPdf
    pdfPage := 6
    verbatim := "amount of tax along with default surcharge @ of KIBOR +3% per annum for" }

/-- KIBOR may be fractional: use basis points for the annual rate, not a floored percent. -/
def digitalDefaultSurchargeAnnualBps (kiborBps : Nat) : Nat := kiborBps + 300

def digitalQuarterlyReportsText : StatutoryText :=
  { act := "Digital Presence Proceeds Tax Act, 2025"
    citation := "Sections 8(1)–(2), 9"
    pdfFile := digitalPdf
    pdfPage := 7
    verbatim := "shall file a quarterly statement in the manner as prescribed to the Commissioner Inland Revenue containing foreign vendor wise information | shall file a quarterly statement in the manner as prescribed to the Commissioner Inland Revenue containing information regarding total credit amount | required to file a quarterly statement in the manner as prescribed providing client-wise information" }

/-- Frequency only; a filing day within the quarter is not fixed by these sections. -/
def digitalReportIntervalMonths : Nat := 3

def digitalNonfilingPenaltyText : StatutoryText :=
  { act := "Digital Presence Proceeds Tax Act, 2025"
    citation := "Section 10"
    pdfFile := digitalPdf
    pdfPage := 7
    verbatim := "liable to a penalty of one million rupees for each default." }

def digitalNonfilingPenaltyRupees (defaults : Nat) : Nat := defaults * 1000000

def digitalSuspensionTriggerText : StatutoryText :=
  { act := "Digital Presence Proceeds Tax Act, 2025"
    citation := "Section 11"
    pdfFile := digitalPdf
    pdfPage := 8
    verbatim := "The payment intermediary shall suspend the remittances of proceeds of such foreign vendors if it is reported to them by Commissioner that such vendors are advertising continuously for one hundred and twenty days without the payment of this tax by the foreign vendor:" }

/-- Under section 11, suspension requires the Commissioner's report, continuous
advertising for at least 120 days, and non-payment of this tax; 120 unpaid days
without continuous advertising does not trigger suspension. -/
def digitalSuspensionTrigger (reportedByCommissioner : Prop) (continuousAdvertising : Bool)
    (continuousUnpaidDays : Nat) : Prop :=
  reportedByCommissioner ∧ continuousAdvertising = true ∧ 120 ≤ continuousUnpaidDays

theorem digital_suspension_requires_continuous_advertising (reported : Prop) (days : Nat) :
    ¬ digitalSuspensionTrigger reported false days :=
  fun h => Bool.noConfusion h.2.1

theorem digital_suspension_boundary :
    digitalSuspensionTrigger True true 120 ∧
    ¬ digitalSuspensionTrigger True true 119 ∧
    ¬ digitalSuspensionTrigger True false 120 := by
  unfold digitalSuspensionTrigger
  decide +kernel

def digitalAppealClocksText : StatutoryText :=
  { act := "Digital Presence Proceeds Tax Act, 2025"
    citation := "Section 12(1)–(2)"
    pdfFile := digitalPdf
    pdfPage := 8
    verbatim := "appeal with the Appellate Tribunal Inland Revenue within thirty days from the receipt of the order. | Within sixty days of the receipt of the order of the Appellate Tribunal Inland Revenue an aggrieved person or the Commissioner may prefer a reference" }

def digitalTribunalAppealDays : Nat := 30
def digitalHighCourtReferenceDays : Nat := 60

theorem digital_reference_clock_twice_appeal_clock :
    digitalHighCourtReferenceDays = 2 * digitalTribunalAppealDays := rfl

/-! ## New Energy Vehicles Adoption Levy Act, 2025
The supplied four-page PDF ends after §7 and does not reproduce the First
Schedule. No engine-displacement bands or rates are assigned here. -/

def vehicleFirstScheduleText : StatutoryText :=
  { act := "New Energy Vehicles Adoption Levy Act, 2025"
    citation := "Section 3(2)–(3)"
    pdfFile := vehiclesPdf
    pdfPage := 3
    verbatim := "The levy shall be paid at a rate and by such persons as is mentioned in the First Schedule. | The Federal Government may, from time to time, revise the rate or otherwise add or remove a category of internal combustion engine mentioned at the First Schedule." }

def vehicleBusPassengerThresholdText : StatutoryText :=
  { act := "New Energy Vehicles Adoption Levy Act, 2025"
    citation := "Section 2(a)"
    pdfFile := vehiclesPdf
    pdfPage := 2
    verbatim := "more than ten passengers at a time, in addition to the driver, whether for hire or otherwise, and includes a van, mini-bus and coaster;" }

/-- Seating-capacity limb only; vans, mini-buses and coasters are named separately. -/
def vehicleBusPassengerThreshold (passengersExcludingDriver : Nat) : Prop :=
  10 < passengersExcludingDriver

def vehicleTruckPayloadThresholdText : StatutoryText :=
  { act := "New Energy Vehicles Adoption Levy Act, 2025"
    citation := "Section 2(h)"
    pdfFile := vehiclesPdf
    pdfPage := 3
    verbatim := "a motor vehicle designed or adapted primarily for the carriage of goods or materials, having a payload capacity exceeding fifteen hundred kilograms" }

def vehicleTruckPayloadThreshold (payloadKg : Nat) : Prop := 1500 < payloadKg

def vehicleHybridNewEnergyThresholdText : StatutoryText :=
  { act := "New Energy Vehicles Adoption Levy Act, 2025"
    citation := "Sections 2(g)(ii), 3(4)(a)"
    pdfFile := vehiclesPdf
    pdfPage := 3
    verbatim := "by both an electric motor run on a rechargeable battery and an internal combustion engine, capable of achieving a range of no less than fifty kilometers under normal conditions exclusively running on electric motor by a single battery charge; or | The levy shall not apply to any motor vehicle of the following categories, namely:__ | a new energy vehicle;" }

def vehicleHybridNewEnergyThreshold (singleChargeElectricRangeKm : Nat) : Prop :=
  50 ≤ singleChargeElectricRangeKm

theorem vehicle_category_boundaries :
    ¬ vehicleBusPassengerThreshold 10 ∧ vehicleBusPassengerThreshold 11 ∧
    ¬ vehicleTruckPayloadThreshold 1500 ∧ vehicleTruckPayloadThreshold 1501 ∧
    ¬ vehicleHybridNewEnergyThreshold 49 ∧ vehicleHybridNewEnergyThreshold 50 := by
  unfold vehicleBusPassengerThreshold vehicleTruckPayloadThreshold vehicleHybridNewEnergyThreshold
  decide

/-! ## Off the Grid (Captive Power Plants) Levy Act, 2025 -/

inductive CaptiveLevyPhase where
  | immediate | july2025 | february2026 | august2026

def captivePhasePercentText : StatutoryText :=
  { act := "Off the Grid (Captive Power Plants) Levy Act, 2025"
    citation := "Sections 3(1), 4 proviso"
    pdfFile := captivePdf
    pdfPage := 3
    verbatim := "at such rate as notified by the Federal Government in the official Gazette, from time to time. | category, notified by NEPRA, and the self-power generation cost of the captive power plant at the gas tariff notified by OGRA: | Provided that the rate of levy shall be increased by five percent immediately and further increased to ten percent by July, 2025, fifteen percent by February, 2026 and twenty percent by August, 2026." }

/-- Initial increase *by* 5%, then targets *to* 10%, 15% and 20%. This is the
statutory phase schedule, not a day-level effective-date or Gazette tariff model. -/
def captivePhasePercent : CaptiveLevyPhase → Nat
  | .immediate => 5
  | .july2025 => 10
  | .february2026 => 15
  | .august2026 => 20

theorem captive_phase_percent_order :
    captivePhasePercent .immediate < captivePhasePercent .july2025 ∧
    captivePhasePercent .july2025 < captivePhasePercent .february2026 ∧
    captivePhasePercent .february2026 < captivePhasePercent .august2026 := by decide

def captiveAnnualReportText : StatutoryText :=
  { act := "Off the Grid (Captive Power Plants) Levy Act, 2025"
    citation := "Section 5(2)"
    pdfFile := captivePdf
    pdfPage := 3
    verbatim := "An annual report in respect of the utilization of the levy shall be laid before both the Houses of Majlis-e-Shoora (Parliament) after three months from the end of each fiscal year." }

def captiveAnnualReportMonthsAfterFiscalYear : Nat := 3

/-! ## Toshakhana (Management and Regulation) Act, 2024
The Act specifies deposit, not a separate declaration deadline. It supplies
neither a retention-value threshold nor a retention percentage; §7(1) calls
for open auction of existing and future gifts received in Toshakhana. -/

def toshakhanaDepositText : StatutoryText :=
  { act := "Toshakhana (Management and Regulation) Act, 2024"
    citation := "Section 3"
    pdfFile := giftsPdf
    pdfPage := 3
    verbatim := "Gift received by public office holder or private person as part of official delegation shall be deposited in the Toshakhana of Government of Pakistan in thirty days or within such time limit and manner as may be prescribed." }

def toshakhanaDepositDays : Nat := 30

def toshakhanaDepositWithinDays (daysSinceReceipt : Nat) (prescribedDays : Option Nat) : Prop :=
  daysSinceReceipt ≤ prescribedDays.getD toshakhanaDepositDays

theorem toshakhana_default_deposit_boundary :
    toshakhanaDepositWithinDays 30 none ∧ ¬ toshakhanaDepositWithinDays 31 none := by
  unfold toshakhanaDepositWithinDays
  decide

def toshakhanaFineText : StatutoryText :=
  { act := "Toshakhana (Management and Regulation) Act, 2024"
    citation := "Section 5"
    pdfFile := giftsPdf
    pdfPage := 3
    verbatim := "Whoever contravenes or attempts to contravene or abets in contravention of section-3 or any rules made thereunder shall be punishable with fine equal to five times the assessed market value of the gift." }

def toshakhanaFineRupees (assessedMarketValueRupees : Nat) : Nat :=
  5 * assessedMarketValueRupees

def toshakhanaAuctionText : StatutoryText :=
  { act := "Toshakhana (Management and Regulation) Act, 2024"
    citation := "Section 7(1)"
    pdfFile := giftsPdf
    pdfPage := 3
    verbatim := "The existing and future gifts to be received in Toshakhana shall be disposed of through open auction." }

/-! ## Pakistan Maritime Zones Act, 2023
These are baseline-distance comparisons, not a map: the notified baseline,
delimitation and the shelf's seabed/subsoil and natural-prolongation conditions
are not encoded by a radial inequality. The 200 NM limit belongs to the EEZ;
§9(1) states 350 NM for the fixed points of the shelf's outer limit line. -/

def territorialLimitText : StatutoryText :=
  { act := "Pakistan Maritime Zones Act, 2023"
    citation := "Section 3(2)"
    pdfFile := maritimePdf
    pdfPage := 3
    verbatim := "The breadth of the territorial sea is twelve nautical miles measured from the baseline." }

def territorialLimitNm : Nat := 12
def inTerritorialDistance (distanceNm : Nat) : Prop := distanceNm ≤ territorialLimitNm

def contiguousLimitText : StatutoryText :=
  { act := "Pakistan Maritime Zones Act, 2023"
    citation := "Section 7(1)"
    pdfFile := maritimePdf
    pdfPage := 6
    verbatim := "contiguous zone, is an area adjacent to and beyond the territorial sea, the limit of which is twenty-four nautical miles measured from the baseline." }

def contiguousLimitNm : Nat := 24
def inContiguousDistance (distanceNm : Nat) : Prop :=
  territorialLimitNm < distanceNm ∧ distanceNm ≤ contiguousLimitNm

def eezLimitText : StatutoryText :=
  { act := "Pakistan Maritime Zones Act, 2023"
    citation := "Section 8(1)"
    pdfFile := maritimePdf
    pdfPage := 6
    verbatim := "is an area beyond and adjacent to the territorial sea, the limit of which is two hundred natitical miles from the baseline." }

def eezLimitNm : Nat := 200
def inEezDistance (distanceNm : Nat) : Prop :=
  territorialLimitNm < distanceNm ∧ distanceNm ≤ eezLimitNm

def shelfOuterLineText : StatutoryText :=
  { act := "Pakistan Maritime Zones Act, 2023"
    citation := "Section 9(1)"
    pdfFile := maritimePdf
    pdfPage := 8
    verbatim := "comprises the seabed and subsoil of the submarine areas that extend beyond the limit of the territorial sea of Pakistan throughout the natural prolongation of the land territory of Pakistan to the outer limit line comprising fixed points measured three hundred and fifty nautical miles from the baseline, declared under sub-section (3) of section 3, as notified by the Federal Government in the official Gazette." }

def shelfOuterLineNm : Nat := 350
def inShelfDistanceEnvelope (distanceNm : Nat) : Prop :=
  territorialLimitNm < distanceNm ∧ distanceNm ≤ shelfOuterLineNm

theorem maritime_outer_limits_strict :
    territorialLimitNm < contiguousLimitNm ∧ contiguousLimitNm < eezLimitNm ∧
    eezLimitNm < shelfOuterLineNm := by decide

theorem maritime_territorial_disjoint_from_eez (distanceNm : Nat)
    (h : inTerritorialDistance distanceNm) : ¬ inEezDistance distanceNm :=
  fun e => (Nat.not_lt_of_ge h) e.1

theorem maritime_contiguous_strictly_within_eez_distance :
    (∀ d, inContiguousDistance d → inEezDistance d) ∧
    (∃ d, inEezDistance d ∧ ¬ inContiguousDistance d) := by
  refine ⟨fun _ h => ⟨h.1, Nat.le_trans h.2 (by decide)⟩, ⟨eezLimitNm, ?_⟩⟩
  unfold inEezDistance inContiguousDistance
  decide

theorem maritime_eez_strictly_within_shelf_envelope :
    (∀ d, inEezDistance d → inShelfDistanceEnvelope d) ∧
    (∃ d, inShelfDistanceEnvelope d ∧ ¬ inEezDistance d) := by
  refine ⟨fun _ h => ⟨h.1, Nat.le_trans h.2 (by decide)⟩, ⟨shelfOuterLineNm, ?_⟩⟩
  unfold inShelfDistanceEnvelope inEezDistance
  decide

theorem maritime_radial_widths :
    territorialLimitNm = 12 ∧ contiguousLimitNm - territorialLimitNm = 12 ∧
    eezLimitNm - territorialLimitNm = 188 ∧ eezLimitNm - contiguousLimitNm = 176 ∧
    shelfOuterLineNm - territorialLimitNm = 338 ∧ shelfOuterLineNm - eezLimitNm = 150 := by
  decide

def maritimeSafetyZoneText : StatutoryText :=
  { act := "Pakistan Maritime Zones Act, 2023"
    citation := "Section 10(2)"
    pdfFile := maritimePdf
    pdfPage := 9
    verbatim := "The limits of safety zones mentioned in sub-section (1) shall not exceed a distance of five hundred meters around them, measured from each point of their outer edge except as authorized by generally accepted international standards." }

def maritimeSafetyDistanceAllowed (distanceMeters : Nat) (authorizedByStandards : Prop) : Prop :=
  distanceMeters ≤ 500 ∨ authorizedByStandards

/-! ## Supreme Court (Practice and Procedure) Act, 2023
In this consolidated PDF §§3–4 were omitted in 2024 and §5 in 2025. It does not
support formalizing the original bench-size minima or intra-court appeal clock
as rules of this edition. -/

inductive SupremeCommitteeSeat where
  | chiefJustice | nextSeniorMostJudge | chiefJusticeNominee

def supremeCommitteeText : StatutoryText :=
  { act := "Supreme Court (Practice and Procedure) Act, 2023"
    citation := "Section 2(1)–(2), as substituted"
    pdfFile := supremePdf
    pdfPage := 2
    verbatim := "by the Committee comprising the Chief Justice, the next senior most Judge in order of seniority and a Judge to be nominated by the Chief Justice: | Provided that if a member for any reason is unable to attend meeting of the Committee, the Chief Justice may nominate any other Judge of the Supreme Court as a member of the Committee. | be by majority." }

/-- Seats are fixed; §2 permits a substitute for an unavailable member. -/
def supremeCommitteeSeats : List SupremeCommitteeSeat :=
  [.chiefJustice, .nextSeniorMostJudge, .chiefJusticeNominee]

def supremeCommitteeMajority (votesInFavor : Nat) : Prop :=
  votesInFavor ≤ supremeCommitteeSeats.length ∧ supremeCommitteeSeats.length < 2 * votesInFavor

theorem supreme_committee_majority_boundary :
    supremeCommitteeSeats.length = 3 ∧
    ¬ supremeCommitteeMajority 1 ∧ supremeCommitteeMajority 2 ∧ supremeCommitteeMajority 3 := by
  unfold supremeCommitteeMajority
  decide

def supremeUrgentFixationText : StatutoryText :=
  { act := "Supreme Court (Practice and Procedure) Act, 2023"
    citation := "Section 7"
    pdfFile := supremePdf
    pdfPage := 3
    verbatim := "An application pleading urgency or seeking interim relief, filed in a cause, appeal or matter, shall be fixed for hearing within fourteen days from the date of its filing." }

def supremeUrgentFixationOnTime (daysFromFiling : Nat) : Prop := daysFromFiling ≤ 14

theorem supreme_urgent_fixation_boundary :
    supremeUrgentFixationOnTime 14 ∧ ¬ supremeUrgentFixationOnTime 15 := by
  unfold supremeUrgentFixationOnTime
  decide

def supremeTranscriptFeeText : StatutoryText :=
  { act := "Supreme Court (Practice and Procedure) Act, 2023"
    citation := "Section 7B"
    pdfFile := supremePdf
    pdfPage := 3
    verbatim := "only a certified copy of the transcript against payment of a fee amounting to Rupees fifty per page shall be used." }

def supremeTranscriptFeeRupees (pages : Nat) : Nat := 50 * pages

/-! ## Virtual Assets Act, 2026 -/

inductive VirtualAuthoritySeat where
  | chair | financeSecretary | lawJusticeSecretary | centralBankGovernor
  | securitiesCommissionChair | amlCftAuthorityChair | digitalAuthorityChair
  | independentDirector

def virtualAuthorityCompositionText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 7(1)(a)–(h)"
    pdfFile := virtualPdf
    pdfPage := 11
    verbatim := "(a) Chairperson - to be appointed by the Federal Government (b) the Secretary, Ministry of Finance; (c) the Secretary, Ministry of Law and Justice; (d) the Governor, State Bank of Pakistan; (e) the Chairperson, Securities and Exchange Commission of Pakistan; (f) the Chairman, National AML-CFT Authority; (g) the Chairperson, Pakistan Digital Authority; and (h) two independent directors with proven expertise" }

/-- One position per list entry; the repeated role gives two independent-director seats. -/
def virtualAuthoritySeats : List VirtualAuthoritySeat :=
  [.chair, .financeSecretary, .lawJusticeSecretary, .centralBankGovernor,
    .securitiesCommissionChair, .amlCftAuthorityChair, .digitalAuthorityChair,
    .independentDirector, .independentDirector]

def virtualMemberTermsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 7(2)"
    pdfFile := virtualPdf
    pdfPage := 11
    verbatim := "The members of the Authority, other than ex-officio members, shall hold office for a term of three years and shall be eligible for one further term of three years." }

def virtualNonExOfficioMemberTermYears : Nat := 3
def virtualNonExOfficioMemberFurtherTerms : Nat := 1

theorem virtual_member_total_years :
    (1 + virtualNonExOfficioMemberFurtherTerms) * virtualNonExOfficioMemberTermYears = 6 := rfl

def virtualChairExperienceAndReappointmentsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 11(1), continuation"
    pdfFile := virtualPdf
    pdfPage := 14
    verbatim := "years' relevant professional experience, and shall be eligible for re-appointment for maximum two terms on such term or terms as the Federal Government may determine." }

/-- Section 11 separately states the Chairperson's reappointment limit; this
does not resolve its interaction with the general non-ex-officio rule in §7(2). -/
def virtualChairFurtherTerms : Nat := 2

def virtualChairMinimumExperienceText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 11(1), read with continuation on p. 14"
    pdfFile := virtualPdf
    pdfPage := 13
    verbatim := "The Chairperson shall have demonstrable expertise in digital finance or technology and a minimum of three" }

def virtualChairMinimumExperienceYears : Nat := 3

def virtualManagingDirectorTermsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 12(1)"
    pdfFile := virtualPdf
    pdfPage := 14
    verbatim := "The Authority shall appoint a Managing Director for a term of three years, extendable for a further maximum of two term of three years only." }

def virtualManagingDirectorTermYears : Nat := 3
def virtualManagingDirectorFurtherTerms : Nat := 2

theorem virtual_managing_director_total_years :
    (1 + virtualManagingDirectorFurtherTerms) * virtualManagingDirectorTermYears = 9 := rfl

def virtualAuthorityMeetingsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 8(1)–(2)"
    pdfFile := virtualPdf
    pdfPage := 11
    verbatim := "The Authority may meet any time on requisition of the Chairperson or at requisition of at least fifty percent of the members. Provided however, the Authority shall meet at least twice a year. | The quorum of the Authority's meeting shall be at fifty percent of the total membership with the mandatory presence of the (a) (b) and (d) as mentioned in section 7." }

def virtualMeetingsPerYearMinimum : Nat := 2

def virtualMeetingRequisition (chairRequests : Prop) (memberRequests : Nat) : Prop :=
  chairRequests ∨
    (memberRequests ≤ virtualAuthoritySeats.length ∧
      virtualAuthoritySeats.length ≤ 2 * memberRequests)

/-- At least half of the statutory membership, with the three offices specified
in §8(2) present; presiding arrangements are separately addressed by §8(3). -/
def virtualMeetingQuorum (present : Nat) (chair financeSecretary centralBankGovernor : Prop) :
    Prop :=
  present ≤ virtualAuthoritySeats.length ∧ virtualAuthoritySeats.length ≤ 2 * present ∧
    chair ∧ financeSecretary ∧ centralBankGovernor

theorem virtual_quorum_boundary :
    virtualAuthoritySeats.length = 9 ∧ ¬ virtualMeetingQuorum 4 True True True ∧
    virtualMeetingQuorum 5 True True True ∧ ¬ virtualMeetingQuorum 9 False True True := by
  unfold virtualMeetingQuorum
  decide

def virtualMeetingMajorityText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 8(4)"
    pdfFile := virtualPdf
    pdfPage := 12
    verbatim := "All decisions in the meeting shall be made with majority of the present members." }

def virtualMeetingMajority (present votesInFavor : Nat) : Prop :=
  votesInFavor ≤ present ∧ present < 2 * votesInFavor

theorem virtual_majority_at_minimum_quorum :
    ¬ virtualMeetingMajority 5 2 ∧ virtualMeetingMajority 5 3 := by
  unfold virtualMeetingMajority
  decide

def virtualInitialLicenseText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 21(3)"
    pdfFile := virtualPdf
    pdfPage := 18
    verbatim := "A license granted to a Virtual Asset Service Providers shall specify the Virtual Asset Services that is permitted to undertake and shall remain in force unless suspended or revoked." }

/-- Section 21(3) does not state a fixed license term, and §§19–21 do not set
a fixed numeric decision deadline for an ordinary application. -/
def virtualLicenseRemainsInForce (suspended revoked : Prop) : Prop := ¬ suspended ∧ ¬ revoked

def virtualLicenseTransitionText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 70(1)–(2) and proviso"
    pdfFile := virtualPdf
    pdfPage := 31
    verbatim := "Any Person providing Virtual Asset Services Immediately before the commencement of this Act shall, within six months of such commencement, apply to the Authority for a license under this Act or shall cease to provide such services. | After the commencement of this Act, within six months, a Person who has submitted a complete application as per sub-section (1) may continue to provide existing Virtual Asset Services: | Provided that such Person fully complies with any interim directives issued by the Authority and continues to adhere to the core obligations of this Act" }

def virtualTransitionMonthsFromCommencement : Nat := 6

/-- For a pre-commencement provider; the application is under §70(1). -/
def virtualTransitionMayContinue (monthsFromCommencement : Nat)
    (completeApplication compliesWithInterimDirectives adheresToCoreObligations : Prop) :
    Prop :=
  monthsFromCommencement ≤ virtualTransitionMonthsFromCommencement ∧
    completeApplication ∧ compliesWithInterimDirectives ∧ adheresToCoreObligations

theorem virtual_transition_boundary :
    virtualTransitionMayContinue 6 True True True ∧
    ¬ virtualTransitionMayContinue 7 True True True ∧
    ¬ virtualTransitionMayContinue 6 True False True := by
  unfold virtualTransitionMayContinue
  decide

structure VirtualCriminalCeilings where
  prisonYears : Nat
  fineRupees : Nat

def virtualUnlicensedServiceCeilingsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 54(1)"
    pdfFile := virtualPdf
    pdfPage := 26
    verbatim := "Whoever, willfully, provides an unlicensed Virtual Asset Service shall be punishable with imprisonment for a term up to five years, or with fine up to fifty million Rupees, or with both." }

def virtualUnlicensedServiceCeilings : VirtualCriminalCeilings := ⟨5, 50000000⟩

def virtualUnlawfulOfferingCeilingsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 54(2)"
    pdfFile := virtualPdf
    pdfPage := 26
    verbatim := "Whoever conducts an Initial Virtual Assets Offering in contravention of this Act, Rules and Regulations shall be punishable with imprisonment for a term up to three years, or with fine up to twenty-five million Rupees or with both." }

def virtualUnlawfulOfferingCeilings : VirtualCriminalCeilings := ⟨3, 25000000⟩

def virtualNaturalMarketAbuseCeilingsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 54(3)(a)"
    pdfFile := virtualPdf
    pdfPage := 27
    verbatim := "Whoever, wilfully, contravenes section 52 shall be punishable: | in the case of natural person, with imprisonment for a term up to three years or with fine up to twenty-five million Rupees or with both." }

def virtualNaturalMarketAbuseCeilings : VirtualCriminalCeilings := ⟨3, 25000000⟩

def virtualCorporateMarketAbuseText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 54(3)(b)"
    pdfFile := virtualPdf
    pdfPage := 27
    verbatim := "in the case of a legal person, with fine or three times the amount of any profit gained or loss avoided as a result of the contravention. If the amount of profit gained or loss avoided cannot be determined, a fine not exceeding 15% of the total annual turnover of the body corporate in the preceding financial year." }

def virtualCorporateMarketAbuseProfitOrLossAmount (profitGainedOrLossAvoided : Nat) : Nat :=
  3 * profitGainedOrLossAvoided

/-- Applies when profit or loss avoided cannot be determined. Cross multiplication
compares to the exact percentage of preceding-year turnover without rounding. -/
def virtualCorporateMarketAbuseTurnoverCap (fine precedingYearTurnover : Nat) : Prop :=
  100 * fine ≤ 15 * precedingYearTurnover

theorem virtual_turnover_cap_boundary :
    virtualCorporateMarketAbuseTurnoverCap 15 100 ∧
    ¬ virtualCorporateMarketAbuseTurnoverCap 16 100 := by
  unfold virtualCorporateMarketAbuseTurnoverCap
  decide

def virtualFalseStatementCeilingsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 54(4)"
    pdfFile := virtualPdf
    pdfPage := 27
    verbatim := "Whoever, knowingly, makes any false or misleading statement in any application, return or document submitted to the Authority shall be punishable with imprisonment for a term up to three years, or with fine up to twenty million Pakistani Rupees, or with both." }

def virtualFalseStatementCeilings : VirtualCriminalCeilings := ⟨3, 20000000⟩

def virtualObstructionCeilingsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 54(5)"
    pdfFile := virtualPdf
    pdfPage := 27
    verbatim := "Whoever, obstructs an officer of the Authority in the exercise of powers under this Act shall be punishable with imprisonment for a term up to two years, or with fine up to ten million Pakistani Rupees, or with both." }

def virtualObstructionCeilings : VirtualCriminalCeilings := ⟨2, 10000000⟩

def virtualFailureToComplyCeilingsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 54(6)"
    pdfFile := virtualPdf
    pdfPage := 27
    verbatim := "Whoever, willfully, fails to comply with any order or decision of the Authority shall be punishable with imprisonment up to one year, or with fine up to twenty-five million Pakistani Rupees and the Authority may also impose administrative penalties prescribed in this Act." }

def virtualFailureToComplyCeilings : VirtualCriminalCeilings := ⟨1, 25000000⟩

def virtualRefusingInformationCeilingsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 57(3)"
    pdfFile := virtualPdf
    pdfPage := 28
    verbatim := "Any person who, wilfully, refuses to provide information required by the Authorized Officer under sub-section (1) shall be punishable with imprisonment for a term up to one year or with fine up to one million rupees or with both." }

def virtualRefusingInformationCeilings : VirtualCriminalCeilings := ⟨1, 1000000⟩

def virtualAdministrativeFineText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 59(1)(c), (4)"
    pdfFile := virtualPdf
    pdfPage := 28
    verbatim := "impose a financial penalty up to the maximum amount prescribed by the Rules; | The Authority may impose a fine up to twenty-five million rupees for any contravention of the provisions of this Act." }

/-- The §59(4) fine; §59(1)(c) separately refers to a rules-prescribed maximum. -/
def virtualAdministrativeFineCapRupees : Nat := 25000000

theorem virtual_unlicensed_fine_twice_administrative_cap :
    virtualUnlicensedServiceCeilings.fineRupees = 2 * virtualAdministrativeFineCapRupees := rfl

def virtualAdjournmentText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 58(4)"
    pdfFile := virtualPdf
    pdfPage := 28
    verbatim := "Hearings shall not be adjourned except for sufficient cause to be recorded, and for no more than fourteen days at a time." }

def virtualAdjournmentAllowed (days : Nat) (sufficientCauseRecorded : Prop) : Prop :=
  sufficientCauseRecorded ∧ days ≤ 14

def virtualEmergencyOrderText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 60"
    pdfFile := virtualPdf
    pdfPage := 29
    verbatim := "issue an order temporarily suspending specified Virtual Asset Services or freezing related assets for a period not exceeding thirty days." }

def virtualEmergencyOrderMaximumDays : Nat := 30

def virtualBlockingOrderReviewText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 61(5)"
    pdfFile := virtualPdf
    pdfPage := 29
    verbatim := "A person aggrieved by an order may submit a representation within ten days; the Authority shall respond in writing within fifteen days." }

def virtualBlockingOrderRepresentationDays : Nat := 10
def virtualBlockingOrderResponseDays : Nat := 15

def virtualTribunalTermsText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Section 62(2)–(3)"
    pdfFile := virtualPdf
    pdfPage := 29
    verbatim := "and two members, one being a technical expert and the other being a financial expert | hold office for a period of three years and shall be eligible for re-appointment for a similar term or terms and shall cease to hold office on attaining the age of sixty years or the expiry of the term, whichever is earlier." }

def virtualTribunalSeats : Nat := 1 + 2
def virtualTribunalTermYears : Nat := 3
def virtualTribunalCeasesAtAgeYears : Nat := 60

def virtualAppealClocksText : StatutoryText :=
  { act := "Virtual Assets Act, 2026"
    citation := "Sections 63, 64(1)–(2), 65"
    pdfFile := virtualPdf
    pdfPage := 30
    verbatim := "within thirty days of the date on which the order was communicated, in accordance with the Prescribed Rules. | An appeal to the Virtual Assets Appellate Tribunal shall be filed within thirty days from the date of such order | The Virtual Assets Appellate Tribunal shall decide an appeal expeditiously but not later than three months of its presentation to the Tribunal. | may file an appeal to the Supreme Court of Pakistan within thirty days from the date of such order and in such manner as may be prescribed." }

/-- Sections 63 and 64 use different clock origins; neither is silently
substituted for the other. The §65 order is the Tribunal's own order. -/
def virtualAppealFromCommunicationDays : Nat := 30
def virtualFilingFromAuthorityOrderDays : Nat := 30
def virtualTribunalDecisionFromPresentationMonths : Nat := 3
def virtualSupremeAppealFromTribunalOrderDays : Nat := 30

/-! ## Geographical Indications (Registration and Protection) Act, 2020 -/

inductive GiRegistrationKind where
  | registrant | authorizedUser

def giInitialTermText : StatutoryText :=
  { act := "Geographical Indications (Registration and Protection) Act, 2020"
    citation := "Section 25(1)–(2)"
    pdfFile := giPdf
    pdfPage := 17
    verbatim := "The registration of a Registrant of geographical indication shall be perpetual. | The registration of an authorized user shall be for a period of ten years." }

/-- `none` is perpetual registration, not a missing duration. -/
def giInitialTermYears : GiRegistrationKind → Option Nat
  | .registrant => none
  | .authorizedUser => some 10

def giRenewalTermText : StatutoryText :=
  { act := "Geographical Indications (Registration and Protection) Act, 2020"
    citation := "Section 25(3)"
    pdfFile := giPdf
    pdfPage := 17
    verbatim := "on application made in the prescribed manner, by the authorized user, within the prescribed period and subject to the payment of the prescribed fee, renew the registration of the authorized user, for a period of ten years from the date of expiration of the original registration or of the last renewal of registration" }

def giAuthorizedUserRenewalTermYears : Nat := 10

theorem gi_registration_and_renewal_terms :
    giInitialTermYears .registrant = none ∧
    giInitialTermYears .authorizedUser = some giAuthorizedUserRenewalTermYears :=
  ⟨rfl, rfl⟩

def giGraceRenewalText : StatutoryText :=
  { act := "Geographical Indications (Registration and Protection) Act, 2020"
    citation := "Proviso to Section 25(4)"
    pdfFile := giPdf
    pdfPage := 17
    verbatim := "the Registrar shall not remove the authorized user from the register, if an application is made in the prescribed form and the prescribed fee and surcharge is paid within six months from the expiration of the last registration of the authorized user, as the case may be, and shall renew the registration of the authorized user for a period of ten years." }

def giGraceRenewalMonths : Nat := 6

def giGraceRenewalEligible (monthsAfterExpiry : Nat)
    (prescribedApplication feeAndSurchargePaid : Prop) : Prop :=
  monthsAfterExpiry ≤ giGraceRenewalMonths ∧ prescribedApplication ∧ feeAndSurchargePaid

def giRestorationText : StatutoryText :=
  { act := "Geographical Indications (Registration and Protection) Act, 2020"
    citation := "Section 25(5)"
    pdfFile := giPdf
    pdfPage := 17
    verbatim := "Where an authorized user has been removed from the register for non-payment of the prescribed fee, the Registrar shall, after six months and within one year from the expiration of the last registration of the authorized user, on receipt of an application in the prescribed form and on payment of the prescribed fee, if satisfied that it is just so to do, restore the authorized user | for a period of ten years from the expiration of the last registration." }

def giRestorationWindow (monthsAfterExpiry : Nat) : Prop :=
  6 < monthsAfterExpiry ∧ monthsAfterExpiry ≤ 12

def giRestorationEligible (monthsAfterExpiry : Nat)
    (removedForNonpayment prescribedApplication feePaid registrarSatisfied : Prop) : Prop :=
  giRestorationWindow monthsAfterExpiry ∧ removedForNonpayment ∧
    prescribedApplication ∧ feePaid ∧ registrarSatisfied

theorem gi_renewal_and_restoration_boundary :
    giGraceRenewalEligible 6 True True ∧ ¬ giGraceRenewalEligible 7 True True ∧
    ¬ giRestorationWindow 6 ∧ giRestorationWindow 7 ∧ giRestorationWindow 12 ∧
    ¬ giRestorationWindow 13 := by
  unfold giGraceRenewalEligible giRestorationWindow
  decide

theorem gi_grace_and_restoration_disjoint (monthsAfterExpiry : Nat) (a b : Prop)
    (h : giGraceRenewalEligible monthsAfterExpiry a b) :
    ¬ giRestorationWindow monthsAfterExpiry :=
  fun r => (Nat.not_lt_of_ge h.1) r.1

end Statutes.Modern2023To2026
