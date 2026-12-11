import Godel.Procedures

/-! Mechanical rules from the National Assembly's 14th edition. `pdfPage`
counts physical pages from one. Quotations omit editorial amendment apparatus.
-/

namespace Godel.FederalFinanceAndBills

set_option Elab.async false

/-! ## Article 10: arrest and preventive detention -/

def art10_2_text : ConstitutionalText :=
  { article := "Article 10(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 30
    verbatim := "Every person who is arrested and detained in custody shall be produced before a magistrate within a period of twenty-four hours of such arrest, excluding the time necessary for the journey from the place of arrest to the court of the nearest magistrate, and no such person shall be detained in custody beyond the said period without the authority of a magistrate." }

/-- For an arrest to which clause (2) applies. Supply only the necessary journey
time to the nearest magistrate. The last argument is elapsed time in custody. -/
def magistrateClockMet
    (journeyHours hoursToProduction custodyHours : Nat) (hasAuthority : Prop) : Prop :=
  hoursToProduction ≤ 24 + journeyHours ∧
    (24 + journeyHours < custodyHours → hasAuthority)

def art10_3_text : ConstitutionalText :=
  { article := "Article 10(3)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 30
    verbatim := "Nothing in clauses (1) and (2) shall apply to any person who is arrested or detained under any law providing for preventive detention." }

def art10_9_text : ConstitutionalText :=
  { article := "Article 10(9)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 32
    verbatim := "Nothing in this Article shall apply to any person who for the time being is an enemy alien." }

def magistrateClockApplies (underPreventiveDetentionLaw enemyAlien : Bool) : Bool :=
  !underPreventiveDetentionLaw && !enemyAlien

theorem magistrateClock_production_at_deadline (journey : Nat) :
    magistrateClockMet journey (24 + journey) (24 + journey) False :=
  ⟨Nat.le_refl _, fun h => Nat.lt_irrefl _ h⟩

theorem magistrateClock_overstay_requires_authority
    {journey production custody : Nat} {authority : Prop}
    (h : magistrateClockMet journey production custody authority)
    (overstay : 24 + journey < custody) : authority :=
  h.2 overstay

structure PreventiveReviewReport where
  filedAt : Nat
  sufficientCause : Bool
  affordedInPersonHearing : Bool

def art10_4_text : ConstitutionalText :=
  { article := "Article 10(4)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 31
    verbatim := "No law providing for preventive detention shall be made except to deal with persons acting in a manner prejudicial to the integrity, security or defence of Pakistan or any part thereof, or external affairs of Pakistan, or public order, or the maintenance of supplies or services, and no such law shall authorize the detention of a person for a period exceeding three months unless the appropriate Review Board has, after affording him an opportunity of being heard in person, reviewed his case and reported, before the expiration of the said period, that there is, in its opinion, sufficient cause for such detention, and, if the detention is continued after the said period of three months, unless the appropriate Review Board has reviewed his case and reported, before the expiration of each period of three months, that there is, in its opinion, sufficient cause for such detention." }

/-- `monthEnd m` gives the actual expiry at month `m` from detention, in the
same time units as `through` and the report date. `reportFor period` is the
appropriate Review Board's report for that period, starting at index zero. -/
def preventiveReviewsMet (monthEnd : Nat → Nat) (through : Nat)
    (reportFor : Nat → Option PreventiveReviewReport) : Prop :=
  ∀ period, monthEnd (3 * (period + 1)) < through →
    ∃ report, reportFor period = some report ∧
      report.filedAt < monthEnd (3 * (period + 1)) ∧ report.sufficientCause = true ∧
      (period = 0 → report.affordedInPersonHearing = true)

theorem preventiveReview_required_after_three_months
    {monthEnd : Nat → Nat} {through : Nat}
    {reportFor : Nat → Option PreventiveReviewReport}
    (h : preventiveReviewsMet monthEnd through reportFor)
    (overstay : monthEnd 3 < through) :
    ∃ report, reportFor 0 = some report ∧ report.filedAt < monthEnd 3 ∧
      report.sufficientCause = true ∧ report.affordedInPersonHearing = true := by
  obtain ⟨report, filed, timely, sufficient, heard⟩ := h 0 overstay
  exact ⟨report, filed, timely, sufficient, heard rfl⟩

def art10_5_proviso_end_text : ConstitutionalText :=
  { article := "Article 10(5), proviso (continued)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 32
    verbatim := "refuse to disclose facts which such authority considers it to be against the public interest to disclose." }

def art10_5_text : ConstitutionalText :=
  { article := "Article 10(5), including start of proviso"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 31
    verbatim := "When any person is detained in pursuance of an order made under any law providing for preventive detention, the authority making the order shall, within fifteen days from such detention, communicate to such person the grounds on which the order has been made, and shall afford him the earliest opportunity of making a representation against the order : Provided that the authority making any such order may" }

/-- The deadline to communicate the grounds, not a deadline for representation.
The proviso permits withholding facts in the public interest. -/
def preventiveGroundsTimely (daysSinceDetention : Nat) : Prop :=
  daysSinceDetention ≤ 15

theorem preventiveGrounds_day_fifteen_not_sixteen :
    preventiveGroundsTimely 15 ∧ ¬ preventiveGroundsTimely 16 := by
  unfold preventiveGroundsTimely
  decide +kernel

inductive AggregateDetentionException where
  | employedByWorksForOrActsOnInstructionsOfEnemy
  | actsOrAttemptsAgainstIntegritySecurityOrDefence
  | commitsOrAttemptsFederallyDefinedAntiNationalAct
  | memberOfAssociationWithAntiNationalObjectsOrActivities
  | enemyAlien
  deriving DecidableEq, Repr

def art10_7_text : ConstitutionalText :=
  { article := "Article 10(7)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 32
    verbatim := "Within a period of twenty-four months commencing on the day of his first detention in pursuance of an order made under a law providing for preventive detention, no person shall be detained in pursuance of any such order for more than a total period of eight months in the case of a person detained for acting in a manner prejudicial to public order and twelve months in any other case : Provided that this clause shall not apply to any person who is employed by, or works for, or acts on instructions received from, the enemy, or who is acting or attempting to act in a manner prejudicial to the integrity, security or defence of Pakistan or any part thereof or who commits or attempts to commit any act which amounts to an anti-national activity as defined in a Federal law or is a member of any association which has for its objects, or which indulges in, any such anti-national activity." }

/-- `(windowMonths, maximumTotalMonths)`. The window starts on the day of
first preventive detention. `none` means only that no aggregate limit is
returned. The clause (7) proviso does not waive the separate clause (4) rule,
while clause (9) excludes an enemy alien from all of Article 10. -/
def preventiveAggregateLimit (prejudicialToPublicOrder : Bool)
    (exception : Option AggregateDetentionException) : Option (Nat × Nat) :=
  match exception with
  | some _ => none
  | none => some (24, if prejudicialToPublicOrder then 8 else 12)

theorem preventiveAggregateLimit_cases :
    preventiveAggregateLimit true none = some (24, 8) ∧
    preventiveAggregateLimit false none = some (24, 12) ∧
    (∀ publicOrder reason, preventiveAggregateLimit publicOrder (some reason) = none) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-! ## Age floors and absence from sittings -/

def art51_2_text : ConstitutionalText :=
  { article := "Article 51(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 48
    verbatim := "A person shall be entitled to vote if–– (a) he is a citizen of Pakistan; (b) he is not less than eighteen years of age; (c) his name appears on the electoral roll; and (d) he is not declared by a competent court to be of unsound mind." }

def voterAgeFloor : Nat := 18

def art62_1_b_text : ConstitutionalText :=
  { article := "Article 62(1)(b)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 56
    verbatim := "he is, in the case of the National Assembly, not less than twenty-five years of age and is enrolled as a voter in any electoral roll in–" }

def nationalAssemblyAgeFloor : Nat := 25

def art113_text : ConstitutionalText :=
  { article := "Article 113"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 83
    verbatim := "The qualifications and disqualifications for membership of the National Assembly set out in Articles 62 and 63 shall also apply for membership of a Provincial Assembly as if reference therein to “National Assembly” were a reference to “Provincial Assembly”." }

def provincialAssemblyAgeFloor : Nat := nationalAssemblyAgeFloor

def art62_1_c_text : ConstitutionalText :=
  { article := "Article 62(1)(c)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 56
    verbatim := "he is, in the case of the Senate, not less than thirty years of age and is enrolled as a voter in any area in a Province or, as the case may be, the Federal Capital" }

def senateAgeFloor : Nat := 30

def art41_2_text : ConstitutionalText :=
  { article := "Article 41(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 43
    verbatim := "A person shall not be qualified for election as President unless he is a Muslim of not less than forty-five years of age and is qualified to be elected as member of the National Assembly." }

def presidentAgeFloor : Nat := 45

theorem constitutionalAgeFloors_strict :
    voterAgeFloor < nationalAssemblyAgeFloor ∧
    nationalAssemblyAgeFloor = provincialAssemblyAgeFloor ∧
    provincialAssemblyAgeFloor < senateAgeFloor ∧ senateAgeFloor < presidentAgeFloor := by
  decide +kernel

inductive AttendanceDay where
  | noSitting
  | presentOrOnLeave
  | absentWithoutLeave
  deriving DecidableEq, Repr

def art64_2_text : ConstitutionalText :=
  { article := "Article 64(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 62
    verbatim := "A House may declare the seat of a member vacant if, without leave of the House, he remains absent for forty consecutive days of its sittings." }

/-- Chronological days, one entry per day. A non-sitting day does not count
or break consecutiveness. The result is eligibility to declare a vacancy
at the end of this record, not an automatic vacancy. -/
def absenceMayVacateSeat (days : List AttendanceDay) : Bool :=
  decide (40 ≤ days.foldl (fun run day =>
    match day with
    | .noSitting => run
    | .presentOrOnLeave => 0
    | .absentWithoutLeave => run + 1) (0 : Nat))

theorem absenceMayVacateSeat_sittingDayBoundary :
    absenceMayVacateSeat (List.replicate 39 .absentWithoutLeave) = false ∧
    absenceMayVacateSeat
      (List.replicate 39 .absentWithoutLeave ++ List.replicate 5 .noSitting ++
        [.absentWithoutLeave]) = true ∧
    absenceMayVacateSeat
      (List.replicate 39 .absentWithoutLeave ++ [.presentOrOnLeave, .absentWithoutLeave]) =
        false := by decide +kernel

/-! ## Presidential electoral college: exact weights and statutory rounding -/

inductive Province where
  | balochistan
  | khyberPakhtunkhwa
  | punjab
  | sindh
  deriving DecidableEq, Repr

def art106_1_text : ConstitutionalText :=
  { article := "Article 106(1), seat table"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 81
    verbatim := "Balochistan 51 11 3 65 Khyber Pakhtunkhwa 115 26 4 145 Punjab 297 66 8 371 Sindh 130 29 9 168" }

def provincialSeats : Province → Nat
  | .balochistan => 65
  | .khyberPakhtunkhwa => 145
  | .punjab => 371
  | .sindh => 168

def smallestProvincialAssemblySeats : Nat :=
  min (min (provincialSeats .balochistan) (provincialSeats .khyberPakhtunkhwa))
    (min (provincialSeats .punjab) (provincialSeats .sindh))

def art41_3_text : ConstitutionalText :=
  { article := "Article 41(3)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 43
    verbatim := "shall be elected in accordance with the provisions of the Second Schedule by the members of an electoral college consisting of–– (a) the members of both Houses; and (b) the members of the Provincial Assemblies." }

def art51_1_text : ConstitutionalText :=
  { article := "Article 51(1)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 48
    verbatim := "There shall be three hundred and thirty-six seats for members in the National Assembly, including seats reserved for women and non-Muslims." }

def art59_1_text : ConstitutionalText :=
  { article := "Article 59(1)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 53
    verbatim := "The Senate shall consist of ninety-six members" }

def secondSchedule18_1_a_text : ConstitutionalText :=
  { article := "Second Schedule, paragraph 18(1)(a)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 220
    verbatim := "the number of votes cast in the Majlis-e-Shoora (Parliament) in favour of each candidate shall be counted;" }

def parliamentaryVoteWeight (nationalAssemblyVotes senateVotes : Nat) : Nat :=
  nationalAssemblyVotes + senateVotes

def secondSchedule18_1_b_text : ConstitutionalText :=
  { article := "Second Schedule, paragraph 18(1)(b)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 220
    verbatim := "the number of votes cast in a Provincial Assembly in favour of each candidate shall be multiplied by the total number of seats in the Provincial Assembly for the time being having the smallest number of seats and divided by the total number of seats in the Provincial Assembly in which the votes have been cast; and" }

/-- The numerator before statutory rounding; its positive denominator is
`provincialSeats province`. `votes` is the count of valid ballots for one candidate. -/
def provincialWeightNumerator (province : Province) (votes : Fin (provincialSeats province + 1)) :
    Nat :=
  votes.val * smallestProvincialAssemblySeats

theorem provincialFullWeight_exact (province : Province) :
    0 < provincialSeats province ∧
    provincialWeightNumerator province ⟨provincialSeats province, Nat.lt_succ_self _⟩ =
      65 * provincialSeats province := by
  cases province <;> decide +kernel

def secondSchedule18_2_text : ConstitutionalText :=
  { article := "Second Schedule, paragraph 18(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 221
    verbatim := "A fraction shall be rounded off to the nearest whole." }

/-- The text does not specify a tie convention for exactly one half, so the
nearest-integer relation admits both results in that case. -/
def provincialRounding (province : Province) (votes : Fin (provincialSeats province + 1))
    (rounded : Nat) : Prop :=
  let numerator := provincialWeightNumerator province votes
  let denominator := provincialSeats province
  let whole := numerator / denominator
  let twiceRemainder := 2 * (numerator % denominator)
  (twiceRemainder ≤ denominator ∧ rounded = whole) ∨
    (denominator ≤ twiceRemainder ∧ rounded = whole + 1)

theorem punjabSplit_rounds_candidate_weights_separately :
    provincialRounding .punjab ⟨123, by decide⟩ 22 ∧
    provincialRounding .punjab ⟨124, by decide⟩ 22 ∧
    (123 + 124 + 124 : Nat) = provincialSeats .punjab ∧ (22 + 22 + 22 : Nat) ≠ 65 := by
  unfold provincialRounding
  decide +kernel

def secondSchedule18_1_c_text : ConstitutionalText :=
  { article := "Second Schedule, paragraph 18(1)(c) and Explanation"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 221
    verbatim := "(c) the number of votes calculated in the manner referred to in clause (b) shall be added to the number of votes counted under clause (a). Explanation.–In this paragraph, ‘‘total number of seats’’ includes seats reserved for non-Muslims and women." }

/-- The four provincial inputs are each the separately rounded weight
for this candidate, as computed under paragraph 18(1)(b) and (2). -/
def presidentialCandidateTally (na senate balochistan khyberPakhtunkhwa punjab sindh : Nat) :
    Nat :=
  parliamentaryVoteWeight na senate + balochistan + khyberPakhtunkhwa + punjab + sindh

/-- Full-seat capacity, as if every seat cast its ballot for one candidate.
This is not a conservation law for sums of rounded, multi-candidate tallies. -/
def presidentialElectoralCapacity : Nat :=
  let fullWeight := fun p =>
    provincialWeightNumerator p ⟨provincialSeats p, Nat.lt_succ_self _⟩ / provincialSeats p
  presidentialCandidateTally NA_TOTAL SENATE_TOTAL
    (fullWeight .balochistan) (fullWeight .khyberPakhtunkhwa) (fullWeight .punjab)
    (fullWeight .sindh)

theorem presidentialElectoralCapacity_exact :
    smallestProvincialAssemblySeats = 65 ∧ parliamentaryVoteWeight NA_TOTAL SENATE_TOTAL = 432 ∧
    presidentialElectoralCapacity = 432 + 4 * 65 ∧ presidentialElectoralCapacity = 692 := by
  decide +kernel

/-! ## Bicameral ordinary bills and Money Bills -/

inductive LegislativeHouse where
  | nationalAssembly
  | senate
  deriving DecidableEq, Repr

def art70_1_text : ConstitutionalText :=
  { article := "Article 70(1)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 64
    verbatim := "A Bill with respect to any matter in the Federal Legislative List may originate in either House and shall, if it is passed by the House in which it originated, be transmitted to the other House; and, if the Bill is passed without amendment by the other House also, it shall be presented to the President for assent." }

def ordinaryBillReceivingHouse : LegislativeHouse → LegislativeHouse
  | .nationalAssembly => .senate
  | .senate => .nationalAssembly

inductive OrdinaryBillProgress where
  | pendingInReceivingHouse (completedDaysSinceLaying : Nat)
  | rejectedByReceivingHouse
  | passedUnamended
  | amendmentsAwaitingOrigin
  | amendmentsAcceptedByOrigin
  | amendmentsNotPassedByOrigin
  deriving DecidableEq, Repr

inductive OrdinaryBillRoute where
  | awaitingReceivingHouse
  | returnToOrigin
  | awaitingOriginRequest
  | jointSitting
  | presentForAssent
  deriving DecidableEq, Repr

def art70_2_text : ConstitutionalText :=
  { article := "Article 70(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 64
    verbatim := "If a Bill transmitted to a House under clause (1) is passed with amendments it shall be sent back to the House in which it originated and if that House passes the Bill with those amendments it shall be presented to the President for assent." }

def art70_3_text : ConstitutionalText :=
  { article := "Article 70(3)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 64
    verbatim := "If a Bill transmitted to a House under clause (1) is rejected or is not passed within ninety days of its laying in the House or a Bill sent to a House under clause (2) with amendments is not passed by that House with such amendments, the Bill, at the request of the House in which it originated, shall be considered in a joint sitting and if passed by the votes of the majority of the members present and voting in the joint sitting it shall be presented to the President for assent." }

/-- `originRequestsJoint` is the request of the originating House alone. The
deadline test applies to a bill still unpassed once the 90-day window elapses,
not one that has already passed on the final day. -/
def ordinaryBillRoute (progress : OrdinaryBillProgress) (originRequestsJoint : Bool) :
    OrdinaryBillRoute :=
  let onDisagreement := if originRequestsJoint then .jointSitting else .awaitingOriginRequest
  match progress with
  | .pendingInReceivingHouse days =>
    if 90 ≤ days then onDisagreement else .awaitingReceivingHouse
  | .rejectedByReceivingHouse | .amendmentsNotPassedByOrigin => onDisagreement
  | .amendmentsAwaitingOrigin => .returnToOrigin
  | .passedUnamended | .amendmentsAcceptedByOrigin => .presentForAssent

theorem ordinaryBillRoute_day_ninety_requires_origin_request :
    ordinaryBillRoute (.pendingInReceivingHouse 89) true = .awaitingReceivingHouse ∧
    ordinaryBillRoute (.pendingInReceivingHouse 90) false = .awaitingOriginRequest ∧
    ordinaryBillRoute (.pendingInReceivingHouse 90) true = .jointSitting := by decide +kernel

def art73_1_text : ConstitutionalText :=
  { article := "Article 73(1)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 65
    verbatim := "Notwithstanding anything contained in Article 70, a Money Bill shall originate in the National Assembly: Provided that simultaneously when a Money Bill, including the Finance Bill containing the Annual Budget Statement, is presented in the National Assembly, a copy thereof shall be transmitted to the Senate which may, within fourteen days, make recommendations thereon to the National Assembly." }

/-- Origin and last day for Senate recommendations, measured from the
simultaneous presentation in the Assembly and transmission to the Senate. -/
def moneyBillOriginAndRecommendationWindow : LegislativeHouse × Nat :=
  (.nationalAssembly, 14)

theorem moneyBill_origin_and_senate_window :
    moneyBillOriginAndRecommendationWindow.1 ≠ .senate ∧
    14 ≤ moneyBillOriginAndRecommendationWindow.2 ∧
    ¬ 15 ≤ moneyBillOriginAndRecommendationWindow.2 := by decide +kernel

inductive MoneyBillRecommendationStatus where
  | noneMade
  | notConsidered
  | considered (incorporated : Bool)
  deriving DecidableEq, Repr

def art73_1A_text : ConstitutionalText :=
  { article := "Article 73(1A)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 65
    verbatim := "The National Assembly shall consider the recommendations of the Senate and after the Bill has been passed by the Assembly with or without incorporating the recommendations of the Senate, it shall be presented to the President for assent." }

def moneyBillMayPresentForAssent (passedByNationalAssembly : Bool)
    (recommendations : MoneyBillRecommendationStatus) : Bool :=
  match recommendations with
  | .notConsidered => false
  | .noneMade | .considered _ => passedByNationalAssembly

theorem moneyBill_senateRecommendations_nonbinding :
    moneyBillMayPresentForAssent true (.considered true) = true ∧
    moneyBillMayPresentForAssent true (.considered false) = true ∧
    moneyBillMayPresentForAssent true .notConsidered = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## The National Finance Commission -/

def art160_1_text : ConstitutionalText :=
  { article := "Article 160(1)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 105
    verbatim := "Within six months of the commencing day and thereafter at intervals not exceeding five years, the President shall constitute a National Finance Commission consisting of the Minister of Finance of the Federal Government, the Ministers of Finance of the Provincial Governments, and such other persons as may be appointed by the President after consultation with the Governors of the Provinces." }

/-- Constitution of the Commission, not the dates of its Awards. -/
def nfcConstitutionWindowsMet (monthsFromCommencingDay intervalYears : Nat) : Prop :=
  monthsFromCommencingDay ≤ 6 ∧ intervalYears ≤ 5

def art160_3A_text : ConstitutionalText :=
  { article := "Article 160(3A)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 106
    verbatim := "The share of the Provinces in each Award of National Finance Commission shall not be less than the share given to the Provinces in the previous Award." }

/-- Shares are the collective provincial shares, measured exactly in a common
unit. `lastAward` is the last index under consideration, from zero. -/
def nfcAwardFloorMet (share : Nat → Nat) (lastAward : Nat) : Prop :=
  ∀ i, i < lastAward → share i ≤ share (i + 1)

theorem nfcAwardShares_nondecreasing {share : Nat → Nat} {lastAward i j : Nat}
    (valid : nfcAwardFloorMet share lastAward) (hij : i ≤ j) (hj : j ≤ lastAward) :
    share i ≤ share j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
      exact Nat.le_trans (ih (Nat.le_trans (Nat.le_succ j) hj)) (valid j (Nat.lt_of_succ_le hj))

/-! ## Caretaker decision stages -/

inductive CaretakerOffice where
  | primeMinister
  | chiefMinister
  deriving DecidableEq, Repr

def art224A_1_start_text : ConstitutionalText :=
  { article := "Article 224A(1), start"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 159
    verbatim := "(1) In case the Prime Minister and the Leader of the Opposition in the outgoing National Assembly do not agree on any person to be appointed as the care-taker Prime Minister, within three days of the dissolution of the National Assembly, they shall forward two nominees each to a Committee to be" }

def art224A_1_end_text : ConstitutionalText :=
  { article := "Article 224A(1), continued"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 160
    verbatim := "immediately constituted by the Speaker of the National Assembly, comprising eight members of the outgoing National Assembly, or the Senate, or both, having equal representation from the Treasury and the Opposition, to be nominated by the Prime Minister and the Leader of the Opposition respectively." }

def art224A_2_text : ConstitutionalText :=
  { article := "Article 224A(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 160
    verbatim := "In case a Chief Minister and the Leader of the Opposition in the outgoing Provincial Assembly do not agree on any person to be appointed as the care-taker Chief Minister, within three days of the dissolution of that Assembly, they shall forward two nominees each to a Committee to be immediately constituted by the Speaker of the Provincial Assembly, comprising six members of the outgoing Provincial Assembly having equal representation from the Treasury and the Opposition, to be nominated by the Chief Minister and the Leader of the Opposition respectively." }

/-- The default total committee size under (1) or (2), equally divided
between Treasury and Opposition; clause (5) is a small-opposition exception. -/
def caretakerStandardCommitteeSize : CaretakerOffice → Nat
  | .primeMinister => 8
  | .chiefMinister => 6

inductive CaretakerStage where
  | consultation
  | committee
  | electionCommission
  | decided (totalWindowDays : Nat)
  deriving DecidableEq, Repr

inductive CaretakerAction where
  | decide (daysSinceStageStart : Nat)
  | referOnExpiry
  deriving DecidableEq, Repr

def art224A_3_text : ConstitutionalText :=
  { article := "Article 224A(3)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 160
    verbatim := "The Committee constituted under clause (1) or (2) shall finalize the name of the care-taker Prime Minister or care-taker Chief Minister, as the case may be, within three days of the referral of the matter to it: Provided that in case of inability of the Committee to decide the matter in the aforesaid period, the names of the nominees shall be referred to the Election Commission of Pakistan for final decision within two days." }

/-- The decision actor is the pair of leaders, the committee, or the Election
Commission, according to the stage. Referral on expiry accounts for the
preceding window in full. The sum budgets statutory windows, not additional
handoff delays or the interval from final decision to appointment. -/
def caretakerStep : CaretakerStage → CaretakerAction → Option CaretakerStage
  | .consultation, .decide days => if days ≤ 3 then some (.decided days) else none
  | .consultation, .referOnExpiry => some .committee
  | .committee, .decide days => if days ≤ 3 then some (.decided (3 + days)) else none
  | .committee, .referOnExpiry => some .electionCommission
  | .electionCommission, .decide days =>
    if days ≤ 2 then some (.decided (3 + 3 + days)) else none
  | _, _ => none

theorem caretakerDecision_bounded {stage : CaretakerStage} {action : CaretakerAction}
    {total : Nat} (h : caretakerStep stage action = some (.decided total)) :
    total ≤ 3 + 3 + 2 := by
  cases stage <;> cases action <;> dsimp only [caretakerStep] at h
  · split at h
    · rename_i within
      cases h
      exact Nat.le_trans within (by decide)
    · cases h
  · cases h
  · split at h
    · rename_i within
      cases h
      exact Nat.add_le_add_left (Nat.le_trans within (by decide : 3 ≤ 3 + 2)) 3
    · cases h
  · cases h
  · split at h
    · rename_i within
      cases h
      exact Nat.add_le_add_left within (3 + 3)
    · cases h
  · cases h
  · cases h
  · cases h

theorem caretakerFullEscalation_hits_day_eight :
    caretakerStep .consultation .referOnExpiry = some .committee ∧
    caretakerStep .committee .referOnExpiry = some .electionCommission ∧
    caretakerStep .electionCommission (.decide 2) = some (.decided 8) ∧
    caretakerStep .electionCommission (.decide 3) = none := by decide +kernel

end Godel.FederalFinanceAndBills
