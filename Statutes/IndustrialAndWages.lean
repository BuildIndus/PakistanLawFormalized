import Statutes.Source

/-! # Trade unions, collective bargaining, apprenticeship and minimum wages

Four federal labour statutes, modelled on the editions in the cited official PDFs:

* Industrial Relations Act, 2012 (Act No. X of 2012), which applies in the Islamabad Capital
  Territory and to trans-provincial establishments (s. 1(3));
* Apprenticeship Act, 2018, printed in the PDF as "ACT NO. I OF 2018";
* Minimum Wages for Unskilled Workers Ordinance, 1969 (W.P. Ord. XX of 1969), in the edition
  "Updated till 15.12.2021": its Schedule was substituted by Act IX of 1993, s. 4 (w.e.f.
  1-7-1992), and the bracketed column-2 wage entries of that Schedule were substituted by
  Act VII of 2016, s. 2 (PDF p. 5, footnotes 1 and 2);
* Minimum Wages Ordinance, 1961 (Ordinance No. XXXIX of 1961).

Conventions: counts of persons, votes and members are natural numbers; periods are whole
days, months or completed years as named in each argument; money is whole Pakistani rupees.
Percentage thresholds are expressed by cross-multiplication so no rounding is involved
(e.g. "not less than one-third of `n`" is `n ≤ 3 * k`). Calendar dates are encoded as
`yyyymmdd` natural numbers (e.g. 1 July 2015 is `20150701`).
-/

namespace Statutes.IndustrialAndWages

private def iraPdf : String :=
  "pdfs/administrator964ce81cc171ed5dcd0960630e922422-8ec80569cc40.pdf"

private def apprenticeshipPdf : String :=
  "pdfs/administrator966764310bd0a8a2f0112e1e9d587eb5-1c9cc11593e5.pdf"

private def unskilledWagesPdf : String :=
  "pdfs/administrator31e6d281dd11ab76ee53d229d181e63b-95677f5438ae.pdf"

private def minimumWagesPdf : String :=
  "pdfs/administrator26a975453aac76e06711066e6c07e718-7b5e0baa2009.pdf"

/-! ## Small constructive Bool helpers (zero axioms) -/

private theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false =>
    have h' : false = true := h
    exact Bool.noConfusion h'
  | true => rfl

private theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false =>
    have h' : false = true := h
    exact Bool.noConfusion h'
  | true => exact h

private theorem not_le_of_lt' {a b : Nat} (h : a < b) : ¬ b ≤ a :=
  fun h' => Nat.lt_irrefl a (Nat.lt_of_lt_of_le h h')

/-! ## Industrial Relations Act, 2012 -/

/-! ### Registration of trade unions -/

def executiveWorkmenShareText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 8(1)(d)"
    pdfFile := iraPdf
    pdfPage := 12
    verbatim := "(d) the number of persons forming the executive which shall not exceed the prescribed limit and shall include not less than seventy five percent from amongst the workmen actually engaged or employed in the establishment or establishments or the industry for which the trade union has been formed: Provided that the condition of being employed in any establishment or an industry as aforesaid shall not apply to the remaining twenty-five percent of the members of such executives;" }

/-- Section 8(1)(d) constitution requirement on the executive (the "prescribed limit" on its
size is left to the rules). `insiders` are members actually engaged or employed in the
establishment(s)/industry; `outsiders` are the rest. At least 75% must be insiders:
`75 * (insiders + outsiders) ≤ 100 * insiders`, i.e. `3 * total ≤ 4 * insiders`. -/
def executiveCompositionValid (insiders outsiders : Nat) : Bool :=
  decide (3 * (insiders + outsiders) ≤ 4 * insiders)

/-- The 25% outsider ceiling follows: outsiders are at most one quarter of the executive. -/
theorem executive_outsiders_at_most_quarter {insiders outsiders : Nat}
    (h : executiveCompositionValid insiders outsiders = true) :
    4 * outsiders ≤ insiders + outsiders := by
  have h1 : 3 * (insiders + outsiders) ≤ 4 * insiders := of_decide_eq_true h
  rw [Nat.mul_add] at h1
  have h4i : 4 * insiders = 3 * insiders + insiders := Nat.succ_mul 3 insiders
  rw [h4i, Nat.add_comm (3 * insiders) (3 * outsiders),
    Nat.add_comm (3 * insiders) insiders] at h1
  have h2 : 3 * outsiders ≤ insiders := z_le_of_add_le_add_right h1
  have h4o : 4 * outsiders = 3 * outsiders + outsiders := Nat.succ_mul 3 outsiders
  rw [h4o]
  exact Nat.add_le_add_right h2 outsiders

theorem executive_composition_cliff :
    executiveCompositionValid 15 5 = true ∧ executiveCompositionValid 14 6 = false ∧
    executiveCompositionValid 3 1 = true ∧ executiveCompositionValid 2 1 = false := by
  decide

def officerTermAndMeetingsText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 8(1)(j), (l)"
    pdfFile := iraPdf
    pdfPage := 13
    verbatim := "(j) the manner of election of officers by the general body of the trade union and the term, not exceeding two years, for which an officer may hold office upon his election or re-election; | (l) the meeting of the executive and of the general body of the trade union so that the executive shall meet at least once in every three months and the general body at least once a year." }

/-- Section 8(1)(j): an officer's term (in months) under the union constitution may not
exceed two years. -/
def officerTermPermitted (termMonths : Nat) : Bool := decide (termMonths ≤ 24)

/-- Section 8(1)(l): maximum gaps (in months) between meetings of the executive and of the
general body. -/
def executiveMeetingMaxGapMonths : Nat := 3
def generalBodyMeetingMaxGapMonths : Nat := 12

theorem officer_term_cliff :
    officerTermPermitted 24 = true ∧ officerTermPermitted 25 = false ∧
    executiveMeetingMaxGapMonths = 3 ∧ generalBodyMeetingMaxGapMonths = 12 := by
  decide

def registrationOneFifthText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 8(2)(b)"
    pdfFile := iraPdf
    pdfPage := 13
    verbatim := "(b) where there are two or more registered trade unions in the establishment, group of establishments or industry with which the trade union is connected, unless it has as its members not less than one-fifth of the total number of workmen employed in such establishment, group of establishments or industry, as the case may be." }

/-- Section 8(2)(b) membership condition for registering a workmen's union. The one-fifth
(20%) floor bites only where two or more registered unions already exist. Other s. 8
conditions (all members being workmen of the industry, the constitution's contents) are
separate. -/
def registrationMembershipSatisfied (existingRegisteredUnions members totalWorkmen : Nat) :
    Bool :=
  if 2 ≤ existingRegisteredUnions then decide (totalWorkmen ≤ 5 * members) else true

theorem registration_one_fifth_required {u m t : Nat} (hu : 2 ≤ u)
    (h : registrationMembershipSatisfied u m t = true) : t ≤ 5 * m := by
  unfold registrationMembershipSatisfied at h
  rw [if_pos hu] at h
  exact of_decide_eq_true h

theorem registration_no_floor_below_two_unions {u : Nat} (hu : u < 2) (m t : Nat) :
    registrationMembershipSatisfied u m t = true := by
  unfold registrationMembershipSatisfied
  rw [if_neg (not_le_of_lt' hu)]

theorem registration_one_fifth_cliff :
    registrationMembershipSatisfied 2 20 100 = true ∧
    registrationMembershipSatisfied 2 19 100 = false ∧
    registrationMembershipSatisfied 1 1 100 = true := by
  decide

def registrationSevenDaysText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 9(1)–(2)"
    pdfFile := iraPdf
    pdfPage := 13
    verbatim := "issue the registration certificate in the prescribed form within seven days. | (2) In case the application has been rejected or a certificate of registration has not been issued within a period of seven days as provided in sub-section (1), as the case may be, the trade union may appeal to the Commission" }

/-- Section 9(2): the union may appeal to the Commission once its application is rejected,
or once seven days have elapsed since receipt without a certificate being issued. -/
def registrationAppealOpen (rejected certificateIssued : Bool) (daysSinceReceipt : Nat) : Bool :=
  rejected || (!certificateIssued && decide (7 < daysSinceReceipt))

theorem registration_appeal_after_seven_days :
    registrationAppealOpen false false 7 = false ∧ registrationAppealOpen false false 8 = true ∧
    registrationAppealOpen false true 30 = false ∧ registrationAppealOpen true false 0 = true := by
  decide

def cancellationTenPercentText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 11(1)(d)"
    pdfFile := iraPdf
    pdfPage := 14
    verbatim := "(d) obtained less than ten percent of total votes polled in an election for determination of a Collective Bargaining Agent, or is not a contestant in such election;" }

def cancellationCrossReferenceText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 11(4)"
    pdfFile := iraPdf
    pdfPage := 14
    verbatim := "(4) The registration of a trade union shall not be cancelled on the ground mentioned in clause (d) of sub-section (1) if the unfair labour practice is not committed within three months prior to the date of submission of the application to the Commission." }

/-- Section 11(1)(d) ground on which the Registrar may seek cancellation (subject to the
Commission's permission under s. 11(2)): in "an election for determination of a Collective
Bargaining Agent" the union obtained less than 10% of the total votes polled, "or is not a
contestant in such election". Both limbs presuppose that such an election was actually held:
if `electionHeld = false` there is no election in which the union could have polled under 10%
or failed to contest, so the ground never arises (in particular a union is not exposed to
cancellation merely because no CBA election has taken place).

PDF quirk: s. 11(1) as printed runs (a), (b), (d), (e), (f), (g) with no clause (c), and
s. 11(4) (`cancellationCrossReferenceText`) bars cancellation "on the ground mentioned in clause
(d) of sub-section (1) if the unfair labour practice is not committed within three months" — an
unfair-labour-practice limitation that does not match the printed clause (d) (the low-vote
ground). The cross-reference is reproduced as printed and is NOT modelled here: this function
applies no three-month limitation to the low-vote ground. -/
def lowVoteCancellationGround (electionHeld contestant : Bool)
    (votesObtained totalVotesPolled : Nat) : Bool :=
  electionHeld && (!contestant || decide (10 * votesObtained < totalVotesPolled))

theorem low_vote_ground_cliff :
    lowVoteCancellationGround true true 10 100 = false ∧
    lowVoteCancellationGround true true 9 100 = true ∧
    lowVoteCancellationGround true false 100 100 = true ∧
    lowVoteCancellationGround false true 0 100 = false ∧
    lowVoteCancellationGround false false 0 0 = false := by
  decide

/-- Section 11(1)(d): without a CBA election the ground cannot fire, whatever the other inputs. -/
theorem low_vote_ground_needs_election (contestant : Bool) (votesObtained totalVotesPolled : Nat) :
    lowVoteCancellationGround false contestant votesObtained totalVotesPolled = false := rfl

def registrarAppealText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 12"
    pdfFile := iraPdf
    pdfPage := 15
    verbatim := "A trade union, its members or an officer may prefer an appeal against the order, decision and proceeding conducted by the Registrar within thirty days before the Commission." }

/-- Section 12: appeal against the Registrar lies to the Commission within thirty days. -/
def registrarAppealInTime (daysSinceOrder : Nat) : Bool := decide (daysSinceOrder ≤ 30)

theorem registrar_appeal_thirty_days :
    registrarAppealInTime 30 = true ∧ registrarAppealInTime 31 = false := by
  decide

/-! ### Collective bargaining agent (s. 19) -/

def cbaSingleUnionText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 19(1)–(2)"
    pdfFile := iraPdf
    pdfPage := 17
    verbatim := "(1) Where there is only one registered trade union in an establishment or a group of establishments, that trade union shall if it has as its members not less than one-third of the total number of workmen employed in such establishment or group of establishments, upon an application made in this behalf be certified by the Registrar in the prescribed manner to be the collective bargaining agent for such establishment or group of establishments. | hold within fifteen days from the making of the application, a secret ballot | Provided that the Registrar may, in the case of a large establishment having its branches in more than one town, hold the secret ballot within thirty days from the making of the application:" }

/-- Section 19(1): the sole registered union is certified on application if its members are
at least one-third (33⅓%) of the workmen employed. -/
def soleUnionCertifiable (registeredUnions members totalWorkmen : Nat) : Bool :=
  registeredUnions == 1 && decide (totalWorkmen ≤ 3 * members)

theorem sole_union_one_third_required {u m t : Nat}
    (h : soleUnionCertifiable u m t = true) : t ≤ 3 * m :=
  of_decide_eq_true (band_right h)

theorem sole_union_one_third_cliff :
    soleUnionCertifiable 1 100 300 = true ∧ soleUnionCertifiable 1 99 300 = false ∧
    soleUnionCertifiable 2 300 300 = false := by
  decide

/-- Section 19(2): with more than one registered union the Registrar holds the secret ballot
within 15 days of the application, or 30 days for a large establishment with branches in more
than one town. -/
def secretBallotDeadlineDays (largeMultiTownEstablishment : Bool) : Nat :=
  if largeMultiTownEstablishment then 30 else 15

theorem secret_ballot_deadlines :
    secretBallotDeadlineDays false = 15 ∧ secretBallotDeadlineDays true = 30 := by
  decide

def cbaVoterListText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 19(5), (8)"
    pdfFile := iraPdf
    pdfPage := 18
    verbatim := "(5) The Registrar shall, after verification of the lists submitted by the trade unions, prepare a list of voters in which shall be included the name of every workman whose period of employment as computed in accordance with sub-section (4), is not less than three months and who is a member of any of the contesting trade unions and shall, at least four days prior to the date fixed for the poll, send to each of the contesting trade unions a certified copy of the list of voters so prepared. | (8) No person shall canvass for vote within a radius of fifty metres of the polling station." }

/-- Section 19(5): inclusion in the voters' list (months of employment as computed under
s. 19(4), counting the preceding season for seasonal factories). -/
def onVotersList (monthsOfEmployment : Nat) (memberOfContestingUnion : Bool) : Bool :=
  decide (3 ≤ monthsOfEmployment) && memberOfContestingUnion

/-- Section 19(5): the certified voters' list must reach each contesting union at least four
days before the poll. -/
def votersListTimely (sentDay pollDay : Nat) : Bool := decide (sentDay + 4 ≤ pollDay)

/-- Section 19(8): canvassing is prohibited within fifty metres of the polling station. -/
def canvassingProhibitedAt (metresFromPollingStation : Nat) : Bool :=
  decide (metresFromPollingStation ≤ 50)

theorem voter_list_rules :
    onVotersList 3 true = true ∧ onVotersList 2 true = false ∧ onVotersList 12 false = false ∧
    votersListTimely 6 10 = true ∧ votersListTimely 7 10 = false ∧
    canvassingProhibitedAt 50 = true ∧ canvassingProhibitedAt 51 = false := by
  decide

def cbaBallotThresholdText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 19(9)(e), provisos"
    pdfFile := iraPdf
    pdfPage := 19
    verbatim := "Provided that no trade union shall be certified to be the collective bargaining agent for an establishment or group of establishments unless the number of votes received by it is not less than one-third of the total number of votes of workmen mentioned in the voters’ list employed in such establishment or group of establishments: Provided further that, if no trade union secures such number of votes in the first poll, a second poll shall be held between the trade unions which secure the two highest numbers of votes in the first poll and the trade union which secures a majority of the votes cast at the second poll shall be certified in the prescribed manner to be the collective bargaining agent: Provided also that, if the number of votes secured by two or more trade unions securing the highest number of votes is equal, further poll shall be held between them until one of them secures a majority of the votes cast at such further poll." }

/-- Outcome of the first secret-ballot poll under s. 19(9). -/
inductive FirstPollOutcome where
  | certifyLeader
  | secondPoll
  | furtherPollTie
  deriving Repr, DecidableEq

/-- Section 19(9)(e) and provisos, given the highest and second-highest vote counts and the
number of workmen on the voters' list. The leader is certified only with at least one-third of
the voters' list (not of votes cast). A tie for first place is sent to a further poll between
the tied unions; otherwise, short of one-third, a run-off between the top two follows. -/
def firstPollOutcome (leaderVotes runnerUpVotes votersOnList : Nat) : FirstPollOutcome :=
  if leaderVotes = runnerUpVotes then .furtherPollTie
  else if votersOnList ≤ 3 * leaderVotes then .certifyLeader
  else .secondPoll

/-- Second or further poll: a strict majority of the votes cast at that poll. -/
def runoffWinnerCertified (votesForUnion votesCast : Nat) : Bool :=
  decide (votesCast < 2 * votesForUnion)

theorem first_poll_certified_needs_one_third {l r n : Nat}
    (h : firstPollOutcome l r n = .certifyLeader) : n ≤ 3 * l := by
  unfold firstPollOutcome at h
  by_cases hlr : l = r
  · rw [if_pos hlr] at h
    exact FirstPollOutcome.noConfusion h
  · rw [if_neg hlr] at h
    by_cases hn : n ≤ 3 * l
    · exact hn
    · rw [if_neg hn] at h
      exact FirstPollOutcome.noConfusion h

theorem cba_one_third_cliff :
    firstPollOutcome 100 80 300 = .certifyLeader ∧
    firstPollOutcome 99 80 300 = .secondPoll ∧
    firstPollOutcome 120 120 300 = .furtherPollTie ∧
    runoffWinnerCertified 51 100 = true ∧ runoffWinnerCertified 50 100 = false := by
  decide

def cbaTenureText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 19(10)–(11)"
    pdfFile := iraPdf
    pdfPage := 19
    verbatim := "(10) If no trade union indicates under clause (a) of sub-section (3) that it desires to be a contestant in the secret ballot, the Registrar shall certify the trade union which has made the application under sub-section (2) to be the collective bargaining agent for a period of two years. | no application for the determination of the collective bargaining agent for such establishment or group shall be entertained within a period of two years from the date of such certification except where the registration of such a registered trade union is cancelled before the expiration of the period: Provided that for the trade unions having membership of more than five thousand and presence in more than one province, the period of two years will be enhanced to three years." }

/-- Section 19(11): years from certification during which no fresh CBA application is
entertained (absent cancellation of the CBA's registration). -/
def cbaApplicationBarYears (unionMembership : Nat) (presentInMoreThanOneProvince : Bool) : Nat :=
  if 5000 < unionMembership && presentInMoreThanOneProvince then 3 else 2

/-- Section 19(11): whether a fresh CBA application may be entertained `yearsSince`
completed years after certification. -/
def freshCbaApplicationEntertained (unionMembership : Nat) (multiProvince : Bool)
    (completedYearsSinceCertification : Nat) (registrationCancelled : Bool) : Bool :=
  registrationCancelled ||
    decide (cbaApplicationBarYears unionMembership multiProvince ≤ completedYearsSinceCertification)

theorem cba_bar_years :
    cbaApplicationBarYears 5000 true = 2 ∧ cbaApplicationBarYears 5001 true = 3 ∧
    cbaApplicationBarYears 100000 false = 2 ∧
    freshCbaApplicationEntertained 800 false 1 false = false ∧
    freshCbaApplicationEntertained 800 false 2 false = true ∧
    freshCbaApplicationEntertained 6000 true 2 false = false ∧
    freshCbaApplicationEntertained 6000 true 1 true = true := by
  decide

theorem cba_bar_at_least_two_years (m : Nat) (p : Bool) : 2 ≤ cbaApplicationBarYears m p := by
  unfold cbaApplicationBarYears
  cases (decide (5000 < m) && p) with
  | true => exact Nat.le_succ 2
  | false => exact Nat.le_refl 2

/-! ### Workers' participation (ss. 23, 25, 27) -/

def shopStewardText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 23(1)"
    pdfFile := iraPdf
    pdfPage := 20
    verbatim := "23. Shop steward.— (1) In every factory/establishment in which twenty-five or more workmen are employed, shop stewards, from amongst the workmen in a shop, Section or department of the factory/establishment, shall,—" }

/-- Section 23(1): shop stewards are required where 25 or more workmen are employed. -/
def shopStewardsRequired (workmenEmployed : Nat) : Bool := decide (25 ≤ workmenEmployed)

def worksCouncilText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Sections 23(3), 25(1)"
    pdfFile := iraPdf
    pdfPage := 21
    verbatim := "(3) A shop steward shall hold office for a period of one year from date of his election or nomination as the case may be. | 25. Works Council.— (1) In every factory/establishment in which fifty or more workmen are employed or were employed on any day in the preceding twelve months, the employer shall constitute, in the prescribed manner, a work council consisting of representatives of the employer and the workmen in such a manner that the number of the representatives of the workmen is not less than the number of the representatives of the employer in the works council." }

/-- Section 23(3): a shop steward's term in months. -/
def shopStewardTermMonths : Nat := 12

/-- Section 25(1): a Works Council is required if 50 or more workmen are employed now or were
employed on any day in the preceding twelve months (pass the larger figure). -/
def worksCouncilRequired (maxWorkmenOnAnyDayInLast12Months : Nat) : Bool :=
  decide (50 ≤ maxWorkmenOnAnyDayInLast12Months)

/-- Section 25(1): the workmen's representatives are not fewer than the employer's. -/
def worksCouncilBalanced (employerReps workmenReps : Nat) : Bool :=
  decide (employerReps ≤ workmenReps)

theorem participation_thresholds :
    shopStewardsRequired 24 = false ∧ shopStewardsRequired 25 = true ∧
    shopStewardTermMonths = 12 ∧
    worksCouncilRequired 49 = false ∧ worksCouncilRequired 50 = true ∧
    worksCouncilBalanced 3 3 = true ∧ worksCouncilBalanced 4 3 = false := by
  decide

def workersParticipationText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 27(1), (3)"
    pdfFile := iraPdf
    pdfPage := 22
    verbatim := "(1) In every factory/establishment employing fifty persons of more there shall be elected or nominated workers’ representatives to participate to the extent of fifty per cent in the management of the factory/establishment: Provided that there shall be elected or nominated at least one worker’s representative to participate in the management of such factory establishment: Provided further that, for the purpose of determining the number of workers’ representatives in the management of the factory/establishment, fractions equal to, or greater than one half shall be regarded as one and lesser fractions shall be ignored. | (3) The workers’ representative shall hold office for a period of two years" }

/-- Section 27(1) applies to a factory/establishment employing fifty or more persons
(the PDF prints "fifty persons of more"). -/
def workersParticipationRequired (personsEmployed : Nat) : Bool := decide (50 ≤ personsEmployed)

/-- Section 27(1): number of workers' representatives for a management body of `seats`
members, reading "fifty per cent" against that body. Half of `seats` has a fraction of
exactly one half when `seats` is odd, which counts as one; and there is at least one
representative. -/
def workersRepresentatives (seats : Nat) : Nat := max 1 ((seats + 1) / 2)

/-- Section 27(3): term of workers' representatives, in months. -/
def workersRepresentativeTermMonths : Nat := 24

theorem workers_representatives_at_least_one (seats : Nat) : 1 ≤ workersRepresentatives seats :=
  z_le_max_left 1 _

theorem workers_participation_examples :
    workersParticipationRequired 49 = false ∧ workersParticipationRequired 50 = true ∧
    workersRepresentatives 0 = 1 ∧ workersRepresentatives 1 = 1 ∧
    workersRepresentatives 6 = 3 ∧ workersRepresentatives 7 = 4 ∧
    workersRepresentativeTermMonths = 24 := by
  decide

/-! ### Individual grievances (s. 33) -/

def grievanceNinetyDaysText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 33(1)"
    pdfFile := iraPdf
    pdfPage := 26
    verbatim := "33. Redress of individual grievances.— (1) A worker may bring his grievance in respect of any right guaranteed or secured to him by or under any law or any award or settlement for the time being in force to the notice of his employer in writing, either himself or through his shop steward or collective bargaining agent within ninety days of the day on which the cause of such grievance arises." }

/-- Section 33(1): grievance notice to the employer within ninety days of the cause. -/
def grievanceNoticeInTime (daysSinceCause : Nat) : Bool := decide (daysSinceCause ≤ 90)

def grievanceDecisionClocksText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 33(2)–(4), (6)"
    pdfFile := iraPdf
    pdfPage := 27
    verbatim := "(2) Where a worker himself brings his grievance to the notice of the employer, the employer shall, within fifteen days of the grievance being brought to his notice, communicate his decision in writing to the worker. | (3) Where a worker brings his grievance to the notice of his employer through his shop steward or collective bargaining agent, the employer shall, within seven days of the grievance being brought to his notice, communicate his decision in writing to the shop steward or as the case may be the collective bargaining agent. | it shall give a decision within seven days from the date of the matter being brought before it as if such matter were an industrial dispute: Provided that a worker who desires to so take the matter to the Commission shall do so within a period of sixty days from the date of the communication of the employer or, as the case may be, from the expiry of the period mentioned in sub-section (2), or sub-section (3), as the case may be. | the defaulter shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to seventy-five thousand rupees, or with both." }

/-- Section 33(2)–(3): days within which the employer must communicate a written decision. -/
def employerGrievanceDecisionDays (throughShopStewardOrCba : Bool) : Nat :=
  if throughShopStewardOrCba then 7 else 15

/-- Section 33(4) proviso: the worker's window, in days, to take the matter to the
Commission (from the employer's communication or expiry of the employer's period). -/
def grievanceCommissionWindowDays : Nat := 60

/-- Section 33(4): days within which the Commission must decide. -/
def commissionGrievanceDecisionDays : Nat := 7

/-- Section 33(6): maximum punishment for non-compliance (months of imprisonment, rupees). -/
def grievanceNonComplianceMaxImprisonmentMonths : Nat := 12
def grievanceNonComplianceMaxFine : Nat := 75000

theorem grievance_clocks :
    grievanceNoticeInTime 90 = true ∧ grievanceNoticeInTime 91 = false ∧
    employerGrievanceDecisionDays false = 15 ∧ employerGrievanceDecisionDays true = 7 ∧
    grievanceCommissionWindowDays = 60 ∧ commissionGrievanceDecisionDays = 7 ∧
    grievanceNonComplianceMaxImprisonmentMonths = 12 ∧ grievanceNonComplianceMaxFine = 75000 := by
  decide

/-! ### Disputes, strikes and lock-outs (ss. 35, 38, 41, 42) -/

def bilateralNegotiationText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Sections 35(2)–(3), 38(1)"
    pdfFile := iraPdf
    pdfPage := 28
    verbatim := "shall try to settle the dispute by bilateral negotiations within ten days of receipt of the communication or within such further period as may be agreed upon by the parties | the employer or the collective bargaining agent may, within seven days from the end of the period referred to in sub-section (2), serve on the other party to the dispute a notice of lock-out or strike, as the case may be, in accordance with the provisions of this Act. | 38. Proceedings before Conciliator.— (1) The Conciliator shall within fifteen days call a meeting of the parties to the dispute for the purpose of bringing about a settlement." }

/-- Section 35(2): the bilateral negotiation period ends ten days after receipt of the
communication, plus any further period the parties agree. -/
def bilateralPeriodEndDay (communicationReceivedDay agreedExtensionDays : Nat) : Nat :=
  communicationReceivedDay + 10 + agreedExtensionDays

/-- Section 35(3): a strike/lock-out notice may be served within seven days from the end of
the bilateral negotiation period (after negotiations fail). -/
def strikeNoticeServiceTimely (bilateralEndDay noticeDay : Nat) : Bool :=
  decide (bilateralEndDay ≤ noticeDay) && decide (noticeDay ≤ bilateralEndDay + 7)

/-- Section 38(1): days within which the Conciliator calls a meeting of the parties. -/
def conciliatorMeetingDays : Nat := 15

theorem negotiation_clocks :
    bilateralPeriodEndDay 0 0 = 10 ∧ strikeNoticeServiceTimely 10 17 = true ∧
    strikeNoticeServiceTimely 10 18 = false ∧ strikeNoticeServiceTimely 10 9 = false ∧
    conciliatorMeetingDays = 15 := by
  decide

def strikeNoticeText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Sections 41, 42(1), 42(3)"
    pdfFile := iraPdf
    pdfPage := 30
    verbatim := "41. Notice of strike or lock-out.— The period of a notice of lock-out or strike given under sub-section (3) of section 35 shall be fourteen days. | the workmen may go on strike or, as the case may be, the employer may declare a lock-out, on the expiration of the period of the notice under section 41 or upon a declaration by the Conciliator that the conciliation proceedings have failed, whichever is the later. | (3) Where a strike or lock-out lasts for more than thirty days, the Government, may by order in writing, prohibit the strike or lock-out:" }

/-- Section 41: the notice period for a strike or lock-out, in days. -/
def strikeNoticeDays : Nat := 14

/-- Section 42(1): earliest day a strike or lock-out may begin, where conciliation failed
and no arbitration was agreed: the later of notice expiry and the Conciliator's declaration. -/
def earliestStrikeOrLockoutDay (noticeServedDay conciliationFailureDeclaredDay : Nat) : Nat :=
  max (noticeServedDay + strikeNoticeDays) conciliationFailureDeclaredDay

theorem strike_not_before_fourteen_days (n f : Nat) :
    n + 14 ≤ earliestStrikeOrLockoutDay n f :=
  z_le_max_left (n + strikeNoticeDays) f

theorem strike_not_before_conciliation_failure (n f : Nat) :
    f ≤ earliestStrikeOrLockoutDay n f :=
  z_le_max_right (n + strikeNoticeDays) f

/-- Section 42(3): the Government may prohibit a strike or lock-out lasting more than thirty
days, or earlier on the proviso's grounds (serious hardship to the community or prejudice to
the national interest, in a dispute the Commission may adjudicate). -/
def governmentMayProhibitStrike (daysLasted : Nat) (hardshipOrNationalInterest : Bool) : Bool :=
  decide (30 < daysLasted) || hardshipOrNationalInterest

theorem strike_examples :
    earliestStrikeOrLockoutDay 0 5 = 14 ∧ earliestStrikeOrLockoutDay 0 20 = 20 ∧
    governmentMayProhibitStrike 30 false = false ∧ governmentMayProhibitStrike 31 false = true ∧
    governmentMayProhibitStrike 1 true = true := by
  decide

def awardDurationText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 42(5)–(6)"
    pdfFile := iraPdf
    pdfPage := 31
    verbatim := "make such order as it deems fit as expeditiously as possible but not exceeding thirty days from the date on which the dispute referred to it: | (6) An award of the Commission shall be for such period as may be specified in the award which shall not be more than two years." }

/-- Section 42(6): an award's specified period, in months, may not exceed two years. -/
def commissionAwardPeriodPermitted (months : Nat) : Bool := decide (months ≤ 24)

theorem award_period_cliff :
    commissionAwardPeriodPermitted 24 = true ∧ commissionAwardPeriodPermitted 25 = false := by
  decide

/-! ### Appeals and penalties (ss. 58, 69, 74, 75) -/

def commissionAppealText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 58(1), (2)(c), (4)"
    pdfFile := iraPdf
    pdfPage := 40
    verbatim := "within thirty days of such award, decision, sentence or order prefer an appeal to the Commission. | within a period of sixty days following the filing of the appeal | (4) The Full Bench shall decide such appeal within twenty days of its being preferred:" }

/-- Section 58(1): appeal from a Bench to the Commission (Full Bench) within thirty days. -/
def benchAppealInTime (daysSinceAward : Nat) : Bool := decide (daysSinceAward ≤ 30)

/-- Section 58(2)(c), (4): Full Bench decision targets (days). The 60-day target does not
invalidate a late decision; under s. 58(4) a stay on a reinstatement order lapses at 20 days. -/
def fullBenchDecisionDays : Nat := 60
def reinstatementStayAppealDays : Nat := 20

theorem commission_appeal_clocks :
    benchAppealInTime 30 = true ∧ benchAppealInTime 31 = false ∧
    fullBenchDecisionDays = 60 ∧ reinstatementStayAppealDays = 20 := by
  decide

def failingToImplementPenaltyText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Section 69"
    pdfFile := iraPdf
    pdfPage := 44
    verbatim := "69. Penalty for failing to implement settlement, etc.— Whoever wilfully fails to implement any term of any settlement, award or decision which is his duty under this Act to implement shall be punishable with imprisonment which may extend to fifteen days or a fine which may extend to thirty thousand rupees, or with both and, in the case of continuing failure, with a further fine which may extend to five thousand rupees for every day after the first during which the failure continues." }

/-- Section 69: maximum total fine (rupees) for a wilful failure continuing over
`daysOfFailure ≥ 1` days: Rs. 30,000 plus Rs. 5,000 for every day after the first. -/
def failingToImplementMaxFine (daysOfFailure : Nat) : Nat :=
  30000 + 5000 * (daysOfFailure - 1)

theorem failing_to_implement_fines :
    failingToImplementMaxFine 1 = 30000 ∧ failingToImplementMaxFine 2 = 35000 ∧
    failingToImplementMaxFine 11 = 80000 := by
  decide

def participationAndResidualPenaltyText : StatutoryText :=
  { act := "Industrial Relations Act, 2012 (X of 2012)"
    citation := "Sections 74(1), 75"
    pdfFile := iraPdf
    pdfPage := 45
    verbatim := "(1) Whoever contravenes the provisions of section 27 or section 28 shall be punishable with imprisonment which may extend to fifteen days or fine which may extend to one hundred thousand rupees, or with both. | 75. Penalty for other offences.— Whoever contravenes, or fails to comply with, any of the provisions of this Act shall, if no other penalty is provided by this Act for such contravention or failure, be punishable with fine which may extend to ten thousand rupees." }

/-- Sections 74(1) and 75: maximum fines (rupees). -/
def participationContraventionMaxFine : Nat := 100000
def residualOffenceMaxFine : Nat := 10000

theorem participation_fine_is_ten_times_residual :
    participationContraventionMaxFine = 10 * residualOffenceMaxFine := rfl

/-! ## Apprenticeship Act, 2018 -/

def stipendDefinitionText : StatutoryText :=
  { act := "Apprenticeship Act, 2018 (I of 2018)"
    citation := "Section 2(n)"
    pdfFile := apprenticeshipPdf
    pdfPage := 4
    verbatim := "(n) “stipend” means a monthly emolument paid by an employer to apprentices during entire period of training at a rate of minimum of fifty percent of minimum wages prescribed by the Federal Government." }

/-- Section 2(n): the monthly stipend is at least 50% of the federal minimum wage, throughout
the entire period of training. (The PDF prescribes no 60%/70% progression.) -/
def stipendLawful (monthlyStipend monthlyMinimumWage : Nat) : Bool :=
  decide (monthlyMinimumWage ≤ 2 * monthlyStipend)

/-- Section 2(n) boundary examples. The wage figures are illustrative caller-supplied inputs:
`37000` is NOT a rate taken from any PDF cited in this module (the 1969 Ordinance's Schedule,
in the edition updated till 15.12.2021, ends at Rs. 13,000 from 1 July 2015); `13000` is that
last Schedule entry. Section 2(n) itself fixes only the 50% ratio to "minimum wages prescribed
by the Federal Government", not any rupee amount. -/
theorem stipend_half_minimum_wage :
    stipendLawful 18500 37000 = true ∧ stipendLawful 18499 37000 = false ∧
    stipendLawful 6500 13000 = true := by
  decide

theorem stipend_at_least_half {s w : Nat} (h : stipendLawful s w = true) : w ≤ 2 * s :=
  of_decide_eq_true h

def terminationCompensationText : StatutoryText :=
  { act := "Apprenticeship Act, 2018 (I of 2018)"
    citation := "Sections 4(3) proviso, 5, 6(1)(b)"
    pdfFile := apprenticeshipPdf
    pdfPage := 5
    verbatim := "(a) employer to carry out the terms and conditions of the contract, the employer shall pay to the apprentice an amount equal to double the amount of stipend for the remaining period; (b) apprentice, he shall refund to the employer cost of training which shall not exceed the amount of three months stipend paid, however, this condition shall be waived of by the competent authority on genuine grounds or unavoidable circumstances which compel an apprentice to terminate the apprenticeship contract. | constitute such apprenticeship committees under the chairmanship of an employer with forty percent representation from employers, forty percent from the Federal Government and twenty percent from elected workers | (b) reimbursement of partial cost of training not exceeding fifty percent to employers as may be prescribed; and" }

/-- Section 4(3)(a): on termination for the employer's failure, the employer pays double the
stipend for the remaining period (months remaining × monthly stipend × 2). -/
def employerDefaultPayment (monthlyStipend remainingMonths : Nat) : Nat :=
  2 * (monthlyStipend * remainingMonths)

/-- The two provisions under which an apprentice may owe the employer money. They are kept
apart because only the first carries a waiver clause. -/
inductive ApprenticeRefundProvision where
  /-- s. 4(3) proviso, clause (b): refund of cost of training where the contract is terminated
  for the apprentice's failure — "shall not exceed the amount of three months stipend paid,
  however, this condition shall be waived of by the competent authority on genuine grounds or
  unavoidable circumstances which compel an apprentice to terminate the apprenticeship
  contract". -/
  | s4_3_b
  /-- s. 8(2): "refund of expenses and compensation as may be prescribed which shall not be more
  than three stipends paid to him during, period of training" (failure to carry out the
  contract, voluntarily quitting, continued adverse reports, termination for misconduct).
  Section 8(2) prints NO waiver clause. -/
  | s8_2
  deriving DecidableEq, Repr

/-- Ceiling on what the apprentice may be made to pay: three months' stipend under either
provision. `waivedByCompetentAuthority` (the competent authority's waiver "on genuine grounds
or unavoidable circumstances") reduces the liability to nil ONLY under s. 4(3)(b), the only
provision that provides for waiver; under s. 8(2) the flag is ignored, because s. 8(2) has no
waiver clause and this model does not read the s. 4(3)(b) waiver into it. -/
def apprenticeRefundCap (provision : ApprenticeRefundProvision) (monthlyStipend : Nat)
    (waivedByCompetentAuthority : Bool) : Nat :=
  match provision, waivedByCompetentAuthority with
  | .s4_3_b, true => 0
  | _, _ => 3 * monthlyStipend

/-- Section 5: committee composition 40% employers, 40% Federal Government, 20% elected
workers (exact shares). -/
def apprenticeshipCommitteeValid (employers government workers : Nat) : Bool :=
  let total := employers + government + workers
  decide (5 * employers = 2 * total) && decide (5 * government = 2 * total) &&
    decide (5 * workers = total)

/-- Section 6(1)(b): fund reimbursement to an employer is at most 50% of the training cost. -/
def reimbursementPermitted (reimbursement trainingCost : Nat) : Bool :=
  decide (2 * reimbursement ≤ trainingCost)

theorem apprenticeship_money_rules :
    employerDefaultPayment 20000 6 = 240000 ∧
    apprenticeRefundCap .s4_3_b 20000 false = 60000 ∧
    apprenticeRefundCap .s4_3_b 20000 true = 0 ∧
    apprenticeRefundCap .s8_2 20000 false = 60000 ∧
    apprenticeRefundCap .s8_2 20000 true = 60000 ∧
    apprenticeshipCommitteeValid 2 2 1 = true ∧ apprenticeshipCommitteeValid 4 4 2 = true ∧
    apprenticeshipCommitteeValid 3 2 1 = false ∧
    reimbursementPermitted 50 100 = true ∧ reimbursementPermitted 51 100 = false := by
  decide

def apprenticeQuotaText : StatutoryText :=
  { act := "Apprenticeship Act, 2018 (I of 2018)"
    citation := "Section 7(c)"
    pdfFile := apprenticeshipPdf
    pdfPage := 6
    verbatim := "(c) train apprentices in a proportion of minimum five percent or more of the total number of persons employed on an average, in his establishment, or in such other proportion as the competent authority may, by order in writing, determine in respect of his establishment: Provided that, if an employer chooses not to train apprentices in proportion as required under this Act, he shall pay training contribution to apprenticeship fund which shall be in proportion to training cost he would have otherwise incurred in meeting his liability or he may get required number of persons trained from any other establishment at his cost;" }

/-- Section 7(c) default quota (absent a different proportion ordered by the competent
authority): apprentices ≥ 5% of the average number of persons employed, i.e.
`100 * apprentices ≥ 5 * average`, equivalently `average ≤ 20 * apprentices`. The Act sets no
headcount threshold; under the proviso the employer may instead pay a training contribution
or have the required number trained elsewhere at its cost. -/
def apprenticeQuotaMet (apprentices averagePersonsEmployed : Nat) : Bool :=
  decide (averagePersonsEmployed ≤ 20 * apprentices)

/-- The least number of apprentices meeting the 5% default quota (5% rounded up). -/
def minimumApprentices (averagePersonsEmployed : Nat) : Nat := (averagePersonsEmployed + 19) / 20

theorem apprentice_quota_examples :
    apprenticeQuotaMet 5 100 = true ∧ apprenticeQuotaMet 4 100 = false ∧
    apprenticeQuotaMet 6 101 = true ∧ apprenticeQuotaMet 5 101 = false ∧
    minimumApprentices 100 = 5 ∧ minimumApprentices 101 = 6 ∧ minimumApprentices 19 = 1 ∧
    apprenticeQuotaMet 0 0 = true := by
  decide

def apprenticeRefundText : StatutoryText :=
  { act := "Apprenticeship Act, 2018 (I of 2018)"
    citation := "Section 8(2)"
    pdfFile := apprenticeshipPdf
    pdfPage := 7
    verbatim := "shall be liable to the payment of such refund of expenses and compensation as may be prescribed which shall not be more than three stipends paid to him during, period of training." }

/-- Sections 4(3)(b) and 8(2): under either provision, waived or not, the apprentice's liability
never exceeds three months' stipend. -/
theorem apprentice_refund_at_most_three_stipends (p : ApprenticeRefundProvision) (s : Nat)
    (w : Bool) : apprenticeRefundCap p s w ≤ 3 * s := by
  cases p <;> cases w <;> first | exact Nat.zero_le _ | exact Nat.le_refl _

/-- **Section 8(2) has no waiver:** the s. 8(2) ceiling is three stipends whether or not the
competent authority purports to waive; the waiver in s. 4(3)(b) is confined to the s. 4(3)(b)
refund. -/
theorem apprentice_s8_2_refund_not_waivable (s : Nat) (w : Bool) :
    apprenticeRefundCap .s8_2 s w = 3 * s := by
  cases w <;> rfl

/-- Section 4(3)(b): waiver by the competent authority extinguishes the termination refund. -/
theorem apprentice_s4_3_b_refund_waivable (s : Nat) :
    apprenticeRefundCap .s4_3_b s true = 0 ∧ apprenticeRefundCap .s4_3_b s false = 3 * s :=
  ⟨rfl, rfl⟩

def apprenticePenaltyText : StatutoryText :=
  { act := "Apprenticeship Act, 2018 (I of 2018)"
    citation := "Section 13(1)–(2)"
    pdfFile := apprenticeshipPdf
    pdfPage := 8
    verbatim := "he shall be liable to a penalty which may extend up to twice the amount required to be paid as minimum stipend for the period of non-compliance to the minimum number of apprentices as required to be trained under this Act. The amount of any fine shall be deposited in the apprenticeship fund. | Provided that an aggrieved person may file an appeal to the authority through apprenticeship committee within thirty days of imposition of a penalty under this Act." }

/-- Section 13(1): penalty ceiling = twice the minimum stipend that would have been paid for
the non-compliance period to the minimum required number of apprentices. -/
def apprenticePenaltyCeiling (minimumMonthlyStipend monthsOfNonCompliance
    requiredApprentices : Nat) : Nat :=
  2 * (minimumMonthlyStipend * monthsOfNonCompliance * requiredApprentices)

/-- Section 13(2) proviso: appeal within thirty days of imposition. -/
def apprenticePenaltyAppealInTime (daysSinceImposition : Nat) : Bool :=
  decide (daysSinceImposition ≤ 30)

theorem apprentice_penalty_examples :
    apprenticePenaltyCeiling 18500 12 5 = 2220000 ∧
    apprenticePenaltyAppealInTime 30 = true ∧ apprenticePenaltyAppealInTime 31 = false := by
  decide

def apprenticeExemptionSavingText : StatutoryText :=
  { act := "Apprenticeship Act, 2018 (I of 2018)"
    citation := "Sections 14, 15"
    pdfFile := apprenticeshipPdf
    pdfPage := 9
    verbatim := "exempt conditionally, any establishment or class of establishments from all or any of the provisions of this Act for not more than one year, in case of natural calamity. | 15. Saving. Nothing in this Act applies to an establishment which has not been in existence at least for a period-of two years." }

/-- Section 15: the Act applies only to establishments in existence for at least two years
(completed years). This is the Act's only size/age applicability threshold. -/
def apprenticeshipActApplies (completedYearsInExistence : Nat) : Bool :=
  decide (2 ≤ completedYearsInExistence)

/-- Section 14: exemption only in case of natural calamity, for at most one year (months). -/
def apprenticeshipExemptionPermitted (naturalCalamity : Bool) (months : Nat) : Bool :=
  naturalCalamity && decide (months ≤ 12)

theorem apprenticeship_applicability :
    apprenticeshipActApplies 1 = false ∧ apprenticeshipActApplies 2 = true ∧
    apprenticeshipExemptionPermitted true 12 = true ∧
    apprenticeshipExemptionPermitted true 13 = false ∧
    apprenticeshipExemptionPermitted false 1 = false := by
  decide

/-! ## Minimum Wages for Unskilled Workers Ordinance, 1969

Source edition: the PDF is headed "Updated till 15.12.2021". Amendment history of the Schedule
as printed on PDF p. 5: the Schedule itself is marked "Subs. By Act IX of 1993, s. 4 (w.e.f.
1-7-1992)" (footnote 1), and the bracketed column-2 wage entries inside it are marked "Subs. By
Act VII of 2016, s. 2" (footnote 2). So the wage time series in column 2 is the 2016 Act's
text set inside the 1993 Schedule, not a Schedule substituted as a whole in 2016. Nothing later
than the PDF's 15.12.2021 date (nor any provincial minimum-wage law or notification) is
reflected here. -/

def unskilledApplicationText : StatutoryText :=
  { act := "Minimum Wages for Unskilled Workers Ordinance, 1969 (W.P. Ord. XX of 1969)"
    citation := "Section 1(4)"
    pdfFile := unskilledWagesPdf
    pdfPage := 2
    verbatim := "(4) It shall apply to every commercial and industrial establishment | but shall not apply to | (a) persons in the service of Pakistan, as defined in | (b) any establishment, undertaking or installation relating to the defence services, civil armed forces, postal, telegraph and telephone services, ports, railways, fire-fighting services, electricity, gas, water-supply, public conservancy and hospitals; and (c) any establishment or undertaking, which Government, by notification in the official Gazette, declares to be engaged in a public utility service for the purposes of this Ordinance." }

def unskilledScheduleAmendmentText : StatutoryText :=
  { act := "Minimum Wages for Unskilled Workers Ordinance, 1969 (W.P. Ord. XX of 1969)"
    citation := "Schedule, editorial footnotes 1 and 2 (amendment history)"
    pdfFile := unskilledWagesPdf
    pdfPage := 5
    verbatim := "Subs. By Act IX of 1993, s. 4 (w.e.f. 1-7-1992). | Subs. By Act VII of 2016, s. 2." }

def unskilledMinimumWageText : StatutoryText :=
  { act := "Minimum Wages for Unskilled Workers Ordinance, 1969 (W.P. Ord. XX of 1969)"
    citation := "Section 3 and Explanation"
    pdfFile := unskilledWagesPdf
    pdfPage := 4
    verbatim := "3. Minimum wages in commercial and industrial establishments. Every unskilled worker, other than an apprentice, employed in a commercial or industrial establishment situated in an area specified in column 1 of the Schedule, shall be paid wages at a rate not lower than the minimum wages per month specified against such area in column 2 of the Schedule: Provided that where an employer provides housing accommodation to a worker, he may deduct from the wages of such a worker, an amount not exceeding that specified in column 3 of the Schedule and where the employer provides a worker with transport to and from the place of work, he may deduct from the wages of such a worker an amount not exceeding that specified in column 4 of the Schedule. | (i) “month” means a normal working period of twenty-six days calculated at the rate of forty-eight hours of work per week; and" }

/-- Explanation (i) to s. 3: a "month" is 26 working days at 48 hours per week. -/
def wageMonthWorkingDays : Nat := 26
def wageMonthWeeklyHours : Nat := 48

/-- Column 1 of the Schedule. -/
inductive ScheduleArea where
  | karachiDistricts
  | industrialArea
  | otherAreas
  deriving Repr, DecidableEq

def unskilledScheduleText : StatutoryText :=
  { act := "Minimum Wages for Unskilled Workers Ordinance, 1969 (W.P. Ord. XX of 1969)"
    citation := "Schedule (s. 3) (Schedule subs. by Act IX of 1993, s. 4; bracketed column-2 wage entries subs. by Act VII of 2016, s. 2); Section 7"
    pdfFile := unskilledWagesPdf
    pdfPage := 5
    verbatim := "Karachi Districts 8000 pm (w.e.f. 1st July, 2012 till 30th June, 2013) Rs. 25/- p.m. Rs. 10/- p.m. | Industrial area 10000 pm (w.e.f. 1st July, 2013 till 30th June, 2014) Rs. 20/- p.m. Rs. 5/- p.m. | Other areas 12000 pm (w.e.f. 1st July, 2014 till 30th June, 2015) Rs. 13/- p.m. Rs. 2/- p.m. | 13000 pm (w.e.f. 1st July, 2015) | 7. Penalty. Any employer who contravenes any provisions of this Ordinance shall be punishable with simple imprisonment for a term which may extend to six months, or with fine which may extend to two thousand rupees, or with both." }

/-- Column 2 of the Schedule, for a date encoded `yyyymmdd`. The Schedule was substituted by
Act IX of 1993; the single bracketed column-2 entry, substituted by Act VII of 2016, is a time
series common to every area (the row alignment in the PDF is typographical). Dates before
1 July 2012 return `none` (the earlier column-2 entries are not reproduced in this PDF).

`some 13000` for every date from 1 July 2015 is the LAST entry printed in the PDF edition
"Updated till 15.12.2021" (it has no end date); for dates after 15.12.2021 the value is only
that open-ended printed entry carried forward, not a statement that no later rate was fixed. -/
def unskilledMinimumMonthlyWage (date : Nat) : Option Nat :=
  if date < 20120701 then none
  else if date < 20130701 then some 8000
  else if date < 20140701 then some 10000
  else if date < 20150701 then some 12000
  else some 13000

/-- Column 3: maximum monthly deduction (rupees) for housing accommodation. -/
def housingDeductionCap : ScheduleArea → Nat
  | .karachiDistricts => 25
  | .industrialArea => 20
  | .otherAreas => 13

/-- Column 4: maximum monthly deduction (rupees) for transport to and from work. -/
def transportDeductionCap : ScheduleArea → Nat
  | .karachiDistricts => 10
  | .industrialArea => 5
  | .otherAreas => 2

/-- Maximum total permitted deduction for the facilities actually provided. -/
def permittedDeductions (area : ScheduleArea) (housingProvided transportProvided : Bool) : Nat :=
  (if housingProvided then housingDeductionCap area else 0) +
    (if transportProvided then transportDeductionCap area else 0)

/-- Section 3: does a month's cash wage (after any housing/transport deductions) satisfy the
Ordinance? Apprentices are outside s. 3; dates outside the reproduced Schedule are not
assessed (`true`). PRECONDITION (not an argument): the worker is an unskilled worker employed in
a commercial or industrial establishment to which the Ordinance applies — s. 1(4)
(`unskilledApplicationText`) excludes persons in the service of Pakistan, the listed defence,
communications, transport, utility and hospital establishments, and notified public utility
services, and for those the function's answer has no statutory meaning. -/
def unskilledWageCompliant (area : ScheduleArea) (date : Nat) (apprentice : Bool)
    (housingProvided transportProvided : Bool) (cashPaidAfterDeductions : Nat) : Bool :=
  apprentice ||
    match unskilledMinimumMonthlyWage date with
    | none => true
    | some rate =>
      decide (rate ≤ cashPaidAfterDeductions + permittedDeductions area housingProvided transportProvided)

/-- Section 7 maxima: simple imprisonment (months) and fine (rupees). -/
def unskilledWagesMaxImprisonmentMonths : Nat := 6
def unskilledWagesMaxFine : Nat := 2000

/-- Column-2 boundaries as printed. The last conjunct is evaluated at 15 December 2021, the
date to which the cited PDF is updated. -/
theorem unskilled_schedule_rates :
    unskilledMinimumMonthlyWage 20120630 = none ∧
    unskilledMinimumMonthlyWage 20120701 = some 8000 ∧
    unskilledMinimumMonthlyWage 20130630 = some 8000 ∧
    unskilledMinimumMonthlyWage 20130701 = some 10000 ∧
    unskilledMinimumMonthlyWage 20140701 = some 12000 ∧
    unskilledMinimumMonthlyWage 20150630 = some 12000 ∧
    unskilledMinimumMonthlyWage 20150701 = some 13000 ∧
    unskilledMinimumMonthlyWage 20211215 = some 13000 := by
  decide

theorem unskilled_schedule_deductions :
    permittedDeductions .karachiDistricts true true = 35 ∧
    permittedDeductions .industrialArea true true = 25 ∧
    permittedDeductions .otherAreas true true = 15 ∧
    permittedDeductions .otherAreas false false = 0 := by
  decide

theorem unskilled_wage_cliffs :
    unskilledWageCompliant .karachiDistricts 20160101 false true true 12965 = true ∧
    unskilledWageCompliant .karachiDistricts 20160101 false true true 12964 = false ∧
    unskilledWageCompliant .otherAreas 20160101 false false false 13000 = true ∧
    unskilledWageCompliant .otherAreas 20160101 false false false 12999 = false ∧
    unskilledWageCompliant .otherAreas 20160101 true false false 0 = true ∧
    wageMonthWorkingDays = 26 ∧ wageMonthWeeklyHours = 48 ∧
    unskilledWagesMaxImprisonmentMonths = 6 ∧ unskilledWagesMaxFine = 2000 := by
  decide

/-- From 1 July 2015 (the final Schedule entry in the PDF edition updated till 15.12.2021),
every non-apprentice unskilled worker **employed in a commercial or industrial establishment
to which the Ordinance applies** must receive at least Rs. 13,000 per month counting permitted
deductions.

Scope limits: (i) the floor does not reach the s. 1(4) exclusions — persons in the service of
Pakistan; establishments, undertakings or installations relating to the defence services, civil
armed forces, postal, telegraph and telephone services, ports, railways, fire-fighting
services, electricity, gas, water-supply, public conservancy and hospitals; and establishments
notified as engaged in a public utility service — nor workers outside a "commercial
establishment" or "industrial establishment" as defined in s. 2; (ii) Rs. 13,000 is the floor
under THIS Ordinance as printed in the 2021 edition only: the theorem holds for every `date ≥
20150701` because the printed entry has no end date, and says nothing about rates fixed after
15.12.2021 or under any other (e.g. provincial) minimum-wage law. -/
theorem unskilled_wage_floor_from_july_2015 {area : ScheduleArea} {date : Nat}
    {housing transport : Bool} {paid : Nat} (hd : 20150701 ≤ date)
    (h : unskilledWageCompliant area date false housing transport paid = true) :
    13000 ≤ paid + permittedDeductions area housing transport := by
  have hr : unskilledMinimumMonthlyWage date = some 13000 := by
    unfold unskilledMinimumMonthlyWage
    rw [if_neg (fun h' => not_le_of_lt' h' (Nat.le_trans (by decide) hd)),
      if_neg (fun h' => not_le_of_lt' h' (Nat.le_trans (by decide) hd)),
      if_neg (fun h' => not_le_of_lt' h' (Nat.le_trans (by decide) hd)),
      if_neg (fun h' => not_le_of_lt' h' hd)]
  unfold unskilledWageCompliant at h
  rw [hr] at h
  exact of_decide_eq_true h

/-! ## Minimum Wages Ordinance, 1961 -/

def wagesBoardText : StatutoryText :=
  { act := "Minimum Wages Ordinance, 1961 (XXXIX of 1961)"
    citation := "Section 3(1)"
    pdfFile := minimumWagesPdf
    pdfPage := 3
    verbatim := "the Provincial Government shall establish a Minimum Wages Board for the Province consisting of the following four members to be appointed by it, namely:— (a) the Chairman of the Board ; (b) one independent member ; (c) one member to represent the employers of the Province ; and (d) one member to represent the workers of the Province ;" }

def wagesBoardIndustryMembersText : StatutoryText :=
  { act := "Minimum Wages Ordinance, 1961 (XXXIX of 1961)"
    citation := "Section 3(1) proviso"
    pdfFile := minimumWagesPdf
    pdfPage := 4
    verbatim := "Provided that for the purpose of discharging the function of a Board specified in section 5 the following two more members appointed by the Provincial Government shall be added, namely :— (i) one member to represent the employers connected with the industry concerned ; and (ii) one member to represent the workers engaged in such industry." }

/-- Members of a Minimum Wages Board. -/
structure BoardComposition where
  chairman : Nat
  independent : Nat
  provincialEmployers : Nat
  provincialWorkers : Nat
  industryEmployers : Nat
  industryWorkers : Nat
  deriving Repr, DecidableEq

/-- Section 3(1): the statutory composition: four members, plus one employers' and one
workers' member of the industry concerned when acting under s. 5. -/
def statutoryBoard (industrySpecificFunction : Bool) : BoardComposition :=
  { chairman := 1, independent := 1, provincialEmployers := 1, provincialWorkers := 1,
    industryEmployers := if industrySpecificFunction then 1 else 0,
    industryWorkers := if industrySpecificFunction then 1 else 0 }

def BoardComposition.size (b : BoardComposition) : Nat :=
  b.chairman + b.independent + b.provincialEmployers + b.provincialWorkers +
    b.industryEmployers + b.industryWorkers

theorem board_sizes :
    (statutoryBoard false).size = 4 ∧ (statutoryBoard true).size = 6 := by
  decide

/-- Employers' and workers' representation on the statutory Board is always equal. -/
theorem board_employer_worker_parity (b : Bool) :
    (statutoryBoard b).provincialEmployers + (statutoryBoard b).industryEmployers =
      (statutoryBoard b).provincialWorkers + (statutoryBoard b).industryWorkers := by
  cases b <;> rfl

def referBackText : StatutoryText :=
  { act := "Minimum Wages Ordinance, 1961 (XXXIX of 1961)"
    citation := "Section 6(1)(b)"
    pdfFile := minimumWagesPdf
    pdfPage := 5
    verbatim := "(b) if it considers that the recommendation is not in any respect, equitable to the employers or the workers, within thirty days of such receipt, refer it back to the Board for reconsideration" }

/-- Section 6(1)(b): the Provincial Government may refer a recommendation back to the Board
within thirty days of receipt. -/
def referBackInTime (daysSinceReceipt : Nat) : Bool := decide (daysSinceReceipt ≤ 30)

def periodicalReviewText : StatutoryText :=
  { act := "Minimum Wages Ordinance, 1961 (XXXIX of 1961)"
    citation := "Section 7(1) proviso"
    pdfFile := minimumWagesPdf
    pdfPage := 6
    verbatim := "Provided that no recommendation shall be reviewed earlier than one year from the date on which it was made, unless the special circumstances of a case so required, and later than three years from such date." }

/-- Section 7(1) proviso: a review `monthsSinceRecommendation` after the recommendation
may not be earlier than one year (unless special circumstances so require) nor later than
three years. -/
def reviewTimingPermitted (monthsSinceRecommendation : Nat) (specialCircumstances : Bool) :
    Bool :=
  (decide (12 ≤ monthsSinceRecommendation) || specialCircumstances) &&
    decide (monthsSinceRecommendation ≤ 36)

theorem review_no_later_than_three_years {m : Nat} {s : Bool}
    (h : reviewTimingPermitted m s = true) : m ≤ 36 :=
  of_decide_eq_true (band_right h)

theorem review_window :
    reviewTimingPermitted 11 false = false ∧ reviewTimingPermitted 11 true = true ∧
    reviewTimingPermitted 12 false = true ∧ reviewTimingPermitted 36 false = true ∧
    reviewTimingPermitted 37 false = false ∧ reviewTimingPermitted 37 true = false ∧
    referBackInTime 30 = true ∧ referBackInTime 31 = false := by
  decide

def underpaymentPenaltyText : StatutoryText :=
  { act := "Minimum Wages Ordinance, 1961 (XXXIX of 1961)"
    citation := "Section 9(3) & Section 12(3)"
    pdfFile := minimumWagesPdf
    pdfPage := 7
    verbatim := "(3) Any employer who contravenes the provisions of this section shall be punishable with imprisonment for a term which may extend to six months or with fine which may extend to five hundred rupees or with both, and if the Court trying such contravention by order so directs, shall also pay to the worker concerned such sum as may be specified in the order to represent the difference between the amount actually paid to such worker and the amount which would have been paid to him had there been no such contravention. | shall be punishable with fine which may extend to five hundred rupees." }

/-- Section 9(3): maxima for paying below the declared minimum rate (months, rupees). -/
def underpaymentMaxImprisonmentMonths : Nat := 6
def underpaymentMaxFine : Nat := 500

/-- Section 9(3): the difference the Court may order paid to the worker (if it so directs). -/
def underpaymentDifference (amountDue amountPaid : Nat) : Nat := amountDue - amountPaid

/-- Section 12(3): maximum fine for non-compliance with a Board's direction or obstruction. -/
def boardObstructionMaxFine : Nat := 500

def rulesPenaltyText : StatutoryText :=
  { act := "Minimum Wages Ordinance, 1961 (XXXIX of 1961)"
    citation := "Section 17(3)"
    pdfFile := minimumWagesPdf
    pdfPage := 8
    verbatim := "(3) Rules made under this section may provide that any contravention thereof shall be punishable with fine not exceeding five hundred rupees." }

/-- Section 17(3): maximum fine that rules may prescribe. -/
def rulesContraventionMaxFine : Nat := 500

theorem minimum_wages_1961_penalties :
    underpaymentMaxImprisonmentMonths = 6 ∧ underpaymentMaxFine = 500 ∧
    boardObstructionMaxFine = 500 ∧ rulesContraventionMaxFine = 500 ∧
    underpaymentDifference 13000 12000 = 1000 ∧ underpaymentDifference 13000 14000 = 0 := by
  decide

end Statutes.IndustrialAndWages
