import Statutes.Source

/-! # Transport, mining and public-safety statutes

Governance compositions, quorums, terms, age and working-hour limits, statutory clocks and
penalty ceilings from seven federal statutes, each anchored to the cited page of its
official PDF:

* Pakistan Civil Aviation Act, 2023 (XLIX of 2023);
* Pakistan Airports Authority Act, 2023 (XLV of 2023), as amended by Act XLII of 2026;
* Pakistan Air Safety Investigation Act, 2023 (L of 2023);
* Railways Act, 1890 (IX of 1890);
* Mines Act, 1923 (IV of 1923);
* Explosives Act, 1884 (IV of 1884), as amended by Act XVII of 2025;
* Pakistan Arms Ordinance, 1965 (W.P. Ordinance XX of 1965).

The Arms Ordinance is a West Pakistan provincial Ordinance: the Governor of West Pakistan
promulgated it under Article 79 of the 1962 Constitution, and its s. 1(2) as printed says it
"extends to the whole of Pakistan except the Tribal Areas" (p. 3). Its present territorial
reach and any later provincial amendments or adaptations are outside this model.

Conventions. Day and month clocks take whole elapsed days or months; ages are completed
years; hours are whole hours unless a definition says minutes. A rule models only the
quoted words, not rules, regulations, exemption orders or other laws.

Primary-source findings that differ from common secondary summaries:
* The Air Safety Investigation Act fixes no 30-day preliminary-report or 12-month
  final-report deadline. The clocks modelled here are 45 days for comments on a draft
  final report (s. 15(4)), 90 days for a response to findings (s. 17(1)), 24 hours for
  mandatory occurrence notification (s. 20(1)) and the direct 24-hour notification duty of
  pilots, airport operators and air traffic control (s. 6(1)). The list is not exhaustive:
  s. 3(1) also says "as soon as may be" (with a six-month outer limit) and s. 35(2) requires
  the annual report by the last Friday of the following January. The 45-day, 90-day and
  24-hour tests are ceilings only, not complete tests of lawfulness.
* Railways Act ss. 71A–71H (railway servants' hours of employment) are omitted in the
  cited edition, so the Act sets no weekly hour cap for railway servants.
* Mines Act s. 22B caps above-ground work at eight hours a day, not ten. Ten hours is
  only the s. 25(3)–(4) exemption ceiling. Section 25A as printed says "forty-night
  hours"; read with s. 22B, the weekly threshold is modelled as 48. A "week" runs from
  midnight on Saturday night to the next Saturday midnight (s. 3(l)), and hours a relay
  worker works after midnight count towards the previous day (s. 22D).
* Explosives Act s. 13 is a power of arrest without warrant, not a penalty provision.
-/

namespace Statutes.TransportAndSafety

private def caaPdf : String :=
  "pdfs/administrator6fa779b323edea8004e21ad2bdf6edce-e99401bd7986.pdf"

private def paaPdf : String :=
  "pdfs/administrator064916083ef86b3f0532df449713808a-a9274080faaa.pdf"

private def asiPdf : String :=
  "pdfs/administrator5afa54cfe5116abda27490c525c07ecc-9ea6c3cf95ba.pdf"

private def railwaysPdf : String :=
  "pdfs/administrator2ee5578ca7f0081f5d589a84de29b868-482766df8be6.pdf"

private def minesPdf : String :=
  "pdfs/administratordf20c39174d64c9b1cf2340693bace92-205483f47507.pdf"

private def explosivesPdf : String :=
  "pdfs/administrator2f1da8cc107ec077896ca6fc93905fb3-02f7344861e7.pdf"

private def armsPdf : String :=
  "pdfs/administrator2701799c7e89322eccef4e176dc98764-0f40c356e8fb.pdf"

/-! ## Shared vocabulary -/

/-- Maximum imprisonment. `term` covers "imprisonment" and "imprisonment of either
description"; `simple` is used only where the statute says simple imprisonment.

`life` is an ordering sentinel. `prisonAtLeast n` is true and `prisonAtMost n` is false
for every finite `n`, so `prisonAtLeast 1000` says only that life outranks every stated
term. It does not equate life with any number of months, and the Pakistan Penal Code s. 57
rule of reckoning life as twenty-five years when computing fractions is not applied. -/
inductive PrisonCeiling where
  | none
  | simple (months : Nat)
  | term (months : Nat)
  | life
  deriving Repr

/-- `unlimited` is a bare "or with fine" with no stated maximum. -/
inductive FineCeiling where
  | none
  | unlimited
  | rupees (amount : Nat)
  deriving Repr

structure PenaltyCeiling where
  prison : PrisonCeiling
  fine : FineCeiling
  deriving Repr

/-- Whether the maximum imprisonment is at least `months`. -/
def PenaltyCeiling.prisonAtLeast (months : Nat) (p : PenaltyCeiling) : Bool :=
  match p.prison with
  | .none => false
  | .simple m => decide (months ≤ m)
  | .term m => decide (months ≤ m)
  | .life => true

/-- Whether the maximum imprisonment is finite and at most `months`. -/
def PenaltyCeiling.prisonAtMost (months : Nat) (p : PenaltyCeiling) : Bool :=
  match p.prison with
  | .none => true
  | .simple m => decide (m ≤ months)
  | .term m => decide (m ≤ months)
  | .life => false

/-- Whether the maximum fine is a stated amount of at most `rupees` (or no fine). -/
def PenaltyCeiling.fineAtMost (rupees : Nat) (p : PenaltyCeiling) : Bool :=
  match p.fine with
  | .none => true
  | .unlimited => false
  | .rupees r => decide (r ≤ rupees)

/-- The stated maximum fine, or 0 where the fine is absent or unlimited. -/
def PenaltyCeiling.statedFine (p : PenaltyCeiling) : Nat :=
  match p.fine with
  | .rupees r => r
  | _ => 0

private theorem band_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => nomatch h

private theorem band_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | _, true, _ => rfl
  | true, false, h => nomatch h
  | false, false, h => nomatch h

/-! ## Pakistan Civil Aviation Act, 2023 -/

def caaBoardCompositionText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 6(1)"
    pdfFile := caaPdf
    pdfPage := 16
    verbatim := "(a) The Secretary, who shall also be the Chairperson of the Board; (b) The Vice Chief of Air Staff, Pakistan Air Force; (c) The Director General; | (f) Not more than four private members, appointed by the Prime Minister in such manner as may be prescribed by the rules" }

/-- Ex officio seats: clauses (a)–(e), the Finance and Planning seats counting once each
whether held by the Secretary or by a nominee. -/
def caaBoardExOfficioSeats : Nat := 5

/-- Clause (f) permits zero to four private members. -/
def caaBoardPrivateMembersLawful (privateMembers : Nat) : Bool := decide (privateMembers ≤ 4)

def caaBoardSize (privateMembers : Nat) : Nat := caaBoardExOfficioSeats + privateMembers

theorem caa_board_size_bounds (privateMembers : Nat)
    (h : caaBoardPrivateMembersLawful privateMembers = true) :
    5 ≤ caaBoardSize privateMembers ∧ caaBoardSize privateMembers ≤ 9 :=
  ⟨Nat.le_add_right 5 privateMembers, Nat.add_le_add_left (of_decide_eq_true h) 5⟩

def caaBoardSecretaryTermText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 6(2)"
    pdfFile := caaPdf
    pdfPage := 17
    verbatim := "The Board may appoint a senior officer of the Authority as the Secretary of the Board for a term of three years from the date of assumption of office, which the Board may extend for two other similar terms." }

/-- One three-year term plus up to two further three-year terms. -/
def caaBoardSecretaryMaxYears : Nat := 3 + 2 * 3

def caaPrivateMemberAgeText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 6(3)(b)"
    pdfFile := caaPdf
    pdfPage := 17
    verbatim := "A person shall be disqualified for being appointed as a private member if he— | (b) has not attained the age of forty years;" }

/-- Only the age disqualification; clauses (a) and (c)–(h) are separate. -/
def caaPrivateMemberAgeQualified (ageYears : Nat) : Bool := decide (40 ≤ ageYears)

def caaPrivateMemberAbsenceText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 6(4)(c); Section 6(5)"
    pdfFile := caaPdf
    pdfPage := 17
    verbatim := "(c) without leave of absence, absents himself from three consecutive meetings of the Board; | shall be eligible for reappointment for one similar term." }

/-- Ground for removal after a hearing. The Act never states the private members' term,
although s. 6(5) permits reappointment for "one similar term". -/
def caaPrivateMemberRemovableForAbsence (consecutiveMeetingsMissedWithoutLeave : Nat) : Bool :=
  decide (3 ≤ consecutiveMeetingsMissedWithoutLeave)

theorem caa_board_member_boundaries :
    caaBoardSecretaryMaxYears = 9 ∧
    caaPrivateMemberAgeQualified 39 = false ∧ caaPrivateMemberAgeQualified 40 = true ∧
    caaPrivateMemberRemovableForAbsence 2 = false ∧
    caaPrivateMemberRemovableForAbsence 3 = true ∧
    caaBoardPrivateMembersLawful 4 = true ∧ caaBoardPrivateMembersLawful 5 = false := by
  decide +kernel

def caaBoardMeetingFrequencyText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 7(1)"
    pdfFile := caaPdf
    pdfPage := 17
    verbatim := "The Board shall meet at least once in a quarter and at such other times and places as the Chairperson may direct." }

/-- Meetings held in each quarter of a year; every quarter needs at least one. -/
def caaBoardMeetingsSufficient (q1 q2 q3 q4 : Nat) : Bool :=
  decide (1 ≤ q1) && decide (1 ≤ q2) && decide (1 ≤ q3) && decide (1 ≤ q4)

def caaBoardQuorumText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 7(3)"
    pdfFile := caaPdf
    pdfPage := 18
    verbatim := "The Chairperson or, in his absence, a member authorized by him in this behalf and three other members including one private member shall constitute a quorum for a meeting of the Board." }

/-- `presiding`: the Chairperson, or in his absence an authorized member, is present.
`legallyCountedOthers`: other members counted as present for quorum. Under s. 13(4) a
member who has disclosed an interest and abstains or withdraws in respect of the matter is
still treated as present, so callers include such members in this count.
`privateAmongOtherMembers`: at least one of those other members is a private member. In
"three other members including one private member" the private member is one of the three
others, so a private member presiding under an authorization does not by himself satisfy
the requirement. -/
def caaBoardQuorum (presiding : Bool) (legallyCountedOthers : Nat)
    (privateAmongOtherMembers : Bool) : Bool :=
  presiding && decide (3 ≤ legallyCountedOthers) && privateAmongOtherMembers

theorem caa_quorum_needs_four_members (presiding : Bool) (legallyCountedOthers : Nat)
    (privateAmongOtherMembers : Bool)
    (h : caaBoardQuorum presiding legallyCountedOthers privateAmongOtherMembers = true) :
    4 ≤ 1 + legallyCountedOthers ∧ privateAmongOtherMembers = true :=
  ⟨by
    have h3 : 3 ≤ legallyCountedOthers := of_decide_eq_true (band_right (band_left h))
    rw [Nat.add_comm]
    exact Nat.succ_le_succ h3,
   band_right h⟩

theorem caa_quorum_boundaries :
    caaBoardQuorum true 3 true = true ∧ caaBoardQuorum true 3 false = false ∧
    caaBoardQuorum true 2 true = false ∧ caaBoardQuorum false 8 true = false ∧
    caaBoardMeetingsSufficient 1 1 1 1 = true ∧ caaBoardMeetingsSufficient 3 0 2 1 = false := by
  decide +kernel

def caaConflictQuorumText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 13(4)"
    pdfFile := caaPdf
    pdfPage := 21
    verbatim := "(4) For the purpose of determining whether there is a quorum where a member abstains from meeting in terms of this section, that member shall be treated as being present at that meeting notwithstanding that he cannot vote or has withdrawn from the meeting in respect of the matter in question." }

/-- Members counted for quorum: those attending plus those who abstain or withdraw under
s. 13(3), whom s. 13(4) treats as present. -/
def caaQuorumCount (attendingOthers abstainingOrWithdrawnOthers : Nat) : Nat :=
  attendingOthers + abstainingOrWithdrawnOthers

/-- Two members attending and one conflicted member who has withdrawn still make three
other members for quorum. -/
theorem caa_conflicted_member_counts_for_quorum :
    caaBoardQuorum true (caaQuorumCount 2 1) true = true ∧
    caaBoardQuorum true (caaQuorumCount 2 0) true = false := by
  decide +kernel

def caaBoardDecisionText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 7(4)"
    pdfFile := caaPdf
    pdfPage := 18
    verbatim := "A decision at a meeting of the Board shall be adopted by a simple majority of the members present and voting except that in the case of an equality of votes the Chairperson or the member presiding the meeting shall have a casting vote in addition to his original vote." }

/-- Votes cast for and against by members present and voting; on a tie the presiding
member's casting vote decides. -/
def caaBoardMotionCarried (votesFor votesAgainst : Nat) (castingVoteFor : Bool) : Bool :=
  decide (votesAgainst < votesFor) || (decide (votesFor = votesAgainst) && castingVoteFor)

theorem caa_board_vote_boundaries :
    caaBoardMotionCarried 4 3 false = true ∧ caaBoardMotionCarried 3 3 true = true ∧
    caaBoardMotionCarried 3 3 false = false ∧ caaBoardMotionCarried 3 4 true = false := by
  decide +kernel

def caaDirectorGeneralText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 10(1)"
    pdfFile := caaPdf
    pdfPage := 19
    verbatim := "(a) an officer in the service of Pakistan, (b) an officer of the Authority, or (c) any other person having an experience of ten years in Civil Aviation or regulatory enforcement as the Director General for a term of three years from the date of assumption of office and where the Prime Minister considers it so appropriate, he may extend the term of the Director General for a period not exceeding two years" }

inductive CaaDgCandidate where
  | serviceOfPakistanOfficer
  | authorityOfficer
  | otherPerson
  deriving Repr

/-- The ten-year experience requirement is attached to clause (c) only. -/
def caaDgEligible (candidate : CaaDgCandidate) (relevantExperienceYears : Nat) : Bool :=
  match candidate with
  | .otherPerson => decide (10 ≤ relevantExperienceYears)
  | _ => true

/-- The section repeats the extension clause verbatim; it is read as one extension power. -/
def caaDgExtensionLawful (extensionYears : Nat) : Bool := decide (extensionYears ≤ 2)

def caaDgTenureYears (extensionYears : Nat) : Nat := 3 + extensionYears

theorem caa_dg_tenure_at_most_five (extensionYears : Nat)
    (h : caaDgExtensionLawful extensionYears = true) : caaDgTenureYears extensionYears ≤ 5 :=
  Nat.add_le_add_left (of_decide_eq_true h) 3

def caaActingDgText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 10(5)"
    pdfFile := caaPdf
    pdfPage := 20
    verbatim := "In the absence or inability of the Director General to perform his functions, the Chairperson may appoint a senior officer of the Authority to discharge the functions and exercise the powers of the Director General or inability for a term which shall not exceed ninety days." }

def caaActingDgTermLawful (days : Nat) : Bool := decide (days ≤ 90)

theorem caa_dg_boundaries :
    caaDgEligible .otherPerson 9 = false ∧ caaDgEligible .otherPerson 10 = true ∧
    caaDgEligible .authorityOfficer 0 = true ∧
    caaDgExtensionLawful 2 = true ∧ caaDgExtensionLawful 3 = false ∧
    caaActingDgTermLawful 90 = true ∧ caaActingDgTermLawful 91 = false := by
  decide +kernel

def caaInitialLicencePeriodText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 65(2)"
    pdfFile := caaPdf
    pdfPage := 42
    verbatim := "Notwithstanding the provisions of sub-section (1), a licensing authority may, for the reasons to be recorded, grant a licence for an initial period of not less than five years." }

/-- A fixed-period air service licence under s. 65(2); the default under s. 65(1) is a
licence valid until revoked. -/
def caaFixedInitialLicencePeriodLawful (years : Nat) : Bool := decide (5 ≤ years)

def caaLicenceRenewalText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 66(1), (3)"
    pdfFile := caaPdf
    pdfPage := 43
    verbatim := "An application for renewal of an air service licence shall be submitted to the Director General not less than sixty days prior to the date of its expiry. | As soon as may be, but not later than thirty days of its receipt, the Director General shall make a determination as to whether the application is complete" }

/-- Subject to the s. 66(7)(a) power to take an application at any time before expiry. -/
def caaRenewalApplicationTimely (daysBeforeExpiry : Nat) : Bool := decide (60 ≤ daysBeforeExpiry)

def caaRenewalCompletenessDeterminationTimely (daysSinceReceipt : Nat) : Bool :=
  decide (daysSinceReceipt ≤ 30)

theorem caa_licence_clocks :
    caaFixedInitialLicencePeriodLawful 4 = false ∧ caaFixedInitialLicencePeriodLawful 5 = true ∧
    caaRenewalApplicationTimely 60 = true ∧ caaRenewalApplicationTimely 59 = false ∧
    caaRenewalCompletenessDeterminationTimely 30 = true ∧
    caaRenewalCompletenessDeterminationTimely 31 = false := by
  decide +kernel

/-- Days allowed to file an appeal from receipt of the decision, and days allowed to
decide it from receipt of the appeal. -/
structure AppealClock where
  filingDays : Nat
  decisionDays : Nat
  deriving Repr

/-- Filing is timely within the window or where the appellate authority condones delay. -/
def AppealClock.filingTimely (c : AppealClock) (daysSinceReceipt : Nat) (condoned : Bool) :
    Bool :=
  decide (daysSinceReceipt ≤ c.filingDays) || condoned

def caaInspectorAppealText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 109(2)(a), (3), (5)"
    pdfFile := caaPdf
    pdfPage := 70
    verbatim := "(a) it is filed within thirty days of the receipt of the decision; | The Director General shall not later than thirty days of the receipt of the appeal, either confirm, vary or set aside the decision appealed against | the Director General may on good cause shown condone the limitation of filing the appeal" }

/-- Appeal to the Director General against an inspector or authorized person. -/
def caaInspectorAppealClock : AppealClock := ⟨30, 30⟩

def caaMedicalAppealText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 110(2)(a), (3)"
    pdfFile := caaPdf
    pdfPage := 71
    verbatim := "(a) it is filed within thirty days of the receipt of the decision; | Every appeal shall be considered and decided by the Director General within thirty days of its receipt assisted by at least two medical practitioners appointed by the Secretary, one of whom shall have appropriate experience in aviation medicine." }

/-- Appeal to the Director General against a medical assessor. -/
def caaMedicalAppealClock : AppealClock := ⟨30, 30⟩

/-- At least two appointed practitioners, at least one experienced in aviation medicine. -/
def caaMedicalAppealPanelLawful (practitioners aviationMedicineExperts : Nat) : Bool :=
  decide (2 ≤ practitioners) && decide (1 ≤ aviationMedicineExperts) &&
    decide (aviationMedicineExperts ≤ practitioners)

def caaSecretaryAppealText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 111(1)(g), (2)(a), (3)"
    pdfFile := caaPdf
    pdfPage := 72
    verbatim := "(g) an appeal under section 109 or 110; | (a) it is filed within thirty days of the receipt of the decision; | The Secretary shall not later than sixty days of the receipt of the appeal, either confirm, vary or set aside the decision appealed against" }

/-- Appeal to the Secretary against orders of the Director General. -/
def caaSecretaryAppealClock : AppealClock := ⟨30, 60⟩

/-- Sum of the statutory filing and decision windows from receipt of an inspector's
decision to the Secretary's decision on a second appeal, with each window used in full and
no delay condoned. The sum assumes each decision is served and received the day it is made:
the second appeal's thirty days run from receipt of the Director General's decision
(s. 111(2)(a)), so any gap before receipt adds to the real elapsed time. -/
def caaTwoTierAppealMaxDays : Nat :=
  caaInspectorAppealClock.filingDays + caaInspectorAppealClock.decisionDays +
    caaSecretaryAppealClock.filingDays + caaSecretaryAppealClock.decisionDays

theorem caa_appeal_clocks :
    caaInspectorAppealClock.filingTimely 30 false = true ∧
    caaInspectorAppealClock.filingTimely 31 false = false ∧
    caaInspectorAppealClock.filingTimely 31 true = true ∧
    caaMedicalAppealClock.decisionDays = 30 ∧ caaSecretaryAppealClock.decisionDays = 60 ∧
    caaMedicalAppealPanelLawful 2 1 = true ∧ caaMedicalAppealPanelLawful 1 1 = false ∧
    caaMedicalAppealPanelLawful 3 0 = false ∧
    caaTwoTierAppealMaxDays = 150 := by
  decide +kernel

/-! ### Civil Aviation offences (Chapter XIV) -/

def caaControlledAirspaceText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 113"
    pdfFile := caaPdf
    pdfPage := 73
    verbatim := "shall be punished with imprisonment for a term which may extend to six months, or a fine which may extend to one hundred thousand rupees, or with both." }

def caaControlledAirspaceCeiling : PenaltyCeiling := ⟨.term 6, .rupees 100000⟩

def caaEndangeringByHolderText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 114"
    pdfFile := caaPdf
    pdfPage := 73
    verbatim := "shall be punished with imprisonment for a term which may extend to one year, or with fine which may extend to five hundred thousand rupees, or with both." }

def caaEndangeringByHolderCeiling : PenaltyCeiling := ⟨.term 12, .rupees 500000⟩

def caaActingWithoutDocumentText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 115"
    pdfFile := caaPdf
    pdfPage := 73
    verbatim := "without holding a valid aviation document, shall be punished with simple imprisonment for a term which may extend to one month or with fine which may extend to five hundred thousand rupees, or with both." }

def caaActingWithoutDocumentCeiling : PenaltyCeiling := ⟨.simple 1, .rupees 500000⟩

def caaOnboardViolenceText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 116"
    pdfFile := caaPdf
    pdfPage := 73
    verbatim := "shall be punished with imprisonment for a term which may extend to five years, or with fine which may extend to five hundred thousand rupees, or with both." }

def caaOnboardViolenceCeiling : PenaltyCeiling := ⟨.term 60, .rupees 500000⟩

def caaDisorderlyConductText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 117"
    pdfFile := caaPdf
    pdfPage := 73
    verbatim := "Whoever being on board an aircraft presents disorderly or indecent conduct, or is in a state of intoxication, shall be punished with imprisonment for a term which may extend to three years, or with fine which may extend to one hundred thousand rupees, or with both." }

def caaDisorderlyConductCeiling : PenaltyCeiling := ⟨.term 36, .rupees 100000⟩

def caaFlightInterruptionText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 118"
    pdfFile := caaPdf
    pdfPage := 74
    verbatim := "shall be punished with imprisonment of either description for a term which may extend to seven years, or with fine which may extend to five hundred thousand rupees, or with both." }

def caaFlightInterruptionCeiling : PenaltyCeiling := ⟨.term 84, .rupees 500000⟩

def caaDestroyingAircraftText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 119"
    pdfFile := caaPdf
    pdfPage := 74
    verbatim := "shall be punished with imprisonment of either description for a term which may extend to fifteen years or with fine which may extend to one million rupees, or with both." }

def caaDestroyingAircraftCeiling : PenaltyCeiling := ⟨.term 180, .rupees 1000000⟩

def caaCargoInterferenceText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 120"
    pdfFile := caaPdf
    pdfPage := 74
    verbatim := "intended addressee or recipient thereof; shall be punished with imprisonment for a term which may extend to three years, or with fine which may extend to one hundred thousand rupees, or with both." }

def caaCargoInterferenceCeiling : PenaltyCeiling := ⟨.term 36, .rupees 100000⟩

def caaHeightDirectionText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 121(1)"
    pdfFile := caaPdf
    pdfPage := 74
    verbatim := "Whoever willfully or negligently fails to comply with any direction contained in a notification issued under section 79, shall be punished with imprisonment for a term which may extend to one year or with fine which may extend to one million rupees, or with both." }

def caaHeightDirectionCeiling : PenaltyCeiling := ⟨.term 12, .rupees 1000000⟩

def caaFailureToDemolishText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 121(2)"
    pdfFile := caaPdf
    pdfPage := 74
    verbatim := "shall be punished with imprisonment for a term which may extend to three years, or with fine which may extend to two million rupees, or with both." }

def caaFailureToDemolishCeiling : PenaltyCeiling := ⟨.term 36, .rupees 2000000⟩

def caaDangerousFlyingText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 122"
    pdfFile := caaPdf
    pdfPage := 75
    verbatim := "shall be punished with imprisonment for a term which may extend to six month, or with a fine which may extend to one million rupees, or with both." }

def caaDangerousFlyingCeiling : PenaltyCeiling := ⟨.term 6, .rupees 1000000⟩

def caaRuleContraventionText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 123"
    pdfFile := caaPdf
    pdfPage := 75
    verbatim := "a person contravening that rule or regulation shall be punished with simple imprisonment for a term which may extend to three months or fine which may extend to one hundred thousand rupees, or with both." }

def caaRuleContraventionCeiling : PenaltyCeiling := ⟨.simple 3, .rupees 100000⟩

/-- The Chapter XIV offences with stated ceilings (s. 121 split by sub-section). -/
inductive CaaOffence where
  | s113 | s114 | s115 | s116 | s117 | s118 | s119 | s120 | s121_1 | s121_2 | s122 | s123
  deriving Repr

def caaOffenceCeiling : CaaOffence → PenaltyCeiling
  | .s113 => caaControlledAirspaceCeiling
  | .s114 => caaEndangeringByHolderCeiling
  | .s115 => caaActingWithoutDocumentCeiling
  | .s116 => caaOnboardViolenceCeiling
  | .s117 => caaDisorderlyConductCeiling
  | .s118 => caaFlightInterruptionCeiling
  | .s119 => caaDestroyingAircraftCeiling
  | .s120 => caaCargoInterferenceCeiling
  | .s121_1 => caaHeightDirectionCeiling
  | .s121_2 => caaFailureToDemolishCeiling
  | .s122 => caaDangerousFlyingCeiling
  | .s123 => caaRuleContraventionCeiling

def caaBailableText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 132"
    pdfFile := caaPdf
    pdfPage := 76
    verbatim := "All offences under this Act except the offences under section 116, 118, 119 and 121 shall be bailable." }

/-- Whether s. 132 expressly declares the offence bailable. Section 132 declares every
offence bailable except those under ss. 116, 118, 119 and 121; it does not expressly declare
the excepted offences non-bailable. A `false` here means only "not expressly bailable under
this Act"; how the Code of Criminal Procedure s. 4(1)(b) and Schedule II classify the excepted
offences is outside this model. -/
def caaOffenceExpresslyBailableUnderAct : CaaOffence → Bool
  | .s116 | .s118 | .s119 | .s121_1 | .s121_2 => false
  | _ => true

def caaSummaryTrialText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 133"
    pdfFile := caaPdf
    pdfPage := 77
    verbatim := "A Magistrate of the first class may try any offence other than an offence under section 116, 117, 118 or 119 in a summary manner and may impose any amount of fine under this Act." }

def caaOffenceSummarilyTriable : CaaOffence → Bool
  | .s116 | .s117 | .s118 | .s119 => false
  | _ => true

theorem caa_offence_ceiling_bounds (o : CaaOffence) :
    (caaOffenceCeiling o).prisonAtMost 180 = true ∧
    (caaOffenceCeiling o).fineAtMost 2000000 = true := by
  cases o <;> decide +kernel

/-- Every offence excepted from the s. 132 bail clause carries a maximum of at least one
year's imprisonment. -/
theorem caa_bail_excepted_offences_carry_a_year (o : CaaOffence) :
    caaOffenceExpresslyBailableUnderAct o = false →
      (caaOffenceCeiling o).prisonAtLeast 12 = true := by
  cases o <;> decide +kernel

/-- Every offence excluded from summary trial under s. 133 is also excepted from the s. 132
bail clause, except the s. 117 offence. The converse fails: s. 121 is excepted from the
bail clause but may be tried summarily. -/
theorem caa_summary_exclusions_vs_bail :
    (∀ o : CaaOffence, caaOffenceSummarilyTriable o = false →
      caaOffenceExpresslyBailableUnderAct o = false ∨ o = .s117) ∧
    caaOffenceSummarilyTriable .s117 = false ∧ caaOffenceExpresslyBailableUnderAct .s117 = true ∧
    caaOffenceSummarilyTriable .s121_1 = true ∧
    caaOffenceExpresslyBailableUnderAct .s121_1 = false :=
  ⟨fun o h => by
    cases o
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact absurd h (by decide),
   rfl, rfl, rfl, rfl⟩

def caaRuleAdministrativePenaltyText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 125(2)"
    pdfFile := caaPdf
    pdfPage := 75
    verbatim := "a person contravening that rule or regulation shall pay a fine which may extend to one hundred thousand rupees and if the contravention continues after the conviction, with an additional fine which may extend to ten thousand rupees for every day during which such contravention continues." }

/-- Maximum for a rule-based administrative contravention continuing for the given days
after conviction. -/
def caaRuleAdministrativePenaltyCap (daysContinuedAfterConviction : Nat) : Nat :=
  100000 + 10000 * daysContinuedAfterConviction

def caaCompoundingText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023 (XLIX of 2023)"
    citation := "Section 134(1)–(2)"
    pdfFile := caaPdf
    pdfPage := 77
    verbatim := "the Director General may, at any stage, compound any offence under this Act other than the offence under section 116, 118 or 119, provided that the persons accused of the offence deposits such sum of money to the fund of the Authority as may be agreed to by the Director General as penalty which shall in no case be less than fifty thousand rupees or half of the maximum fine provided for that offence under this Act whichsoever amount is higher. | An offence under this Act shall not be compoundable if the accused has previously been convicted under the Act or his previous offence has been compounded by the Director General." }

def caaOffenceCompoundable (o : CaaOffence) (priorConvictionOrCompounding : Bool) : Bool :=
  (match o with
    | .s116 | .s118 | .s119 => false
    | _ => true) && !priorConvictionOrCompounding

/-- Whole rupees needed for "half of the maximum fine": half rounded up, so an odd maximum
of 100,001 needs 50,001, not the 50,000 that floor division would give. -/
def halfInWholeRupees (maximumFine : Nat) : Nat := (maximumFine + 1) / 2

/-- Statutory floor of the compounding deposit, whichever is higher. -/
def caaCompoundingMinimum (maximumFine : Nat) : Nat := max 50000 (halfInWholeRupees maximumFine)

/-- The s. 134(1) floor for a proposed deposit, stated exactly: at least fifty thousand
rupees and at least half the maximum fine (`maximumFine ≤ 2 * deposit`). -/
def caaCompoundingDepositMeetsFloor (maximumFine deposit : Nat) : Bool :=
  decide (50000 ≤ deposit) && decide (maximumFine ≤ 2 * deposit)

private theorem div_go_fuel_irrel (k : Nat) (hk : 0 < k) :
    ∀ f1 f2 a b (ha : a < f1) (hb : b < f2), a = b →
      Nat.div.go k hk f1 a ha = Nat.div.go k hk f2 b hb := by
  intro f1
  induction f1 with
  | zero => intro f2 a b ha; exact absurd ha (Nat.not_lt_zero a)
  | succ f1 ih =>
    intro f2 a b ha hb hab
    cases f2 with
    | zero => exact absurd hb (Nat.not_lt_zero b)
    | succ f2 =>
      subst hab
      change (if h : k ≤ a then Nat.div.go k hk f1 (a - k) _ + 1 else 0) =
             (if h : k ≤ a then Nat.div.go k hk f2 (a - k) _ + 1 else 0)
      by_cases hka : k ≤ a
      · rw [dif_pos hka, dif_pos hka]
        exact congrArg (· + 1) (ih f2 (a - k) (a - k) _ _ rfl)
      · rw [dif_neg hka, dif_neg hka]

private theorem div_two_step (m : Nat) : (m + 2) / 2 = m / 2 + 1 := by
  change (m + 2).div 2 = m.div 2 + 1
  rw [Nat.div.eq_def (m + 2) 2, Nat.div.eq_def m 2]
  have h2 : 0 < 2 := Nat.zero_lt_succ 1
  rw [dif_pos h2, dif_pos h2]
  change (if h : 2 ≤ m + 2 then Nat.div.go 2 h2 (m + 2) (m + 2 - 2) _ + 1 else 0) =
    Nat.div.go 2 h2 (m + 1) m _ + 1
  rw [dif_pos (Nat.le_add_left 2 m)]
  exact congrArg (· + 1) (div_go_fuel_irrel 2 h2 _ _ _ _ _ _ (rfl : m + 2 - 2 = m))

private theorem le_two_mul_half_in_whole_rupees :
    ∀ n : Nat, n ≤ 2 * halfInWholeRupees n ∧ n + 1 ≤ 2 * halfInWholeRupees (n + 1)
  | 0 => ⟨Nat.zero_le _, by decide⟩
  | n + 1 => by
    have ih := le_two_mul_half_in_whole_rupees n
    refine ⟨ih.2, ?_⟩
    show n + 1 + 1 ≤ 2 * ((n + 1 + 2) / 2)
    rw [div_two_step (n + 1), Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right ih.1 2

theorem caa_compounding_floor (maximumFine : Nat) :
    50000 ≤ caaCompoundingMinimum maximumFine ∧
    halfInWholeRupees maximumFine ≤ caaCompoundingMinimum maximumFine ∧
    caaCompoundingDepositMeetsFloor maximumFine (caaCompoundingMinimum maximumFine) = true := by
  have h1 : 50000 ≤ caaCompoundingMinimum maximumFine :=
    z_le_max_left 50000 (halfInWholeRupees maximumFine)
  have h2 : halfInWholeRupees maximumFine ≤ caaCompoundingMinimum maximumFine :=
    z_le_max_right 50000 (halfInWholeRupees maximumFine)
  have h3 : maximumFine ≤ 2 * caaCompoundingMinimum maximumFine :=
    Nat.le_trans (le_two_mul_half_in_whole_rupees maximumFine).1 (Nat.mul_le_mul_left 2 h2)
  refine ⟨h1, h2, ?_⟩
  unfold caaCompoundingDepositMeetsFloor
  rw [decide_eq_true h1, decide_eq_true h3]
  rfl

theorem caa_compounding_and_admin_boundaries :
    caaCompoundingMinimum (caaOffenceCeiling .s113).statedFine = 50000 ∧
    caaCompoundingMinimum (caaOffenceCeiling .s121_2).statedFine = 1000000 ∧
    caaCompoundingMinimum 100001 = 50001 ∧
    caaCompoundingDepositMeetsFloor 100001 50000 = false ∧
    caaCompoundingDepositMeetsFloor 100001 50001 = true ∧
    caaCompoundingDepositMeetsFloor 0 49999 = false ∧
    caaOffenceCompoundable .s121_2 false = true ∧
    caaOffenceCompoundable .s119 false = false ∧
    caaOffenceCompoundable .s113 true = false ∧
    caaRuleAdministrativePenaltyCap 0 = 100000 ∧
    caaRuleAdministrativePenaltyCap 5 = 150000 := by
  decide +kernel

/-! ## Pakistan Airports Authority Act, 2023 -/

def paaBoardCompositionText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 6(1)"
    pdfFile := paaPdf
    pdfPage := 10
    verbatim := "(a) The Secretary, who shall also be the Chairperson of the Board; (b) The Vice Chief of Air Staff, Pakistan Air Force; (c) The Director General; | (ca) An officer of the Division concerned to which business of this Act is allocated not below the rank of Joint Secretary nominated by the Secretary; | (f) The Chairman of the Federal Board of Revenue or a senior officer of the Federal Board of Revenue nominated by him: and (g) Not more than four private members, appointed by the Prime Minister" }

/-- Clauses (a), (b), (c), (ca) (inserted by Act XLII of 2026), (d), (e) and (f). -/
def paaBoardExOfficioSeats : Nat := 7

def paaBoardPrivateMembersLawful (privateMembers : Nat) : Bool := decide (privateMembers ≤ 4)

def paaBoardSize (privateMembers : Nat) : Nat := paaBoardExOfficioSeats + privateMembers

/-- Co-opted advisers under s. 6(2) do not vote and are not members. -/
theorem paa_board_size_bounds (privateMembers : Nat)
    (h : paaBoardPrivateMembersLawful privateMembers = true) :
    7 ≤ paaBoardSize privateMembers ∧ paaBoardSize privateMembers ≤ 11 :=
  ⟨Nat.le_add_right 7 privateMembers, Nat.add_le_add_left (of_decide_eq_true h) 7⟩

def paaBoardSecretaryTermText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 6(3)"
    pdfFile := paaPdf
    pdfPage := 10
    verbatim := "The Board may appoint a senior officer of the Authority as the Secretary of the Board for a term of three years from the date of assumption of office which the Board may extend for two other similar terms." }

def paaBoardSecretaryMaxYears : Nat := 3 + 2 * 3

def paaPrivateMemberTermText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 6(4), (5)(b), (6)(c), (7)"
    pdfFile := paaPdf
    pdfPage := 11
    verbatim := "A private member shall hold office for three years from the date of assumption of office | (b) has not attained the age of forty years; | (c) without leave of absence, absents himself from three consecutive meetings of the Authority; | shall be eligible for reappointment for one similar term." }

def paaPrivateMemberTermYears : Nat := 3

/-- Original term plus one reappointment, for a member not disqualified or removed. -/
def paaPrivateMemberMaxYears : Nat := paaPrivateMemberTermYears + paaPrivateMemberTermYears

def paaPrivateMemberAgeQualified (ageYears : Nat) : Bool := decide (40 ≤ ageYears)

def paaPrivateMemberRemovableForAbsence (consecutiveMeetingsMissedWithoutLeave : Nat) : Bool :=
  decide (3 ≤ consecutiveMeetingsMissedWithoutLeave)

theorem paa_board_member_boundaries :
    paaBoardSecretaryMaxYears = 9 ∧ paaPrivateMemberMaxYears = 6 ∧
    paaPrivateMemberAgeQualified 39 = false ∧ paaPrivateMemberAgeQualified 40 = true ∧
    paaPrivateMemberRemovableForAbsence 3 = true ∧
    paaBoardPrivateMembersLawful 5 = false := by
  decide +kernel

def paaBoardQuorumText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 7(3)"
    pdfFile := paaPdf
    pdfPage := 12
    verbatim := "The Chairperson or, in his absence, a member authorized by him in this behalf and three other members shall constitute a quorum for a meeting of the Board." }

/-- Unlike the Civil Aviation Act, no private member is required. `legallyCountedOthers`
includes any member who abstains or withdraws under s. 14(3), whom s. 14(4) treats as
present for quorum. -/
def paaBoardQuorum (presiding : Bool) (legallyCountedOthers : Nat) : Bool :=
  presiding && decide (3 ≤ legallyCountedOthers)

def paaConflictQuorumText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 14(4)"
    pdfFile := paaPdf
    pdfPage := 15
    verbatim := "(4) For the purpose of determining whether there is a quorum where a member abstains from meeting in terms of this section, that member shall be treated as being present at that meeting notwithstanding that he cannot vote or has withdrawn from the meeting in respect of the matter in question." }

/-- A meeting of the presiding member and three ex officio members is quorate for the
Airports Authority Board but not for the Civil Aviation Authority Board. Two attending
members and one who withdrew for a conflict of interest still make three others for the
Airports Authority quorum (s. 14(4)). -/
theorem paa_quorum_differs_from_caa :
    paaBoardQuorum true 3 = true ∧ caaBoardQuorum true 3 false = false ∧
    paaBoardQuorum true 2 = false ∧ paaBoardQuorum false 6 = false ∧
    paaBoardQuorum true (caaQuorumCount 2 1) = true := by
  decide +kernel

def paaCirculationText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 7(4A)"
    pdfFile := paaPdf
    pdfPage := 12
    verbatim := "In case of urgency and notwithstanding anything contained in this section, the Chairperson _may allow transaction of any business of the Board through circulation among the members and, if approved by the two-third majority of the members, it shall be deemed to have been approved by the Board." }

/-- Two-thirds of all members (not of those responding), by exact cross-multiplication;
the Chairperson must also have allowed circulation for urgency. The board must have at
least one member and the approvals cannot exceed the membership. -/
def paaCirculationApproved (allowedForUrgency : Bool) (approving totalMembers : Nat) : Bool :=
  allowedForUrgency && decide (0 < totalMembers) && decide (approving ≤ totalMembers) &&
    decide (2 * totalMembers ≤ 3 * approving)

theorem paa_circulation_boundaries :
    paaCirculationApproved true 6 9 = true ∧ paaCirculationApproved true 5 9 = false ∧
    paaCirculationApproved true 7 10 = true ∧ paaCirculationApproved true 6 10 = false ∧
    paaCirculationApproved true 8 11 = true ∧ paaCirculationApproved true 7 11 = false ∧
    paaCirculationApproved false 11 11 = false ∧
    paaCirculationApproved true 0 0 = false ∧ paaCirculationApproved true 12 11 = false := by
  decide +kernel

def paaDirectorGeneralText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 10(1b), (4)"
    pdfFile := paaPdf
    pdfPage := 14
    verbatim := "The term of office of the Director General shall be three years and the Prime Minister may extend the term for a period not exceeding two years. | Director General during his absence or inability for a term which shall not exceed ninety days." }

def paaDgExtensionLawful (extensionYears : Nat) : Bool := decide (extensionYears ≤ 2)

def paaDgTenureYears (extensionYears : Nat) : Nat := 3 + extensionYears

def paaActingDgTermLawful (days : Nat) : Bool := decide (days ≤ 90)

theorem paa_dg_tenure_at_most_five (extensionYears : Nat)
    (h : paaDgExtensionLawful extensionYears = true) : paaDgTenureYears extensionYears ≤ 5 :=
  Nat.add_le_add_left (of_decide_eq_true h) 3

theorem paa_acting_dg_boundary :
    paaActingDgTermLawful 90 = true ∧ paaActingDgTermLawful 91 = false := by
  decide +kernel

/-! ### Airports Authority offences (Chapter VI) -/

def paaDamageText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 39(1)–(2)"
    pdfFile := paaPdf
    pdfPage := 26
    verbatim := "Whoever attempts at or damages an airport, or any facility or other property of the Authority, shall be punished with a simple imprisonment for a term which may extend to six months, or with fine which may extend to five hundred thousand rupees, or with both. | shall be punished with imprisonment of either description for a term which may extend to seven years or with fine which may extend to one million rupees, or with both." }

def paaDamageCeiling : PenaltyCeiling := ⟨.simple 6, .rupees 500000⟩

/-- s. 39(2): damage endangering life or aircraft safety. -/
def paaEndangeringDamageCeiling : PenaltyCeiling := ⟨.term 84, .rupees 1000000⟩

def paaTrespassText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 40(1)–(3)"
    pdfFile := paaPdf
    pdfPage := 26
    verbatim := "shall, be punished with simple imprisonment for a term which may extend to three months, or with fine which may extend to twenty-five thousand rupees, or with both. | shall be punished with imprisonment of either description for a term which may extend to five years, or with fine which may extend to five hundred thousand rupees, or with both. | shall, be punished with simple imprisonment for a term which may extend to one month, or with fine which may extend to twenty-five thousand rupees, or with both." }

/-- s. 40(1), as amended by Act XLII of 2026 ("months"). -/
def paaRestrictedAreaTrespassCeiling : PenaltyCeiling := ⟨.simple 3, .rupees 25000⟩

/-- s. 40(2): entry with intent to damage, interfere or harm. -/
def paaHarmfulTrespassCeiling : PenaltyCeiling := ⟨.term 60, .rupees 500000⟩

/-- s. 40(3): owner or keeper failing to prevent an animal's entry. -/
def paaAnimalEntryCeiling : PenaltyCeiling := ⟨.simple 1, .rupees 25000⟩

def paaDirectionsText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 41(2); Section 42(5)"
    pdfFile := paaPdf
    pdfPage := 27
    verbatim := "Whoever knowingly and wilfully neglects or disobeys any direction passed under sub-section (1), shall be punished with simple imprisonment for a term which may extend to one month, or with a fine which may extend to ten thousand rupees, or with both. | Whoever wilfully fails to comply with an order under this section shall be punished with simple imprisonment for a term which may extend to one months or fine which may extend to five thousand rupees, or with both." }

def paaRowdyBehaviourDirectionCeiling : PenaltyCeiling := ⟨.simple 1, .rupees 10000⟩

def paaSearchOrderCeiling : PenaltyCeiling := ⟨.simple 1, .rupees 5000⟩

def paaRuleContraventionText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 43(1)–(2)"
    pdfFile := paaPdf
    pdfPage := 27
    verbatim := "a person contravening that rule or regulation shall be punished with simple imprisonment for a term which may extend to three months or fine which may extend to one hundred thousand rupees, or with both. | a person contravening that rule or regulation shall pay a fine which may extend to twenty thousand rupees and in the case of a continuing contravention with an additional fine which may extend to five thousand rupees for every day during which such contravention continues after the conviction for the first such contravention." }

def paaRuleContraventionCeiling : PenaltyCeiling := ⟨.simple 3, .rupees 100000⟩

/-- s. 43(2): fine imposed by the airport manager or authorized officer. -/
def paaManagerFineCap (daysContinuedAfterFirstConviction : Nat) : Nat :=
  20000 + 5000 * daysContinuedAfterFirstConviction

def paaAdministrativePenaltyText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 44"
    pdfFile := paaPdf
    pdfPage := 28
    verbatim := "require that person to pay a penalty which may extend to five thousand rupees." }

def paaScheduleActPenaltyCap : Nat := 5000

inductive PaaOffence where
  | s39_1 | s39_2 | s40_1 | s40_2 | s40_3 | s41_2 | s42_5 | s43_1
  deriving Repr

def paaOffenceCeiling : PaaOffence → PenaltyCeiling
  | .s39_1 => paaDamageCeiling
  | .s39_2 => paaEndangeringDamageCeiling
  | .s40_1 => paaRestrictedAreaTrespassCeiling
  | .s40_2 => paaHarmfulTrespassCeiling
  | .s40_3 => paaAnimalEntryCeiling
  | .s41_2 => paaRowdyBehaviourDirectionCeiling
  | .s42_5 => paaSearchOrderCeiling
  | .s43_1 => paaRuleContraventionCeiling

def paaProcedureText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Sections 50, 51(1), 52(1)–(2)"
    pdfFile := paaPdf
    pdfPage := 30
    verbatim := "All offences under this Act except the offence under section 39 shall be bailable. | A Magistrate of the first class shall try an offence under this Act, except an offence under section 39, in a summary manner | (a) half of the maximum fine provided for that offence under the Act; or (b) fifty thousand rupees if half of the maximum fine provided for that offence under the Act is less than fifty thousand rupees. | An offence under this Act shall not be compoundable if the accused has previously been convicted under the Act or his previous offence has been compounded by an airport manager." }

/-- Whether s. 50 expressly declares the offence bailable. Section 50 declares every offence
bailable except the s. 39 offence; it does not expressly declare that offence
non-bailable, and its classification under the Code of Criminal Procedure s. 4(1)(b) and
Schedule II is outside this model. -/
def paaOffenceExpresslyBailableUnderAct : PaaOffence → Bool
  | .s39_1 | .s39_2 => false
  | _ => true

/-- Section 52(1) states the floor as two cases rather than as a maximum. Half the maximum
fine is taken in whole rupees rounded up; comparing that with fifty thousand gives the
same answer as comparing the exact half, since both are below fifty thousand exactly when
the maximum fine is below one hundred thousand. -/
def paaCompoundingMinimum (maximumFine : Nat) : Nat :=
  if halfInWholeRupees maximumFine < 50000 then 50000 else halfInWholeRupees maximumFine

/-- The Airports Authority's two-case floor equals the Civil Aviation Act's
"whichsoever amount is higher" floor for every maximum fine. -/
theorem paa_compounding_matches_caa (maximumFine : Nat) :
    paaCompoundingMinimum maximumFine = caaCompoundingMinimum maximumFine := by
  unfold paaCompoundingMinimum caaCompoundingMinimum
  rw [Nat.max_def]
  by_cases h : 50000 ≤ halfInWholeRupees maximumFine
  · rw [if_neg (Nat.not_lt_of_ge h), if_pos h]
  · rw [if_pos (Nat.lt_of_not_ge h), if_neg h]

theorem paa_offence_boundaries :
    (paaOffenceCeiling .s39_2).prisonAtLeast 84 = true ∧
    (paaOffenceCeiling .s40_1).prisonAtMost 3 = true ∧
    paaOffenceExpresslyBailableUnderAct .s39_1 = false ∧
    paaOffenceExpresslyBailableUnderAct .s40_2 = true ∧
    paaCompoundingMinimum (paaOffenceCeiling .s40_1).statedFine = 50000 ∧
    paaCompoundingMinimum (paaOffenceCeiling .s39_2).statedFine = 500000 ∧
    paaCompoundingMinimum 99999 = 50000 ∧ paaCompoundingMinimum 100001 = 50001 ∧
    paaManagerFineCap 0 = 20000 ∧ paaManagerFineCap 4 = 40000 ∧
    paaScheduleActPenaltyCap = 5000 := by
  decide +kernel

def paaUnclaimedPropertyText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023 (XLV of 2023)"
    citation := "Section 47(2), (3)(a)–(b), (4)"
    pdfFile := paaPdf
    pdfPage := 29
    verbatim := "is not claimed by the owner, person in-charge or any other person having a lawful claim over it within thirty days, the airport manager or authorized officer shall, publish a notice in at least two newspapers having wide circulation in Pakistan and through such other means as may be prescribed | (a) where a claim to the vehicle, animal, equipment good or thing is received within thirty days of the auction, he shall, after deducting the expenses of removal, custody and sale and any other amount due to the Authority, pay the sale proceeds to the owner, person in-charge or the person having lawful claim over the vehicle, animal, equipment or thing; or | (b) where no such claim is received within thirty days, deposit the sale proceeds with the Federal Government | (4) Notwithstanding other provisions of this section, where the airport manager or authorized officer considers that the good or thing mentioned at sub-section (2) is perishable or prone to quick decay and deterioration, he may, in the manner prescribed by the rules, immediately sell it through public auction without the requirement of publication of notice, but the owner or person in-charge of the good or thing may, within thirty days of the disposal, claim and receive the sale proceed after deduction of expenses of removal, custody and sale and any other amount due to the Authority." }

/-- `isPerishable`: the airport manager or authorized officer considers the good or thing
perishable or prone to quick decay under s. 47(4). Only for other property does the
s. 47(2) clock apply: once thirty days in custody pass without a claim, notice is due in at
least two newspapers with wide circulation in Pakistan and by any prescribed means. -/
def paaUnclaimedNoticeDue (isPerishable : Bool) (daysInCustodyUnclaimed : Nat) : Bool :=
  !isPerishable && decide (30 < daysInCustodyUnclaimed)

/-- Section 47(4): perishable property may be sold at once by public auction, in the manner
the rules prescribe, without published notice. -/
def paaImmediateSaleWithoutNoticePermitted (isPerishable : Bool) : Bool := isPerishable

/-- Whether the net sale proceeds (after removal, custody and sale expenses and other
amounts due to the Authority) go to the claimant (true) or, for ordinary property, to the
Federal Government. `eligibleClaimant`: for ordinary property, the owner, person in-charge
or a person with a lawful claim (s. 47(3)(a)); for perishable property, only the owner or
person in-charge (s. 47(4)). The thirty days run from the auction or disposal. Section
47(4) does not say where unclaimed proceeds of perishable property go. -/
def paaProceedsToClaimant (eligibleClaimant : Bool) (daysAfterAuctionWhenClaimed : Nat) : Bool :=
  eligibleClaimant && decide (daysAfterAuctionWhenClaimed ≤ 30)

theorem paa_unclaimed_property_boundaries :
    paaUnclaimedNoticeDue false 30 = false ∧ paaUnclaimedNoticeDue false 31 = true ∧
    paaUnclaimedNoticeDue true 31 = false ∧
    paaImmediateSaleWithoutNoticePermitted true = true ∧
    paaImmediateSaleWithoutNoticePermitted false = false ∧
    paaProceedsToClaimant true 30 = true ∧ paaProceedsToClaimant true 31 = false ∧
    paaProceedsToClaimant false 1 = false := by
  decide +kernel

/-! ## Pakistan Air Safety Investigation Act, 2023 -/

def asiBureauEstablishmentText : StatutoryText :=
  { act := "Pakistan Air Safety Investigation Act, 2023 (L of 2023)"
    citation := "Section 3(1)"
    pdfFile := asiPdf
    pdfPage := 5
    verbatim := "As soon as may be, but not later than six months of the coming into force of this Act, the Federal Government shall, by notification in the official Gazette, establish the Bureau of Aircraft Safety Investigations" }

def asiBureauEstablishedInTime (monthsAfterCommencement : Nat) : Bool :=
  decide (monthsAfterCommencement ≤ 6)

def asiDirectorTermText : StatutoryText :=
  { act := "Pakistan Air Safety Investigation Act, 2023 (L of 2023)"
    citation := "Section 4(1)"
    pdfFile := asiPdf
    pdfPage := 6
    verbatim := "The Director shall be appointed by the Prime Minister in the manner prescribed by the rules for a usual term of three years from the date of assumption of office." }

/-- A "usual" term; the Act states no extension or reappointment rule. -/
def asiDirectorUsualTermYears : Nat := 3

def asiCoolingOffText : StatutoryText :=
  { act := "Pakistan Air Safety Investigation Act, 2023 (L of 2023)"
    citation := "Section 11(1)(a)"
    pdfFile := asiPdf
    pdfPage := 10
    verbatim := "For so long as he holds office and for a period of two years thereafter, the Director and every investigator, officer, expert, servant and other person employed in the Bureau shall not — (a) Own, or be a shareholder, director, partner or an employee of any aviation undertaking or business;" }

/-- `none` while in office; `some y` for completed years since leaving the Bureau. -/
def asiAviationInterestBarred (completedYearsSinceLeaving : Option Nat) : Bool :=
  match completedYearsSinceLeaving with
  | none => true
  | some y => decide (y < 2)

def asiDraftReportCommentText : StatutoryText :=
  { act := "Pakistan Air Safety Investigation Act, 2023 (L of 2023)"
    citation := "Section 15(4)"
    pdfFile := asiPdf
    pdfPage := 13
    verbatim := "Thereafter, the Director shall give every agency and person having a direct interest in the findings of the investigation a reasonable opportunity not exceeding forty-five days to make any representation or observation on the draft final report." }

/-- A ceiling test only: s. 15(4) requires a "reasonable opportunity", so a window within
forty-five days (zero days, say) is not lawful merely because it passes this check. -/
def asiDraftReportCommentWindowWithinCeiling (daysGiven : Nat) : Bool := decide (daysGiven ≤ 45)

def asiResponseToFindingsText : StatutoryText :=
  { act := "Pakistan Air Safety Investigation Act, 2023 (L of 2023)"
    citation := "Section 17(1)"
    pdfFile := asiPdf
    pdfPage := 13
    verbatim := "within such period after being notified of the finding or recommendation as may be determined by the Director, which shall in no case exceed ninety days, inform the Director in writing—" }

/-- A ceiling test on the period the Director fixes; it does not judge the period itself. -/
def asiResponsePeriodWithinCeiling (daysFixedByDirector : Nat) : Bool :=
  decide (daysFixedByDirector ≤ 90)

def asiMandatoryReportingText : StatutoryText :=
  { act := "Pakistan Air Safety Investigation Act, 2023 (L of 2023)"
    citation := "Section 20(1)"
    pdfFile := asiPdf
    pdfPage := 15
    verbatim := "to notify all accidents, serious incidents and incidents to the Bureau by most suitable and quickest means but in any case not later than twenty-four hours." }

/-- A ceiling test only: the persons named in the Standing Order must also use the most
suitable and quickest means, so a report within twenty-four hours can still be late. -/
def asiNotificationWithinCeiling (hoursAfterOccurrence : Nat) : Bool :=
  decide (hoursAfterOccurrence ≤ 24)

def asiDirectNotificationText : StatutoryText :=
  { act := "Pakistan Air Safety Investigation Act, 2023 (L of 2023)"
    citation := "Section 6(1)"
    pdfFile := asiPdf
    pdfPage := 8
    verbatim := "Where an accident, serious incident or incident occurs, it shall be the duty of the following to send a notice of such occurrence to the Director with minimum delay and through the most suitable and quickest Means available, but in no case later than twenty-four hours" }

/-- The direct notice duty of the pilot-in-command (or substitutes), the airport operator,
air traffic control and persons named in the rules. A ceiling test only: notice must also
go with minimum delay by the most suitable and quickest means. -/
def asiDirectNoticeWithinCeiling (hoursAfterOccurrence : Nat) : Bool :=
  decide (hoursAfterOccurrence ≤ 24)

/-- The annual-report deadline depends on the calendar (the last Friday of January), so it
is recorded as text only and not modelled as a day count. -/
def asiAnnualReportText : StatutoryText :=
  { act := "Pakistan Air Safety Investigation Act, 2023 (L of 2023)"
    citation := "Section 35(2)"
    pdfFile := asiPdf
    pdfPage := 18
    verbatim := "(2) The Director shall, as soon as practicable after the close of every calendar year, but not later than the last Friday of the immediately following January, submit to the Minister a report on the state of air safety" }

theorem asi_clock_boundaries :
    asiBureauEstablishedInTime 6 = true ∧ asiBureauEstablishedInTime 7 = false ∧
    asiDirectorUsualTermYears = 3 ∧
    asiAviationInterestBarred none = true ∧ asiAviationInterestBarred (some 1) = true ∧
    asiAviationInterestBarred (some 2) = false ∧
    asiDraftReportCommentWindowWithinCeiling 45 = true ∧
    asiDraftReportCommentWindowWithinCeiling 46 = false ∧
    asiResponsePeriodWithinCeiling 90 = true ∧ asiResponsePeriodWithinCeiling 91 = false ∧
    asiNotificationWithinCeiling 24 = true ∧ asiNotificationWithinCeiling 25 = false ∧
    asiDirectNoticeWithinCeiling 24 = true ∧ asiDirectNoticeWithinCeiling 25 = false := by
  decide +kernel

def asiObstructionAndFalseEvidenceText : StatutoryText :=
  { act := "Pakistan Air Safety Investigation Act, 2023 (L of 2023)"
    citation := "Sections 21–25(1)"
    pdfFile := asiPdf
    pdfPage := 15
    verbatim := "conferred to or imposed upon an investigator or other person under this Act shall, on conviction, be punished with imprisonment which may extend to six months, or a fine not exceeding five hundred thousand rupees, or with both. | investigator or other person holding an inquiry or investigation under this Act shall, on conviction, be punished with imprisonment which may extend to three years, or a fine not exceeding one million rupees, or with both. | with imprisonment which may extend to three months, or a fine not exceeding on fifty thousand rupees, or with both. | come to his knowledge, shall, on conviction, be punished with imprisonment which may extend to three months or a fine which may extent to fifty thousand rupees, or with both. | and further deterioration, shall on conviction, be punished with imprisonment which may extend to six months or a fine which may extent to five hundred thousand rupees, or with both." }

def asiObstructionCeiling : PenaltyCeiling := ⟨.term 6, .rupees 500000⟩
def asiFalseEvidenceCeiling : PenaltyCeiling := ⟨.term 36, .rupees 1000000⟩
def asiSummonsCeiling : PenaltyCeiling := ⟨.term 3, .rupees 50000⟩
def asiFailureToReportCeiling : PenaltyCeiling := ⟨.term 3, .rupees 50000⟩
def asiFailureToPreserveCeiling : PenaltyCeiling := ⟨.term 6, .rupees 500000⟩

def asiWreckageAndDisclosureText : StatutoryText :=
  { act := "Pakistan Air Safety Investigation Act, 2023 (L of 2023)"
    citation := "Sections 25(2), 26, 29, 31(1)–(2)"
    pdfFile := asiPdf
    pdfPage := 16
    verbatim := "incident in contravention of the provisions of section 13, shall on conviction, be punished with imprisonment which may extend to three months or a fine which may extent to one hundred thousand rupees, or with both. | publicly available by the Director, shall, on conviction be punished with imprisonment which may extend to three months or a fine which may extent to one hundred thousand mpees; or with both. | All offences under this Act shall be bailable. | compound an offence under this Act subject to the deposit of administrative penalty which shall not be less than fifty thousand rupees. | (2) An offence under this Act shall not be compoundable if the accused has previously been convicted under this Act or his previous offence has been compounded by the Director or the officer of the Bureau authorized by the Director." }

def asiWreckageInterferenceCeiling : PenaltyCeiling := ⟨.term 3, .rupees 100000⟩

/-- The PDF misprints "rupees" as "mpees" in s. 26. -/
def asiUnauthorizedDisclosureCeiling : PenaltyCeiling := ⟨.term 3, .rupees 100000⟩

def asiCompoundingMinimum : Nat := 50000

inductive AsiOffence where
  | s21 | s22 | s23 | s24 | s25_1 | s25_2 | s26
  deriving Repr

def asiOffenceCeiling : AsiOffence → PenaltyCeiling
  | .s21 => asiObstructionCeiling
  | .s22 => asiFalseEvidenceCeiling
  | .s23 => asiSummonsCeiling
  | .s24 => asiFailureToReportCeiling
  | .s25_1 => asiFailureToPreserveCeiling
  | .s25_2 => asiWreckageInterferenceCeiling
  | .s26 => asiUnauthorizedDisclosureCeiling

/-- Section 29: every offence under the Act is bailable. -/
def asiOffenceBailable (_ : AsiOffence) : Bool := true

/-- Section 31: any offence may be compounded, but not where the accused was previously
convicted under the Act or had a previous offence compounded (s. 31(2)). -/
def asiOffenceCompoundable (_ : AsiOffence) (priorConvictionOrCompounding : Bool) : Bool :=
  !priorConvictionOrCompounding

/-- Every offence is bailable (s. 29), carries at most three years, and has a stated
maximum fine of at most one million rupees and at least the s. 31(1) compounding floor of
fifty thousand rupees. It is compoundable for a first-time accused and not for an accused
with a prior conviction or compounding (s. 31(2)). -/
theorem asi_offence_bounds (o : AsiOffence) :
    asiOffenceBailable o = true ∧
    (asiOffenceCeiling o).prisonAtMost 36 = true ∧
    (asiOffenceCeiling o).fineAtMost 1000000 = true ∧
    asiCompoundingMinimum ≤ (asiOffenceCeiling o).statedFine ∧
    asiOffenceCompoundable o false = true ∧ asiOffenceCompoundable o true = false := by
  cases o <;> decide +kernel

theorem asi_compounding_floor : asiCompoundingMinimum = 50000 := rfl

/-! ## Railways Act, 1890 -/

def railwayHoursChapterText : StatutoryText :=
  { act := "Railways Act, 1890 (IX of 1890)"
    citation := "Chapter VI-A, Sections 71A–71H"
    pdfFile := railwaysPdf
    pdfPage := 22
    verbatim := "LIMITATION OF EMPLOYEMENT OF RAILWAY SERVANT | 71A -71H. Omitted" }

/-- Chapter VI-A is omitted in the cited edition, so the Act fixes no weekly hour cap. -/
def railwayServantWeeklyHourCap : Option Nat := none

theorem railway_hours_chapter_omitted : railwayServantWeeklyHourCap = none := rfl

def railwayClaimNoticeText : StatutoryText :=
  { act := "Railways Act, 1890 (IX of 1890)"
    citation := "Section 77"
    pdfFile := railwaysPdf
    pdfPage := 24
    verbatim := "A person shall not be entitled to a refund of an over charge in respect of animals or goods carried by railway or to compensation for the loss, destruction or deterioration of animals or goods delivered to be so carried, unless his claim to the refund or compensation has been preferred in writing by him or on his behalf to the licensee within six months from the date of the delivery of the animals or goods for carriage by railway." }

/-- Time from delivery for carriage to the written claim, as complete calendar months plus
residual days. The claim is in time on or before the six-month date.
`preferredInWritingToLicensee`: the claim was made in writing, by or for the claimant, to the
licensee, as s. 77 requires. Callers supply the canonical split: `residualDays` are the days
after the last complete monthly anniversary, so fewer than the days to the next one. Any
split with more than thirty residual days cannot be canonical and is rejected. -/
def railwayClaimTimely (preferredInWritingToLicensee : Bool) (completeMonths residualDays : Nat) :
    Bool :=
  preferredInWritingToLicensee && decide (residualDays ≤ 30) &&
    (decide (completeMonths < 6) || (decide (completeMonths = 6) && decide (residualDays = 0)))

theorem railway_claim_boundaries :
    railwayClaimTimely true 5 30 = true ∧ railwayClaimTimely true 6 0 = true ∧
    railwayClaimTimely true 6 1 = false ∧ railwayClaimTimely false 1 0 = false ∧
    railwayClaimTimely true 5 31 = false := by
  decide +kernel

def railwayServantOffencesText : StatutoryText :=
  { act := "Railways Act, 1890 (IX of 1890)"
    citation := "Sections 104, 105, 107"
    pdfFile := railwaysPdf
    pdfPage := 29
    verbatim := "he shall be punished with imprisonment for a term which may extend to six months, or with fine which may extend to one thousand rupees, or with both. | that person shall be punished with fine which may extend to two thousand rupees, or with imprisonment which may extend to one year, or with both. | he shall be punished with imprisonment for a term which may extend to two years, or with fine which may extend to five thousand rupees, or with both" }

/-- s. 104: unnecessarily obstructing a level crossing. -/
def railwayLevelCrossingCeiling : PenaltyCeiling := ⟨.term 6, .rupees 1000⟩

/-- s. 105: knowingly false return. -/
def railwayFalseReturnCeiling : PenaltyCeiling := ⟨.term 12, .rupees 2000⟩

/-- s. 107: bringing dangerous or offensive goods in breach of s. 59. -/
def railwayDangerousGoodsCeiling : PenaltyCeiling := ⟨.term 24, .rupees 5000⟩

def railwayTrespassText : StatutoryText :=
  { act := "Railways Act, 1890 (IX of 1890)"
    citation := "Section 122(1), (3)"
    pdfFile := railwaysPdf
    pdfPage := 34
    verbatim := "If a person unlawfully enters upon a railway, he shall be punished with imprisonment for a term which may extend to six months, or with fine which may extend to two thousand rupees, or with both. | Whoever trespasses upon and makes or attempts to make or abets or helps or aids to make an unauthorized temporary or permanent construction over the railway or on its property or commits or attempts to commit any act which may be to the detriment or against the interest of the railway, shall be punished with imprisonment of either description for a term which may extend to three years, or with fine which may extend to twenty thousand rupees, or with both." }

def railwayTrespassCeiling : PenaltyCeiling := ⟨.term 6, .rupees 2000⟩

def railwayEncroachmentCeiling : PenaltyCeiling := ⟨.term 36, .rupees 20000⟩

def railwayWreckingText : StatutoryText :=
  { act := "Railways Act, 1890 (IX of 1890)"
    citation := "Section 126"
    pdfFile := railwaysPdf
    pdfPage := 35
    verbatim := "he shall, whether and injury to any person or property has actually been caused or not, be punished with * * imprisonment for life and shall also be liable to forfeiture of property and fine which may extend to one million rupees, keeping in view the facts of the case" }

/-- After the Railways (Amendment) Act, 2022 the sentence is imprisonment for life; the
fine and forfeiture are additional liabilities. -/
def railwayWreckingCeiling : PenaltyCeiling := ⟨.life, .rupees 1000000⟩

def railwayEndangeringText : StatutoryText :=
  { act := "Railways Act, 1890 (IX of 1890)"
    citation := "Sections 128–129"
    pdfFile := railwaysPdf
    pdfPage := 36
    verbatim := "obstructed or attempts to obstruct any rolling stock upon any railway, he shall be punished with imprisonment for a term which may extend to two years. | he shall be punished with imprisonment for a term which may extend to two years, or with fine, or with both." }

/-- s. 128: wilful act or omission; imprisonment only. -/
def railwayWilfulEndangeringCeiling : PenaltyCeiling := ⟨.term 24, .none⟩

/-- s. 129: rash or negligent act; fine without a stated maximum. -/
def railwayNegligentEndangeringCeiling : PenaltyCeiling := ⟨.term 24, .unlimited⟩

def railwayChildOffenderText : StatutoryText :=
  { act := "Railways Act, 1890 (IX of 1890)"
    citation := "Section 130(1), (3)"
    pdfFile := railwaysPdf
    pdfPage := 36
    verbatim := "If a minor under the age of twelve years is with respect to any railway guilty of any of the acts or omissions mentioned or referred to in any of the four last foregoing sections, he shall be deemed, notwithstanding anything in section 82 or section 83 of the Pakistan Penal Code, (XLV of 1860) to have committed an offence | If a father or guardian fails to execute a bond under sub-section (1) within the time fixed by the Court, he shall be punished with fine which may extend to fifty rupees." }

/-- Whether s. 130(1) displaces the Penal Code's infancy defences for an act under
ss. 126–129. -/
def railwayChildDeemedOffender (completedYears : Nat) : Bool := decide (completedYears < 12)

def railwayGuardianBondDefaultFineCap : Nat := 50

theorem railway_offence_boundaries :
    railwayWreckingCeiling.prisonAtLeast 1000 = true ∧
    railwayWreckingCeiling.prisonAtMost 1000 = false ∧
    railwayEncroachmentCeiling.prisonAtMost 36 = true ∧
    railwayDangerousGoodsCeiling.prisonAtLeast 24 = true ∧
    railwayWilfulEndangeringCeiling.fineAtMost 0 = true ∧
    railwayNegligentEndangeringCeiling.fineAtMost 1000000000 = false ∧
    railwayChildDeemedOffender 11 = true ∧ railwayChildDeemedOffender 12 = false ∧
    railwayGuardianBondDefaultFineCap = 50 := by
  decide +kernel

/-! ## Mines Act, 1923 -/

def minesChildText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Section 3(c)"
    pdfFile := minesPdf
    pdfPage := 6
    verbatim := "(c) Child means a person who has not completed his fifteenth year;" }

def minesIsChild (completedYears : Nat) : Bool := decide (completedYears < 15)

def minesYoungPersonText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Sections 26, 26A, 26B and first proviso"
    pdfFile := minesPdf
    pdfPage := 20
    verbatim := "No child shall be employed in a mine, or be allowed to be present in any part of a mine which is below ground. | No person who has not completed his seventeenth year shall be employed to any part of a mine, unless: (a) a certificate of fitness in the prescribed form and granted to him by a qualified medical practitioner is in the custody of the manager of the mine, and (b) he carries while at work a token giving a reference to such certificate. | unless the hours of work of such person for any day are so fixed as to allow an interval of rest of at least twelve consecutive hours which shall include at-least such seven consecutive hours between the hours of 7 p.m. and 7 a.m. as may be prescribed | Provided that nothing in this section shall apply to any such person while employed or permitted to work in any mine as an apprentice or for the purpose of receiving vocational training, in such circumstances and in accordance with such conditions as may be prescribed" }

def minesYoungTraineeRestText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Section 26B, second proviso"
    pdfFile := minesPdf
    pdfPage := 21
    verbatim := "Provided further that such person while so employed or permitted to work, shall be granted a rest period of at least thirteen consecutive hours between two working periods." }

/-- Age gate for employment: never a child; under seventeen only with the certificate in
the manager's custody and the token carried at work. -/
def minesMayEmploy (completedYears : Nat) (certificateHeldAndTokenCarried : Bool) : Bool :=
  !minesIsChild completedYears && (decide (17 ≤ completedYears) || certificateHeldAndTokenCarried)

/-- s. 26B rest for a person under seventeen.

`prescribedApprenticeOrTrainee`: working as an apprentice or for vocational training in the
prescribed circumstances and conditions (first proviso). The main rule then does not
apply; the second proviso instead requires a rest period of at least thirteen consecutive
hours between two working periods.

Otherwise the daily hours must allow at least twelve consecutive hours of rest that include
the seven consecutive hours between 7 p.m. and 7 a.m. fixed by the rules.
`includesPrescribedNightSpan` says whether the rest covers that prescribed span. Seven
hours of rest at some other time within the 7 p.m.–7 a.m. window are not enough. -/
def minesYoungPersonRestLawful (completedYears : Nat) (prescribedApprenticeOrTrainee : Bool)
    (consecutiveRestHours : Nat) (includesPrescribedNightSpan : Bool) : Bool :=
  decide (17 ≤ completedYears) ||
    (if prescribedApprenticeOrTrainee then decide (13 ≤ consecutiveRestHours)
     else decide (12 ≤ consecutiveRestHours) && includesPrescribedNightSpan)

theorem mines_age_boundaries :
    minesIsChild 14 = true ∧ minesIsChild 15 = false ∧
    minesMayEmploy 14 true = false ∧ minesMayEmploy 15 false = false ∧
    minesMayEmploy 15 true = true ∧ minesMayEmploy 17 false = true ∧
    minesYoungPersonRestLawful 16 false 12 true = true ∧
    minesYoungPersonRestLawful 16 false 11 true = false ∧
    minesYoungPersonRestLawful 16 false 12 false = false ∧
    minesYoungPersonRestLawful 16 true 12 true = false ∧
    minesYoungPersonRestLawful 16 true 13 false = true ∧
    minesYoungPersonRestLawful 17 false 0 false = true := by
  decide +kernel

def minesBoardText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Section 10(1)(a)–(e)"
    pdfFile := minesPdf
    pdfPage := 10
    verbatim := "(b) the Chief Inspector or an Inspector; | (d) two persons nominated by owners of mines or their representatives in such manner as may be prescribed ; | (e) two persons to represent the interest of miners, who shall be nominated in accordance with the following provisions | (i) if there are one or more registered trade unions having in the aggregate as members not less than one quarter of the miners, the said persons shall be nominated by such trade union or trade unions in such manner as may be prescribed ; (ii) if sub-clause (i) is not applicable and there are one or more registered trade unions having in the aggregate as members not less than 1,000 miners, one of the said persons shall be nominated by such trade union or trade unions in such manner as may be prescribed and the other by the appropriate Government ; | (iii) if neither sub-clause (i) nor sub-clause (ii) is applicable, the said persons shall be nominated by the appropriate Government." }

/-- Chairman (a), inspectorate member (b), government nominee (c), two owners' nominees
(d) and two miners' representatives (e). -/
def minesBoardSeats : Nat := 1 + 1 + 1 + 2 + 2

inductive MinersRepNomination where
  | bothByUnions
  | oneByUnionsOneByGovernment
  | bothByGovernment
  deriving Repr

/-- `registeredUnions`: registered trade unions among the miners; `unionMembers`: their
members in aggregate; `miners`: persons not in supervision or management in the Board's
mines. Sub-clauses (i) and (ii) both need "one or more registered trade unions", so with no
registered union sub-clause (iii) applies and the Government nominates both seats, even
where there are no miners. -/
def minersRepNomination (registeredUnions unionMembers miners : Nat) : MinersRepNomination :=
  if 0 < registeredUnions ∧ miners ≤ 4 * unionMembers then .bothByUnions
  else if 0 < registeredUnions ∧ 1000 ≤ unionMembers then .oneByUnionsOneByGovernment
  else .bothByGovernment

def minersRepUnionSeats : MinersRepNomination → Nat
  | .bothByUnions => 2
  | .oneByUnionsOneByGovernment => 1
  | .bothByGovernment => 0

theorem mines_board_boundaries :
    minesBoardSeats = 7 ∧
    minersRepUnionSeats (minersRepNomination 1 2500 10000) = 2 ∧
    minersRepUnionSeats (minersRepNomination 2 2499 10000) = 1 ∧
    minersRepUnionSeats (minersRepNomination 1 1000 10000) = 1 ∧
    minersRepUnionSeats (minersRepNomination 1 999 10000) = 0 ∧
    minersRepUnionSeats (minersRepNomination 1 300 1200) = 2 ∧
    minersRepUnionSeats (minersRepNomination 0 0 0) = 0 ∧
    minersRepUnionSeats (minersRepNomination 0 0 10000) = 0 := by
  decide +kernel

/-- With no registered trade union, the Government nominates both miners' representatives
whatever the numbers. -/
theorem mines_no_union_government_nominates (unionMembers miners : Nat) :
    minersRepNomination 0 unionMembers miners = .bothByGovernment := by
  unfold minersRepNomination
  have h0 : ¬ 0 < 0 := Nat.lt_irrefl 0
  rw [if_neg (fun h => h0 h.1), if_neg (fun h => h0 h.1)]

def minesOperationsNoticeText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Section 14(1)–(2)"
    pdfFile := minesPdf
    pdfPage := 12
    verbatim := "or in the case of proposed mining operations, not less than fifteen days before the commencement of such operations, give to the Chief Inspector and the District Magistrate | If the proposed operations in respect of which notice is given under sub-section (1) are not commenced within sixty days from the date on which the notice was given, the said notice shall be deemed to have expired" }

/-- Proposed operations may start on a notice that was given at least fifteen days and
at most sixty days earlier. -/
def minesOperationsMayCommence (daysSinceNotice : Nat) : Bool :=
  decide (15 ≤ daysSinceNotice) && decide (daysSinceNotice ≤ 60)

theorem mines_operations_notice_boundaries :
    minesOperationsMayCommence 14 = false ∧ minesOperationsMayCommence 15 = true ∧
    minesOperationsMayCommence 60 = true ∧ minesOperationsMayCommence 61 = false := by
  decide +kernel

/-! ### Hours of work (Chapter VI) -/

def minesWeekDefinitionText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Section 3(l)"
    pdfFile := minesPdf
    pdfPage := 7
    verbatim := "(l) “week” means the period between midnight on Saturday night and midnight on the succeeding Saturday night." }

def minesNightRelayText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Section 22D"
    pdfFile := minesPdf
    pdfPage := 18
    verbatim := "Where a worker works in a relay whose period of work extends over midnight, the ensuing day for him shall be deemed to be the period of twenty-four hours beginning at the end of the period of work fixed for the relay, and hours be has worked after midnight shall be counted towards the previous day." }

/-- Hours actually worked on each day of one statutory week: seven entries, Sunday to
Saturday, for the week running from Saturday midnight to the next Saturday midnight
(s. 3(l)). For a relay running past midnight, hours worked after midnight belong to the
day the relay began (s. 22D); callers allocate them before building the list. -/
abbrev WeekHours := List Nat

/-- Whether the list has the seven days of a statutory week. -/
def weekIsStatutory (week : WeekHours) : Bool := decide (week.length = 7)

def weekTotal : WeekHours → Nat
  | [] => 0
  | h :: t => h + weekTotal t

def weekWorkingDays : WeekHours → Nat
  | [] => 0
  | h :: t => (if h = 0 then 0 else 1) + weekWorkingDays t

def weekAllWithin (cap : Nat) : WeekHours → Bool
  | [] => true
  | h :: t => decide (h ≤ cap) && weekAllWithin cap t

def minesHoursText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Sections 22A, 22B(1)–(2), 22C(1)"
    pdfFile := minesPdf
    pdfPage := 17
    verbatim := "No person shall be allowed to work in a mine on more than six days in any one week. | A person employed above ground in a mine shall not be allowed to work for more than forty eight hours in any week or for more than eight hours in any day. | they shall not in any day spread over more than ten and a half hours, and that be shall not work for more than five hours before he has bad an interval for rest of at least half an hour. | A person employed below ground in a mine shall not be allowed to work for more than eight hours in any day." }

/-- Sections 22A–22C for one statutory week, before any exemption: s. 24 supervising
staff defined by rules, the s. 25(1) emergency exception (subject to s. 19), s. 25(3)
continuous processes, s. 25(4) temporary exemptions and s. 25(5) permanent exemption
orders. Where an exemption from s. 22A costs a weekly day of rest, s. 25(2) requires an
equal number of compensatory days of rest within two months. `aboveGround` selects the
s. 22B weekly cap; s. 22C has no separate weekly cap. -/
def minesWeekLawful (aboveGround : Bool) (week : WeekHours) : Bool :=
  weekIsStatutory week && decide (weekWorkingDays week ≤ 6) && weekAllWithin 8 week &&
    (!aboveGround || decide (weekTotal week ≤ 48))

/-- Above-ground daily spread and rest, in minutes: the spread including rest intervals,
and the longest stretch worked before a rest interval of at least thirty minutes. -/
def minesAboveGroundDayArrangementLawful (spreadMinutes longestStretchBeforeHalfHourRest : Nat) :
    Bool :=
  decide (spreadMinutes ≤ 10 * 60 + 30) && decide (longestStretchBeforeHalfHourRest ≤ 5 * 60)

theorem mines_week_boundaries :
    minesWeekLawful true [8, 8, 8, 8, 8, 8, 0] = true ∧
    minesWeekLawful true [8, 8, 8, 8, 8, 8, 1] = false ∧
    minesWeekLawful false [9, 8, 8, 8, 8, 0, 0] = false ∧
    minesWeekLawful false [8, 8, 8, 8, 8, 8, 0] = true ∧
    minesWeekLawful false [8, 8, 8, 8, 8, 8] = false ∧
    minesAboveGroundDayArrangementLawful 630 300 = true ∧
    minesAboveGroundDayArrangementLawful 631 300 = false ∧
    minesAboveGroundDayArrangementLawful 630 301 = false := by
  decide +kernel

private theorem week_total_le_cap_mul_days (cap : Nat) :
    ∀ week : WeekHours, weekAllWithin cap week = true →
      weekTotal week ≤ cap * weekWorkingDays week
  | [], _ => Nat.le_refl 0
  | h :: t, hw => by
    have hh : h ≤ cap := of_decide_eq_true (band_left hw)
    have ih := week_total_le_cap_mul_days cap t (band_right hw)
    show h + weekTotal t ≤ cap * ((if h = 0 then 0 else 1) + weekWorkingDays t)
    by_cases hz : h = 0
    · rw [if_pos hz, Nat.zero_add, hz, Nat.zero_add]
      exact ih
    · rw [if_neg hz, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add hh ih

/-- Below ground, ss. 22A and 22C together already cap the week at 48 hours, matching the
explicit above-ground cap in s. 22B. -/
theorem mines_lawful_week_at_most_48 (aboveGround : Bool) (week : WeekHours)
    (h : minesWeekLawful aboveGround week = true) : weekTotal week ≤ 48 := by
  have h12 := band_left h
  have hdays : weekWorkingDays week ≤ 6 := of_decide_eq_true (band_right (band_left h12))
  have hcap : weekAllWithin 8 week = true := band_right h12
  exact Nat.le_trans (week_total_le_cap_mul_days 8 week hcap) (Nat.mul_le_mul_left 8 hdays)

def minesWomenText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Section 23C(1)–(3)"
    pdfFile := minesPdf
    pdfPage := 18
    verbatim := "No woman shall be employed in any part of a mine which is below ground. | No woman shall be allowed to work in a mine above ground between the hours of 7 P.M. and 6 A. M. | (3) The previsions of this section shall not apply to women who do to perform manual work | and are (a) holding positions of managerial or technical character ; or (b) employed in health and welfare services." }

def minesSupervisingStaffText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Section 24"
    pdfFile := minesPdf
    pdfPage := 19
    verbatim := "Nothing in section 22B, section 22C, section 23, sub-section (4) of section 23B, or in section 23C shall apply to persons who may by rules be defined to be persons holding responsible positions of managerial or technical character or employed in health and welfare services or employed in any confidential capacity." }

/-- `hour` is the clock hour (0–23) of work above ground. Section 23C(3) as printed reads
"who do to perform manual work and are", read here as women who do not perform manual work
and who hold managerial or technical positions or work in health and welfare services; both
conditions are needed. Persons that rules define under s. 24 as supervising staff are
also outside s. 23C; callers fold that into `nonManualWork` and `exemptPosition` only when
the rules so define them. -/
def minesWomanMayWork (belowGround : Bool) (hour : Nat) (nonManualWork exemptPosition : Bool) :
    Bool :=
  (nonManualWork && exemptPosition) || (!belowGround && decide (6 ≤ hour) && decide (hour < 19))

theorem mines_women_boundaries :
    minesWomanMayWork true 10 false false = false ∧
    minesWomanMayWork false 18 false false = true ∧
    minesWomanMayWork false 19 false false = false ∧
    minesWomanMayWork false 5 false false = false ∧
    minesWomanMayWork false 6 false false = true ∧
    minesWomanMayWork true 22 true true = true ∧
    minesWomanMayWork true 22 false true = false ∧
    minesWomanMayWork true 22 true false = false := by
  decide +kernel

def minesExemptionText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Section 25(1)–(5)"
    pdfFile := minesPdf
    pdfPage := 19
    verbatim := "In case of an emergency involving serious risk to the safety of the mine or of persons employed therein, the manager may, subject to the provisions of section 19, permit persons to be employed in contravention of section 22A. section 22B, section 22C, section 23 or sub-section (4) of section 23B on such work as may be necessary to protect the safety of the mine or of the persons employed therein: | he shall be allowed within two months from the date on which the weekly day of rest was due, compensatory days of rest equal in number to the days of rest of which he has been deprived. | be raised to not more than fifty-six hours in any week or ten hours in any day. | for a period not exceeding ninety days in arty calendar year, within the maximum limits of___ (a) ten hours of work in any one day, and (b) twelve hours of spread over, inclusive of intervals for rest or meal, in any one day. | (5) Subject to the maximum limits specified in sub-section (4), the appropriate Government may, by order, grant permanent exemption, to such extent and subject to such conditions as may be specified in the order, to a class of workers engaged either on preparatory car complementary work which must necessarily be carried on outside the mines or on work which is essentially intermittent" }

/-- Section 25(1): in an emergency involving serious risk to the mine's or workers' safety,
the manager may permit work beyond ss. 22A–22C, 23 and 23B(4), subject to s. 19, on work
needed to protect safety. The manager must record the fact at once. No numeric limit
applies, so this is a gate, not a ceiling. -/
def minesEmergencyWorkPermitted (seriousSafetyRisk workNeededForSafety : Bool) : Bool :=
  seriousSafetyRisk && workNeededForSafety

/-- Ceiling under a Chief Inspector's prior approval for prescribed continuous processes. -/
def minesContinuousProcessWithinCeiling (dayHours weekHours : Nat) : Bool :=
  decide (dayHours ≤ 10) && decide (weekHours ≤ 56)

/-- Temporary exemption for exceptional pressure of work. The same daily and spread-over
limits bound a s. 25(5) permanent exemption order, whose other terms are set by the order. -/
def minesTemporaryExemptionWithinCeiling (exemptionDaysThisCalendarYear dayHours spreadHours : Nat) :
    Bool :=
  decide (exemptionDaysThisCalendarYear ≤ 90) && decide (dayHours ≤ 10) && decide (spreadHours ≤ 12)

theorem mines_exemption_boundaries :
    minesContinuousProcessWithinCeiling 10 56 = true ∧
    minesContinuousProcessWithinCeiling 10 57 = false ∧
    minesContinuousProcessWithinCeiling 11 50 = false ∧
    minesTemporaryExemptionWithinCeiling 90 10 12 = true ∧
    minesTemporaryExemptionWithinCeiling 91 10 12 = false ∧
    minesTemporaryExemptionWithinCeiling 90 10 13 = false ∧
    minesEmergencyWorkPermitted true true = true ∧
    minesEmergencyWorkPermitted true false = false := by
  decide +kernel

def minesOvertimeText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Section 25A(1)"
    pdfFile := minesPdf
    pdfPage := 19
    verbatim := "Where in a mine a person. works for more than eight hours in any day or works for more than forty-night hours in any week, whether above ground or below ground, he shall in respect of such overtime work be entitled to wages at the rate of twice his ordinary rate of wages, the period of overtime work being calculated on a daily basis or weekly basis, whichever is more favourable to him." }

/-- Overtime on the daily basis: hours beyond eight on each day. -/
def minesDailyOvertime : WeekHours → Nat
  | [] => 0
  | h :: t => (h - 8) + minesDailyOvertime t

/-- Overtime on the weekly basis. The printed "forty-night" is read as forty-eight. -/
def minesWeeklyOvertime (week : WeekHours) : Nat := weekTotal week - 48

/-- The basis more favourable to the worker. -/
def minesOvertimeHours (week : WeekHours) : Nat :=
  max (minesDailyOvertime week) (minesWeeklyOvertime week)

/-- Pay for the overtime hours at twice the s. 25A Explanation ordinary rate. -/
def minesOvertimePay (ordinaryHourlyRate : Nat) (week : WeekHours) : Nat :=
  2 * ordinaryHourlyRate * minesOvertimeHours week

theorem mines_overtime_most_favourable (week : WeekHours) :
    minesDailyOvertime week ≤ minesOvertimeHours week ∧
    minesWeeklyOvertime week ≤ minesOvertimeHours week :=
  ⟨z_le_max_left _ _, z_le_max_right _ _⟩

theorem mines_overtime_examples :
    minesOvertimeHours [10, 10, 10, 10, 10, 0, 0] = 10 ∧
    minesOvertimeHours [8, 8, 8, 8, 8, 8, 1] = 1 ∧
    minesOvertimeHours [9, 9, 9, 9, 9, 9, 0] = 6 ∧
    minesOvertimeHours [8, 8, 8, 8, 8, 8, 0] = 0 ∧
    minesOvertimePay 100 [10, 10, 10, 10, 10, 0, 0] = 2000 := by
  decide +kernel

/-! ### Leave and holidays with wages (Chapter VI-A) -/

def minesAnnualLeaveText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Sections 28A (part), 28B(1)–(2), (4)"
    pdfFile := minesPdf
    pdfPage := 22
    verbatim := "nor shall such right or privilege be combined with or be in addition to, the benefits under the provisions of this Chapter. | Every person who has completed one year of continuous service in a mine shall be allowed during the subsequent period of twelve months leave with wages for a number of days calculated, at the rate of | (a) one day for every seventeen days of work performed below ground during the previous period of twelve months ; (b) one day for every twenty days of work performed above ground during the previous period of twelve months: | Provided that such person shall cease to earn leave under this section when the leave due to him amounts to twenty days: | (4) For the purpose of this section, a person shall be deemed to have completed a period of continuous service in a mine notwithstanding any interruption in service during that period due to" }

/-- Leave earned from the previous twelve months' work after a year of continuous service.
Below-ground and above-ground days are floored separately into whole blocks of seventeen
and twenty, and part-blocks earn nothing. Section 28B does not say how to round or whether
part-blocks of the two kinds combine; separate flooring is a modelling convention.
`continuousServiceYear` is supplied by the caller, who must apply the s. 28B(4) rule that
holidays, leave, sickness, maternity leave up to twelve weeks, lay-offs and lawful strikes or
illegal lockouts do not break continuity. A more favourable right under another law, award
or contract is saved by s. 28A but cannot be added to these benefits. -/
def minesAnnualLeaveEarned (continuousServiceYear : Bool) (belowGroundDays aboveGroundDays : Nat) :
    Nat :=
  if continuousServiceYear then belowGroundDays / 17 + aboveGroundDays / 20 else 0

/-- Leave due after crediting newly earned leave. Earning stops once twenty days are due;
refused leave credited above the limit under the second proviso is outside this model. -/
def minesLeaveDueAfterAccrual (leaveDue earned : Nat) : Nat :=
  if 20 ≤ leaveDue then leaveDue else min (leaveDue + earned) 20

theorem mines_leave_due_capped (leaveDue earned : Nat) (h : leaveDue ≤ 20) :
    minesLeaveDueAfterAccrual leaveDue earned ≤ 20 := by
  unfold minesLeaveDueAfterAccrual
  by_cases hc : 20 ≤ leaveDue
  · rw [if_pos hc]; exact h
  · rw [if_neg hc]; exact z_min_le_right _ _

def minesOtherLeaveText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Sections 28D and proviso, 28F"
    pdfFile := minesPdf
    pdfPage := 23
    verbatim := "Every person employed in a mine shall be entitled in a year to ten days' casual leave on full wages and sixteen days' sick leave on half average wages: | Provided that casual leave or sick leave admissible under this section shall not be accumulated and carried forward to the succeeding year. | Any person who has been allowed leave for not less than four days under section 28B shall, before his leave begins, be paid the wages due for the period of the leave allowed." }

/-- Yearly casual leave on full wages. Unlike s. 28B annual leave, unused casual and sick
leave is not carried forward (s. 28D proviso). -/
def minesCasualLeaveFullWageDays : Nat := 10

def minesSickLeaveHalfWageDays : Nat := 16

def minesLeaveWagesPaidInAdvance (annualLeaveDaysAllowed : Nat) : Bool :=
  decide (4 ≤ annualLeaveDaysAllowed)

theorem mines_leave_boundaries :
    minesAnnualLeaveEarned true 340 0 = 20 ∧ minesAnnualLeaveEarned true 0 300 = 15 ∧
    minesAnnualLeaveEarned true 16 19 = 0 ∧ minesAnnualLeaveEarned false 340 0 = 0 ∧
    minesLeaveDueAfterAccrual 15 10 = 20 ∧ minesLeaveDueAfterAccrual 20 5 = 20 ∧
    minesCasualLeaveFullWageDays = 10 ∧ minesSickLeaveHalfWageDays = 16 ∧
    minesLeaveWagesPaidInAdvance 3 = false ∧ minesLeaveWagesPaidInAdvance 4 = true := by
  decide +kernel

/-! ### Mines penalties (Chapter VIII) -/

def minesObstructionAndRecordsText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Sections 34(1)–(2), 35, 36, 37"
    pdfFile := minesPdf
    pdfPage := 32
    verbatim := "be punishable with imprisonment for a term which may extend to three months, or with fine which may extend to one thousand rupees, or with both. | shall be punishable with fine which may extend to six hundred rupees. | shall be punishable with imprisonment for a term which may extend to three months, or with fine which may extend to one thousand rupees, or with both. | shall be punishable with fine which may extend to four hundred rupees. | shall be punishable with fine which may extend to one thousand rupees." }

/-- s. 34(1): obstructing an inspector. -/
def minesObstructionCeiling : PenaltyCeiling := ⟨.term 3, .rupees 1000⟩

/-- s. 34(2): refusing to produce registers or preventing examination. -/
def minesRefusalToProduceCeiling : PenaltyCeiling := ⟨.none, .rupees 600⟩

/-- s. 35: falsification of certificates, plans, registers or records. -/
def minesFalsificationCeiling : PenaltyCeiling := ⟨.term 3, .rupees 1000⟩

/-- s. 36: omission to furnish plans, returns and the like. -/
def minesOmissionToFurnishCeiling : PenaltyCeiling := ⟨.none, .rupees 400⟩

/-- s. 37: unlawful employment or presence of persons, save as s. 25 permits. -/
def minesEmploymentContraventionCeiling : PenaltyCeiling := ⟨.none, .rupees 1000⟩

def minesGeneralAndDangerousText : StatutoryText :=
  { act := "Mines Act, 1923 (IV of 1923)"
    citation := "Sections 39, 40(1)–(2)"
    pdfFile := minesPdf
    pdfPage := 33
    verbatim := "shall be punish able with fine which may extend to two thousand rupees, and, in the case of a continuing contravention, with a further fine which may extend to two hundred rupees for every day on which the offender is proved to have persisted in the contravention after the date of the first conviction. | if such contravention results in loss of life, with imprisonment which may extend to one year, or with fine which may extend to four thousand rupees, or with both; or, if such contravention results in serious bodily injury, with imprisonment which may extend to six months, or with fine which may extend to two thousand rupees, or with both; or, if such contravention otherwise causes injury, or danger to workers or other persons in or about the mine with imprisonment which may extend to one month, or with fine which may extend to one thousand rupees or with both. | Where a person having been convicted under this section is again convicted thereunder, be shall be punishable with double the punishment provided by sub-section (1)." }

/-- s. 39 residual penalty, with the daily fine for persisting after first conviction. -/
def minesResidualFineCap (daysPersistedAfterFirstConviction : Nat) : Nat :=
  2000 + 200 * daysPersistedAfterFirstConviction

inductive MinesContraventionResult where
  | lossOfLife
  | seriousBodilyInjury
  | otherInjuryOrDanger
  deriving Repr

/-- s. 40: maximum months of imprisonment and maximum fine; a repeat conviction doubles
both under s. 40(2). -/
def minesDangerousContraventionCeiling (result : MinesContraventionResult) (repeatConviction : Bool) :
    Nat × Nat :=
  let base : Nat × Nat :=
    match result with
    | .lossOfLife => (12, 4000)
    | .seriousBodilyInjury => (6, 2000)
    | .otherInjuryOrDanger => (1, 1000)
  if repeatConviction then (2 * base.1, 2 * base.2) else base

theorem mines_repeat_conviction_doubles (result : MinesContraventionResult) :
    minesDangerousContraventionCeiling result true =
      (2 * (minesDangerousContraventionCeiling result false).1,
        2 * (minesDangerousContraventionCeiling result false).2) := by
  cases result <;> rfl

theorem mines_penalty_boundaries :
    minesDangerousContraventionCeiling .lossOfLife false = (12, 4000) ∧
    minesDangerousContraventionCeiling .lossOfLife true = (24, 8000) ∧
    minesDangerousContraventionCeiling .otherInjuryOrDanger true = (2, 2000) ∧
    minesResidualFineCap 0 = 2000 ∧ minesResidualFineCap 10 = 4000 ∧
    minesObstructionCeiling.prisonAtMost 3 = true ∧
    minesRefusalToProduceCeiling.fineAtMost 600 = true ∧
    minesOmissionToFurnishCeiling.fineAtMost 399 = false ∧
    minesEmploymentContraventionCeiling.prisonAtLeast 1 = false ∧
    minesFalsificationCeiling.fineAtMost 1000 = true := by
  decide +kernel

/-! ## Explosives Act, 1884 -/

def explosivesMinorViolationText : StatutoryText :=
  { act := "Explosives Act, 1884 (IV of 1884)"
    citation := "Section 5A(1)"
    pdfFile := explosivesPdf
    pdfPage := 6
    verbatim := "Where a licensee commits no minor violations which are non-malicious, he shall be liable to an administrative penalty not exceeding half a million rupees." }

def explosivesMajorViolationText : StatutoryText :=
  { act := "Explosives Act, 1884 (IV of 1884)"
    citation := "Section 5A(2)–(4)"
    pdfFile := explosivesPdf
    pdfPage := 7
    verbatim := "Where a licensee commits minor violations which are malicious, he shall be liable to an administrative penalty not exceeding one million rupees. | Where a licensee commits major violations which are non-malicious, he shall be liable to imprisonment not exceeding three years or a fine not exceeding ten million rupees or both. | Where a licensee commits major violations which are malicious, he shall be liable to imprisonment not exceeding seven years or a fine not exceeding twenty million rupees or both." }

inductive ExplosivesViolation where
  | minor
  | major
  deriving Repr

/-- Minor violations attract an administrative penalty (imposed by the Department under
s. 6B(1)); major violations are criminal and tried by an Anti-terrorism Court. Section
5A(1) as printed reads "commits no minor violations"; it is read as "commits minor
violations", in line with s. 5A(2)–(4). -/
inductive ExplosivesSanction where
  | administrative (capRupees : Nat)
  | criminal (ceiling : PenaltyCeiling)
  deriving Repr

def explosivesLicenseeSanction : ExplosivesViolation → Bool → ExplosivesSanction
  | .minor, false => .administrative 500000
  | .minor, true => .administrative 1000000
  | .major, false => .criminal ⟨.term 36, .rupees 10000000⟩
  | .major, true => .criminal ⟨.term 84, .rupees 20000000⟩

/-- The monetary cap of a s. 5A sanction. -/
def ExplosivesSanction.moneyCap : ExplosivesSanction → Nat
  | .administrative c => c
  | .criminal p => p.statedFine

/-- Malice doubles every monetary cap that s. 5A(1)–(4) sets for a licensee. Non-licensees
fall under other sections. -/
theorem explosives_malice_doubles_money_cap (v : ExplosivesViolation) :
    (explosivesLicenseeSanction v true).moneyCap =
      2 * (explosivesLicenseeSanction v false).moneyCap := by
  cases v <;> rfl

theorem explosives_licensee_ladder :
    (explosivesLicenseeSanction .minor false).moneyCap = 500000 ∧
    (explosivesLicenseeSanction .minor true).moneyCap = 1000000 ∧
    (explosivesLicenseeSanction .major false).moneyCap = 10000000 ∧
    (explosivesLicenseeSanction .major true).moneyCap = 20000000 := by
  decide +kernel

def explosivesProhibitedExplosiveText : StatutoryText :=
  { act := "Explosives Act, 1884 (IV of 1884)"
    citation := "Section 6(3)"
    pdfFile := explosivesPdf
    pdfPage := 7
    verbatim := "any explosive in contravention of a notification issued under sub-section (1), shall be punishable with fine which may extend to two million rupees" }

def explosivesProhibitedExplosiveCeiling : PenaltyCeiling := ⟨.none, .rupees 2000000⟩

def explosivesDisqualifiedPersonText : StatutoryText :=
  { act := "Explosives Act, 1884 (IV of 1884)"
    citation := "Section 6A(1)(a)(i)–(iv), (2)"
    pdfFile := explosivesPdf
    pdfPage := 8
    verbatim := "(i) who has not completed the age of eighteen years; or (ii) who has been sentenced on conviction of any offence involving violence or moral turpitude for a term of not less than six months at any time during a period of five years after the expiration of the sentence; or | (iv) whose licence under this Act has been cancelled, for contravention of the provisions of this Act or of the rules made thereunder, at any time during a period of five years from the date of cancellation of such licence; | shall be punishable with a fine which may extend to two million rupees." }

/-- Disqualification under s. 6A(1)(a). `violentSentence`: months of the sentence and
completed years since it expired, if sentenced for violence or moral turpitude.
`yearsSinceCancellation`: completed years since a licence was cancelled for breach. -/
def explosivesPersonDisqualified (completedYears : Nat) (violentSentence : Option (Nat × Nat))
    (peaceBondInForce : Bool) (yearsSinceCancellation : Option Nat) : Bool :=
  decide (completedYears < 18) ||
    (match violentSentence with
      | some (months, yearsSinceExpiry) => decide (6 ≤ months) && decide (yearsSinceExpiry < 5)
      | none => false) ||
    peaceBondInForce ||
    (match yearsSinceCancellation with
      | some y => decide (y < 5)
      | none => false)

def explosivesDisqualifiedPersonCeiling : PenaltyCeiling := ⟨.none, .rupees 2000000⟩

theorem explosives_disqualification_boundaries :
    explosivesPersonDisqualified 17 none false none = true ∧
    explosivesPersonDisqualified 18 none false none = false ∧
    explosivesPersonDisqualified 30 (some (6, 4)) false none = true ∧
    explosivesPersonDisqualified 30 (some (5, 0)) false none = false ∧
    explosivesPersonDisqualified 30 (some (6, 5)) false none = false ∧
    explosivesPersonDisqualified 30 none true none = true ∧
    explosivesPersonDisqualified 30 none false (some 4) = true ∧
    explosivesPersonDisqualified 30 none false (some 5) = false ∧
    explosivesDisqualifiedPersonCeiling.fineAtMost 2000000 = true ∧
    explosivesProhibitedExplosiveCeiling.prisonAtLeast 1 = false := by
  decide +kernel

def explosivesAppealText : StatutoryText :=
  { act := "Explosives Act, 1884 (IV of 1884)"
    citation := "Section 6B(2)–(3)"
    pdfFile := explosivesPdf
    pdfPage := 9
    verbatim := "(2) The Anti-terrorism Court established under the Anti-terrorism Act, 1997 (XXVII of 1997) shall have jurisdiction to try the offences under sub-sections (3) and (4) of section 5A. | Any person aggrieved by the decision of Anti-terrorist Court under sub-section (2) may prefer an appeal before the concerned High Court within thirty days from the date of communication of such decision or order." }

/-- Appeal to the High Court against an Anti-terrorism Court decision on a major violation
tried under s. 6B(2). Section 6B(3) does not cover the Department's administrative
penalties under s. 6B(1). -/
def explosivesAppealTimely (daysSinceCommunication : Nat) : Bool :=
  decide (daysSinceCommunication ≤ 30)

def explosivesAccidentNoticeFineText : StatutoryText :=
  { act := "Explosives Act, 1884 (IV of 1884)"
    citation := "Section 8(2)"
    pdfFile := explosivesPdf
    pdfPage := 9
    verbatim := "Whoever in contravention of sub-section (1) fails to give notice of any accident shall be punishable with fine which may extend to half a million rupees or if the accident is attended by loss" }

def explosivesAccidentNoticePrisonText : StatutoryText :=
  { act := "Explosives Act, 1884 (IV of 1884)"
    citation := "Section 8(2) (continued)"
    pdfFile := explosivesPdf
    pdfPage := 10
    verbatim := "of human life, with imprisonment for a term which may extend to three months, or with fine, or with both." }

/-- Failure to notify an accident; a fatal accident adds up to three months' imprisonment
and the fine has no stated maximum. -/
def explosivesAccidentNoticeCeiling (lossOfLife : Bool) : PenaltyCeiling :=
  if lossOfLife then ⟨.term 3, .unlimited⟩ else ⟨.none, .rupees 500000⟩

def explosivesArrestText : StatutoryText :=
  { act := "Explosives Act, 1884 (IV of 1884)"
    citation := "Section 13"
    pdfFile := explosivesPdf
    pdfPage := 12
    verbatim := "Whoever is found committing any act for which he is punishable under this Act or the rules under this Act, and which tends to cause explosion or fire in or about any place where an explosive is manufactured or stored, or any railway or port, or any carriage, aircraft or vessel, may be apprehended without a warrant by a Police-officer, or by the occupier of, or the agent or servant of, or other person authorized by the occupier of, that place, or by any agent or servant of, or other person authorized by, the railway administration of conservator of the port or the officer-in-charge of the air port" }

/-- Section 13 confers a power of arrest without warrant; it sets no penalty. The first
three arguments are the offence and circumstance gate. `byAuthorizedPerson`: the arrest
is made by a person s. 13 names, namely a police officer; the occupier of the place, or
the occupier's agent, servant or authorized person; or an agent, servant or authorized
person of the railway administration, the port conservator or the airport
officer-in-charge. -/
def explosivesArrestWithoutWarrant (foundCommittingPunishableAct tendsToCauseExplosionOrFire
    atCoveredPlace byAuthorizedPerson : Bool) : Bool :=
  foundCommittingPunishableAct && tendsToCauseExplosionOrFire && atCoveredPlace &&
    byAuthorizedPerson

theorem explosives_procedure_boundaries :
    explosivesAppealTimely 30 = true ∧ explosivesAppealTimely 31 = false ∧
    (explosivesAccidentNoticeCeiling false).fineAtMost 500000 = true ∧
    (explosivesAccidentNoticeCeiling false).prisonAtLeast 1 = false ∧
    (explosivesAccidentNoticeCeiling true).prisonAtMost 3 = true ∧
    explosivesArrestWithoutWarrant true true true true = true ∧
    explosivesArrestWithoutWarrant true false true true = false ∧
    explosivesArrestWithoutWarrant true true true false = false := by
  decide +kernel

/-! ## Pakistan Arms Ordinance, 1965 -/

/-- Promulgated by the Governor of West Pakistan as a provincial Ordinance. The printed
extent clause is kept as text; the Ordinance's present territorial reach is not modelled. -/
def armsOriginAndExtentText : StatutoryText :=
  { act := "Pakistan Arms Ordinance, 1965 (W.P. Ordinance XX of 1965)"
    citation := "Preamble; Section 1(2)"
    pdfFile := armsPdf
    pdfPage := 3
    verbatim := "AND WHEREAS the Provincial Assembly of West Pakistan is not in session and the Governor of West Pakistan is satisfied that circumstances exist which render immediate legislation necessary | (2) It extends to the whole of Pakistan except the Tribal Areas," }

def armsLicenceAppealText : StatutoryText :=
  { act := "Pakistan Arms Ordinance, 1965 (W.P. Ordinance XX of 1965)"
    citation := "Section 12(2)"
    pdfFile := armsPdf
    pdfPage := 10
    verbatim := "An appeal against an order of cancellation or suspension under clause (a) of sub-section (1) may be made by the person whose licence has been cancelled or suspended to the immediate official superior to the authority making the order, within sixty days of the receipt by him of a copy of the order where appeal lies to Government, and where appeal lies to any other authority, within thirty days of the receipt by him of a copy of the order." }

/-- Appeal against a cancellation or suspension by an officer, authority or District
Magistrate under s. 12(1)(a) only. Section 12(2) gives no appeal against a cancellation by a
convicting court or a Government notification under s. 12(1)(b). Days run from the
holder's receipt of a copy of the order. -/
def armsLicenceAppealTimely (appealToGovernment : Bool) (daysSinceCopyReceived : Nat) : Bool :=
  decide (daysSinceCopyReceived ≤ if appealToGovernment then 60 else 30)

theorem arms_appeal_boundaries :
    armsLicenceAppealTimely true 60 = true ∧ armsLicenceAppealTimely true 61 = false ∧
    armsLicenceAppealTimely false 30 = true ∧ armsLicenceAppealTimely false 31 = false := by
  decide +kernel

/-- `provisoListed`: cannon, grenade, bomb or rocket; light or heavy automatic weapon;
or rifle, musket, pistol or revolver at or above the listed bores, or ammunition for them. -/
inductive ArmsWeaponClass where
  | ordinary
  | provisoListed
  deriving Repr

/-- Months of imprisonment: the minimum the court must impose (0 where imprisonment is
optional) and the maximum. Ordinary cases may be punished with fine alone, with no stated
maximum fine. -/
structure SentenceBand where
  minMonths : Nat
  maxMonths : Nat
  deriving Repr

def armsSection13Text : StatutoryText :=
  { act := "Pakistan Arms Ordinance, 1965 (W.P. Ordinance XX of 1965)"
    citation := "Section 13, punishment and proviso"
    pdfFile := armsPdf
    pdfPage := 11
    verbatim := "shall be punished with imprisonment for a term which may extend to seven years, or with fine, or with both: | (a) cannon, grenade, bomb or rocket; or | shall be imprisonment for a term which is not less than three years." }

def armsSection13Band : ArmsWeaponClass → SentenceBand
  | .ordinary => ⟨0, 84⟩
  | .provisoListed => ⟨36, 84⟩

def armsSection14Text : StatutoryText :=
  { act := "Pakistan Arms Ordinance, 1965 (W.P. Ordinance XX of 1965)"
    citation := "Section 14(b) and proviso"
    pdfFile := armsPdf
    pdfPage := 11
    verbatim := "(b) on any search being made under Section 21, conceals or attempts to conceal any arms, ammunition or military stores, shall be punished with imprisonment for a term which may extend to seven years, or with fine, or with both : | shall be imprisonment for a term which is not less than two years." }

def armsSection14Band : ArmsWeaponClass → SentenceBand
  | .ordinary => ⟨0, 84⟩
  | .provisoListed => ⟨24, 84⟩

def armsSection16Text : StatutoryText :=
  { act := "Pakistan Arms Ordinance, 1965 (W.P. Ordinance XX of 1965)"
    citation := "Section 16 and proviso"
    pdfFile := armsPdf
    pdfPage := 12
    verbatim := "Shall be punished with imprisonment for a term which may extend to three years or with fine, or with both: | Shall be imprisonment for a term which is not less than one year." }

def armsSection16Band : ArmsWeaponClass → SentenceBand
  | .ordinary => ⟨0, 36⟩
  | .provisoListed => ⟨12, 36⟩

def armsMagistrateTrialText : StatutoryText :=
  { act := "Pakistan Arms Ordinance, 1965 (W.P. Ordinance XX of 1965)"
    citation := "Section 14-A(1)"
    pdfFile := armsPdf
    pdfPage := 11
    verbatim := "an offence, punishable under Section 13 or Section 14 shall, unless it has been committed in respect of any of the arms, ammunition or military stores referred to in the proviso to the said Section 13, be triable by a Magistrate of the First Class." }

/-- For offences under ss. 13–14 only: s. 14-A(1) does not reach s. 16. -/
def armsTriableByMagistrate (weapon : ArmsWeaponClass) : Bool :=
  match weapon with
  | .ordinary => true
  | .provisoListed => false

def armsIsProvisoListed : ArmsWeaponClass → Bool
  | .ordinary => false
  | .provisoListed => true

def armsMinorPenaltiesText : StatutoryText :=
  { act := "Pakistan Arms Ordinance, 1965 (W.P. Ordinance XX of 1965)"
    citation := "Sections 15, 17, 18, 19"
    pdfFile := armsPdf
    pdfPage := 12
    verbatim := "when the doing or omitting to do such act is not punishable under Sec. 13 or Section 14, be punished with fine which may extend to five hundred rupees. | shall be punished with fine which may extend to two hundred rupees. | punished with imprisonment for a term which may extend to six months, or with fine which may extend to Rs. 500 or with both. | shall be punished with imprisonment for a term which may extend to one month or with fine which may extend to two hundred rupees, or with both." }

def armsLicenceBreachCeiling : PenaltyCeiling := ⟨.none, .rupees 500⟩
def armsRuleBreachCeiling : PenaltyCeiling := ⟨.none, .rupees 200⟩
def armsFailureToInformCeiling : PenaltyCeiling := ⟨.term 6, .rupees 500⟩
def armsRefusalToProduceCeiling : PenaltyCeiling := ⟨.term 1, .rupees 200⟩

def armsConfiscationText : StatutoryText :=
  { act := "Pakistan Arms Ordinance, 1965 (W.P. Ordinance XX of 1965)"
    citation := "Section 20 and proviso"
    pdfFile := armsPdf
    pdfPage := 13
    verbatim := "it shall be in the discretion of the committing Court or magistrate further to direct that the whole or any portion of such arms, ammunition or military stores, and any vessel, vehicle or any other type of transport used to convey the same, and any type of package or container in which the same may have been concealed, together with the other contents of such package or container shall be confiscated : | Provided that where such conviction is in respect of an offence punishable under this Ordinance with imprisonment for not less than twelve months, the Court or the magistrate convicting such person shall direct that the whole or any portion of such arms, ammunition or military stores shall be confiscated." }

/-- Read as an offence with a minimum term of at least twelve months. Mandatory
confiscation then covers the whole or any portion of the arms, ammunition or military
stores only; confiscating conveyances, packages, containers and their contents remains
discretionary under the main paragraph, as does all confiscation in other cases. -/
def armsConfiscationMandatory (band : SentenceBand) : Bool := decide (12 ≤ band.minMonths)

theorem arms_bands_well_formed (w : ArmsWeaponClass) :
    (armsSection13Band w).minMonths ≤ (armsSection13Band w).maxMonths ∧
    (armsSection14Band w).minMonths ≤ (armsSection14Band w).maxMonths ∧
    (armsSection16Band w).minMonths ≤ (armsSection16Band w).maxMonths := by
  cases w <;> decide +kernel

/-- Under ss. 13, 14 and 16, mandatory s. 20 confiscation (of the whole or part of the arms,
ammunition or military stores) applies exactly to proviso-listed weapons. Under ss. 13 and
14 those are also the cases s. 14-A(1) keeps from magistrate trial. Section 14-A(1) does
not cover s. 16, so for s. 16 the theorem states only the confiscation result. -/
theorem arms_proviso_weapon_consequences (w : ArmsWeaponClass) :
    armsConfiscationMandatory (armsSection13Band w) = !armsTriableByMagistrate w ∧
    armsConfiscationMandatory (armsSection14Band w) = !armsTriableByMagistrate w ∧
    armsConfiscationMandatory (armsSection16Band w) = armsIsProvisoListed w := by
  cases w <;> decide +kernel

theorem arms_minor_penalty_boundaries :
    armsLicenceBreachCeiling.fineAtMost 500 = true ∧
    armsLicenceBreachCeiling.prisonAtLeast 1 = false ∧
    armsFailureToInformCeiling.prisonAtMost 6 = true ∧
    armsRefusalToProduceCeiling.fineAtMost 199 = false ∧
    armsRuleBreachCeiling.fineAtMost 200 = true := by
  decide +kernel

end Statutes.TransportAndSafety
