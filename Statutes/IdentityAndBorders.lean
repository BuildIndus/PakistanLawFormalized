import Statutes.Source

/-! # Identity, registration, passports, borders, emigration and public assembly
Five federal statutes, every number checked against the official primary-source PDF:

1. **National Database and Registration Authority Ordinance, 2000 (VIII of 2000)** —
   s. 3(3) (Chairman and *not less than five* members — the statutory DEFAULT minimum, which
   the second proviso lets the Federal Government increase or decrease by Gazette
   notification), s. 3(5) (three-year term; retirement at sixty-five), s. 3(6) (vacancy filled
   within sixty days), s. 3(9) (vacancy/defect validity saving), s. 4(2) (quorum of three),
   s. 4(4) (majority of members present; casting vote on a tie), s. 9(1) (registration at
   eighteen; minors within one month of birth), s. 10(1) (National Identity Card at eighteen),
   s. 17(1) (surrender within sixty days of death), s. 18(1)–(3) (show-cause notice; closed
   list of cancellation grounds; appeal within thirty days), s. 19(1) (no passport at eighteen
   without an NIC), s. 20 (power to exempt), ss. 28, 29(2), 30.
   NOTE: the ninety-day NIC application window is printed in **s. 30(1)(e)** (an offence), not
   in s. 10, and the one-month clock in **s. 9(1)** governs registration of a newborn citizen.
2. **Passports Act, 1974 (XX of 1974)** — s. 4(1)–(3) (age twelve; one year; non-bailable),
   s. 6(1)–(2) (three years; trafficking minimum six months and Rs. 1,000; clause (b)
   bailable), s. 7(4) (twenty-four hours), s. 8(2)–(4) (show cause; two-week post-impounding
   hearing; no notice in subversion cases; review within thirty days), s. 13(3) (six months).
3. **Foreigners Act, 1946 (XXXI of 1946)** — s. 9 (burden of proof), s. 14(1)–(2) (three
   years; illegal entry ten years and fine up to Rs. 10,000), s. 14A (no bail),
   s. 14C (post-sentence custody not exceeding three months). The Act prints NO numeric clock
   for detention orders under s. 3(2)(g) / s. 4(1), so no theorem here bounds total confinement
   under the Act.
4. **Emigration Ordinance, 1979 (XVIII of 1979)** — s. 2(1)(e) (sons "not above the age of
   twenty-one"; "incapacitated sons above the age of twenty-one"), s. 2(1)(ja) (six months
   abroad), s. 4B(1) (fifteen days), s. 16(2)(g) (minimum
   emigration age is delegated to rules — the Ordinance itself prints NO numeric minimum age),
   ss. 17–23 penalties (as amended by Act VIII of 2025), s. 24(6) proviso (deemed sanction after
   sixty days), s. 24A (appeal within forty-five days).
5. **Peaceful Assembly and Public Order Act, 2024 (XIX of 2024)** — s. 2(a) (more than fifteen
   persons), s. 3(1) (seven days; forty-eight hours), s. 4(3), 4(6)–(8) (permission and
   designated-area gate; recall; Red Zones), s. 5(4) and s. 6 (fifteen-day
   appeal/revision clocks; fifteen-day decision, extension capped at fifteen days, then
   deemed granted), s. 8 (three years; ten years for a repeat offence).

Every hand-written theorem is kernel-checked with zero axioms (no `simp`, no `omega`). -/

namespace Statutes.IdentityAndBorders

private def nadraPdf : String :=
  "pdfs/administrator413b54beecc75f8df45c9a57fcea6d16-c44cb2547652.pdf"

private def passportsPdf : String :=
  "pdfs/administrator0ca6ad9e71e29aa62dce67b3f67aff45-d4b410b77453.pdf"

private def foreignersPdf : String :=
  "pdfs/administrator8922590399098ddfed00a6db56f2f91b-b22ee065d1db.pdf"

private def emigrationPdf : String :=
  "pdfs/administrator134638c99323be93a26c9cb34428ac7f-75ddfa88fac2.pdf"

private def assemblyPdf : String :=
  "pdfs/administrator4ccd7794a621e3a9c55730ad39238412-1b14114b29af.pdf"

/-- A statutory punishment band. Terms are in months; fines in rupees. `fineCap = none` means
the statute prints no ceiling. `imprisonmentMandatory` / `fineMandatory` record whether the
provision joins the components with "and" (cumulative) rather than "or" (alternative). -/
structure Penalty where
  maxMonths             : Nat
  minMonths             : Nat
  fineCap               : Option Nat
  fineFloor             : Nat
  imprisonmentMandatory : Bool
  fineMandatory         : Bool
  deriving Repr

/-! ## 1. NADRA Ordinance, 2000 — governance -/

def nadraS3CompositionText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 3(3), 3(5)"
    pdfFile := nadraPdf
    pdfPage := 7
    verbatim := "(3) The Authority shall consist of a Chairman, also to be called the Registrar General of Pakistan, and not less than five members to be appointed by the Federal Government: | (5) The Chairman and a member shall, unless he resigns or is removed from office earlier as hereinafter provided, hold office for a term of three years and shall be eligible for reappointment for | Provided that a Chairman or a member shall retire on attaining the age of sixty five years." }

def nadraS3MembersProvisoText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 3(3), second proviso (added by Act V of 2007, s. 2)"
    pdfFile := nadraPdf
    pdfPage := 7
    verbatim := "Provided further that the Federal Government may, from time to time, by notification in the official Gazette, increase or decrease the number of members and prescribe mode of their appointment as it may deem fit" }

def nadraS3ValiditySavingText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 3(9)"
    pdfFile := nadraPdf
    pdfPage := 8
    verbatim := "(9) No act or proceeding of the Authority shall be invalid by reason only of the existence of a vacancy in, or defect in the constitution of, the Authority." }

/-- s. 3(3): the statutory DEFAULT minimum number of members besides the Chairman ("not less
than five", the words "not less than" having been inserted by Act V of 2007). This is not an
immutable floor: under the second proviso to s. 3(3) (`nadraS3MembersProvisoText`, added by the
same Act) the Federal Government may, by notification in the official Gazette, "increase or
decrease the number of members". `5` is therefore the figure that governs only absent such a
notification; this module does not model any notified number. -/
def nadraMinMembers : Nat := 5
def nadraTermYears : Nat := 3
def nadraRetirementAge : Nat := 65

/-- s. 3(3), default composition: a Chairman and at least five members, **absent a Gazette
notification under the second proviso varying the number of members** (in which case the
notified number, not `5`, governs and this predicate does not apply).

This is a composition check only, not a validity test: by s. 3(9)
(`nadraS3ValiditySavingText`) no act or proceeding of the Authority is invalid by reason only
of a vacancy in, or defect in the constitution of, the Authority, so `false` here does not by
itself invalidate anything the Authority does. -/
def authorityDulyComposed (membersExclChairman : Nat) : Bool :=
  decide (nadraMinMembers ≤ membersExclChairman)

/-- s. 3(5) proviso: a Chairman or member must retire on attaining the age of sixty-five. -/
def mayHoldNadraOffice (age : Nat) : Bool := decide (age < nadraRetirementAge)

/-- **s. 3(5) term vs. retirement:** anyone appointed at age 63 or 64 hits the retirement age
before a full three-year term can run — the proviso truncates the term. -/
theorem nadra_retirement_truncates_term (a : Nat) (h : 63 ≤ a) :
    nadraRetirementAge < a + nadraTermYears := Nat.add_le_add_right h 3

/-- s. 3(5) proviso at its boundary: 64 may hold office, 65 may not. -/
theorem nadra_retirement_boundary :
    mayHoldNadraOffice 64 = true ∧ mayHoldNadraOffice 65 = false := ⟨rfl, rfl⟩

def nadraS3VacancyText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 3(6)"
    pdfFile := nadraPdf
    pdfPage := 8
    verbatim := "(6) In case of vacancy occurring due to death, resignation or removal of the Chairman or a member, the Federal Government shall within a period not exceeding sixty days, appoint an other qualified person to fill such vacancy." }

def nadraVacancyFillDays : Nat := 60

/-- s. 3(6): a vacancy is filled in time if filled within sixty days. -/
def vacancyFilledInTime (daysSinceVacancy : Nat) : Bool :=
  decide (daysSinceVacancy ≤ nadraVacancyFillDays)

theorem nadra_vacancy_boundary :
    vacancyFilledInTime 60 = true ∧ vacancyFilledInTime 61 = false := ⟨rfl, rfl⟩

def nadraS4QuorumText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 4(2)"
    pdfFile := nadraPdf
    pdfPage := 8
    verbatim := "(2) Three members shall constitute a quorum for a meeting of the Authority requiring a decision by the Authority." }

def nadraS4MajorityText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 4(4)"
    pdfFile := nadraPdf
    pdfPage := 9
    verbatim := "(4) The decisions of the Authority shall be taken by the majority of its members present, and in case of a tie, the member presiding a meeting shall have a casting vote." }

def nadraQuorum : Nat := 3

/-- s. 4(2) + s. 4(4): outcome of a vote with `present` members, `yes`/`no` votes and the
presiding member's casting preference. `none` = no valid decision (no quorum, or no majority of
members present and no tie). -/
def authorityResolution (present yes no : Nat) (presiderYes : Bool) : Option Bool :=
  if present < nadraQuorum then none
  else if present < 2 * yes then some true
  else if present < 2 * no then some false
  else if yes = no then some presiderYes
  else none

/-- **s. 4(2)/(4) minority control:** with only a bare quorum present, TWO members bind the
Authority — one third of the smallest Authority under the s. 3(3) statutory DEFAULT (Chairman +
five members). The "one third" ratio holds only for that default: a Gazette notification under
the second proviso to s. 3(3) may increase or decrease the number of members, while the s. 4(2)
quorum of three is fixed by the Ordinance itself; and by s. 3(9) a vacancy or defect in
constitution does not by itself invalidate the decision. -/
theorem nadra_two_members_bind_authority :
    authorityResolution 3 2 1 false = some true ∧
    2 * 3 = 1 + nadraMinMembers := ⟨rfl, rfl⟩

/-- s. 4(2): below quorum nothing can be decided, even unanimously. -/
theorem nadra_no_decision_without_quorum (present yes no : Nat) (b : Bool)
    (h : present < nadraQuorum) : authorityResolution present yes no b = none := by
  dsimp only [authorityResolution]
  rw [if_pos h]

/-- s. 4(4): on a tie the presiding member's casting vote decides. -/
theorem nadra_casting_vote (b : Bool) : authorityResolution 4 2 2 b = some b := by
  cases b <;> rfl

/-- s. 4(2) vs. s. 3(3): the quorum is exactly half of the statutory-DEFAULT minimum Authority
(1 + 5), i.e. absent a Gazette notification under the second proviso to s. 3(3) increasing or
decreasing the number of members; if the number is so varied the "half" relation no longer
holds, the quorum of three being fixed by s. 4(2). The `authorityDulyComposed` boundary (4 vs.
5) is likewise the default one, and s. 3(9) saves acts done despite a defect in constitution. -/
theorem nadra_quorum_half_minimum_authority :
    2 * nadraQuorum = 1 + nadraMinMembers ∧ authorityDulyComposed 4 = false ∧
    authorityDulyComposed 5 = true := ⟨rfl, rfl, rfl⟩

/-! ## 2. NADRA Ordinance — registration, NIC, cards -/

def nadraS9RegistrationText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 9(1)"
    pdfFile := nadraPdf
    pdfPage := 13
    verbatim := "9. Registration of citizens.—(1) Every citizen in or out of Pakistan who has attained the age of eighteen years shall get himself and a parent or guardian of every citizen who has not attained that age shall, not later than one month after the birth of such citizen, get such citizen registered in accordance with the provisions of this Ordinance:" }

def nadraS9ExtensionText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 9(1), first proviso"
    pdfFile := nadraPdf
    pdfPage := 14
    verbatim := "Provided that the Authority may, on case-to-case basis, extend the period for registration of a citizen who has not attained the age of eighteen years:" }

def nadraAdultAge : Nat := 18
def nadraNewbornRegistrationMonths : Nat := 1

inductive RegistrationDuty where
  | self
  | parentOrGuardian
  deriving DecidableEq, Repr

/-- s. 9(1): who bears the registration duty. -/
def s9DutyBearer (age : Nat) : RegistrationDuty :=
  if nadraAdultAge ≤ age then .self else .parentOrGuardian

/-- s. 9(1) and first proviso: a minor is registered in time if registered within one month
after birth plus any case-specific extension granted by the Authority (calendar months). -/
def minorRegistrationTimely (monthsAfterBirth extensionMonths : Nat) : Bool :=
  decide (monthsAfterBirth ≤ nadraNewbornRegistrationMonths + extensionMonths)

theorem nadra_s9_duty_switch :
    s9DutyBearer 17 = .parentOrGuardian ∧ s9DutyBearer 18 = .self := ⟨rfl, rfl⟩

/-- s. 9(1): without an extension, registration two months after birth is late; the
Authority's proviso power can cure it. -/
theorem nadra_s9_one_month_clock :
    minorRegistrationTimely 1 0 = true ∧ minorRegistrationTimely 2 0 = false ∧
    minorRegistrationTimely 2 1 = true := ⟨rfl, rfl, rfl⟩

def nadraS10NicText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 10(1)"
    pdfFile := nadraPdf
    pdfPage := 14
    verbatim := "10. National Identity Cards. —(1) The Authority shall issue or renew, or cause to be issued or renewed, in such manner and on terms and conditions, subject to every citizen who has attained the age of eighteen years and got himself registered under section 9, a card to be called National Identity Card in such form, with such period of validity upon payment of such fee in such form and manner as may be prescribed:" }

/-- s. 10(1): an NIC is issuable to a registered citizen aged eighteen or more. -/
def nicIssuable (age : Nat) (registered : Bool) : Bool :=
  decide (nadraAdultAge ≤ age) && registered

theorem nadra_no_nic_below_eighteen (age : Nat) (r : Bool) (h : age < nadraAdultAge) :
    nicIssuable age r = false := by
  dsimp only [nicIssuable]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

def nadraS19PassportText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 19(1)"
    pdfFile := nadraPdf
    pdfPage := 17
    verbatim := "19. Cards necessary for certain purposes. —(1) No citizen who has attained the age of eighteen years but does not possess or produce a National Identity Card shall be granted a passport, permit or other travel document for going out of Pakistan." }

/-- s. 19(1): a citizen aged eighteen or more without an NIC may not be granted a passport. -/
def passportBarredForNoNic (age : Nat) (hasNic : Bool) : Bool :=
  decide (nadraAdultAge ≤ age) && !hasNic

/-- **s. 19 ⇒ s. 10 coherence:** whoever is barred from a passport for lacking an NIC is, once
registered, age-eligible for an NIC. -/
theorem nadra_s19_bar_implies_s10_eligible (age : Nat)
    (h : passportBarredForNoNic age false = true) : nicIssuable age true = true := by
  dsimp only [passportBarredForNoNic, nicIssuable] at *
  cases hd : decide (nadraAdultAge ≤ age) with
  | false => rw [hd] at h; exact h
  | true => rfl

def nadraS30_1Text : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 30(1)(d)–(f) and penalty"
    pdfFile := nadraPdf
    pdfPage := 21
    verbatim := "(e) does not, without reasonable cause, apply for a National Identity Card within ninety days of his attaining the age of eighteen years; or | shall, in addition to any other penalty to which he may be liable under any other law, be punishable with rigorous imprisonment for a term which may extend to six months, or with fine not exceeding fifty thousand rupees, or with both." }

def nadraS20ExemptionText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 20"
    pdfFile := nadraPdf
    pdfPage := 17
    verbatim := "20. Power to exempt. The Federal Government, or with the approval of Federal Government, the Authority or any officer authorised by the Authority in this behalf may, by order, in special circumstances to be recorded in writing exempt any person or class of persons from the requirement of possessing or producing any card for any purpose for which it is required by or under this Ordinance, or any rules or regulations made thereunder, to be possessed or produced." }

def nicApplicationGraceDays : Nat := 90

/-- s. 30(1)(e): failing, without reasonable cause, to apply for an NIC within ninety days of
turning eighteen. -/
def nicApplicationOffence (daysSinceEighteenth : Nat) (applied reasonableCause : Bool) : Bool :=
  !applied && !reasonableCause && decide (nicApplicationGraceDays < daysSinceEighteenth)

def nadraS30_1Penalty : Penalty :=
  { maxMonths := 6, minMonths := 0, fineCap := some 50000, fineFloor := 0,
    imprisonmentMandatory := false, fineMandatory := false }

/-- **Eighteenth-birthday grace gap (s. 19(1) vs. s. 30(1)(e)):** during the ninety-day window
after turning eighteen, a citizen commits no offence by lacking an NIC, yet s. 19(1) already
bars a passport.

The gap is the default position only: under s. 20 (`nadraS20ExemptionText`) the Federal
Government — or, with its approval, the Authority or an authorised officer — may by order, in
special circumstances recorded in writing, exempt any person or class of persons from the
requirement of possessing or producing a card. `passportBarredForNoNic` does not model such an
exemption order, so this theorem states the s. 19(1) bar absent a s. 20 exemption. -/
theorem nadra_grace_gap (d : Nat) (h : d ≤ nicApplicationGraceDays) :
    nicApplicationOffence d false false = false ∧ passportBarredForNoNic 18 false = true := by
  dsimp only [nicApplicationOffence]
  rw [decide_eq_false (Nat.not_lt_of_le h)]
  exact ⟨rfl, rfl⟩

/-- s. 30(1)(e): after day ninety, absent reasonable cause, the offence is complete. -/
theorem nadra_nic_offence_after_ninety (d : Nat) (h : nicApplicationGraceDays < d) :
    nicApplicationOffence d false false = true := by
  dsimp only [nicApplicationOffence]
  rw [decide_eq_true h]
  rfl

def nadraS30LossText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 30(1)(c)"
    pdfFile := nadraPdf
    pdfPage := 20
    verbatim := "(c) fails, without reasonable cause, to report to any Registration Officer any loss of a card within thirty days of such loss;" }

def cardLossReportDays : Nat := 30

def nadraS17SurrenderText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 17(1)"
    pdfFile := nadraPdf
    pdfPage := 16
    verbatim := "(1) In case of the death of any holder of a card or certificate issued under this Ordinance, his card or certificate shall be surrendered or given up to the District Registrar, or any other person or authority prescribed by regulations, by the spouse, heir, next of kin, parent or guardian, as the case may be, of such holder within sixty days of such death." }

def cardSurrenderAfterDeathDays : Nat := 60

/-- s. 30(1)(c) vs. s. 17(1): a lost card must be reported in half the time allowed to the
heirs for surrendering a deceased holder's card. -/
theorem nadra_loss_vs_death_clock :
    2 * cardLossReportDays = cardSurrenderAfterDeathDays := rfl

def nadraS18NoticeText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 18(1), proviso"
    pdfFile := nadraPdf
    pdfPage := 16
    verbatim := "Provided that no order shall be made unless such person has been given notice in writing calling upon him to show cause why the order should not be made." }

def nadraS18AppealText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 18(3)"
    pdfFile := nadraPdf
    pdfPage := 17
    verbatim := "(3) Any person in respect of whose card an order under sub-section (1) has been made may, within thirty days of the order, appeal to the Federal Government against the order and the decision of the Federal Government in appeal shall be final: Provided that no order on such appeal shall be passed unless the appellant has been given an opportunity of being heard." }

def nadraS18GroundsText : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 18(2)"
    pdfFile := nadraPdf
    pdfPage := 16
    verbatim := "(2) An order under sub-section (1) cancelling, impounding or confiscating a card may be made only if there is reason to believe | the card has been obtained by a person who is not eligible to hold such card, by posing himself as eligible; | more than one cards have been obtained by the same person on the same eligibility criteria; | the particulars shown on the card have been obliterated or tampered with; or | the card is forged." }

def nadraCardAppealDays : Nat := 30

def nadraS28Text : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 28"
    pdfFile := nadraPdf
    pdfPage := 20
    verbatim := "shall be punishable with imprisonment for a term which may extend to five years, or with fine which may extend to one million rupees, or with both:" }

def nadraS28Penalty : Penalty :=
  { maxMonths := 60, minMonths := 0, fineCap := some 1000000, fineFloor := 0,
    imprisonmentMandatory := false, fineMandatory := false }

def nadraS29Text : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 29(2)"
    pdfFile := nadraPdf
    pdfPage := 20
    verbatim := "(2) Whoever contravenes the provisions of sub-section (1) shall be punished with rigorous imprisonment for a term which may extend to fourteen years, or with fine commensurate with the nature of offence and harm, if any, caused to a particular registration or database system as aforesaid by such contravention, but in any case not less than one million rupees, or with both." }

def nadraS29Penalty : Penalty :=
  { maxMonths := 168, minMonths := 0, fineCap := none, fineFloor := 1000000,
    imprisonmentMandatory := false, fineMandatory := false }

def nadraS30_2Text : StatutoryText :=
  { act := "National Database and Registration Authority Ordinance, 2000 (VIII of 2000)"
    citation := "Section 30(2) (as amended by Act XIX of 2011)"
    pdfFile := nadraPdf
    pdfPage := 21
    verbatim := "(e) holds more than one card on the same eligibility criteria; or | be punishable with rigorous imprisonment for a term which may extend to five years or with fine not exceeding one hundred thousand rupees, or with both:" }

def nadraS30_2Penalty : Penalty :=
  { maxMonths := 60, minMonths := 0, fineCap := some 100000, fineFloor := 0,
    imprisonmentMandatory := false, fineMandatory := false }

/-- **NADRA penalty ladder:** s. 30(1) (6 months / Rs. 50,000) < s. 30(2) (5 years /
Rs. 100,000 — exactly double) ≤ s. 28 (5 years / Rs. 1 million) < s. 29(2) (14 years); and
the s. 29(2) fine FLOOR equals the s. 28 fine CEILING. -/
theorem nadra_penalty_ladder :
    nadraS30_1Penalty.maxMonths < nadraS30_2Penalty.maxMonths ∧
    nadraS30_2Penalty.maxMonths = nadraS28Penalty.maxMonths ∧
    nadraS28Penalty.maxMonths < nadraS29Penalty.maxMonths ∧
    nadraS30_2Penalty.fineCap = some (2 * 50000) ∧
    nadraS28Penalty.fineCap = some nadraS29Penalty.fineFloor := by
  refine ⟨?_, rfl, ?_, rfl, rfl⟩ <;> decide

/-! ## 3. Passports Act, 1974 -/

def passportsS4Text : StatutoryText :=
  { act := "Passports Act, 1974 (XX of 1974)"
    citation := "Section 4(1)"
    pdfFile := passportsPdf
    pdfPage := 2
    verbatim := "4. Punishment for contravention of sections 3, etc. —(1) A citizen of Pakistan who is of the age of twelve years or more shall be punishable with imprisonment for a term which may extend to one year, or with fine, or with both, if he—" }

def passportsS4CustodianText : StatutoryText :=
  { act := "Passports Act, 1974 (XX of 1974)"
    citation := "Section 4(2)–(3)"
    pdfFile := passportsPdf
    pdfPage := 3
    verbatim := "an offence punishable under subsection (1) or sub-section (2) shall be non-bailable. | (2) A person departing from or entering, or attempting to depart from or enter, Pakistan in whose custody or charge a person who has not attained the age of twelve years departs from or enters, or attempts to depart from or enter, Pakistan in contravention of section 3 or clause (b) of sub-section (1) shall, in addition to any penalty to which he may be otherwise liable, be liable to the penalty provided for in that sub-section." }

def passportLiabilityAge : Nat := 12

def passportsS4Penalty : Penalty :=
  { maxMonths := 12, minMonths := 0, fineCap := none, fineFloor := 0,
    imprisonmentMandatory := false, fineMandatory := false }

/-- Who answers under s. 4 for an unlawful departure/entry by a citizen of the given age. -/
inductive S4Liable where
  | traveller
  | custodian
  deriving DecidableEq, Repr

/-- s. 4(1)–(2): a traveller aged twelve or more is personally liable; for a child under twelve
the accompanying custodian bears the s. 4(1) penalty. -/
def s4LiablePerson (age : Nat) : S4Liable :=
  if passportLiabilityAge ≤ age then .traveller else .custodian

/-- s. 4(3): offences under s. 4(1)–(2) are non-bailable. -/
def s4NonBailable : Bool := true

theorem passports_s4_age_boundary :
    s4LiablePerson 11 = .custodian ∧ s4LiablePerson 12 = .traveller := ⟨rfl, rfl⟩

/-- **Passports s. 4 vs. NADRA s. 19 (ages 12–17):** a citizen aged 12–17 is already criminally
liable for departing without a passport, but is neither NIC-eligible (NADRA s. 10) nor
refused a passport for lacking an NIC (NADRA s. 19). -/
theorem passport_liability_precedes_nic (age : Nat) (h12 : 12 ≤ age) (h18 : age < 18) :
    s4LiablePerson age = .traveller ∧ nicIssuable age true = false ∧
    passportBarredForNoNic age false = false := by
  have h12' : passportLiabilityAge ≤ age := h12
  have h18' : ¬ nadraAdultAge ≤ age := Nat.not_le_of_gt h18
  refine ⟨?_, nadra_no_nic_below_eighteen age true h18, ?_⟩
  · dsimp only [s4LiablePerson]
    rw [if_pos h12']
  · dsimp only [passportBarredForNoNic]
    rw [decide_eq_false h18']
    rfl

def passportsS6Text : StatutoryText :=
  { act := "Passports Act, 1974 (XX of 1974)"
    citation := "Section 6(1)"
    pdfFile := passportsPdf
    pdfPage := 3
    verbatim := "6. Penalties for certain offences relating to passport.—(1) A person shall be punishable with imprisonment which may-extend to three years, or with fine, or with both, if he— | (h) traffics in passports or any documents required for obtaining a passport; or" }

def passportsS6ProvisoText : StatutoryText :=
  { act := "Passports Act, 1974 (XX of 1974)"
    citation := "Section 6(1) proviso, 6(2)"
    pdfFile := passportsPdf
    pdfPage := 4
    verbatim := "Provided that a person guilty of an offence punishable under clause (h) shall be punished with rigorous imprisonment for a term which shall not be less than six months and with fine which shall not be less than one thousand rupees. (2) Notwithstanding anything contained in the Code of Criminal Procedure, 1898 (Act V of 1898), an offence punishable under clause (b) of sub-section (1) shall be a bailable offence." }

inductive S6Clause where
  | a | b | c | d | e | f | g | h | i | j
  deriving DecidableEq, Repr

/-- s. 6(1) with the clause-(h) proviso: trafficking carries mandatory rigorous imprisonment of
at least six months and a fine of at least Rs. 1,000 (within the three-year ceiling). -/
def passportsS6Penalty : S6Clause → Penalty
  | .h => { maxMonths := 36, minMonths := 6, fineCap := none, fineFloor := 1000,
            imprisonmentMandatory := true, fineMandatory := true }
  | _  => { maxMonths := 36, minMonths := 0, fineCap := none, fineFloor := 0,
            imprisonmentMandatory := false, fineMandatory := false }

/-- s. 6(2): only clause (b) (false attestation) is declared bailable by the Act itself. -/
def s6DeclaredBailable : S6Clause → Bool
  | .b => true
  | _  => false

/-- s. 6: only trafficking (clause (h)) has a statutory minimum; every clause shares the
three-year ceiling. -/
theorem passports_s6_minimum_only_for_trafficking (cl : S6Clause) :
    (passportsS6Penalty cl).maxMonths = 36 ∧
    ((passportsS6Penalty cl).minMonths = 0 ∨ cl = .h) := by
  cases cl <;> first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr rfl⟩

def passportsS7Text : StatutoryText :=
  { act := "Passports Act, 1974 (XX of 1974)"
    citation := "Section 7(4)"
    pdfFile := passportsPdf
    pdfPage := 4
    verbatim := "(4) Every officer making an arrest under this section shall, within a period of twenty-four hours of such arrest exclusive of the time necessary for the journey from the place of arrest to the court of the nearest Magistrate, take or send the person arrested before a Magistrate having jurisdiction in the case or before the officer incharge of the nearest police station;" }

def arrestProductionHours : Nat := 24

/-- s. 7(4): production is in time if made within twenty-four hours exclusive of journey time. -/
def producedInTime (hoursSinceArrest journeyHours : Nat) : Bool :=
  decide (hoursSinceArrest ≤ arrestProductionHours + journeyHours)

/-- s. 7(4): journey time only ever extends the twenty-four-hour clock. -/
theorem passports_s7_journey_excluded (j : Nat) : producedInTime 24 j = true := by
  dsimp only [producedInTime]
  have hj : 24 ≤ arrestProductionHours + j := Nat.le_add_right 24 j
  rw [decide_eq_true hj]

def passportsS8NoticeText : StatutoryText :=
  { act := "Passports Act, 1974 (XX of 1974)"
    citation := "Section 8(2) and proviso (subs. by Act XV of 1992)"
    pdfFile := passportsPdf
    pdfPage := 4
    verbatim := "(2) Subject to sub-section (3), before making an order under sub-section (1) in respect of the passport issued to any person, the Federal Government shall give such person notice in writing calling upon him to show cause why the order should not made: | Provided that no such notice need be given in the case of an order impounding a Passport if it is necessary in the opinion of the Secretary or such other officer to take immediate action, but an opportunity to show cause against the making of the order shall be afforded to the person to whom the order relates, within two weeks from the making of the order." }

def passportsS8ReviewText : StatutoryText :=
  { act := "Passports Act, 1974 (XX of 1974)"
    citation := "Section 8(3)–(4)"
    pdfFile := passportsPdf
    pdfPage := 5
    verbatim := "it shall not be necessary to give to such person the notice provided for in sub-section (2) or to afford him an opportunity of being heard. | (4) Any person in respect of whose passport an order under sub-section (1) has been made in the circumstances referred to in sub-Section (3) may, within thirty days of the date of the order, apply to the Federal Government for a review of the order; and the decision of the Federal Government in review shall be final." }

inductive OrderKind where
  | returnRequired
  | cancel
  | impound
  | confiscate
  deriving DecidableEq, Repr

structure DocOrderFacts where
  kind          : OrderKind
  urgent        : Bool   -- immediate action necessary in the Secretary's/officer's opinion
  subversive    : Bool   -- s. 8(3) reason to believe of subversive/prejudicial activities
  deriving DecidableEq, Repr

def passportPostHearingDays : Nat := 14
def passportReviewDays : Nat := 30

/-- s. 8(2)–(3): is a prior show-cause notice required? -/
def passportPriorNotice (f : DocOrderFacts) : Bool :=
  match f.subversive, f.kind, f.urgent with
  | true,  _,        _    => false
  | false, .impound, true => false
  | false, _,        _    => true

/-- s. 8(2) proviso: post-order show-cause window (two weeks) for urgent impounding. -/
def passportPostOrderHearing (f : DocOrderFacts) : Option Nat :=
  match f.subversive, f.kind, f.urgent with
  | false, .impound, true => some passportPostHearingDays
  | _,     _,        _    => none

/-- s. 8(4): review (within thirty days) lies only in the s. 8(3) subversion cases. -/
def passportReview (f : DocOrderFacts) : Option Nat :=
  if f.subversive then some passportReviewDays else none

/-- NADRA s. 18(1) proviso: a card order always requires a prior show-cause notice. This is the
PROCEDURAL requirement only; whether any order cancelling, impounding or confiscating a card
can be made at all is governed by the closed list of grounds in s. 18(2)
(`nadraS18GroundsText`), which this function does not model. -/
def nadraPriorNotice (_ : DocOrderFacts) : Bool := true

/-- **Passports s. 8 has no procedural dead end:** every passport order is preceded by notice,
followed by a two-week hearing, or open to thirty-day review. -/
theorem passport_s8_no_dead_end (f : DocOrderFacts) :
    passportPriorNotice f = true ∨ passportPostOrderHearing f = some 14 ∨
    passportReview f = some 30 := by
  obtain ⟨k, u, s⟩ := f
  cases s <;> cases k <;> cases u <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-- s. 8(2) proviso: urgency dispenses with prior notice ONLY for impounding — never for
cancellation, confiscation or a return order (outside s. 8(3)). -/
theorem passport_urgency_only_impound (k : OrderKind) (hk : k ≠ .impound) :
    passportPriorNotice ⟨k, true, false⟩ = true := by
  cases k with
  | impound => exact absurd rfl hk
  | returnRequired => rfl
  | cancel => rfl
  | confiscate => rfl

/-- **NADRA s. 18 vs. Passports s. 8(3) — a PROCEDURAL comparison.** Where s. 8(3) of the
Passports Act applies ("subversive" facts), a passport may be cancelled with no notice and no
hearing, whereas the NADRA s. 18(1) proviso allows no exception to prior show-cause notice;
both statutes give the same thirty-day window to challenge (NADRA appeal s. 18(3); passport
review s. 8(4)).

The theorem does NOT say a NADRA card can be cancelled on "subversive" facts after notice.
NADRA s. 18(2) (`nadraS18GroundsText`) confines cancellation, impounding and confiscation to a
closed list — reason to believe that (a) the card was obtained by an ineligible person posing
as eligible, (b) more than one card was obtained by the same person on the same eligibility
criteria, (c) the particulars on the card have been obliterated or tampered with, or (d) the
card is forged. Subversive or prejudicial activity is not among them, so on those facts alone
a NADRA card may not be cancelled at all; `nadraPriorNotice` records only that, whatever the
ground, notice is never dispensed with. -/
theorem nadra_vs_passport_cancellation :
    let f : DocOrderFacts := ⟨.cancel, true, true⟩
    passportPriorNotice f = false ∧ passportPostOrderHearing f = none ∧
    nadraPriorNotice f = true ∧ passportReview f = some nadraCardAppealDays := ⟨rfl, rfl, rfl, rfl⟩

/-- Outside s. 8(3) no review lies under s. 8(4). -/
theorem passport_no_review_unless_subversive (k : OrderKind) (u : Bool) :
    passportReview ⟨k, u, false⟩ = none := rfl

def passportsS13Text : StatutoryText :=
  { act := "Passports Act, 1974 (XX of 1974)"
    citation := "Section 13(3)"
    pdfFile := passportsPdf
    pdfPage := 6
    verbatim := "(3) Rules made under sub-section (1) may provide that a contravention thereof shall be punishable with imprisonment for a term which may extend to six months, or with fine, or with both." }

def passportsRulesMaxMonths : Nat := 6

/-- Passports penalty ladder: rules (6 months) < s. 4 (1 year) < s. 6 (3 years); the
trafficking floor equals the rule-breach ceiling. -/
theorem passports_penalty_ladder :
    passportsRulesMaxMonths < passportsS4Penalty.maxMonths ∧
    passportsS4Penalty.maxMonths < (passportsS6Penalty .a).maxMonths ∧
    (passportsS6Penalty .h).minMonths = passportsRulesMaxMonths := by
  refine ⟨?_, ?_, rfl⟩ <;> decide

/-! ## 4. Foreigners Act, 1946 -/

def foreignersS9Text : StatutoryText :=
  { act := "Foreigners Act, 1946 (XXXI of 1946)"
    citation := "Section 9"
    pdfFile := foreignersPdf
    pdfPage := 8
    verbatim := "whether any person is or is not a foreigner or is or is not a foreigner of a particular class or description the onus of proving that such person is not a foreigner or is not a foreigner of such particular class or description, as the case may be, shall, notwithstanding anything contained in the Evidence Act, 1872 (I of 1872), lie upon such person." }

/-- s. 9: outside s. 8, a person is treated as a foreigner unless he discharges the onus of
proving otherwise. -/
def treatedAsForeigner (provedNotForeigner : Bool) : Bool := !provedNotForeigner

theorem foreigners_s9_onus : treatedAsForeigner false = true := rfl

def foreignersS14Text : StatutoryText :=
  { act := "Foreigners Act, 1946 (XXXI of 1946)"
    citation := "Section 14(1)–(2) (subs. by Ord. XXV of 2000)"
    pdfFile := foreignersPdf
    pdfPage := 9
    verbatim := "he shall, except as otherwise provided herein, be punished with imprisonment for a term which may extend to three years and shall also be liable to fine, | (2) Where any person knowingly enters into Pakistan illegally, he shall be guilty of an offence under this Act and shall be punished with imprisonment for a term which may extend to ten years and fine which may extend to ten thousand rupees." }

def foreignersS14_1Penalty : Penalty :=
  { maxMonths := 36, minMonths := 0, fineCap := none, fineFloor := 0,
    imprisonmentMandatory := true, fineMandatory := false }

def foreignersS14_2Penalty : Penalty :=
  { maxMonths := 120, minMonths := 0, fineCap := some 10000, fineFloor := 0,
    imprisonmentMandatory := true, fineMandatory := true }

def foreignersS14ABailText : StatutoryText :=
  { act := "Foreigners Act, 1946 (XXXI of 1946)"
    citation := "Section 14A"
    pdfFile := foreignersPdf
    pdfPage := 9
    verbatim := "any person accused of an offence punishable under sub-section (2) of section 14 shall not be released on bail if there appear reasonable grounds for believing that he has been guilty of such an offence." }

/-- s. 14A: bail barred for a s. 14(2) accused where reasonable grounds of guilt appear. -/
def s14ABailBarred (illegalEntryCharge reasonableGrounds : Bool) : Bool :=
  illegalEntryCharge && reasonableGrounds

def foreignersS14CText : StatutoryText :=
  { act := "Foreigners Act, 1946 (XXXI of 1946)"
    citation := "Section 14C"
    pdfFile := foreignersPdf
    pdfPage := 10
    verbatim := "14C. Custody pending deportation. A foreigner, having no permission to stay in Pakistan, who has been convicted and sentenced to imprisonment under this Act shall not be released on the expiry of the sentence and shall continue to remain in custody for a period not exceeding three months to enable arrangements for his deportation to be finalized." }

def postSentenceCustodyMonths : Nat := 3

/-- s. 14C: post-sentence custody is lawful only for a convicted foreigner without permission
to stay, and only up to three months. -/
def postSentenceCustodyLawful (noPermission convicted : Bool) (monthsAfterSentence : Nat) : Bool :=
  noPermission && convicted && decide (monthsAfterSentence ≤ postSentenceCustodyMonths)

theorem foreigners_s14C_boundary :
    postSentenceCustodyLawful true true 3 = true ∧
    postSentenceCustodyLawful true true 4 = false ∧
    postSentenceCustodyLawful false true 1 = false := ⟨rfl, rfl, rfl⟩

/-- **s. 14(2) maximum sentence + s. 14C post-sentence custody = 123 months.** This is plain
arithmetic on two printed ceilings: the maximum single s. 14(2) sentence for knowing illegal
entry (10 years = 120 months) plus the maximum s. 14C custody pending deportation after that
sentence expires (3 months).

It is NOT a bound on how long a person can be confined under the Act. It does not cover:
* detention or confinement under an order made under s. 3(2)(g), carried out under s. 4(1),
  for which the Act prints no time limit at all;
* pre-trial custody of a s. 14(2) accused who is refused bail under s. 14A;
* further sentences (up to three years each) under s. 14(1) for other contraventions of the
  Act or of orders under it, which may run consecutively to the s. 14(2) sentence. -/
theorem foreigners_s14_2_max_sentence_plus_s14C_custody :
    foreignersS14_2Penalty.maxMonths + postSentenceCustodyMonths = 123 := rfl

/-- **Illegal entry: Foreigners Act s. 14(2) vs. Passports Act s. 4(1)(b).** Knowing illegal
entry under the Foreigners Act (s. 14(2): 10 years, mandatory imprisonment AND fine, s. 14A
bail bar) carries ten times the ceiling for a citizen entering without a passport (Passports
Act s. 4(1)(b): 1 year, imprisonment OR fine).

The "foreigner vs. citizen" label is a gloss drawn from the Foreigners Act's subject-matter,
not from the words of s. 14(2), which literally reads "Where any person knowingly enters into
Pakistan illegally" — "any person", not "any foreigner". The theorem compares the two penalty
bands only; it does not decide whether s. 14(2) can reach a citizen. -/
theorem foreigner_vs_citizen_entry :
    foreignersS14_2Penalty.maxMonths = 10 * passportsS4Penalty.maxMonths ∧
    foreignersS14_2Penalty.imprisonmentMandatory = true ∧
    passportsS4Penalty.imprisonmentMandatory = false ∧
    s14ABailBarred true true = true := ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Emigration Ordinance, 1979 -/

def emigrationS2DependentText : StatutoryText :=
  { act := "Emigration Ordinance, 1979 (XVIII of 1979)"
    citation := "Section 2(1)(e)"
    pdfFile := emigrationPdf
    pdfPage := 3
    verbatim := "in relation to an emigrant, means the spouse, sons not above the age of twenty‑one years, and unmarried sisters and daughters of the emigrant, and includes aged or incapacitated parents, incapacitated sons above the age of twenty‑one years and widowed and divorced sisters and daughters of the emigrant wholly dependent upon and residing with the emigrant" }

inductive Relation where
  | spouse
  | son
  | daughter
  | sister
  | parent
  deriving DecidableEq, Repr

structure Relative where
  relation              : Relation
  age                   : Nat
  unmarried             : Bool
  widowedOrDivorced     : Bool
  aged                  : Bool   -- relevant to parents only ("aged or incapacitated parents")
  incapacitated         : Bool   -- parents, and sons above twenty-one ("incapacitated sons")
  whollyDependentResiding : Bool
  deriving DecidableEq, Repr

def dependentSonAgeLimit : Nat := 21

/-- s. 2(1)(e): the core list (spouse, sons not above 21, unmarried sisters and daughters) plus
the inclusive list, read as qualified by "wholly dependent upon and residing with the
emigrant". The inclusive list distinguishes "aged or incapacitated parents" from
"incapacitated sons above the age of twenty-one years": age alone qualifies a parent but never
a son, so the son branch tests `incapacitated` only. (The closing limb of the definition, on
the children of widowed or divorced sisters and daughters, is not modelled.) -/
def isDependent (r : Relative) : Bool :=
  match r.relation with
  | .spouse => true
  | .son => decide (r.age ≤ dependentSonAgeLimit) ||
            (r.incapacitated && r.whollyDependentResiding)
  | .daughter | .sister => r.unmarried || (r.widowedOrDivorced && r.whollyDependentResiding)
  | .parent => (r.aged || r.incapacitated) && r.whollyDependentResiding

/-- **s. 2(1)(e) gender asymmetry:** an unmarried daughter is a dependent at any age; a
non-incapacitated son ceases to be one above twenty-one. -/
theorem emigration_dependent_gender_asymmetry (a : Nat) (h : 21 < a) :
    isDependent ⟨.daughter, a, true, false, false, false, false⟩ = true ∧
    isDependent ⟨.son, a, true, false, false, false, false⟩ = false := by
  refine ⟨rfl, ?_⟩
  dsimp only [isDependent]
  have h' : ¬ a ≤ dependentSonAgeLimit := Nat.not_le_of_gt h
  rw [decide_eq_false h']
  rfl

/-- **s. 2(1)(e) "aged" qualifies parents, not sons:** a son above twenty-one who is "aged" but
not incapacitated is not a dependent even if wholly dependent on and residing with the
emigrant; an incapacitated son in the same position is; and an aged (not incapacitated) parent
is. -/
theorem emigration_incapacity_not_age_for_sons (a : Nat) (h : 21 < a) :
    isDependent ⟨.son, a, false, false, true, false, true⟩ = false ∧
    isDependent ⟨.son, a, false, false, false, true, true⟩ = true ∧
    isDependent ⟨.parent, a, false, false, true, false, true⟩ = true := by
  have h' : ¬ a ≤ dependentSonAgeLimit := Nat.not_le_of_gt h
  refine ⟨?_, ?_, rfl⟩
  · dsimp only [isDependent]
    rw [decide_eq_false h']
    rfl
  · dsimp only [isDependent]
    rw [decide_eq_false h']
    rfl

def emigrationS2OverseasText : StatutoryText :=
  { act := "Emigration Ordinance, 1979 (XVIII of 1979)"
    citation := "Section 2(1)(ja) (ins. by Act XVIII of 2016)"
    pdfFile := emigrationPdf
    pdfPage := 4
    verbatim := "who is working or residing abroad permanently or temporarily for not less than six months" }

/-- s. 2(1)(ja): an "Overseas Pakistani" (citizen or NICOP holder) abroad six months or more. -/
def isOverseasPakistani (citizenOrNicop : Bool) (monthsAbroad : Nat) : Bool :=
  citizenOrNicop && decide (6 ≤ monthsAbroad)

theorem emigration_overseas_boundary :
    isOverseasPakistani true 5 = false ∧ isOverseasPakistani true 6 = true := ⟨rfl, rfl⟩

def emigrationS4BText : StatutoryText :=
  { act := "Emigration Ordinance, 1979 (XVIII of 1979)"
    citation := "Section 4B(1) (ins. by Act XVIII of 2016)"
    pdfFile := emigrationPdf
    pdfPage := 5
    verbatim := "shall, in accordance with such procedure as may be prescribed and within fifteen days of receipt of such complaint, refer it to the Government concerned for appropriate action, with a copy to the complainant." }

def complaintReferralDays : Nat := 15

def emigrationS16AgeText : StatutoryText :=
  { act := "Emigration Ordinance, 1979 (XVIII of 1979)"
    citation := "Section 16(2)(g)"
    pdfFile := emigrationPdf
    pdfPage := 9
    verbatim := "(g) the age below which person of either sex may not emigrate except as dependents;" }

/-- s. 16(2)(g): the minimum emigration age is NOT printed in the Ordinance; it is a rule-made
parameter (`none` = no rule). Dependents are exempt by the text itself. -/
def emigrationAgeBar (ruleMinAge : Option Nat) (age : Nat) (asDependent : Bool) : Bool :=
  match ruleMinAge with
  | none => false
  | some m => decide (age < m) && !asDependent

/-- s. 16(2)(g): whatever minimum age the rules fix, it never bars emigration as a dependent;
and absent a rule, the Ordinance itself imposes no age bar. -/
theorem emigration_age_bar_spares_dependents (rule : Option Nat) (age : Nat) :
    emigrationAgeBar rule age true = false ∧ emigrationAgeBar none age false = false := by
  refine ⟨?_, rfl⟩
  cases rule with
  | none => rfl
  | some m =>
    dsimp only [emigrationAgeBar]
    cases decide (age < m) <;> rfl

def emigrationS17Text : StatutoryText :=
  { act := "Emigration Ordinance, 1979 (XVIII of 1979)"
    citation := "Section 17(1) (subs. by Act VIII of 2025)"
    pdfFile := emigrationPdf
    pdfPage := 9
    verbatim := "17. Unlawful emigration, etc.―(1) Whoever, except in conformity with the provisions of this Ordinance and the rules, emigrates or departs or attempts to emigrate or depart shall be punishable with imprisonment for a term which may extend to five years and with fine up to one million rupees." }

def emigrationS17_2Text : StatutoryText :=
  { act := "Emigration Ordinance, 1979 (XVIII of 1979)"
    citation := "Section 17(2)(i)–(ii)"
    pdfFile := emigrationPdf
    pdfPage := 10
    verbatim := "(i) for a first offence, with imprisonment for a term which may extend to five years, or with fine, or with both ; and (ii) for a second or subsequent offence, with imprisonment for a term which may extend to seven years, or with fine, or with both." }

def emigrationS18to20Text : StatutoryText :=
  { act := "Emigration Ordinance, 1979 (XVIII of 1979)"
    citation := "Sections 18–20 (s. 18 subs. by Act VIII of 2025)"
    pdfFile := emigrationPdf
    pdfPage := 10
    verbatim := "shall be punishable with imprisonment for a term which may extend to fourteen years and with fine up to two million rupees. | be punishable with imprisonment for a term which may extend to five years, or with fine, or with both. | be punishable with fine which may extend to ten thousand rupees." }

def emigrationS22to23Text : StatutoryText :=
  { act := "Emigration Ordinance, 1979 (XVIII of 1979)"
    citation := "Sections 22–23 (s. 22 subs. by Act VIII of 2025)"
    pdfFile := emigrationPdf
    pdfPage := 11
    verbatim := "shall be punishable with imprisonment for a term which may extend to fourteen years and with fine up to two million rupees. | 23. Penalty for other offences.—Whoever contravenes, or fails to comply with, any of the provisions of this Ordinance or the rules shall, if no other penalty is provided by this Ordinance for such contravention or failure, be punishable with imprisonment for a term which may extend to one year and with fine." }

inductive EmigrationOffence where
  | s17_1_unlawfulEmigration
  | s17_2_facilitationFirst
  | s17_2_facilitationRepeat
  | s18_fraudulentInducement
  | s19_falseGovtRepresentation
  | s20_abandoningForeignEmployer
  | s22_illegalFees
  | s23_residual
  deriving DecidableEq, Repr

/-- Emigration Ordinance ss. 17–23 punishment bands (fine figures as amended by Act VIII of
2025). -/
def emigrationPenalty : EmigrationOffence → Penalty
  | .s17_1_unlawfulEmigration =>
      { maxMonths := 60, minMonths := 0, fineCap := some 1000000, fineFloor := 0,
        imprisonmentMandatory := true, fineMandatory := true }
  | .s17_2_facilitationFirst =>
      { maxMonths := 60, minMonths := 0, fineCap := none, fineFloor := 0,
        imprisonmentMandatory := false, fineMandatory := false }
  | .s17_2_facilitationRepeat =>
      { maxMonths := 84, minMonths := 0, fineCap := none, fineFloor := 0,
        imprisonmentMandatory := false, fineMandatory := false }
  | .s18_fraudulentInducement =>
      { maxMonths := 168, minMonths := 0, fineCap := some 2000000, fineFloor := 0,
        imprisonmentMandatory := true, fineMandatory := true }
  | .s19_falseGovtRepresentation =>
      { maxMonths := 60, minMonths := 0, fineCap := none, fineFloor := 0,
        imprisonmentMandatory := false, fineMandatory := false }
  | .s20_abandoningForeignEmployer =>
      { maxMonths := 0, minMonths := 0, fineCap := some 10000, fineFloor := 0,
        imprisonmentMandatory := false, fineMandatory := true }
  | .s22_illegalFees =>
      { maxMonths := 168, minMonths := 0, fineCap := some 2000000, fineFloor := 0,
        imprisonmentMandatory := true, fineMandatory := true }
  | .s23_residual =>
      { maxMonths := 12, minMonths := 0, fineCap := none, fineFloor := 0,
        imprisonmentMandatory := true, fineMandatory := true }

/-- s. 17(2): a repeat facilitation offence raises the ceiling from five to seven years. -/
theorem emigration_repeat_escalation :
    (emigrationPenalty .s17_2_facilitationFirst).maxMonths + 24 =
    (emigrationPenalty .s17_2_facilitationRepeat).maxMonths := rfl

/-- ss. 18 and 22 (14 years, Rs. 2 million) double the s. 17(1) fine cap, and their prison
ceiling equals NADRA s. 29(2). Abandoning a foreign employer (s. 20) is fine-only. -/
theorem emigration_penalty_structure :
    (emigrationPenalty .s18_fraudulentInducement).fineCap = some (2 * 1000000) ∧
    (emigrationPenalty .s17_1_unlawfulEmigration).fineCap = some 1000000 ∧
    (emigrationPenalty .s22_illegalFees).maxMonths = nadraS29Penalty.maxMonths ∧
    (emigrationPenalty .s20_abandoningForeignEmployer).maxMonths = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- **Leaving Pakistan unlawfully — two statutes, two ceilings.** Unlawful emigration (Emigration
Ordinance s. 17(1): 5 years AND fine up to Rs. 1 million) carries five times the ceiling for
departing without a passport (Passports Act s. 4(1)(a): 1 year OR fine). -/
theorem emigration_vs_passport_departure :
    (emigrationPenalty .s17_1_unlawfulEmigration).maxMonths = 5 * passportsS4Penalty.maxMonths ∧
    (emigrationPenalty .s17_1_unlawfulEmigration).fineMandatory = true ∧
    passportsS4Penalty.fineMandatory = false := ⟨rfl, rfl, rfl⟩

def emigrationS24SanctionText : StatutoryText :=
  { act := "Emigration Ordinance, 1979 (XVIII of 1979)"
    citation := "Section 24(6) proviso (subs. by Act VI of 1985)"
    pdfFile := emigrationPdf
    pdfPage := 12
    verbatim := "Provided that, in a case in which the complaint is not accompanied by such sanction, the Special Court shall, immediately on its receipt, refer the matter to the Federal Government; and, if the required sanction is neither received nor refused within sixty days of the receipt of the reference by the Federal Government, such sanction shall be deemed to have been duly accorded." }

def sanctionDeemingDays : Nat := 60

/-- s. 24(6) proviso: sanction is deemed accorded once sixty days pass with neither grant nor
refusal. -/
def sanctionDeemedAccorded (daysSinceReceipt : Nat) (received refused : Bool) : Bool :=
  !received && !refused && decide (sanctionDeemingDays < daysSinceReceipt)

/-- s. 24(6): government silence beyond sixty days ⇒ deemed sanction; an express refusal
blocks deeming forever. -/
theorem emigration_deemed_sanction (d : Nat) (h : sanctionDeemingDays < d) :
    sanctionDeemedAccorded d false false = true ∧
    sanctionDeemedAccorded d false true = false := by
  dsimp only [sanctionDeemedAccorded]
  rw [decide_eq_true h]
  exact ⟨rfl, rfl⟩

def emigrationS24AText : StatutoryText :=
  { act := "Emigration Ordinance, 1979 (XVIII of 1979)"
    citation := "Section 24A (ins. by Act XI of 1987)"
    pdfFile := emigrationPdf
    pdfPage := 12
    verbatim := "A person sentenced by a Special Court may, within forty-five days of the order, prefer an appeal to the High Court. | the person in respect of whom the offence is alleged to have been committed may, within a period of forty-five days, appeal, to the High Court against the order." }

def specialCourtAppealDays : Nat := 45

/-- s. 24A: convict and victim share the same forty-five-day window, fifteen days longer than
the thirty-day NADRA s. 18(3) / Passports s. 8(4) windows. -/
theorem emigration_appeal_window :
    specialCourtAppealDays = nadraCardAppealDays + 15 ∧
    nadraCardAppealDays = passportReviewDays := ⟨rfl, rfl⟩

/-! ## 6. Peaceful Assembly and Public Order Act, 2024 (Islamabad Capital Territory) -/

def assemblyS2Text : StatutoryText :=
  { act := "Peaceful Assembly and Public Order Act, 2024 (XIX of 2024)"
    citation := "Section 2(a)"
    pdfFile := assemblyPdf
    pdfPage := 2
    verbatim := "means any public, religious or political gathering, rally, sit in or concourse of more than fifteen persons in or on any public road or any other public place or premises wholly or partly open to the air;" }

/-- s. 2(a): a gathering is an "Assembly" only above fifteen persons. -/
def isAssembly (persons : Nat) : Bool := decide (15 < persons)

theorem assembly_threshold : isAssembly 15 = false ∧ isAssembly 16 = true := ⟨rfl, rfl⟩

def assemblyS3Text : StatutoryText :=
  { act := "Peaceful Assembly and Public Order Act, 2024 (XIX of 2024)"
    citation := "Section 3(1) and provisos"
    pdfFile := assemblyPdf
    pdfPage := 3
    verbatim := "(1) The Event Coordinator of the assembly shall apply in writing under his signature to the District Magistrate not later than seven days of the intended date of the assembly: Provided that if the application is not filed earlier than seven days of the intended date of the assembly, the District Magistrate may decline the permission if Event Coordinator fails to provide justifiable and reasonable grounds for late filing of the application: Provided further that no application for holding of assembly shall be entertained if file less than forty-eight hours of the commencement of the assembly." }

def applicationLeadHours : Nat := 7 * 24
def applicationCutoffHours : Nat := 48

inductive ApplicationStatus where
  | timely
  | lateJustified
  | lateMayBeDeclined
  | notEntertained
  deriving DecidableEq, Repr

/-- s. 3(1): status of an application filed `hoursBefore` hours before commencement (seven days
modelled as 168 hours). -/
def s3Status (hoursBefore : Nat) (justified : Bool) : ApplicationStatus :=
  if hoursBefore < applicationCutoffHours then .notEntertained
  else if hoursBefore < applicationLeadHours then
    (if justified then .lateJustified else .lateMayBeDeclined)
  else .timely

/-- s. 3(1) second proviso: inside forty-eight hours no justification can save an application. -/
theorem assembly_48h_absolute_bar (h : Nat) (j : Bool) (hh : h < 48) :
    s3Status h j = .notEntertained := by
  dsimp only [s3Status]
  have h' : h < applicationCutoffHours := hh
  rw [if_pos h']

/-- s. 3(1): filed seven days (168 hours) or more ahead, the application is timely. -/
theorem assembly_seven_day_timely (h : Nat) (j : Bool) (hh : 168 ≤ h) :
    s3Status h j = .timely := by
  dsimp only [s3Status]
  have h1 : ¬ h < applicationCutoffHours := Nat.not_lt_of_le (Nat.le_trans (by decide : 48 ≤ 168) hh)
  have h2 : ¬ h < applicationLeadHours := Nat.not_lt_of_le hh
  rw [if_neg h1, if_neg h2]

/-- s. 3(1) first proviso: the late window [48 h, 168 h) turns on justification. -/
theorem assembly_late_window :
    s3Status 48 true = .lateJustified ∧ s3Status 167 false = .lateMayBeDeclined := ⟨rfl, rfl⟩

def assemblyS4Text : StatutoryText :=
  { act := "Peaceful Assembly and Public Order Act, 2024 (XIX of 2024)"
    citation := "Section 4(3), 4(6)"
    pdfFile := assemblyPdf
    pdfPage := 4
    verbatim := "(3) The District Magistrate shall not permit any assembly in any other area other than the defined designated area. | (6) No assembly shall take place without prior permission of the District Magistrate." }

def assemblyS4RecallRedZoneText : StatutoryText :=
  { act := "Peaceful Assembly and Public Order Act, 2024 (XIX of 2024)"
    citation := "Section 4(7)–(8)"
    pdfFile := assemblyPdf
    pdfPage := 4
    verbatim := "(7) The District Magistrate may, by order in writing, recall or amend any order passed by him | (8) The Government may, by notification in the official Gazette, designate a specific area of the ICT as a Red Zone or High Security Zone, thereby prohibiting all types of assemblies in that area." }

/-- **ss. 3–4 permission / designated-area gate only.** By s. 4(6) no assembly may take place
without the District Magistrate's prior permission, and by s. 4(3) permission may be given only
for the defined designated area; a gathering of fifteen or fewer is not an "Assembly" (s. 2(a))
and is outside the gate. `true` means only that this gate is passed — it is a NECESSARY, not a
sufficient, condition of lawfulness under the Act. Independently of this gate an assembly can be
barred or brought to an end by:
* a ban imposed by the District Magistrate under s. 5;
* recall or amendment of the permission under s. 4(7) (`assemblyS4RecallRedZoneText`);
* a Red Zone / High Security Zone notification under s. 4(8), "prohibiting all types of
  assemblies in that area";
* a command to disperse under s. 7 (and dispersal by force under s. 7(2));
* departure from the locality, route, date, time and manner fixed in the order (s. 4(4)).
None of these is modelled by this function. -/
def assemblyLawful (persons : Nat) (permitted designatedArea : Bool) : Bool :=
  !isAssembly persons || (permitted && designatedArea)

/-- s. 4(6): above fifteen persons, the ss. 3–4 gate fails without prior permission, whatever
the area. (The converse does not hold as a statement of lawfulness — see `assemblyLawful`.) -/
theorem assembly_permission_needed (n : Nat) (hn : 15 < n) (d : Bool) :
    assemblyLawful n false d = false := by
  dsimp only [assemblyLawful, isAssembly]
  rw [decide_eq_true hn]
  rfl

def assemblyS5Text : StatutoryText :=
  { act := "Peaceful Assembly and Public Order Act, 2024 (XIX of 2024)"
    citation := "Section 5(4)"
    pdfFile := assemblyPdf
    pdfPage := 5
    verbatim := "(4) Any person or organization affected by the ban may file a revision before the Chief Commissioner within fifteen days of the issuance of the order." }

def assemblyS6Text : StatutoryText :=
  { act := "Peaceful Assembly and Public Order Act, 2024 (XIX of 2024)"
    citation := "Section 6(1)–(4)"
    pdfFile := assemblyPdf
    pdfPage := 5
    verbatim := "(1) The Event Coordinator or any person concerned aggrieved by an order passed by the District Magistrate, may prefer an appeal in writing before the Chief Commissioner within fifteen days. | Provided that such order shall be passed not later than fifteen days from the date of filling of Appeal or within such extended period as the Chief Commissioner, for reasons to be recorded in writing, fix provided that such extended period shall not in any case exceed fifteen days failing which the Appeal would be deemed to be granted. | (3) The Event Coordinator or any person concerned aggrieved by an order passed by the Chief Commissioner, may prefer a Revision in writing before the Secretary Ministry of Interior within fifteen days of the order. | Provided further that such extended period shall not in any case exceed fifteen days failing which the Revision would be deemed to be granted." }

def assemblyChallengeDays : Nat := 15
def assemblyDecisionDays : Nat := 15
def assemblyMaxExtensionDays : Nat := 15

/-- s. 6(2)/(4) provisos: an undecided appeal/revision is deemed granted once the fifteen-day
decision period plus any recorded extension (capped at fifteen days) has run. -/
def deemedGranted (daysSinceFiling extensionFixed : Nat) (decided : Bool) : Bool :=
  !decided && decide (assemblyDecisionDays + min extensionFixed assemblyMaxExtensionDays < daysSinceFiling)

/-- **s. 6 hard outer limit:** whatever extension is purportedly fixed, an appeal or revision
still undecided on day 31 is deemed granted. -/
theorem assembly_deemed_grant_day_31 (ext : Nat) : deemedGranted 31 ext false = true := by
  dsimp only [deemedGranted]
  have h : assemblyDecisionDays + min ext assemblyMaxExtensionDays < 31 :=
    Nat.lt_succ_of_le (Nat.add_le_add_left (Statutes.z_min_le_right ext 15) 15)
  rw [decide_eq_true h]
  rfl

/-- s. 6: without an extension the appeal is deemed granted from day 16. -/
theorem assembly_deemed_grant_no_extension :
    deemedGranted 15 0 false = false ∧ deemedGranted 16 0 false = true := ⟨rfl, rfl⟩

/-- **s. 6 end-to-end clock:** from the District Magistrate's order to the deemed outcome of a
revision, the statute allows at most 15 + (15 + 15) + 15 + (15 + 15) = 90 days. -/
theorem assembly_end_to_end_90_days :
    assemblyChallengeDays + (assemblyDecisionDays + assemblyMaxExtensionDays) +
    assemblyChallengeDays + (assemblyDecisionDays + assemblyMaxExtensionDays) = 90 := rfl

def assemblyS8Text : StatutoryText :=
  { act := "Peaceful Assembly and Public Order Act, 2024 (XIX of 2024)"
    citation := "Section 8(1)–(2)"
    pdfFile := assemblyPdf
    pdfPage := 6
    verbatim := "(1) Whoever is a member of an unlawful assembly, shall be punished with imprisonment of either description for a term which may extend to three years, or with fine, or with both. (2) Whoever, having been convicted by a court in Pakistan of an offence punishable under this Act with imprisonment for a term of three years or more, shall, for every subsequent offence, be subject to imprisonment for a term that may extend to ten years." }

def assemblyS8_1Penalty : Penalty :=
  { maxMonths := 36, minMonths := 0, fineCap := none, fineFloor := 0,
    imprisonmentMandatory := false, fineMandatory := false }

/-- s. 8(2) prints only imprisonment (no fine alternative) for the repeat offence. -/
def assemblyS8_2Penalty : Penalty :=
  { maxMonths := 120, minMonths := 0, fineCap := none, fineFloor := 0,
    imprisonmentMandatory := true, fineMandatory := false }

/-- s. 8(2) trigger: a prior conviction for an offence punishable with three years or more. -/
def priorQualifies (priorOffenceMaxMonths : Nat) : Bool := decide (36 ≤ priorOffenceMaxMonths)

def assemblyPenalty (priorQualifyingConviction : Bool) : Penalty :=
  if priorQualifyingConviction then assemblyS8_2Penalty else assemblyS8_1Penalty

/-- **s. 8 self-trigger:** a prior s. 8(1) conviction (exactly three years) itself satisfies the
"three years or more" condition, so every second unlawful-assembly offence faces ten years. -/
theorem assembly_s8_self_trigger :
    priorQualifies assemblyS8_1Penalty.maxMonths = true ∧
    (assemblyPenalty (priorQualifies assemblyS8_1Penalty.maxMonths)).maxMonths = 120 :=
  ⟨rfl, rfl⟩

/-! ## 7. Cross-statute alignments -/

/-- **Three-year and ten-year bands across statutes:** Passports s. 6(1), Foreigners s. 14(1)
and Peaceful Assembly s. 8(1) all cap at 36 months; Foreigners s. 14(2) (illegal entry) and
Peaceful Assembly s. 8(2) (repeat unlawful assembly) both cap at 120 months. -/
theorem cross_statute_bands :
    (passportsS6Penalty .a).maxMonths = foreignersS14_1Penalty.maxMonths ∧
    foreignersS14_1Penalty.maxMonths = assemblyS8_1Penalty.maxMonths ∧
    foreignersS14_2Penalty.maxMonths = assemblyS8_2Penalty.maxMonths := ⟨rfl, rfl, rfl⟩

/-- Exact statutory numbers of this module, gathered in one kernel-checked statement. -/
theorem exact_numbers :
    nadraMinMembers = 5 ∧ nadraTermYears = 3 ∧ nadraRetirementAge = 65 ∧
    nadraVacancyFillDays = 60 ∧ nadraQuorum = 3 ∧ nadraAdultAge = 18 ∧
    nadraNewbornRegistrationMonths = 1 ∧ nicApplicationGraceDays = 90 ∧
    cardLossReportDays = 30 ∧ cardSurrenderAfterDeathDays = 60 ∧ nadraCardAppealDays = 30 ∧
    passportLiabilityAge = 12 ∧ arrestProductionHours = 24 ∧ passportPostHearingDays = 14 ∧
    passportReviewDays = 30 ∧ passportsRulesMaxMonths = 6 ∧ postSentenceCustodyMonths = 3 ∧
    dependentSonAgeLimit = 21 ∧ complaintReferralDays = 15 ∧ sanctionDeemingDays = 60 ∧
    specialCourtAppealDays = 45 ∧ applicationLeadHours = 168 ∧ applicationCutoffHours = 48 ∧
    assemblyChallengeDays = 15 ∧ assemblyDecisionDays = 15 ∧ assemblyMaxExtensionDays = 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Statutes.IdentityAndBorders
