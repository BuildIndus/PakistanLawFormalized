import Statutes.Source

/-! # Digital, Telecom & Electronic-Media Statutes
Formalization of exact statutory clocks, data-retention periods, licensing/appeal deadlines,
governance compositions/quorums/terms and penalty ceilings from the official primary-source PDFs:
1. Prevention of Electronic Crimes Act, 2016 (XL of 2016) — as amended up to Act II of 2025
   (Social Media Protection and Regulatory Authority, Social Media Complaint Council, Social Media
   Protection Tribunal, offence ceilings ss. 3–26A, procedural clocks ss. 30A–39, s. 47 appeal).
2. Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002) — as amended up
   to Act XXIV of 2026 (composition, tenure, quorum, licensing clocks, Councils of Complaints,
   s. 29A fines, s. 30A appeal, s. 33 offences).
3. Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996) — as amended up to
   Act XXV of 2024 (Authority, Telecommunication Appellate Tribunal, s. 7 appeal chain, s. 23
   enforcement orders, tariff/right-of-way/spectrum clocks, s. 31 offences).
4. Electronic Transactions Ordinance, 2002 (LI of 2002) — Electronic Certification Accreditation
   Council (composition, terms, decision clock) and Chapter 8 offence ceilings, including the
   ss. 36–37 omission effected by PECA s. 54(1).

Units: clocks are in days/hours/months as the statute states them; imprisonment is in months;
fines are in whole rupees.  All hand-written theorems are kernel-checked with zero axioms. -/

namespace Statutes.DigitalAndMedia

private def pecaPdf : String :=
  "pdfs/administrator6a061efe0ed5bd153fa8b79b8eb4cba7-b0666ee6094b.pdf"

private def pemraPdf : String :=
  "pdfs/administrator0d8373dfae195c4de13b0bd012416abb-2bba147298de.pdf"

private def ptaPdf : String :=
  "pdfs/administratorcf6de2451af9e9d016e5fef2ac7e1562-c0398b6973d7.pdf"

private def etoPdf : String :=
  "pdfs/administratordbc98dd49f2df3b1d07bb986dcceb9a3-79f702d206ad.pdf"

/-! ## 0. Shared constructive helpers (zero-axiom) -/

/-- `elapsed` is timely under a statutory clock of `limit` units ("within" / "not exceeding"). -/
def within (limit elapsed : Nat) : Bool := decide (elapsed ≤ limit)

/-- Acting earlier than a timely act is also timely. -/
theorem within_mono {limit e1 e2 : Nat} (h : e1 ≤ e2) (h2 : within limit e2 = true) :
    within limit e1 = true :=
  decide_eq_true (Nat.le_trans h (of_decide_eq_true h2))

private theorem band_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem band_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

/-- Statutory ceiling comparison where `none` means "fine without a statutory ceiling":
`capLt a b` holds iff ceiling `a` is strictly below ceiling `b`. -/
def capLt : Option Nat → Option Nat → Bool
  | some x, some y => decide (x < y)
  | some _, none   => true
  | _, _           => false

/-- Sum of a chain of statutory clocks; `none` (an unclocked step) makes the chain unbounded. -/
def clockSum : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some d :: rest =>
    match clockSum rest with
    | some s => some (d + s)
    | none   => none

/-- Re-appointment rule attached to a statutory term of office. -/
inductive Reappointment where
  /-- single term, expressly "non-extendable" -/
  | nonExtendable
  /-- eligible for exactly one further term of the same length -/
  | onceMore
  /-- "eligible for appointment for a similar term or terms" — no statutory count limit -/
  | similarTermOrTerms
  /-- "for a similar term or as the Prime Minister may determine" — executive discretion -/
  | discretionary
  deriving Repr

structure Tenure where
  termYears : Nat
  rule      : Reappointment
  deriving Repr

/-- Maximum total years of service fixed by statute (`none` = no statutory cap on terms). -/
def maxServiceYears (t : Tenure) : Option Nat :=
  match t.rule with
  | .nonExtendable      => some t.termYears
  | .onceMore           => some (2 * t.termYears)
  | .similarTermOrTerms => none
  | .discretionary      => none

/-! ## 1. Prevention of Electronic Crimes Act, 2016 -/

/-! ### 1.1 Two co-existing definitions of "Tribunal" (s. 2(1)(xxxa)) -/

def pecaTribunalDefsText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 2(1)(xxxa) (inserted twice: Act XXV of 2024, s. 6 and Act II of 2025, s. 2)"
    pdfFile := pecaPdf
    pdfPage := 10
    verbatim := "(xxxa) “Tribunal” means the Telecommunication Appellate Tribunal established under section 7A of the Pakistan Telecommunication (re-organization) Act, 1996 (XVII of 1996) as amended through the Establishment of Telecommunication Appellate Tribunal Act, 2024 (XXV of 2024). | (xxxa) “Tribunal” means the Social Media Protection Tribunal established under Chapter 1C;" }

inductive TribunalBody where
  | telecomAppellate
  | socialMediaProtection
  deriving Repr

/-- Both clause-(xxxa) definitions printed in the PDF, in insertion order. -/
def pecaTribunalDefinitions : List TribunalBody := [.telecomAppellate, .socialMediaProtection]

/-- The same clause label (xxxa) defines "Tribunal" as two distinct bodies. -/
theorem peca_tribunal_definition_conflict :
    pecaTribunalDefinitions.length = 2 ∧
    TribunalBody.telecomAppellate ≠ TribunalBody.socialMediaProtection :=
  ⟨rfl, fun h => TribunalBody.noConfusion h⟩

def pecaS2XText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 2X (appeal against decisions of the Social Media Protection Tribunal)"
    pdfFile := pecaPdf
    pdfPage := 19
    verbatim := "Any person aggrieved by the final decision of the Tribunal may prefer an appeal to the Supreme Court of Pakistan within sixty days of receipt of the decision." }

def ptaS7BText : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 7B (appeal to Supreme Court)"
    pdfFile := ptaPdf
    pdfPage := 15
    verbatim := "Any person aggrieved by an order of the Tribunal may within sixty days thereof prefer an appeal to the Supreme Court" }

/-- Supreme Court appeal clock from a decision of either candidate "Tribunal". -/
def supremeCourtAppealDays : TribunalBody → Nat
  | .telecomAppellate      => 60  -- PTA Act s. 7B
  | .socialMediaProtection => 60  -- PECA s. 2X

/-- The definitional conflict leaves the numerical Supreme Court appeal period invariant at
60 days either way, though the statutory start-of-clock wording differs: PECA s. 2X runs
"within sixty days of receipt of the decision" whereas PTA s. 7B runs "within sixty days
thereof" (of the Tribunal's order). -/
theorem peca_tribunal_conflict_sc_clock_invariant (t : TribunalBody) :
    supremeCourtAppealDays t = 60 := by
  cases t <;> rfl

/-! ### 1.2 Social Media Protection and Regulatory Authority (Chapter 1A) -/

def pecaS2BlText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 2B(1)(l) (blocking directions: 30 days + one 30-day extension)"
    pdfFile := pecaPdf
    pdfPage := 12
    verbatim := "(l) issue directions to the relevant authorities to block or remove the unlawful or offensive content for the reasons to be recorded in writing for a period of thirty days subject to grant of another extension if any for maximum period of thirty days by majority of all the members of the Authority;" }

def pecaS2DText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 2D(1)-(2) (composition of the Authority)"
    pdfFile := pecaPdf
    pdfPage := 12
    verbatim := "(1) The Authority shall consist of a Chairperson and eight other members out of which Secretary Ministry of Interior, Chairman PEMRA and Chairman Pakistan Telecommunication Authority (PTA) or any member of PTA nominated by him shall be the ex-officio members. (2) The Chairperson and five members, other than ex-officio members, shall be appointed by the Federal Government on such terms and conditions as may be determined by it." }

def pecaExOfficioMembers : Nat := 3
def pecaAppointedMembers : Nat := 5
/-- Chairperson + eight other members. -/
def pecaAuthoritySize : Nat := 1 + 8

/-- Strict majority of a body of `n` members. -/
def majorityOf (n : Nat) : Nat := n / 2 + 1

/-- s. 2D(1)–(2): Chairperson + 5 appointed + 3 ex-officio = 9 = Chairperson + 8. -/
theorem peca_2D_composition :
    1 + pecaAppointedMembers + pecaExOfficioMembers = pecaAuthoritySize ∧
    pecaAuthoritySize = 9 ∧ majorityOf pecaAuthoritySize = 5 := by decide +kernel

/-- s. 2B(1)(l): a blocking direction of `days` is valid for 30 days, or up to 60 days if the
extension is granted by a majority of *all* members of the Authority. -/
def blockDirectionValid (days extensionVotes : Nat) : Bool :=
  decide (days ≤ 30) ||
    (decide (days ≤ 30 + 30) && decide (majorityOf pecaAuthoritySize ≤ extensionVotes))

theorem peca_2Bl_boundaries :
    blockDirectionValid 30 0 = true ∧ blockDirectionValid 31 4 = false ∧
    blockDirectionValid 31 5 = true ∧ blockDirectionValid 60 5 = true ∧
    blockDirectionValid 61 9 = false := by decide +kernel

/-- s. 2B(1)(l): no blocking direction can ever exceed 60 days, whatever the vote. -/
theorem peca_2Bl_absolute_cap (d v : Nat) (h : blockDirectionValid d v = true) : d ≤ 60 := by
  dsimp only [blockDirectionValid] at h
  by_cases h1 : d ≤ 30
  · exact Nat.le_trans h1 (by decide)
  · rw [decide_eq_false h1, Bool.false_or] at h
    exact of_decide_eq_true (band_left h)

def pecaS2CText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 2C (complaint on fake information: 24-hour order clock)"
    pdfFile := pecaPdf
    pdfPage := 12
    verbatim := "the Authority shall, on receipt of such application, forthwith, but not later than twenty-four hours, pass such orders as it considers necessary including an order for removal or blocking access to such information," }

def fakeInfoOrderHours : Nat := 24

theorem peca_2C_clock :
    within fakeInfoOrderHours 24 = true ∧ within fakeInfoOrderHours 25 = false := by decide +kernel

def pecaS2D3Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 2D(3) (non-extendable five-year term; age cap 58) and Section 2E(2)-(3)"
    pdfFile := pecaPdf
    pdfPage := 13
    verbatim := "(3) The Chairperson and members, other than ex-officio members, shall be appointed for a non-extendable period of five years/provided the Chairperson or a member does not exceed fifty-eight years of age on the date of his initial appointment. | the Federal Government shall appoint another qualified person within a period not exceeding three months from the date the vacancy occurred. (3) The Federal Government may appoint an acting Chairperson out of the existing members other than ex-officio members for a maximum period of three months, to perform day to day functions." }

def pecaAuthorityTenure : Tenure := ⟨5, .nonExtendable⟩
def pecaAuthorityMaxEntryAge : Nat := 58
def pecaAuthorityVacancyMonths : Nat := 3
def pecaActingChairMaxMonths : Nat := 3

theorem peca_2D3_max_service : maxServiceYears pecaAuthorityTenure = some 5 := rfl

/-- s. 2D(3): an appointee (at most 58 at appointment, non-extendable 5 years) always leaves
office by age 63. -/
theorem peca_2D3_exit_age (age : Nat) (h : age ≤ pecaAuthorityMaxEntryAge) :
    age + pecaAuthorityTenure.termYears ≤ 63 :=
  Nat.add_le_add_right h 5

def pecaS2FText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 2F(2)-(4) (quorum, notice, voting) and Section 2G(2) proviso"
    pdfFile := pecaPdf
    pdfPage := 14
    verbatim := "(2) Five members, including at least two ex-officio members and the Chairperson, shall constitute a quorum for meetings of the Authority. | (3) The members shall have the right to receive at least seven days in .advance notice containing time, date and place of the meeting and the agenda of meeting on which decision by the Authority shall be taken. (4) The decisions of the Authority shall be taken by majority of its members present, and in case of a tie, the Chairperson shall have a casting vote. | Provided that any such exercise of power or performance of function shall be subject to ratification by the Authority within forty-eight hours:" }

/-- s. 2F(2), read literally: the Chairperson present, at least two ex-officio members present,
and at least five members in all (Chairperson + ex-officio + appointed). (The Explanation lets
members elect a presiding member when the Chairperson is absent; that is not modelled here.) -/
def pecaQuorumMet (chairPresent : Bool) (exOfficio appointed : Nat) : Bool :=
  chairPresent && decide (2 ≤ exOfficio) && decide (5 ≤ 1 + exOfficio + appointed)

def pecaMeetingNoticeDays : Nat := 7
def pecaRatificationHours : Nat := 48

theorem peca_2F_quorum_needs_chair (e a : Nat) : pecaQuorumMet false e a = false := rfl

theorem peca_2F_quorum_boundaries :
    pecaQuorumMet true 2 2 = true ∧ pecaQuorumMet true 3 1 = true ∧
    pecaQuorumMet true 3 0 = false ∧ pecaQuorumMet true 1 4 = false := by decide +kernel

/-- Since only 3 ex-officio members exist, every quorum contains at least one of the five
appointed (non-ex-officio) members besides the Chairperson. -/
theorem peca_2F_quorum_needs_appointed_member :
    ∀ e, e < pecaExOfficioMembers + 1 → ∀ a, a < pecaAppointedMembers + 1 →
      pecaQuorumMet true e a = true → 1 ≤ a := by decide +kernel

/-- The 2B(1)(l) extension threshold (majority of all members) equals the quorum size (5):
an extension voted at a minimal quorum needs every member present. -/
theorem peca_extension_threshold_equals_quorum : majorityOf pecaAuthoritySize = 5 := by
  decide +kernel

def pecaS2TText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 2T(1)-(3), (8) (Social Media Complaint Council)"
    pdfFile := pecaPdf
    pdfPage := 17
    verbatim := "constitute Social Media Complaint Council which shall consist of a Chairman and four members including one ex-officio member | (2) The Chairman and members other than ex-officio members of the Council shall be appointed by the Federal Government for a term of three years extendable for another similar term on the terms and conditions of service as may be determined by it. (3) The Chairman and members other than ex-officio member of the Council, shall not exceed sixty-two years of age at the time of their initial appointment. | the Federal Government shall appoint another qualified person within a. period not exceeding two months from the date the vacancy occurred." }

def pecaCouncilSize : Nat := 1 + 4
def pecaCouncilTenure : Tenure := ⟨3, .onceMore⟩
def pecaCouncilMaxEntryAge : Nat := 62
def pecaCouncilVacancyMonths : Nat := 2

theorem peca_2T_max_service : maxServiceYears pecaCouncilTenure = some 6 ∧ pecaCouncilSize = 5 :=
  ⟨rfl, rfl⟩

/-- s. 2T(2)–(3): a Council member (≤ 62 at initial appointment, at most 3 + 3 years) leaves by 68. -/
theorem peca_2T_exit_age (age : Nat) (h : age ≤ pecaCouncilMaxEntryAge) : age + 2 * 3 ≤ 68 :=
  Nat.add_le_add_right h 6

def pecaS2VText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 2V(3), (6)-(7) (Social Media Protection Tribunal)"
    pdfFile := pecaPdf
    pdfPage := 18
    verbatim := "(3) The Chairman and members of a Tribunal shall be appointed by the Federal Government for a period of three years, on such terms and conditions as may be prescribed. | the Federal Government shall appoint another qualified person within a period not exceeding one month from the date, the vacancy occurred. (7) The Tribunal shall decide all cases within ninety days." }

def pecaTribunalTermYears : Nat := 3
def pecaTribunalVacancyMonths : Nat := 1
def pecaTribunalDecideDays : Nat := 90

/-- Vacancy-filling clocks tighten down the Chapter 1A–1C hierarchy: Authority 3 months,
Complaint Council 2 months, Tribunal 1 month. -/
theorem peca_vacancy_clocks_strictly_decreasing :
    pecaTribunalVacancyMonths < pecaCouncilVacancyMonths ∧
    pecaCouncilVacancyMonths < pecaAuthorityVacancyMonths := by decide +kernel

def pecaS29Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 29(3) (Director General NCCIA: non-extendable three-year term)"
    pdfFile := pecaPdf
    pdfPage := 26
    verbatim := "(3) The Federal Government shall appoint the Director General of the NCCIA for a non-extendable term of three years," }

def ncciaDGTenure : Tenure := ⟨3, .nonExtendable⟩

theorem peca_29_dg_max_service : maxServiceYears ncciaDGTenure = some 3 := rfl

/-! ### 1.3 Offences and punishments (Chapter II) -/

def pecaOffences3to9Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Sections 3-9 (punishments)"
    pdfFile := pecaPdf
    pdfPage := 19
    verbatim := "Whoever with dishonest intention gains unauthorized access to any information system or data shall be punished with imprisonment for a term which may extend to three months or with fine which may extend to fifty thousand rupees or with both. | shall be punished with imprisonment for a term which may extend to six months, or with fine which may extend to one hundred thousand rupees or with both. | information system or data shall be punished with imprisonment which may extend to two years or with fine which may extend to five hundred thousand rupees or with both. | Whoever with dishonest intention gains unauthorized access to any critical infrastructure information system or data shall be punished with imprisonment which may extend to three years or with fine which may extend to one million rupees or with both. | any critical infrastructure data shall be punished with imprisonment for a term which may extend to five years, or with fine which may extend to five million rupees or with both. | whole of a critical information system, or data, shall be punished with imprisonment which may extend to seven years or with fine which may extend to ten million rupees or with both. | or activities of proscribed organizations or individuals or groups shall be punished with imprisonment for a term which may extend to seven years or with fine which may extend to ten million rupees or with both." }

def pecaOffences10to16Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Sections 10-16 (punishments)"
    pdfFile := pecaPdf
    pdfPage := 20
    verbatim := "shall be punished with imprisonment of either description for a term which may extend to fourteen years or with fine which may extend to fifty million rupees or with both. | system or device, that advances or is likely to advance interfaith, sectarian or racial hatred, shall be punished with imprisonment for a term which may extend to seven years or with fine or with both. | people for terrorism or plans for terrorism shall be punished with imprisonment for a term which may extend to seven years or with fine or with both. | punished with imprisonment of either description for a term which may extend to three years, or with fine which may extend to two hundred and fifty thousand rupees or with both. (2) Whoever commits offence under sub-section (1) in relation to a critical infrastructure information system or data shall be punished with imprisonment for a term which may extend to seven years or with fine which may extend to five million rupees or with both. | shall be punished with imprisonment for a term which may extend to two years or with fine which may extend to ten million rupees or with both. | be punished with imprisonment for a term which may extend to six months or with fine which may extend to fifty thousand rupees or with both. | identity information without authorization shall be punished with imprisonment for a term which may extend to three years or with fine which may extend to five million rupees, or with both." }

def pecaOffences17to20Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Sections 17-20 (punishments; s. 20(1) proviso carve-out for PEMRA licensees)"
    pdfFile := pecaPdf
    pdfPage := 21
    verbatim := "Pakistan Telecommunication Authority shall be punished with imprisonment for a term which may extend to three years or with fine which may extend to five hundred thousand rupees or with both. | device for transmitting and receiving information shall be punished with imprisonment which may extend to three years or with fine which may extend to one million rupees or with both. | shall be punished with imprisonment of either description for a term which may extend to two years or with fine which may extend to five hundred thousand rupees or with both. | intimidates or harms the reputation or privacy of a natural person, shall be punished with imprisonment for a term which may extend to three years or with fine which may extend to one million rupees or with both: Provided that nothing under this sub-section shall apply to anything aired by a broadcast media or distribution service licensed under the Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)." }

def pecaOffence21Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 21(1)-(2) (offences against modesty; minor aggravation; repeat offender)"
    pdfFile := pecaPdf
    pdfPage := 22
    verbatim := "create hatred or to blackmail, shall be punished with imprisonment for a term which may extend to five years or with fine which may extend to five million rupees or with both. (2) Whoever commits an offence under sub-section (1) with respect to a minor shall be punished with imprisonment for a term which may extend to seven years and with fine which may extend to five million rupees: Provided that in case of a person who has been previously convicted of an offence under sub-section (1) with respect to a minor shall be punished with imprisonment for a term of ten years and with fine." }

def pecaOffences22to23Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Sections 22, 22A, 22B, 22C, 23 (punishments; mandatory minimums)"
    pdfFile := pecaPdf
    pdfPage := 23
    verbatim := "shall be punished with imprisonment for a term which may extend to fourteen years and may extend up to twenty years and with fine which shall not be less than one million rupees. | shall be punished with imprisonment of either description for a term which may extend to ten years and not less than five years with fine which may extend to ten million rupees but not less than five hundred thousand rupees. | shall be punished with imprisonment of either description for a term which shall not be less than fourteen years and may extend up to twenty years and with fine which shall not be less than one million rupees. | suppression, theft or loss of the information system or data shall be punished with imprisonment for a term which may extend to two years or with fine which may extend to one million rupees or with both." }

def pecaOffences24Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 24(2) and Section 24A(5) (cyber stalking; child cyberbullying)"
    pdfFile := pecaPdf
    pdfPage := 24
    verbatim := "(2) Whoever commits the offence specified in sub-section (1) shall be punished with imprisonment for a term which may extend to three years or with fine which may extend to one million rupees or with both: Provided that if victim of the cyber stalking under sub-section (1) is a minor the punishment may extend to five years or with fine which may extend to ten million rupees or with both. | (5) Whoever commits the offence of child cyberbullying as described in sub-section (1), shall be punished with imprisonment of either description for a term which may extend to five years but shall not be less than one year with a fine of up to five hundred thousand rupees and shall not less than one hundred thousand rupees." }

def pecaOffences25to26AText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Sections 25(3)-(4), 26(2), 26A (spamming, spoofing, false and fake information)"
    pdfFile := pecaPdf
    pdfPage := 25
    verbatim := "(3) Whoever commits the offence of spamming as described in sub-section (1) by transmitting harmful, fraudulent, misleading or illegal information, shall be punished with imprisonment for a term which may extend to three months or with fine of rupees fifty thousand which may extend upto rupees five million or with both. (4) Whoever commits the offence of spamming as described in sub-section (1) by transmitting unsolicited information, or engages in direct marketing in violation of sub-section (2), for the first time, shall be punished with fine not exceeding fifty thousand rupees, and for every subsequent violation shall be punished with fine not less than fifty thousand rupees that may extend up to one million rupees. | (2) Whoever commits spoofing shall be punished with imprisonment for a term which may extend to three years or with fine which may extend to five hundred thousand rupees or with both. | unrest in general public or society shall be punished with imprisonment which may extend upto three years or with fine which may extend to two million rupees or with both." }

/-- PECA offences with a statutory punishment (s. 25 spamming is modelled separately). -/
inductive PecaOffence where
  | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11 | s12 | s13_1 | s13_2 | s14 | s15 | s16
  | s17 | s18 | s19 | s20 | s21_1 | s21_2 | s21_2Repeat | s22 | s22A | s22B | s22C | s23
  | s24 | s24Minor | s24A | s26 | s26A
  deriving Repr

/-- Statutory punishment envelope. `maxFine = none` means "with fine" without a ceiling;
`cumulative = true` means imprisonment *and* fine ("and with fine"), not "or". -/
structure Punishment where
  minMonths  : Nat
  maxMonths  : Nat
  minFine    : Nat
  maxFine    : Option Nat
  cumulative : Bool
  deriving Repr

/-- Punishment for each PECA offence, exactly as printed (imprisonment in months). -/
def peca : PecaOffence → Punishment
  | .s3          => ⟨0, 3, 0, some 50000, false⟩
  | .s4          => ⟨0, 6, 0, some 100000, false⟩
  | .s5          => ⟨0, 24, 0, some 500000, false⟩
  | .s6          => ⟨0, 36, 0, some 1000000, false⟩
  | .s7          => ⟨0, 60, 0, some 5000000, false⟩
  | .s8          => ⟨0, 84, 0, some 10000000, false⟩
  | .s9          => ⟨0, 84, 0, some 10000000, false⟩
  | .s10         => ⟨0, 168, 0, some 50000000, false⟩
  | .s11         => ⟨0, 84, 0, none, false⟩
  | .s12         => ⟨0, 84, 0, none, false⟩
  | .s13_1       => ⟨0, 36, 0, some 250000, false⟩
  | .s13_2       => ⟨0, 84, 0, some 5000000, false⟩
  | .s14         => ⟨0, 24, 0, some 10000000, false⟩
  | .s15         => ⟨0, 6, 0, some 50000, false⟩
  | .s16         => ⟨0, 36, 0, some 5000000, false⟩
  | .s17         => ⟨0, 36, 0, some 500000, false⟩
  | .s18         => ⟨0, 36, 0, some 1000000, false⟩
  | .s19         => ⟨0, 24, 0, some 500000, false⟩
  | .s20         => ⟨0, 36, 0, some 1000000, false⟩
  | .s21_1       => ⟨0, 60, 0, some 5000000, false⟩
  | .s21_2       => ⟨0, 84, 0, some 5000000, true⟩
  | .s21_2Repeat => ⟨120, 120, 0, none, true⟩
  | .s22         => ⟨0, 240, 1000000, none, true⟩
  | .s22A        => ⟨60, 120, 500000, some 10000000, true⟩
  | .s22B        => ⟨168, 240, 1000000, none, true⟩
  | .s22C        => ⟨168, 240, 1000000, none, true⟩
  | .s23         => ⟨0, 24, 0, some 1000000, false⟩
  | .s24         => ⟨0, 36, 0, some 1000000, false⟩
  | .s24Minor    => ⟨0, 60, 0, some 10000000, false⟩
  | .s24A        => ⟨12, 60, 100000, some 500000, true⟩
  | .s26         => ⟨0, 36, 0, some 500000, false⟩
  | .s26A        => ⟨0, 36, 0, some 2000000, false⟩

/-- `b` is strictly harsher than `a` on both the imprisonment and the fine ceiling. -/
def strictlyHarsher (a b : PecaOffence) : Bool :=
  decide ((peca a).maxMonths < (peca b).maxMonths) && capLt (peca a).maxFine (peca b).maxFine

/-- Well-formedness: every statutory minimum (both imprisonment and, when capped, fine) is at
or below its maximum. -/
theorem peca_punishments_well_formed (o : PecaOffence) :
    (peca o).minMonths ≤ (peca o).maxMonths ∧
    match (peca o).maxFine with
    | none   => True
    | some m => (peca o).minFine ≤ m := by
  cases o <;> dsimp only [peca] <;> decide

/-- Critical-infrastructure variants are strictly harsher than their ordinary counterparts on
both axes: s. 3→6, s. 4→7, s. 5→8, s. 13(1)→13(2). -/
theorem peca_critical_infrastructure_aggravation :
    strictlyHarsher .s3 .s6 = true ∧ strictlyHarsher .s4 .s7 = true ∧
    strictlyHarsher .s5 .s8 = true ∧ strictlyHarsher .s13_1 .s13_2 = true := by decide +kernel

/-- s. 10 (cyber terrorism) is strictly harsher than each predicate offence in ss. 6–9. -/
theorem peca_cyber_terrorism_dominates_predicates :
    strictlyHarsher .s6 .s10 = true ∧ strictlyHarsher .s7 .s10 = true ∧
    strictlyHarsher .s8 .s10 = true ∧ strictlyHarsher .s9 .s10 = true := by decide +kernel

/-- Minor-victim aggravations: s. 24 proviso is strictly harsher; s. 21(2) raises imprisonment
(5 → 7 years) at the same Rs. 5m fine ceiling but makes the fine cumulative. -/
theorem peca_minor_aggravation :
    strictlyHarsher .s24 .s24Minor = true ∧
    (peca .s21_1).maxMonths < (peca .s21_2).maxMonths ∧
    (peca .s21_1).maxFine = (peca .s21_2).maxFine ∧
    (peca .s21_1).cumulative = false ∧ (peca .s21_2).cumulative = true := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

/-- Child-protection offences (ss. 21(2) proviso, 22A, 22B, 22C, 24A) are the only offences
carrying a mandatory minimum term of imprisonment. -/
def isChildProtectionOffence : PecaOffence → Bool
  | .s21_2Repeat | .s22A | .s22B | .s22C | .s24A => true
  | _ => false

theorem peca_mandatory_minimums_only_child_offences (o : PecaOffence) :
    0 < (peca o).minMonths → isChildProtectionOffence o = true := by
  cases o <;> decide

/-- Exact mandatory minimums: 22B/22C 14 years, 22A 5 years, 24A 1 year; 22/22B/22C fines
not less than Rs. 1m, 22A Rs. 500,000, 24A Rs. 100,000. -/
theorem peca_child_offence_minimums :
    (peca .s22B).minMonths = 14 * 12 ∧ (peca .s22C).minMonths = 14 * 12 ∧
    (peca .s22A).minMonths = 5 * 12 ∧ (peca .s24A).minMonths = 12 ∧
    (peca .s22).minFine = 1000000 ∧ (peca .s22B).minFine = 1000000 ∧
    (peca .s22C).minFine = 1000000 ∧
    (peca .s22A).minFine = 500000 ∧ (peca .s24A).minFine = 100000 := by decide +kernel

/-- The highest imprisonment ceiling in Chapter II is 20 years (ss. 22, 22B, 22C). -/
theorem peca_max_imprisonment_twenty_years (o : PecaOffence) : (peca o).maxMonths ≤ 20 * 12 := by
  cases o <;> decide

/-- s. 20(1) proviso: the dignity offence does not reach content aired by a PEMRA licensee. -/
def s20Applies (airedByPemraLicensee : Bool) : Bool := !airedByPemraLicensee

theorem peca_20_pemra_carve_out : s20Applies true = false ∧ s20Applies false = true := ⟨rfl, rfl⟩

/-- s. 25(3)–(4) spamming: harmful spam fine range, and the unsolicited-spam escalation. -/
def spamHarmful : Punishment := ⟨0, 3, 50000, some 5000000, false⟩

/-- s. 25(4): fine range `(floor, ceiling)` for unsolicited spam given prior violations. -/
def spamUnsolicitedFineRange (priorViolations : Nat) : Nat × Nat :=
  match priorViolations with
  | 0     => (0, 50000)
  | _ + 1 => (50000, 1000000)

theorem peca_25_spam_escalation :
    (spamUnsolicitedFineRange 0).2 = (spamUnsolicitedFineRange 1).1 ∧
    (spamUnsolicitedFineRange 1).2 = 1000000 ∧
    spamHarmful.minFine = 50000 ∧ spamHarmful.maxFine = some 5000000 ∧
    spamHarmful.maxMonths = 3 := by decide +kernel

/-! ### 1.4 Investigation clocks and data retention (Chapter III) -/

def pecaS30AText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 30A(1)-(2) (production within 24 hours; 14-day remand; 30-day total)"
    pdfFile := pecaPdf
    pdfPage := 27
    verbatim := "(1) Where a person is detained for investigation, the investigating officer, within twenty-four hours of the arrest, excluding the time necessary for the journey from the place of arrest to the Court, shall produce the accused before the Court, and may apply for remand of the accused to police custody, or custody of any other investigating agency joined in the investigation for which the maximum period allowed must not be more than fourteen days at one time: | Provided that the total period of such remand shall not in any case exceed thirty days." }

def productionHours : Nat := 24
def remandMaxDays : Nat := 14
def remandTotalDays : Nat := 30

/-- s. 30A: every individual remand ≤ 14 days and the aggregate ≤ 30 days. -/
def remandScheduleValid (l : List Nat) : Bool :=
  l.all (fun d => decide (d ≤ remandMaxDays)) && decide (l.sum ≤ remandTotalDays)

theorem peca_30A_examples :
    remandScheduleValid [14, 14] = true ∧ remandScheduleValid [14, 14, 2] = true ∧
    remandScheduleValid [14, 14, 3] = false ∧ remandScheduleValid [15] = false ∧
    remandScheduleValid [10, 10, 10] = true := by decide +kernel

/-- s. 30A: at most two full 14-day remands can ever be granted. -/
theorem peca_30A_at_most_two_full_remands (n : Nat)
    (h : remandScheduleValid (List.replicate n 14) = true) : n ≤ 2 := by
  match n, h with
  | 0, _ => exact Nat.zero_le 2
  | 1, _ => exact Nat.le_succ 1
  | 2, _ => exact Nat.le_refl 2
  | k + 3, h =>
    have h3 : (List.replicate (k + 3) 14).sum ≤ 30 := of_decide_eq_true (band_right h)
    have h4 : 14 + (14 + 14) ≤ (List.replicate (k + 3) 14).sum :=
      Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right 14 _) 14) 14
    exact absurd (Nat.le_trans h4 h3) (by decide)

def pecaS31S32Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 31(1)-(2) (90-day preservation; 24-hour Court notice) and Section 32(1) (one-year traffic-data retention)"
    pdfFile := pecaPdf
    pdfPage := 28
    verbatim := "preserved and the integrity thereof is maintained for a period not exceeding ninety days as specified in the notice: Provided that the authorized officer shall immediately but not later than twenty-four hours bring to the notice of the Court, the fact of acquisition of such data | (2) The period provided in sub-section (1) for preservation of data may be extended by the Court if so deemed necessary upon receipt of an application from the authorized officer in this behalf. | (1) A service provider shall, within its existing or required technical capability, retain its specified traffic data for a minimum period of one year or such period as the Authority may notify from time to time and, subject to production of a warrant issued by the Court, provide that data to the investigation agency or the authorized officer whenever so required." }

def preservationMaxDays : Nat := 90
def courtNoticeHours : Nat := 24

/-- s. 31(1)–(2): an officer's preservation notice may not exceed 90 days unless the Court
extends the preservation period to a specified total ceiling `extendedDays` (`some extendedDays`),
in which case validity requires `days ≤ extendedDays` (not an unbounded duration). -/
def preservationValid (days : Nat) (courtExtendedDays : Option Nat) : Bool :=
  match courtExtendedDays with
  | none              => within preservationMaxDays days
  | some extendedDays => within extendedDays days

theorem peca_31_boundaries :
    preservationValid 90 none = true ∧ preservationValid 91 none = false ∧
    preservationValid 180 (some 180) = true ∧ preservationValid 181 (some 180) = false ∧
    within courtNoticeHours 24 = true ∧ within courtNoticeHours 25 = false := by decide +kernel

/-- s. 32(1): default minimum traffic-data retention, in months (one year). -/
def trafficRetentionMinMonths : Nat := 12

/-- s. 32(1): effective minimum traffic-data retention period in months — 12 months by default
(`none`), or the Authority-notified period `m` when `some m` is notified ("for a minimum period
of one year or such period as the Authority may notify from time to time"). -/
def retentionMinMonths (notifiedMinMonths : Option Nat) : Nat :=
  match notifiedMinMonths with
  | none   => trafficRetentionMinMonths
  | some m => m

/-- s. 32(1): duration compliance for traffic-data retention (`retainedMonths` meets the default
12-month floor or the Authority-notified period).  This models only the duration requirement:
s. 32(1) also qualifies the duty by the service provider's "existing or required technical
capability", and s. 32(2) requires fulfilling all data-retention and originality requirements
under sections 5 and 6 of the Electronic Transactions Ordinance, 2002 (LI of 2002). -/
def retentionCompliant (retainedMonths : Nat) (notifiedMinMonths : Option Nat) : Bool :=
  decide (retentionMinMonths notifiedMinMonths ≤ retainedMonths)

theorem peca_32_retention_one_year :
    retentionCompliant 12 none = true ∧ retentionCompliant 11 none = false ∧
    retentionCompliant 24 (some 24) = true ∧ retentionCompliant 23 (some 24) = false ∧
    retentionCompliant 6 (some 6) = true ∧ retentionCompliant 5 (some 6) = false ∧
    trafficRetentionMinMonths = 12 := by decide +kernel

/-- Longer retention than compliant retention remains compliant under the same statutory or
notified floor. -/
theorem peca_32_retention_mono {m1 m2 : Nat} {notified : Option Nat}
    (h : m1 ≤ m2) (h1 : retentionCompliant m1 notified = true) :
    retentionCompliant m2 notified = true :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true h1) h)

def pecaS32_3aText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 32(3) (non-licensee retention offence, opening words)"
    pdfFile := pecaPdf
    pdfPage := 28
    verbatim := "(3) Any owner of the information system who is not a licensee of the Authority and violates sub-section (1) shall be guilty of an offence punishable, if committed for the first time, with fine which" }

def pecaS32_3bText : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 32(3) (continued: Rs. 10m first offence; 6 months on repeat; licensee proviso)"
    pdfFile := pecaPdf
    pdfPage := 29
    verbatim := "may extend to ten million rupees and upon any subsequent conviction shall be punishable with imprisonment which may extend to six months or with fine or with both: Provided that where the violation is committed by a licensee of the Authority, the same shall be deemed to be a violation of the terms and conditions of the licensee and shall be treated as such under the Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)." }

/-- Regime governing a s. 32(3) / s. 48(2) violation. -/
inductive RetentionRegime where
  /-- non-licensee, first conviction: fine only -/
  | nonLicenseeFirst
  /-- non-licensee, subsequent conviction: imprisonment ≤ 6 months or fine or both -/
  | nonLicenseeRepeat
  /-- licensee: licence-condition breach under the PTA Act (s. 23 enforcement) -/
  | licenseePtaAct
  deriving Repr

def retentionRegime (licensee : Bool) (priorConvictions : Nat) : RetentionRegime :=
  match licensee, priorConvictions with
  | true, _      => .licenseePtaAct
  | false, 0     => .nonLicenseeFirst
  | false, _ + 1 => .nonLicenseeRepeat

/-- Fine ceiling (`none` = uncapped "or with fine") and imprisonment ceiling in months. -/
def retentionCeilings : RetentionRegime → Option Nat × Nat
  | .nonLicenseeFirst  => (some 10000000, 0)
  | .nonLicenseeRepeat => (none, 6)
  | .licenseePtaAct    => (some 350000000, 0)  -- PTA Act s. 23(3)(i)

theorem peca_32_3_routing :
    retentionRegime false 0 = .nonLicenseeFirst ∧ retentionRegime false 2 = .nonLicenseeRepeat ∧
    retentionRegime true 0 = .licenseePtaAct := ⟨rfl, rfl, rfl⟩

/-- Cross-statute: a licensee routed to the PTA Act faces a fine ceiling 35 times the
non-licensee first-offence ceiling. -/
theorem peca_32_3_licensee_ceiling_35x :
    (retentionCeilings .licenseePtaAct).1 = some (35 * 10000000) ∧
    (retentionCeilings .nonLicenseeFirst).1 = some 10000000 := by decide +kernel

def pecaS33S34Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 33(2) proviso (24-hour Court notice) and Section 34(2) (7-day warrant)"
    pdfFile := pecaPdf
    pdfPage := 29
    verbatim := "Provided that the authorized officer shall immediately but not later than twenty-four hours bring to the notice of the Court, the fact of such search or seizure | (2) The period of a warrant issued under sub-section (1) may be extended beyond seven days if, on an application, a Court authorizes an extension for a further period of time as may be specified by the Court." }

def contentWarrantDays : Nat := 7

def pecaS36Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 36(3) (7 days to approach the Court)"
    pdfFile := pecaPdf
    pdfPage := 31
    verbatim := "the authorized officer shall, within seven days of receipt of the application under sub-section (2), approach the Court for seeking an order not to provide copy of the seized data or information system." }

def forensicImageObjectionDays : Nat := 7

def pecaS37S38Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 37(4)-(5) (30-day review; 30-day appeal) and Section 38(3) proviso (14-day confidentiality)"
    pdfFile := pecaPdf
    pdfPage := 32
    verbatim := "(4) Any person aggrieved from any order passed by the Authority under sub-section (1), may file an application with the Authority for review of the order within thirty days from the date of passing of the order. (5) An appeal against the decision of the Authority in review shall lie before the Tribunal within thirty days of the order of the Authority in review. | Provided that the service provider, for a period not exceeding fourteen days, shall keep confidential and not disclose the existence of any investigation" }

def pecaReviewDays : Nat := 30
def pecaS37AppealDays : Nat := 30
def serviceProviderConfidentialityDays : Nat := 14

def pecaS39Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 39(1) proviso and (3) (7-day real-time collection)"
    pdfFile := pecaPdf
    pdfPage := 33
    verbatim := "Provided that such real-time collection or recording shall not be ordered for a period beyond what is absolutely necessary and in any event for not more than seven days. | (3) The period of real-time collection or recording may be extended beyond seven days if, on an application, the Court authorizes an extension for a further specified period." }

def realTimeCollectionDays : Nat := 7

/-- The four seven-day clocks of PECA—three in Chapter III (ss. 34(2), 36(3), 39(1)) and the
Authority meeting-notice clock in Chapter 1A (s. 2F(3))—all coincide at 7 days. -/
theorem peca_seven_day_clocks :
    contentWarrantDays = 7 ∧ forensicImageObjectionDays = 7 ∧ realTimeCollectionDays = 7 ∧
    pecaMeetingNoticeDays = 7 := ⟨rfl, rfl, rfl, rfl⟩

/-- Unlike the PTA Act chain, the s. 37 route has an unclocked step: the Authority's decision on
review under s. 37(4) has no statutory deadline, so the end-to-end period is unbounded.  Because
s. 37(5)'s "Tribunal" was substituted by Act XXV of 2024 (the Telecommunication Appellate
Tribunal, whereas s. 2V(7)'s 90-day clock belongs to the Social Media Protection Tribunal under
Chapter 1C and PTA s. 7(1)'s 90-day clock governs PTA-Act appeals), `pecaS37Chain` does *not*
assume s. 2V(7)'s 90-day clock applies to the TAT: the Tribunal-decision slot is kept explicit
as `tribunalDecideDays : Option Nat`, and the unbounded review conclusion holds regardless. -/
def pecaS37Chain (tribunalDecideDays : Option Nat) : List (Option Nat) :=
  [some pecaReviewDays, none, some pecaS37AppealDays, tribunalDecideDays, some 60]

theorem peca_37_chain_unbounded (tribunalDecideDays : Option Nat) :
    clockSum (pecaS37Chain tribunalDecideDays) = none := rfl

/-! ### 1.5 Appeal and miscellaneous clocks (Chapters V–VII) -/

def pecaS47S48Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 47 (30-day appeal) and Section 48(2) (directive violation)"
    pdfFile := pecaPdf
    pdfPage := 36
    verbatim := "An appeal against the final judgment or order of a Court shall , within thirty days from the date of provision of its certified copy free of cost, lie— (a) to the High Court concerned against such judgment or order if passed by a court of sessions; or (b) to the court of sessions concerned against such judgment or order if passed by a magistrate. | (2) Any owner of the information system who is not a licensee of the Authority and violates the directives issued under sub-section (1) shall be guilty of an offence punishable, if committed for the first time, with fine which may extend to ten million rupees and upon any subsequent conviction shall be punishable with imprisonment which may extend to six months or with fine or with both:" }

def pecaS47AppealDays : Nat := 30

inductive TrialCourt where
  | sessions
  | magistrate
  deriving Repr

inductive AppellateForum where
  | highCourt
  | sessionsCourt
  deriving Repr

/-- s. 47: forum of appeal from the trial court. -/
def s47Forum : TrialCourt → AppellateForum
  | .sessions   => .highCourt
  | .magistrate => .sessionsCourt

/-- s. 47: the clock runs from the date the free certified copy is provided, not from judgment. -/
def s47Timely (daysSinceCertifiedCopy : Nat) : Bool := within pecaS47AppealDays daysSinceCertifiedCopy

theorem peca_47_appeal :
    s47Forum .sessions = .highCourt ∧ s47Forum .magistrate = .sessionsCourt ∧
    s47Timely 30 = true ∧ s47Timely 31 = false := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

def pecaS52S54Text : StatutoryText :=
  { act := "Prevention of Electronic Crimes Act, 2016 (XL of 2016)"
    citation := "Section 52 (two-year removal-of-difficulties window) and Section 54(1) (omission of ETO ss. 36-37)"
    pdfFile := pecaPdf
    pdfPage := 38
    verbatim := "the Federal Government may, within two years of the commencement of this Act and by order published in the official Gazette, | (1) Sections 36 and 37 of the Electronic Transactions Ordinance, 2002 (LI of 2002) are omitted." }

def removalOfDifficultiesYears : Nat := 2

/-! ## 2. Pakistan Electronic Media Regulatory Authority Ordinance, 2002 -/

def pemraS6Text : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 6(1), (2A), (3) (Chairman and twelve members; appointment panel)"
    pdfFile := pemraPdf
    pdfPage := 8
    verbatim := "(1) The Authority shall consist of a Chairman and twelve members to be appointed by the President of Pakistan. | recommend a panel of five candidates fulfilling the conditions of sub-section (2) and send it to a parliamentary committee consisting of four members two from the National Assembly and two from the Senate | where the parliamentary committee fails to recommend within thirty days of receipt of the panel any person, the division concerned shall forward the panel to the Prime Minister | (3) Out of twelve members one shall be appointed by the Prime Minister on full time basis and five shall be eminent citizens chosen to ensure representation of all provinces with expertise in one or more of the following fields: media, law, human rights, and social service. Of the five members from the general public, two members shall be women." }

def pemraS6bText : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 6(4), (4A), (6) (ex-officio, non-voting members; vacation of office)"
    pdfFile := pemraPdf
    pdfPage := 9
    verbatim := "(4) Secretary, Ministry of Information and Broadcasting, Secretary, Interior Division, Chairman, Pakistan Telecommunication Authority and Chairman, Central Board of Revenue shall be the ex-officio members. (4A). The remaining two members shall, Prime Minister be appointed on need basis on recommendation of the Chairman and they shall be non-voting honorary members, | (6) A member, other than an ex officio member, shall be deemed to have vacated his office if he absents himself for three consecutive meetings of the Authority without the leave of the Authority." }

def pemraFullTime : Nat := 1
def pemraEminent : Nat := 5
def pemraExOfficio : Nat := 4
def pemraNonVoting : Nat := 2
def pemraMembers : Nat := 12
def pemraMinWomen : Nat := 2

/-- s. 6(3)–(4A): 1 full-time + 5 eminent + 4 ex-officio + 2 non-voting = twelve members;
with the Chairman, 11 voting seats on a 13-seat Authority. -/
theorem pemra_6_composition :
    pemraFullTime + pemraEminent + pemraExOfficio + pemraNonVoting = pemraMembers ∧
    1 + pemraMembers - pemraNonVoting = 11 ∧ pemraMinWomen ≤ pemraEminent := by decide +kernel

inductive ChairRecommender where
  | parliamentaryCommittee
  | primeMinister
  deriving Repr

/-- s. 6(2A): the committee recommends if it does so within 30 days of the panel; otherwise the
panel goes to the Prime Minister. -/
def pemraChairRoute (committeeRecommendedOnDay : Option Nat) : ChairRecommender :=
  match committeeRecommendedOnDay with
  | some d => if d ≤ 30 then .parliamentaryCommittee else .primeMinister
  | none   => .primeMinister

theorem pemra_6_2A_route :
    pemraChairRoute (some 30) = .parliamentaryCommittee ∧
    pemraChairRoute (some 31) = .primeMinister ∧ pemraChairRoute none = .primeMinister :=
  ⟨rfl, rfl, rfl⟩

/-- s. 6(6): non-ex-officio member's office is vacated after three consecutive unexcused absences. -/
def pemraOfficeVacated (exOfficio : Bool) (consecutiveAbsences : Nat) : Bool :=
  !exOfficio && decide (3 ≤ consecutiveAbsences)

theorem pemra_6_6_vacation :
    pemraOfficeVacated false 3 = true ∧ pemraOfficeVacated false 2 = false ∧
    pemraOfficeVacated true 10 = false := by decide +kernel

def pemraS7S8Text : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 7(1) (four-year term; retirement at 65) and Section 8(2), (4) (one-third quorum; casting vote)"
    pdfFile := pemraPdf
    pdfPage := 9
    verbatim := "shall hold office for a period of four years and shall be eligible for re-appointment for a similar term or as the Prime Minister may determine: Provided that the Chairman and a member shall retire on attaining the age of sixty-five years. | (2) One-third of the total members shall constitute a quorum for meetings of the Authority requiring a decision by the Authority. | (4) The decisions of the Authority shall be taken by the majority of its members present, and in case of a tie, the member presiding a meeting shall have a casting vote." }

def pemraTenure : Tenure := ⟨4, .discretionary⟩
def pemraRetirementAge : Nat := 65

theorem pemra_7_no_statutory_term_cap :
    maxServiceYears pemraTenure = none ∧ pemraTenure.termYears = 4 := ⟨rfl, rfl⟩

/-- s. 8(2): quorum is one-third of the total members (`3 · present ≥ total`). -/
def pemraQuorumMet (total present : Nat) : Bool := decide (total ≤ 3 * present)

/-- Chairman + twelve members = 13 seats ⇒ quorum 5; if "total members" excludes the Chairman
(12) the quorum is 4. -/
theorem pemra_8_quorum :
    pemraQuorumMet (1 + pemraMembers) 5 = true ∧ pemraQuorumMet (1 + pemraMembers) 4 = false ∧
    pemraQuorumMet pemraMembers 4 = true ∧ pemraQuorumMet pemraMembers 3 = false := by
  decide +kernel

theorem pemra_8_quorum_mono {total p1 p2 : Nat} (hp : p1 ≤ p2)
    (h : pemraQuorumMet total p1 = true) : pemraQuorumMet total p2 = true :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true h) (Nat.mul_le_mul_left 3 hp))

def pemraLicenceConductText : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 20(e), (k) and Section 20A (10% mandatory programming; 5/10-minute ad breaks; two-month dues)"
    pdfFile := pemraPdf
    pdfPage := 13
    verbatim := "provided that the duration of such mandatory programmes do not exceed ten percent of the total duration of broadcast or operation by a station in twenty-four hours | (k) ensure that during a regular programme a continuous break for advertising shall not exceed five minutes and duration between two such successive breaks shall not be less than ten minutes; | The licensee of the Authority shall ensure timely payment of dues not later than two months to the electronic media employees working with it." }

/-- s. 20(e): mandatory public-interest programming cap — up to 10% of the station's actual
total duration of broadcast or operation in a 24-hour period
(`mandatoryMinutes * 10 ≤ actualBroadcastMinutes`).  This models only the compulsory ceiling:
s. 20(e) applies only if permissible under the terms of the licence, and a station may by its
own volition broadcast such content for a longer duration. -/
def mandatoryProgrammingOk (mandatoryMinutes actualBroadcastMinutes : Nat) : Bool :=
  decide (mandatoryMinutes * 10 ≤ actualBroadcastMinutes)

theorem pemra_20e_spec (mandatoryMinutes actualBroadcastMinutes : Nat) :
    mandatoryProgrammingOk mandatoryMinutes actualBroadcastMinutes = true ↔
    mandatoryMinutes * 10 ≤ actualBroadcastMinutes :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem pemra_20e_boundary :
    mandatoryProgrammingOk 144 1440 = true ∧ mandatoryProgrammingOk 145 1440 = false ∧
    mandatoryProgrammingOk 72 720 = true ∧ mandatoryProgrammingOk 73 720 = false ∧
    mandatoryProgrammingOk 0 0 = true ∧ mandatoryProgrammingOk 1 0 = false := by decide +kernel

/-- s. 20(k): a continuous ad break ≤ 5 minutes, and ≥ 10 minutes between successive breaks. -/
def adBreakOk (breakMinutes gapMinutes : Nat) : Bool :=
  decide (breakMinutes ≤ 5) && decide (10 ≤ gapMinutes)

/-- s. 20(k): in any break-plus-gap cycle, advertising is at most one-third of the cycle. -/
theorem pemra_20k_ad_share_at_most_third (b g : Nat) (h : adBreakOk b g = true) :
    b + b + b ≤ b + g := by
  have hb : b ≤ 5 := of_decide_eq_true (band_left h)
  have hg : 10 ≤ g := of_decide_eq_true (band_right h)
  have hbb : b + b ≤ g := Nat.le_trans (Nat.add_le_add hb hb) hg
  exact Nat.le_trans (Nat.add_le_add_right hbb b) (Nat.le_of_eq (Nat.add_comm g b))

def salaryDuesMonths : Nat := 2

def pemraLicensingText : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 22 (100-day licence decision)"
    pdfFile := pemraPdf
    pdfPage := 14
    verbatim := "The Authority shall take decision on the application for a licence within one hundred days from the receipt of the application." }

def licenceDecisionDays : Nat := 100

theorem pemra_22_clock :
    within licenceDecisionDays 100 = true ∧ within licenceDecisionDays 101 = false := by
  decide +kernel

def pemraLicenceTermText : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 24(4)-(4A) (licence validity; 50% renewal fee) and Section 26(4) (Council composition)"
    pdfFile := pemraPdf
    pdfPage := 15
    verbatim := "(4) A licence of broadcast media shall be valid for a period of twenty years and distribution service licence shall be valid for a period not exceeding ten years from the issuance date | (4A) Licence renewal fee shall be fifty percent of applicable fee of last bid price of the same category but shall not include annual gross advertisement revenue in any form whatsoever. | (4) Each Council shall consist of a Chairperson and five members being citizens of eminence, having relevant experience and qualification as may be prescribed, from general public at least two of whom shall be women." }

inductive PemraLicence where
  | broadcastMedia
  | distributionService
  deriving Repr

/-- s. 24(4): maximum licence validity in years (broadcast exactly 20; distribution ≤ 10). -/
def licenceMaxYears : PemraLicence → Nat
  | .broadcastMedia      => 20
  | .distributionService => 10

/-- s. 24(4A): renewal fee = 50% of the last bid price of the same category. -/
def renewalFee (lastBid : Nat) : Nat := lastBid / 2

theorem pemra_24_licence_terms :
    licenceMaxYears .broadcastMedia = 2 * licenceMaxYears .distributionService ∧
    renewalFee 100000000 = 50000000 ∧ 2 * renewalFee 7000000 = 7000000 := by decide +kernel

def pemraCouncilText : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 26(5), (6), (9), (11) (Councils of Complaints)"
    pdfFile := pemraPdf
    pdfPage := 16
    verbatim := "(5) The Chairperson or members, unless earlier removed for misconduct or physical or mental incapacity, shall hold office for a term of two years and shall be eligible for re-appointment for a similar term as the Prime Minister may determine: | or absence from three or more successive meetings of the Council. (6) For the purpose of exercising jurisdiction under sub-section (3) for grievances of the electronic media employees, in each Council, two non-voting honorary members shall be appointed | (9) The Councils may recommend to the Authority for imposition of a fine of not less than two hundred thousand rupees and not more than one million rupees against any individual person. The Councils may also recommend to the Authority appropriate action of censure, fine up to two million rupees in respect of a licensee. | (11) The Council shall verify the content of disinformation on the basis of documentary evidence and make appropriate recommendations to the Authority within a period of thirty days: Provided that not more than two adjournments shall be entertained by the Council" }

def pemraCouncilSize : Nat := 1 + 5
def pemraCouncilTenure : Tenure := ⟨2, .onceMore⟩
def councilIndividualFineFloor : Nat := 200000
def councilIndividualFineCeiling : Nat := 1000000
def councilLicenseeFineCeiling : Nat := 2000000
def disinformationDays : Nat := 30
def maxAdjournments : Nat := 2

/-- s. 26(11) numerical limits only: decision within 30 days and at most two adjournments.
Full compliance with s. 26(11) additionally requires the Council to verify the disinformation
content on the basis of documentary evidence, make appropriate recommendations to the Authority,
and entertain adjournments only upon an advance application by the licensee, complainant, or
aggrieved person. -/
def disinformationProcedureOk (days adjournments : Nat) : Bool :=
  within disinformationDays days && decide (adjournments ≤ maxAdjournments)

theorem pemra_26_council :
    pemraCouncilSize = 6 ∧ maxServiceYears pemraCouncilTenure = some 4 ∧
    disinformationProcedureOk 30 2 = true ∧ disinformationProcedureOk 30 3 = false ∧
    disinformationProcedureOk 31 0 = false := by decide +kernel

/-- s. 6(6) and the s. 26(5) Explanation use the same three-meeting absence threshold. -/
theorem pemra_absence_threshold_shared :
    pemraOfficeVacated false 3 = true ∧ pemraOfficeVacated false 2 = false := by decide +kernel

def pemraS27S29Text : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 27 proviso (30-day Council recommendation) and Section 29(3) (48-hour inspection report)"
    pdfFile := pemraPdf
    pdfPage := 17
    verbatim := "may recommend within thirty days to the Authority to take appropriate action as empowered under this Ordinance. | (3) The authorized officer shall, within forty-eight hours of the inspection, submit his inspection report to the Authority." }

def prohibitionReferenceDays : Nat := 30
def inspectionReportHours : Nat := 48

def pemraSevereDefText : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 2(ua) (definition of severe violation)"
    pdfFile := pemraPdf
    pdfPage := 7
    verbatim := "(ua) “severe violation” means a violation of this Ordinance or violation of Article 19 of the Constitution of the Islamic Republic of Pakistan;" }

def pemraS29AText : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 29A (Rs. 1m fine; Rs. 10m for severe violations)"
    pdfFile := pemraPdf
    pdfPage := 18
    verbatim := "impose fine up to one million rupees on a licensee who contravenes any of the provisions of this Ordinance or the rules or regulations or the code of conduct or the terms and conditions of the licence: Provided that in case of severe violations, the Authority may impose a fine up to ten million rupees on the licensee." }

/-- Source of the norm a licensee contravenes (s. 29A lists all five). -/
inductive ContraventionSource where
  | ordinance
  | rules
  | regulations
  | codeOfConduct
  | licenceTerms
  deriving Repr

/-- s. 2(ua): "severe violation" = a violation of the Ordinance, or of Article 19. -/
def isSevere (src : ContraventionSource) (violatesArticle19 : Bool) : Bool :=
  match src with
  | .ordinance => true
  | _          => violatesArticle19

def fineCap29A (severe : Bool) : Nat := if severe then 10000000 else 1000000

/-- Definitional finding: because s. 2(ua) makes *every* violation of the Ordinance "severe",
any contravention of the Ordinance itself attracts the Rs. 10m ceiling; the Rs. 1m ordinary
ceiling is left only for non-Article-19 breaches of rules, regulations, code or licence terms. -/
theorem pemra_29A_every_ordinance_violation_severe (a19 : Bool) :
    fineCap29A (isSevere .ordinance a19) = 10000000 := rfl

theorem pemra_29A_ordinary_cap_for_subordinate_norms :
    fineCap29A (isSevere .codeOfConduct false) = 1000000 ∧
    fineCap29A (isSevere .licenceTerms true) = 10000000 := ⟨rfl, rfl⟩

/-- Tension: a Council of Complaints may recommend up to Rs. 2m against a licensee, which exceeds
the Authority's ordinary s. 29A ceiling (Rs. 1m) and is imposable only for a severe violation. -/
theorem pemra_council_recommendation_exceeds_ordinary_cap :
    fineCap29A false < councilLicenseeFineCeiling ∧
    councilLicenseeFineCeiling ≤ fineCap29A true ∧
    decide (1500000 ≤ fineCap29A false) = false := by decide +kernel

def pemraS30AText : StatutoryText :=
  { act := "Pakistan Electronic Media Regulatory Authority Ordinance, 2002 (XIII of 2002)"
    citation := "Section 30A (30-day appeal to the High Court) and Section 33(1)-(4) (offences)"
    pdfFile := pemraPdf
    pdfPage := 19
    verbatim := "Any person aggrieved by any decision or order of the Chairman or the Authority may, within thirty days of the receipt therof, prefer an appeal to the High Court within whose territorial jurisdiction the proceedings were initiated and the decision or order has been passed. | (1) Any broadcast media or distribution service operator or person who violates or abets the violation of any of the provisions of the Ordinance shall be guilty of an offence punishable with a fine which may extend to ten million rupees. (2) When such broadcast media or distribution service operator or person repeats the violation or abetment, such person shall be guilty of an offence punishable with imprisonment for a term which may extend to three years, or with fine, or with both. (3) Where the violation, or abetment of the violation of any provision of this Ordinance is made by a person who does not hold a licence, such violation shall be punishable with imprisonment for a term which may extend to four years, or with fine, or with both | shall be guilty of an offence punishable with imprisonment which may extend to three years, or with fine, or both." }

def pemraAppealDays : Nat := 30

inductive PemraOffence where
  | firstViolation
  | repeatViolation
  | unlicensed
  | equipmentDamage
  deriving Repr

/-- s. 33: (imprisonment ceiling in months, fine ceiling — `none` = uncapped "or with fine"). -/
def pemraOffence : PemraOffence → Nat × Option Nat
  | .firstViolation  => (0, some 10000000)
  | .repeatViolation => (36, none)
  | .unlicensed      => (48, none)
  | .equipmentDamage => (36, none)

theorem pemra_33_ladder :
    (pemraOffence .firstViolation).1 = 0 ∧
    (pemraOffence .repeatViolation).1 < (pemraOffence .unlicensed).1 ∧
    (pemraOffence .equipmentDamage).1 = (pemraOffence .repeatViolation).1 ∧
    (pemraOffence .firstViolation).2 = some (fineCap29A true) := by decide +kernel

/-! ## 3. Pakistan Telecommunication (Re-organization) Act, 1996 -/

def ptaS3Text : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 3(2), (9) (three members; four-year terms; majority decisions)"
    pdfFile := ptaPdf
    pdfPage := 9
    verbatim := "(2) The Authority shall consist of three members one of whom shall be a professional telecommunication engineer and other shall be a financial expert, to be appointed by the Federal Government for a term of four years and shall be eligible for appointment for a similar term or terms | Provided that the Federal Government may increase the number of members of the Authority and prescribe their qualifications and mode of appointment. | (9) The decision of the Authority shall, subject to sub-section (8), be taken with the concurrence of the majority of its members." }

def ptaMembers : Nat := 3
def ptaTenure : Tenure := ⟨4, .similarTermOrTerms⟩

/-- s. 3(9): a decision carries with the concurrence of a majority of the `n` members. -/
def ptaDecisionCarried (n concurring : Nat) : Bool := decide (majorityOf n ≤ concurring)

theorem pta_3_authority :
    majorityOf ptaMembers = 2 ∧ ptaDecisionCarried ptaMembers 2 = true ∧
    ptaDecisionCarried ptaMembers 1 = false ∧ maxServiceYears ptaTenure = none := by
  decide +kernel

def ptaS7Text : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 7(1)-(2) (appeals: 30-day filing; 90-day Tribunal and 30-day Authority decision clocks)"
    pdfFile := ptaPdf
    pdfPage := 12
    verbatim := "A person aggrieved by any decision or order of the Authority, on the ground that it is contrary to the provisions of this Act, may, within thirty days of the receipt of such decision or order, prefer an appeal to the Tribunal and the Tribunal shall decide such appeal within ninety days. (2) A person aggrieved by any decision or order of any officer of the Authority acting under the delegated powers of the Authority may, within thirty days of the receipt of the decision or order, appeal to the Authority in prescribed manner and the Authority shall decide such appeal within thirty days." }

def ptaAppealToAuthorityDays : Nat := 30
def ptaAuthorityDecideDays : Nat := 30
def ptaAppealToTribunalDays : Nat := 30
def ptaTribunalDecideDays : Nat := 90
def ptaAppealToSCDays : Nat := 60

/-- Delegated-officer order → Authority → Tribunal → Supreme Court (s. 7(2), s. 7(1), s. 7B):
prescribed statutory stage periods.  Note that `clockSum ptaAppealChain = some 240` is the sum
of these prescribed stage clocks, not an end-to-end wall-clock cap, because s. 7(1) and s. 7(2)
run from *receipt* of each decision or order and thus exclude intervening order-service time
prior to receipt. -/
def ptaAppealChain : List (Option Nat) :=
  [some ptaAppealToAuthorityDays, some ptaAuthorityDecideDays, some ptaAppealToTribunalDays,
   some ptaTribunalDecideDays, some ptaAppealToSCDays]

/-- Sum of the five prescribed statutory stage periods in the PTA appeal chain (`30 + 30 + 30 +
90 + 60 = 240` days), excluding intervening order-service time before receipt under s. 7(1)–(2). -/
theorem pta_7_chain_total : clockSum ptaAppealChain = some 240 := by decide +kernel

def ptaS7AText : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 7A(1), (6) (three-member Tribunal; four-year term; cessation at 68)"
    pdfFile := ptaPdf
    pdfPage := 13
    verbatim := "the Tribunal consist of following three members | is or has been an advocate having for a period of not less than fifteen years’ active practice of conducting cases before a High Court; | (6) The Chairperson and members shall hold office for a period of four years and shall be eligible for re-appointment for a similar term or terms and shall cease to hold office on attaining the age of sixty-eight years or on the expiry of the term, unless renewed, whichever is earlier." }

def ptaS7A7Text : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 7A(7)(b), (12) (entry age ≤ 64; 30-day resignation notice)"
    pdfFile := ptaPdf
    pdfPage := 14
    verbatim := "(b) is not of the age exceeding sixty-four years on the date of his appointment; | with a notice it not less than thirty days resign from his office" }

def tatTenure : Tenure := ⟨4, .similarTermOrTerms⟩
def tatMaxEntryAge : Nat := 64
def tatCessationAge : Nat := 68

/-- Age-68 outer bound at which a Tribunal member appointed at `entryAge` ceases to hold office
after `terms` four-year terms, *assuming* lawful re-appointment.  Note that s. 7A(7)(b)
(PDF p. 14) disqualifies any person exceeding age 64 *"on the date of his appointment"* (without
the qualifier "initial"), so whether re-appointment at ages 65–67 is allowed is an unresolved
textual point; this function models only the age-68 cessation ceiling in s. 7A(6). -/
def tatExitAge (entryAge terms : Nat) : Nat := min (entryAge + 4 * terms) tatCessationAge

/-- s. 7A(6)–(7)(b): an appointee satisfying the entry-age limit (`age ≤ 64`) will not have
their first four-year term truncated by the s. 7A(6) age-68 cessation cap.  (This proves
non-truncation by age 68 only, not immunity from other s. 7A(7) disqualifications such as
insolvency, unsound mind, conviction, medical unfitness, or company directorship.) -/
theorem pta_7A_first_term_completable (age : Nat) (h : age ≤ tatMaxEntryAge) :
    age + tatTenure.termYears ≤ tatCessationAge :=
  Nat.add_le_add_right h 4

/-- Even assuming re-appointment were otherwise permissible, a member appointed at 64 gains
nothing beyond term 1 because the s. 7A(6) age-68 cessation cap bites immediately. -/
theorem pta_7A_reappointment_at_64_void :
    tatExitAge 64 1 = 68 ∧ tatExitAge 64 2 = 68 ∧ tatExitAge 50 2 = 58 ∧ tatExitAge 50 5 = 68 := by
  decide +kernel

def ptaS21Text : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 21(5)-(7) (transitional deemed licences: 12 / 3 / 9 months)"
    pdfFile := ptaPdf
    pdfPage := 20
    verbatim := "be deemed to hold a licence in accordance with the provisions of this Act for a period of twelve months from the commencing date. (6) Every person deemed to be a licensee under sub-section (5) shall, within three months from the commencement of this Act, supply to the Authority full details | the Authority shall, within nine months of the date of the application made to it, issue an order" }

/-- s. 21(5)–(7) transitional clocks (months): subject to s. 21(7) and s. 39, the transitional
deemed licence runs for 12 months from the commencing date; the application is due within 3
months of commencement (s. 21(6)) and the Authority's order within 9 months of the application
(s. 21(7)), so the statutory windows coincide exactly at month 12 (`3 + 9 = 12`). -/
theorem pta_21_transitional_exact_coincidence : 3 + 9 = 12 := rfl

def ptaS23Text : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 23(1), (3) (30-day show cause; Rs. 350m fine; grave-or-persistent sanctions)"
    pdfFile := ptaPdf
    pdfPage := 21
    verbatim := "may by a written notice require the license to show cause within thirty days as to why an enforcement order may not be issued. | (i) levy fine which may extend to three hundred and fifty million rupees; or (ii) suspend or terminate the licence, impose additional conditions or appoint an Administrator to manage the affairs of the licensee, but only if the contravention is grave or persistent." }

def showCauseDays : Nat := 30
def ptaFineCap : Nat := 350000000

inductive S23Failure where
  | noResponse
  | notSatisfied
  | notRemedied
  deriving Repr

inductive S23Sanction where
  | fine (amount : Nat)
  | suspendOrTerminate
  | additionalConditions
  | administrator
  deriving Repr

/-- s. 23(3)(a)–(c): an order may follow failure to respond (after the 30-day show-cause
period), failure to satisfy, or failure to remedy. -/
def s23Triggered (f : S23Failure) (daysSinceNotice : Nat) : Bool :=
  match f with
  | .noResponse => decide (showCauseDays < daysSinceNotice)
  | _           => true

/-- s. 23(3)(i)–(ii): under the s. 23(3) contravention-enforcement route, a fine may not exceed
Rs. 350m, and any non-fine sanction requires a grave or persistent contravention.  (Separately,
s. 23(4), PDF pp. 21–22, independently permits licence suspension, termination, or appointment
of an Administrator without any contravention upon insolvency, receivership over a substantial
part of assets, or insanity or death of an individual licensee.) -/
def s23SanctionLawful (f : S23Failure) (days : Nat) (graveOrPersistent : Bool) :
    S23Sanction → Bool
  | .fine a => s23Triggered f days && decide (a ≤ ptaFineCap)
  | _       => s23Triggered f days && graveOrPersistent

theorem pta_23_boundaries :
    s23SanctionLawful .noResponse 30 false (.fine 1) = false ∧
    s23SanctionLawful .noResponse 31 false (.fine 350000000) = true ∧
    s23SanctionLawful .noResponse 31 false (.fine 350000001) = false ∧
    s23SanctionLawful .notRemedied 31 false .suspendOrTerminate = false ∧
    s23SanctionLawful .notRemedied 31 true .administrator = true := by decide +kernel

/-- Strictly under s. 23(3) (contravention enforcement), without a grave or persistent
contravention only a fine is available.  By contrast, s. 23(4) (PDF pp. 21–22) independently
permits suspension, termination, or appointment of an Administrator—without a contravention—if
the licensee becomes insolvent, has a receiver appointed over a substantial part of its assets,
or (being an individual) becomes insane or dies. -/
theorem pta_23_non_fine_requires_grave (f : S23Failure) (d : Nat) :
    s23SanctionLawful f d false .suspendOrTerminate = false ∧
    s23SanctionLawful f d false .additionalConditions = false ∧
    s23SanctionLawful f d false .administrator = false := by
  dsimp only [s23SanctionLawful]
  exact ⟨Bool.and_false _, Bool.and_false _, Bool.and_false _⟩

def ptaS26Text : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 26(c) (tariff criteria published three months before adoption)"
    pdfFile := ptaPdf
    pdfPage := 22
    verbatim := "(c) the criteria used for the establishment of tariff shall regularly be published three months before the criteria is adopted;" }

def tariffNoticeMonths : Nat := 3

/-- s. 26(c): adoption in month `adopt` is lawful only if publication was ≥ 3 months earlier. -/
def tariffAdoptionLawful (publishedMonth adoptedMonth : Nat) : Bool :=
  decide (publishedMonth + tariffNoticeMonths ≤ adoptedMonth)

theorem pta_26_tariff_notice :
    tariffAdoptionLawful 1 4 = true ∧ tariffAdoptionLawful 1 3 = false := by decide +kernel

def ptaS27AText : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 27A(2) (30-day deemed grant of Right of Way)"
    pdfFile := ptaPdf
    pdfPage := 23
    verbatim := "If the owner of such Right of Way does not respond to such request within a period of thirty days, such request shall be deemed to have been granted." }

def ptaS27A6Text : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 27A(6) (60-day Government decision on Right of Way disputes)"
    pdfFile := ptaPdf
    pdfPage := 24
    verbatim := "to the appropriate Government who shall decide the matter referred to it within a period of sixty days." }

/-- s. 27A(2) (PDF p. 23): if the Right-of-Way owner does not respond within the 30-day window
(`respondedWithinThirtyDays = false`), the request is deemed granted once 30 days have elapsed.
A late response after day 30 does not undo an already-triggered deemed grant, so the boolean
parameter tracks only whether a response was made within the statutory 30-day window. -/
def rightOfWayDeemedGranted (daysElapsed : Nat) (respondedWithinThirtyDays : Bool) : Bool :=
  !respondedWithinThirtyDays && decide (30 < daysElapsed)

def rowDisputeDays : Nat := 60

theorem pta_27A_deemed_grant :
    rightOfWayDeemedGranted 30 false = false ∧ rightOfWayDeemedGranted 31 false = true ∧
    rightOfWayDeemedGranted 90 true = false ∧ rowDisputeDays = 2 * 30 := by decide +kernel

def ptaS31Text : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 31(1)(m) (10-day notice) and Section 31(2) (3 years / Rs. 10m)"
    pdfFile := ptaPdf
    pdfPage := 26
    verbatim := "after ten days written notice, fails or refuses without due cause to provide any information | (2) Every offence specified in sub-section (1) shall be punishable with imprisonment which may extend to three years, or with fine which may extend to ten million rupees. or with both." }

def ptaInfoNoticeDays : Nat := 10
def ptaOffenceMaxMonths : Nat := 36
def ptaOffenceMaxFine : Nat := 10000000

def ptaS43Text : StatutoryText :=
  { act := "Pakistan Telecommunication (Re-organization) Act, 1996 (XVII of 1996)"
    citation := "Section 43(5)-(6) (spectrum: 30-day referral to FAB; 3-month status intimation)"
    pdfFile := ptaPdf
    pdfPage := 35
    verbatim := "refer the application to the Board within thirty days from receipt of such application. | Provided that the Board shall intimate the applicant status of the application within three months." }

def spectrumReferralDays : Nat := 30
def spectrumIntimationMonths : Nat := 3

/-! ## 4. Electronic Transactions Ordinance, 2002 -/

def etoS18Text : StatutoryText :=
  { act := "Electronic Transactions Ordinance, 2002 (LI of 2002)"
    citation := "Section 18(1), (3), (4), (7), (9) (Electronic Certification Accreditation Council)"
    pdfFile := etoPdf
    pdfPage := 11
    verbatim := "(1) Within sixty days of the promulgation of this Ordinance, the Federal Government shall, by notification in the official Gazette, constitute an Certification Council to be known as Electronic Certification Accreditation Council. | (3) The Certification Council shall comprise of five members, with four members from the private sector. One of the Members shall be designated as the chairman. (4) The members of the Certification Council shall be appointed by the Federal Government for a term of three years and shall be eligible for reappointment once for another term of three years after the expiry of their first term of appointment. | (7) A member of the Certification Council shall not be removed except on the grounds of misconduct. | (9) Decisions of the Certification Council shall be taken by a majority of the members, however in case of tie the Chairman shall have a casting vote. | Of the five members of the Certification Council:" }

def etoCouncilSize : Nat := 5
def etoPrivateSector : Nat := 4
def etoTenure : Tenure := ⟨3, .onceMore⟩
def etoConstitutionDays : Nat := 60

/-- s. 18(9) modelled on votes cast: a strict majority of votes cast carries (`no < yes`), and
on a tie (`yes = no`) the Chairman's casting vote carries.  (Note: ETO s. 18(9) literally reads
"a majority of the members, however in case of tie the Chairman shall have a casting vote";
modelling votes cast reflects how a tie can arise when a member abstains or a seat is vacant,
as distinct from requiring an absolute majority of all five seats.) -/
def etoDecisionCarried (yes no : Nat) (chairmanYes : Bool) : Bool :=
  decide (no < yes) || (decide (yes = no) && chairmanYes)

theorem eto_18_council :
    etoPrivateSector + 1 = etoCouncilSize ∧ maxServiceYears etoTenure = some 6 ∧
    etoDecisionCarried 3 2 false = true ∧ etoDecisionCarried 2 2 true = true ∧
    etoDecisionCarried 2 2 false = false := by decide +kernel

/-- With all five members voting a tie is impossible, so the casting vote matters only when a
member abstains or a seat is vacant. -/
theorem eto_18_full_council_never_ties :
    ∀ a, a < etoCouncilSize + 1 → ∀ b, b < etoCouncilSize + 1 →
      a + b = etoCouncilSize → (a = b → False) := by decide +kernel

def etoS19S20Text : StatutoryText :=
  { act := "Electronic Transactions Ordinance, 2002 (LI of 2002)"
    citation := "Section 19 (member qualifications) and Section 20(c) (Rs. 10 repository fee cap)"
    pdfFile := etoPdf
    pdfPage := 12
    verbatim := "(a) one shall be telecommunications engineer with at least seven years work experience, of which at least one year is in the field of cryptography services; (b) two shall be professional or academics with at least seven years work experience in the field of information technology; (c) one shall have an administrative background with at least seven years experience in a private or public organization ; and (d) one member shall be an advocate with at least seven years experience | (c) fee, not exceeding ten Rupees, for every certificate deposited in the repository." }

/-- s. 19: seat allocation (engineer, IT, administrative, advocate). -/
def etoSeats : List Nat := [1, 2, 1, 1]
def etoMinExperienceYears : Nat := 7
def repositoryFeeCap : Nat := 10

theorem eto_19_seats_fill_council : etoSeats.sum = etoCouncilSize := by decide +kernel

theorem eto_20_repository_fee :
    within repositoryFeeCap 10 = true ∧ within repositoryFeeCap 11 = false := by decide +kernel

def etoS26Text : StatutoryText :=
  { act := "Electronic Transactions Ordinance, 2002 (LI of 2002)"
    citation := "Section 26 (90-day speaking-order clock)"
    pdfFile := etoPdf
    pdfPage := 14
    verbatim := "All applications and matters coming before the Certification Council shall be decided through a speaking order, as expeditiously as possible but not later than ninety days except in extraordinary circumstances and for reasons to be recorded." }

def etoDecideDays : Nat := 90

/-- s. 26: a decision is compliant within 90 days, or later only with extraordinary
circumstances *and* recorded reasons. -/
def etoDecisionTimely (days : Nat) (extraordinary reasonsRecorded : Bool) : Bool :=
  within etoDecideDays days || (extraordinary && reasonsRecorded)

theorem eto_26_clock :
    etoDecisionTimely 90 false false = true ∧ etoDecisionTimely 91 false false = false ∧
    etoDecisionTimely 91 true false = false ∧ etoDecisionTimely 200 true true = true := by
  decide +kernel

def etoOffences34To36Text : StatutoryText :=
  { act := "Electronic Transactions Ordinance, 2002 (LI of 2002)"
    citation := "Sections 34(2), 35(2), 36 (offence ceilings)"
    pdfFile := etoPdf
    pdfPage := 16
    verbatim := "(2) The offence under sub-section (1) shall be punishable with imprisonment either description of a term not exceeding seven years, or with fine which may extend to ten million rupees, or with both. | shall be guilty of an offence under this Ordinance punishable with imprisonment of either description of a term not exceeding seven years, or fine which may extend to one million rupees, or with both." }

def etoOffences37To39Text : StatutoryText :=
  { act := "Electronic Transactions Ordinance, 2002 (LI of 2002)"
    citation := "Sections 37(3), 38, 39"
    pdfFile := etoPdf
    pdfPage := 17
    verbatim := "(3) The offences under sub-section (1) and (2) of this section will be punishable with either description of a term not exceeding seven years or fine which may extend to one million rupees, or with both. | All offences under this Ordinance shall be non-bailable, compoundable and cognizable. | No Court inferior to the Court of Sessions shall try any offence under this Ordinance." }

inductive EtoOffence where
  | s34
  | s35
  | s36
  | s37
  deriving Repr

/-- (imprisonment ceiling in months, fine ceiling in rupees). -/
def etoOffence : EtoOffence → Nat × Nat
  | .s34 => (84, 10000000)
  | .s35 => (84, 10000000)
  | .s36 => (84, 1000000)
  | .s37 => (84, 1000000)

/-- PECA s. 54(1): ETO ss. 36 and 37 are omitted (the ETO PDF still prints them). -/
def etoOperative : EtoOffence → Bool
  | .s36 | .s37 => false
  | _           => true

/-- Every ETO offence still in force carries the 7-year / Rs. 10m ceiling. -/
theorem eto_operative_offences_uniform (o : EtoOffence) (h : etoOperative o = true) :
    etoOffence o = (84, 10000000) := by
  cases o
  · rfl
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h

def etoS44Text : StatutoryText :=
  { act := "Electronic Transactions Ordinance, 2002 (LI of 2002)"
    citation := "Section 44(1) (30-day prior publication of rules and regulations)"
    pdfFile := etoPdf
    pdfPage := 18
    verbatim := "in draft form at least thirty days before the intended date of coming into operation." }

def etoPriorPublicationDays : Nat := 30

/-! ## 5. Cross-statute comparisons -/

/-- The four 30-day appeal/review clocks coincide: PECA s. 47, PECA s. 37(5), PEMRA s. 30A and
PTA Act s. 7(1). -/
theorem thirty_day_appeal_clocks_coincide :
    pecaS47AppealDays = 30 ∧ pecaS37AppealDays = 30 ∧ pemraAppealDays = 30 ∧
    ptaAppealToTribunalDays = 30 ∧ pecaReviewDays = 30 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The 90-day decision clocks coincide: Social Media Protection Tribunal (PECA s. 2V(7)),
Telecommunication Appellate Tribunal (PTA s. 7(1)), and the ETO Certification Council (s. 26). -/
theorem ninety_day_decision_clocks_coincide :
    pecaTribunalDecideDays = 90 ∧ ptaTribunalDecideDays = 90 ∧ etoDecideDays = 90 :=
  ⟨rfl, rfl, rfl⟩

/-- Statutory term caps: PECA Authority 5 (non-extendable), PECA Council 6, ETO Council 6,
PEMRA Council 4; PTA, Telecom Appellate Tribunal and PEMRA Authority have no count cap. -/
theorem tenure_caps_compared :
    maxServiceYears pecaAuthorityTenure = some 5 ∧ maxServiceYears pecaCouncilTenure = some 6 ∧
    maxServiceYears etoTenure = some 6 ∧ maxServiceYears pemraCouncilTenure = some 4 ∧
    maxServiceYears ptaTenure = none ∧ maxServiceYears tatTenure = none ∧
    maxServiceYears pemraTenure = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Regulator administrative fine ladder: PEMRA ordinary Rs. 1m < PEMRA severe Rs. 10m <
PTA s. 23 Rs. 350m (= 35 × Rs. 10m). -/
theorem regulator_fine_ladder :
    fineCap29A false < fineCap29A true ∧ fineCap29A true < ptaFineCap ∧
    ptaFineCap = 35 * fineCap29A true := by decide +kernel

/-- Rs. 10m criminal-fine convergence: PECA s. 8, PEMRA s. 33(1), PTA s. 31(2), ETO s. 34(2). -/
theorem ten_million_criminal_fine_convergence :
    (peca .s8).maxFine = some 10000000 ∧ (pemraOffence .firstViolation).2 = some 10000000 ∧
    ptaOffenceMaxFine = 10000000 ∧ (etoOffence .s34).2 = 10000000 := by decide +kernel

/-- Unauthorised access: the omitted ETO s. 36 carried 7 years / Rs. 1m; the PECA s. 3
unauthorised-access offence carries 3 months / Rs. 50,000 (28× and 20× lower). -/
theorem unauthorised_access_ceilings_compared :
    etoOperative .s36 = false ∧
    (etoOffence .s36).1 = 28 * (peca .s3).maxMonths ∧
    some (etoOffence .s36).2 = (peca .s3).maxFine.map (20 * ·) := by decide +kernel

end Statutes.DigitalAndMedia
