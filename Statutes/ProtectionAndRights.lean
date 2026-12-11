import Statutes.Source

/-! # Protection and rights statutes: procedural clocks, ages, working-time limits,
benefit thresholds, and penalty bands

Formalization of exact statutory numbers across seven modern federal protection and
rights Acts, verified directly against the official primary-source PDFs in `src-data/pdfs/`:

1. **Enforcement of Women's Property Rights Act, 2020 (XII of 2020)** (updated till
   17.04.2023; s. 5(4) inserted by Act X of 2021) — 15-day Deputy Commissioner summary
   enquiry report (ss. 4(2), 7(2)), 60-day ("preferably") Ombudsman order / Civil Court
   reference target from receipt of complaint (ss. 4(5), 6(1)), 7-day compliance report
   (s. 5(3)), 30-day representation to the President (s. 5(4)), and 30-day ("preferably")
   order-from-hearing target when court proceedings are pending (s. 7(4)).
2. **Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)** —
   3-year freelance route into the "journalist" definition (alongside professional/regular
   engagement), 14-day complaint and 14-day action clocks before the
   Commission (s. 7) and Federal Ombudsman (s. 8), 14-day agency direction clock (s. 20(1)),
   20-year Chairperson experience route (alongside "demonstrable knowledge"), journalist
   members with "over 25 years", at least
   3 women, 3-name Chairperson shortlist, 2-year term extendable once by 2 years, 30-day
   vacancy filling, 2-year conviction removal ground, one-half-of-total-membership quorum,
   majority-of-members-present decisions with the presiding member's casting vote, 6-month
   rule-making power and 1-year removal-of-difficulties windows, and
   Schedule-I insurance (contract "exceeding one year" vs "under one year" — leaving an
   exactly-one-year literal gap), safety training within the first month and before any
   reporting work, and one-female-board-member obligations.
3. **Torture and Custodial Death (Prevention and Punishment) Act, 2022 (XXVIII of 2022)** —
   30-day investigation clock with at most 5 extra days on the extension branch
   (s. 13(1)-(2); transfer and interim-report alternatives in s. 13(2)-(3)), **three-week**
   (21-day) trial clock from challan (s. 13(4)) — note: the PDF says "three weeks", not
   three months — 30-day appeal filing and 30-day appeal decision (ss. 12(1), 13(5)),
   30-day single-adjournment cap (s. 6(2)), 24-hour intimation and 7-day departmental
   enquiry (s. 7, gated by Explanation-II on a court's strong prima facie finding), 3-day
   protection order (s. 14(2)), 1-year / Rs. 100,000 ceiling for a public official knowingly
   using torture-extracted information against its maker (s. 3(2); s. 3(3) admits it against
   an accused torturer), offence classification (ss. 8-10), and 2-year removal-of-difficulties
   sunset (s. 19).
4. **Prevention of Trafficking in Persons Act, 2018 (XXXIV of 2018)** (as amended by
   Act IX of 2025) — child under 18, base band (up to 10 years, fine up to Rs. 1 million),
   child-or-woman band (up to 14 years, fine up to Rs. 2 million), and aggravated band
   (not less than 14 years, fine up to Rs. 2 million; organized criminal group of 2 or more);
   imprisonment and fine are both mandatory, so a lawful sentence needs a positive term and
   a positive fine.
5. **Prevention of Smuggling of Migrants Act, 2018 (XXVIII of 2018)** (as amended by
   Act X of 2025) — s. 3 (up to 10 years, fine up to Rs. 10 million), s. 4(2) (3-10 years,
   fine up to Rs. 5 million), s. 5 (2-5 years, fine up to Rs. 2 million), and s. 6
   aggravated (7-14 years, fine up to Rs. 10 million); imprisonment and fine both mandatory.
6. **Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)** (as amended by
   Act XX of 2026) — 60-year senior-citizen age (with ICT residence) and card application
   threshold, 12-seat Council,
   3-year term extendable by another 3, 4-member Executive Committee, quarterly meetings,
   one-third quorum, majority of members present with the Chairperson's casting vote, 15-day
   decision circulation, 20%
   statutory discount (medicines, medical fees, domestic fares; card holders, designated
   establishments, exclusive use), 3-member Grievance
   Committee with a 2-week decision clock, Rs. 50,000 / Rs. 1,000,000 (minimum) /
   Rs. 50,000 / Rs. 100,000 fine rules, 15-day compliance notice plus failure to comply,
   15-day appeal from ss. 19-20 decisions, and 2-year removal-of-difficulties sunset.
7. **Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)** — minimum
   employment age 16, 60-day employment-letter transition, 12-hour free period in 24 hours
   with 3 hours rest inside 12 hours of duty (compensation substitute only for a breakless
   day), 6-day week (7th day by agreement at double rate), 30-hour / 6-hour
   seven-consecutive-day rule (editorial reading of a misprint), weekly holiday, 8-day sick
   leave capped at 16 days accumulated, 10 festival holidays, 6 weeks maternity leave and
   benefit (with a minimum-wage floor), 3-month wage averaging and 4-day prepayment,
   48-hour accident-severity threshold, 1-month written termination notice, wage payment by
   the 5th day and 1-month wage period, 2-working-day final pay on employer termination,
   Rs. 5,000 / Rs. 10,000 / Rs. 20,000 / Rs. 50,000 penalty and appeal thresholds, 30-day
   dispute and appeal clocks, and knowing child-employment imprisonment (under 12) and fine
   band (under 16).

Every formalized rule sits immediately below its verbatim `StatutoryText`. Every public
theorem is kernel-checked with zero axioms. -/

namespace Statutes.ProtectionAndRights

private def wprPdf : String :=
  "pdfs/administrator080fe2813f4e31fb566cb0385a414fe1-7c2f1c4018ed.pdf"

private def jpPdf : String :=
  "pdfs/administrator06a573f566a5ad306717dafab28c79cb-44e3007e3328.pdf"

private def torturePdf : String :=
  "pdfs/administrator0d6e158c58fb2a0bb335bcf18d5c2930-4f699c239aee.pdf"

private def tipPdf : String :=
  "pdfs/administrator2daeb72ce7dfc4fe730a2244b617a129-b5f0a3a6e921.pdf"

private def somPdf : String :=
  "pdfs/administratore892215854a3584bd4188bb2384fcbfe-03d5d9a2476c.pdf"

private def seniorPdf : String :=
  "pdfs/administrator1d4920c5ecb396e787b5f596248ce035-5e2571d6157c.pdf"

private def dwPdf : String :=
  "pdfs/administratoref0cf5771342044d48672cc568a30170-a382d35e4bcf.pdf"

/-! ### Private zero-axiom Boolean helpers and shared clock/penalty-band machinery -/

private theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem z_two_mul (n : Nat) : 2 * n = n + n := by
  rw [Nat.succ_mul 1 n, Nat.one_mul]

/-- An act done `elapsed` days (or hours, weeks, months) after its trigger is within an
inclusive statutory clock of `limit` units. -/
def withinClock (elapsed limit : Nat) : Bool :=
  decide (elapsed ≤ limit)

/-- **Inclusive clock boundary:** the last permitted unit is `limit` itself; `limit + 1` is late. -/
theorem withinClock_boundary (limit : Nat) :
    withinClock limit limit = true ∧ withinClock (limit + 1) limit = false :=
  ⟨decide_eq_true (Nat.le_refl limit),
   decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self limit))⟩

/-- **Clock monotonicity:** acting earlier never makes a timely act late. -/
theorem withinClock_earlier {e₁ e₂ limit : Nat} (hle : e₁ ≤ e₂)
    (h : withinClock e₂ limit = true) : withinClock e₁ limit = true :=
  decide_eq_true (Nat.le_trans hle (of_decide_eq_true h))

/-- Statutory imprisonment and fine band. `maxYears = none` means the section fixes only a
minimum term (no ceiling in that section); `minFineRs = 0` means the fine "may extend to"
(or is "up to") the ceiling with no statutory floor. `requiresPositivePunishment = true` means
the section is conjunctive and mandatory ("shall be punished with imprisonment ... **and**
[with] fine"), so a lawful sentence must impose *some* imprisonment **and** *some* fine: a
"may extend to" ceiling with a zero floor does not make a zero term or a zero fine lawful. -/
structure PenaltyBand where
  minYears  : Nat
  maxYears  : Option Nat
  minFineRs : Nat
  maxFineRs : Nat
  requiresPositivePunishment : Bool
  deriving DecidableEq, Repr

/-- **Legal sentence admissibility (not merely a ceiling check):** a sentence of `termMonths`
months' imprisonment with a fine of `fineRs` rupees is a lawful sentence under band `b`.
Terms are counted in months so that sub-year terms under a zero-floor band (e.g. six months
under TIP s. 3(1)) are representable; the band's year floor/ceiling are compared as
`12 × years`. When `b.requiresPositivePunishment`, both a positive term and a positive fine are
required, so `(0, 0)` (or a term without a fine, or a fine without a term) is rejected. -/
def sentenceWithinBand (b : PenaltyBand) (termMonths fineRs : Nat) : Bool :=
  (!b.requiresPositivePunishment || (decide (0 < termMonths) && decide (0 < fineRs))) &&
    decide (b.minYears * 12 ≤ termMonths) &&
    (match b.maxYears with
     | some m => decide (termMonths ≤ m * 12)
     | none => true) &&
    decide (b.minFineRs ≤ fineRs) && decide (fineRs ≤ b.maxFineRs)

theorem sentenceWithinBand_min {b : PenaltyBand} {termMonths fineRs : Nat}
    (h : sentenceWithinBand b termMonths fineRs = true) : b.minYears * 12 ≤ termMonths :=
  of_decide_eq_true (z_and_right (z_and_left (z_and_left (z_and_left h))))

theorem sentenceWithinBand_max {b : PenaltyBand} {m termMonths fineRs : Nat}
    (hm : b.maxYears = some m) (h : sentenceWithinBand b termMonths fineRs = true) :
    termMonths ≤ m * 12 := by
  unfold sentenceWithinBand at h
  rw [hm] at h
  exact of_decide_eq_true (z_and_right (z_and_left (z_and_left h)))

theorem sentenceWithinBand_fine {b : PenaltyBand} {termMonths fineRs : Nat}
    (h : sentenceWithinBand b termMonths fineRs = true) : fineRs ≤ b.maxFineRs :=
  of_decide_eq_true (z_and_right h)

/-- **Mandatory imprisonment *and* fine:** under a band that requires positive punishment, every
lawful sentence imposes a positive term and a positive fine. -/
theorem sentenceWithinBand_positive {b : PenaltyBand} {termMonths fineRs : Nat}
    (hb : b.requiresPositivePunishment = true)
    (h : sentenceWithinBand b termMonths fineRs = true) : 0 < termMonths ∧ 0 < fineRs := by
  have hpos := z_and_left (z_and_left (z_and_left (z_and_left h)))
  rw [hb] at hpos
  have hpos' : (decide (0 < termMonths) && decide (0 < fineRs)) = true := hpos
  exact ⟨of_decide_eq_true (z_and_left hpos'), of_decide_eq_true (z_and_right hpos')⟩

/-- **`(0, 0)` is never a lawful sentence** under a mandatory imprisonment-and-fine band. -/
theorem sentenceWithinBand_zero_rejected {b : PenaltyBand}
    (hb : b.requiresPositivePunishment = true) : sentenceWithinBand b 0 0 = false := by
  cases h : sentenceWithinBand b 0 0
  · rfl
  · exact absurd (sentenceWithinBand_positive hb h).1 (Nat.lt_irrefl 0)

/-- Decision by **a majority of the members present** (not merely of the votes cast), with the
presiding member's / Chairperson's casting vote on a tie. `membersPresent` counts every member
present (abstainers and, where relevant, non-voting members included), so
`votesFor + votesAgainst ≤ membersPresent`. A motion carries when more than half of the members
present vote for it; on a tie (`votesFor = votesAgainst`) the casting vote is an additional vote
for the side it favours, and the motion carries if the casting vote is for it and the votes for
it, plus the casting vote, then exceed half of the members present. With full attendance and
an even split (`2k` present, `k`–`k`), the casting vote alone decides. -/
def majorityWithCastingVote (membersPresent votesFor votesAgainst : Nat)
    (castingVoteFor : Bool) : Bool :=
  decide (votesFor + votesAgainst ≤ membersPresent) &&
    (decide (membersPresent < 2 * votesFor) ||
      (decide (votesFor = votesAgainst) && castingVoteFor &&
        decide (membersPresent < 2 * votesFor + 2)))

/-- **Full-attendance deadlock:** with `2k` members present split `k`–`k`, the casting vote decides. -/
theorem majorityWithCastingVote_tie (k : Nat) (casting : Bool) :
    majorityWithCastingVote (2 * k) k k casting = casting := by
  dsimp only [majorityWithCastingVote]
  rw [decide_eq_true (Nat.le_of_eq (z_two_mul k).symm), decide_eq_false (Nat.lt_irrefl (2 * k)),
    decide_eq_true (rfl : k = k),
    decide_eq_true (show 2 * k < 2 * k + 2 from
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * k)) (Nat.le_succ (2 * k + 1)))]
  cases casting <;> rfl

/-- **Majority of members present, not of votes cast:** with 10 present, 4–3 (three abstaining)
fails although it is a majority of votes cast; 6–4 carries; 5–5 is decided by the casting vote;
4–4 with two abstaining fails even with the casting vote (5 of 10 is not a majority of those
present); 4–4 with one abstaining (9 present) carries with the casting vote. -/
theorem majorityWithCastingVote_examples :
    majorityWithCastingVote 10 4 3 true = false ∧
    majorityWithCastingVote 10 6 4 false = true ∧
    majorityWithCastingVote 10 5 5 true = true ∧
    majorityWithCastingVote 10 5 5 false = false ∧
    majorityWithCastingVote 10 4 4 true = false ∧
    majorityWithCastingVote 9 4 4 true = true ∧
    majorityWithCastingVote 5 4 3 true = false := by
  decide +kernel

/-! ## 1. Enforcement of Women's Property Rights Act, 2020 (XII of 2020)

Verified against the official PDF (updated till 17.04.2023). Section 5(4) was inserted
by Act X of 2021. The 60-day (ss. 4(5), 6(1)) and 30-day (s. 7(4)) Ombudsman targets are
qualified by "preferably" in the text (directory targets); the 15-day, 7-day and 30-day
clocks in ss. 4(2), 5(3), 5(4) and 7(2) are unqualified. -/

def wprDcReportText : StatutoryText :=
  { act := "Enforcement of Women's Property Rights Act, 2020 (XII of 2020)"
    citation := "Section 4(2)"
    pdfFile := wprPdf
    pdfPage := 3
    verbatim := "refer the matter to the concerned Deputy Commissioner, who, after calling the record, if necessary, and issuing notices to the complainant or her adversaries, conduct a summary enquiry and submit a report within fifteen days to the Ombudsman." }

/-- Section 4(2): Deputy Commissioner's summary-enquiry report to the Ombudsman (no court
proceedings pending) within 15 days of the reference. -/
def wprDcReportDays : Nat := 15

def wprDecisionTargetText : StatutoryText :=
  { act := "Enforcement of Women's Property Rights Act, 2020 (XII of 2020)"
    citation := "Section 4(5)"
    pdfFile := wprPdf
    pdfPage := 3
    verbatim := "shall call upon the complainant and her adversaries to submit objections, whereafter he may conduct a hearing, and pass orders under section 5, preferably within sixty days of receipt of the complaint under sub-section (1)." }

/-- Section 4(5): Ombudsman's s. 5 order preferably within 60 days of receipt of the complaint. -/
def wprDecisionTargetDays : Nat := 60

def wprComplianceReportText : StatutoryText :=
  { act := "Enforcement of Women's Property Rights Act, 2020 (XII of 2020)"
    citation := "Section 5(3)"
    pdfFile := wprPdf
    pdfPage := 4
    verbatim := "(3) The concerned Deputy Commissioner shall submit a compliance report within seven days to the Ombudsman in respect of implementation of his orders." }

/-- Section 5(3): Deputy Commissioner's compliance report within 7 days. -/
def wprComplianceReportDays : Nat := 7

def wprRepresentationText : StatutoryText :=
  { act := "Enforcement of Women's Property Rights Act, 2020 (XII of 2020)"
    citation := "Section 5(4) (inserted by Act X of 2021)"
    pdfFile := wprPdf
    pdfPage := 4
    verbatim := "(4) Any person aggrieved by a decision of Ombudsman under sub-section (1), may, within thirty days of decision, make a representation to the President, who may pass such order thereon as he may deem fit." }

/-- Section 5(4): representation to the President within 30 days of the decision. -/
def wprRepresentationDays : Nat := 30

/-- Section 5(4): a representation filed on `filingDay` against a decision of `decisionDay`
is timely (filed on or after the decision and within 30 days of it). -/
def wprRepresentationTimely (decisionDay filingDay : Nat) : Bool :=
  decide (decisionDay ≤ filingDay) && decide (filingDay ≤ decisionDay + wprRepresentationDays)

def wprCourtReferenceText : StatutoryText :=
  { act := "Enforcement of Women's Property Rights Act, 2020 (XII of 2020)"
    citation := "Section 6(1)"
    pdfFile := wprPdf
    pdfPage := 4
    verbatim := "he shall formulate a reference along with all the reports and material collected and submit the same to the concerned Civil Court preferably within sixty days of receipt of the complaint under sub-section (1) of section 4." }

/-- Section 6(1): reference to the Civil Court preferably within 60 days of receipt of the complaint. -/
def wprCourtReferenceTargetDays : Nat := 60

def wprPendingDcReportText : StatutoryText :=
  { act := "Enforcement of Women's Property Rights Act, 2020 (XII of 2020)"
    citation := "Section 7(2)"
    pdfFile := wprPdf
    pdfPage := 4
    verbatim := "(2) The Ombudsman shall make a preliminary assessment of the complaint under sub-section (1), whereafter he may, if the matter requires further probe or investigation, refer the matter to the concerned Deputy Commissioner, who, after calling the record, if necessary, and issuing notices to the complainant or her adversaries, conduct a summary enquiry and submit a report within fifteen days to the Ombudsman." }

/-- Section 7(2): Deputy Commissioner's report (court proceedings pending) within 15 days. -/
def wprPendingDcReportDays : Nat := 15

def wprPendingOrderText : StatutoryText :=
  { act := "Enforcement of Women's Property Rights Act, 2020 (XII of 2020)"
    citation := "Section 7(4)"
    pdfFile := wprPdf
    pdfPage := 5
    verbatim := "(4) Before filing of the report under sub-section (3), the Ombudsman shall call upon the complainant and her adversaries to submit objections, and conduct a hearing and pass orders, preferably within thirty days of the hearing, as to whether the Ombudsman will or will not file a report under sub-section (3)." }

/-- Section 7(4): order on whether to file a report in the pending court case, preferably
within 30 days of the hearing (trigger: hearing, not receipt of complaint). -/
def wprPendingOrderTargetDays : Nat := 30

theorem wpr_clocks_exact :
    wprDcReportDays = 15 ∧ wprDecisionTargetDays = 60 ∧ wprComplianceReportDays = 7 ∧
    wprRepresentationDays = 30 ∧ wprCourtReferenceTargetDays = 60 ∧
    wprPendingDcReportDays = 15 ∧ wprPendingOrderTargetDays = 30 := by
  decide +kernel

/-- **Both s. 4 outcomes share one 60-day target, and both DC reports use one 15-day clock:**
the s. 5 order and the s. 6 Civil Court reference are each targeted at 60 days from receipt of
the complaint; the 15-day DC report fits inside that window. -/
theorem wpr_uniform_complaint_track :
    wprDecisionTargetDays = wprCourtReferenceTargetDays ∧
    wprDcReportDays = wprPendingDcReportDays ∧
    wprDcReportDays < wprDecisionTargetDays ∧
    wprPendingOrderTargetDays < wprDecisionTargetDays := by
  decide +kernel

/-- **Post-decision envelope (conditional on a day-60 decision):** *if* a qualifying s. 5(1)
decision is made on day 60 from receipt of the complaint (the last day of the "preferably"
target), the s. 5(3) compliance report is due by day 67 and the s. 5(4) representation window
closes on day 90. These are not fixed outer limits: an earlier decision (say on day 40) closes
the representation window earlier (day 70), and because the 60-day target is only "preferably",
a later decision shifts both dates later. The 15-day DC report clocks (ss. 4(2), 7(2)) run from
the Ombudsman's referral, not from receipt of the complaint. -/
theorem wpr_post_decision_envelope :
    wprDecisionTargetDays + wprComplianceReportDays = 67 ∧
    wprDecisionTargetDays + wprRepresentationDays = 90 := by
  decide +kernel

/-- **Representation boundary (s. 5(4)):** for any decision day `d`, filing on day `d + 30`
is timely and filing on day `d + 31` is late. -/
theorem wpr_representation_boundary (d : Nat) :
    wprRepresentationTimely d (d + 30) = true ∧ wprRepresentationTimely d (d + 31) = false := by
  dsimp only [wprRepresentationTimely, wprRepresentationDays]
  constructor
  · rw [decide_eq_true (Nat.le_add_right d 30), decide_eq_true (Nat.le_refl (d + 30))]
    rfl
  · rw [decide_eq_true (Nat.le_add_right d 31),
      decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (d + 30)))]
    rfl

/-! ## 2. Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)

Verified against the official PDF (RGN Date 04-12-2025). Note on s. 12(2)(iii): the text
reads "Four journalists" but then lists five union nominees (Islamabad, Karachi, Lahore,
Quetta, Peshawar); the total Commission size is therefore ambiguous on the face of the text,
so the quorum rule is formalized for an arbitrary total membership. -/

def jpFreelanceText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Section 2(1)(j)"
    pdfFile := jpPdf
    pdfPage := 5
    verbatim := "(j) “Journalist” means any person who is professionally or regularly engaged by a newspaper, magazine, news website or other news broadcast medium (whether online or offline), or any person with a substantial track record of freelancing for at least three years for any newspaper, magazine, news website or other news broadcast medium;" }

/-- Section 2(1)(j): the **freelance route** requires a substantial freelancing track record of
at least 3 years. This is only one of two statutory routes into the definition. -/
def jpFreelanceMinYears : Nat := 3

/-- Section 2(1)(j), freelance route only: the 3-year threshold (the "substantial track record"
quality requirement is not modelled). Failing this test does not mean a person is not a
journalist — see `jpJournalist` for the professional/regular-engagement route. -/
def jpFreelanceJournalist (freelanceYears : Nat) : Bool :=
  decide (jpFreelanceMinYears ≤ freelanceYears)

/-- Section 2(1)(j): a "journalist" is a person **professionally or regularly engaged** by a news
medium (no minimum period), **or** a person meeting the 3-year freelance route. -/
def jpJournalist (professionallyOrRegularlyEngaged : Bool) (freelanceYears : Nat) : Bool :=
  professionallyOrRegularlyEngaged || jpFreelanceJournalist freelanceYears

def jpCommissionComplaintText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Section 7(2)-(3)"
    pdfFile := jpPdf
    pdfPage := 7
    verbatim := "the aggrieved journalist or media professional shall file a complaint within a period of fourteen (14) days, against the same before the Commission created under section 12 of the Act. | (3) Upon receipt of information identified in Section 7(2) of this Act, the Commission shall, within a period of fourteen (14) days, take all necessary actions to investigate and prosecute such acts of abuse, violence or intolerant behaviour," }

/-- Section 7(2): complaint of abuse/violence to the Commission within 14 days. -/
def jpComplaintDays : Nat := 14

/-- Section 7(3): Commission to take all necessary investigative/prosecutorial action within 14 days. -/
def jpCommissionActionDays : Nat := 14

def jpHarassmentText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Section 8(2)-(3)"
    pdfFile := jpPdf
    pdfPage := 8
    verbatim := "the aggrieved person may file a complaint against the same before the Federal Ombudsman within a period of fourteen (14) days. | (3) Upon receipt of information identified in Section 8(2) of this Act, the Federal Ombudsman or the relevant authority shall, within a period of fourteen days, take all necessary actions to investigate and prosecute such acts of harassment," }

/-- Section 8(2): harassment complaint to the Federal Ombudsman within 14 days. -/
def jpHarassmentComplaintDays : Nat := 14

/-- Section 8(3): Federal Ombudsman / relevant authority to act within 14 days. -/
def jpOmbudsmanActionDays : Nat := 14

def jpCompositionText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Section 12(2)(i), (iii), (viii)"
    pdfFile := jpPdf
    pdfPage := 9
    verbatim := "(i) A Chairperson, who has demonstrable knowledge of, or practical experience of minimum twenty years in, matters relating to law, justice and human rights; | (iii) Four journalists with over 25 years of experience nominated by the Pakistan Federal Union of Journalists (PFUJ), one nominated member from each Islamabad Union of Journalists, Karachi Union of Journalists, Lahore Union of Journalists, Quetta Union of Journalists and Peshawar Union of Journalists; | (viii) Secretary of the Commission who shall not have a right to vote." }

/-- Section 12(2)(i): the **practical-experience route** for the Chairperson requires a minimum
of 20 years in law, justice and human rights; the alternative "demonstrable knowledge" route
has no year count. -/
def jpChairMinExperienceYears : Nat := 20

/-- Section 12(2)(iii): journalist members need "over" 25 years (strictly more than 25). -/
def jpJournalistMemberExperienceExceeds : Nat := 25

/-- Section 12(2)(iii): number of journalist members as worded ("Four journalists"). -/
def jpClauseIIIJournalists : Nat := 4

/-- Section 12(2)(i), experience route only (20 years). Failing it does not disqualify a
candidate with "demonstrable knowledge" — see `jpChairEligible`. -/
def jpChairExperienceEligible (years : Nat) : Bool :=
  decide (jpChairMinExperienceYears ≤ years)

/-- Section 12(2)(i): Chairperson qualifies through **demonstrable knowledge of**, **or** at
least 20 years' practical experience in, matters relating to law, justice and human rights. -/
def jpChairEligible (demonstrableKnowledge : Bool) (years : Nat) : Bool :=
  demonstrableKnowledge || jpChairExperienceEligible years

def jpJournalistMemberEligible (years : Nat) : Bool :=
  decide (jpJournalistMemberExperienceExceeds < years)

def jpWomenText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Section 12(5)"
    pdfFile := jpPdf
    pdfPage := 10
    verbatim := "(5) Provided that at least three members of the Commission shall be women." }

/-- Section 12(5): at least 3 women members. -/
def jpMinWomenMembers : Nat := 3

def jpWomenRequirementMet (womenMembers : Nat) : Bool :=
  decide (jpMinWomenMembers ≤ womenMembers)

def jpChairShortlistText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Section 13(1)"
    pdfFile := jpPdf
    pdfPage := 10
    verbatim := "shall, invite suggestions for appointment as Chairperson of the Commission and, after proper scrutiny, shall submit a list of three persons to the Federal Government." }

/-- Section 13(1): Ministry of Human Rights submits a shortlist of 3 persons for Chairperson. -/
def jpChairShortlistSize : Nat := 3

def jpTermText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Section 14(1)-(2)"
    pdfFile := jpPdf
    pdfPage := 10
    verbatim := "shall hold office initially for a term of two years from the date on which he/she enters upon his/her office extendable for another two years: Provided that the term of the office may be extended once. | such vacancy shall be filled within 30 days." }

/-- Section 14(1): initial term of 2 years. -/
def jpInitialTermYears : Nat := 2

/-- Section 14(1): each extension is for another 2 years. -/
def jpExtensionYears : Nat := 2

/-- Section 14(1) proviso: the term may be extended once. -/
def jpMaxExtensions : Nat := 1

/-- Section 14(1): maximum total tenure (2 + 1 × 2 = 4 years). -/
def jpMaxTenureYears : Nat := jpInitialTermYears + jpMaxExtensions * jpExtensionYears

/-- Section 14(2): vacancy on resignation filled within 30 days. -/
def jpVacancyFillDays : Nat := 30

/-- Section 14(1): serving `years` after `extensions` extensions is permitted. -/
def jpTenurePermitted (years extensions : Nat) : Bool :=
  decide (extensions ≤ jpMaxExtensions) &&
    decide (years ≤ jpInitialTermYears + extensions * jpExtensionYears)

def jpRemovalText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Section 15(d)"
    pdfFile := jpPdf
    pdfPage := 10
    verbatim := "(d) convicted of any offence involving moral turpitude been sentenced to imprisonment for a term of not less than two years:" }

/-- Section 15(d): conviction ground requires a sentence of at least 2 years. -/
def jpRemovalMinSentenceYears : Nat := 2

def jpRemovalOnConviction (moralTurpitude : Bool) (sentenceYears : Nat) : Bool :=
  moralTurpitude && decide (jpRemovalMinSentenceYears ≤ sentenceYears)

def jpQuorumText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Section 18(3)-(4)"
    pdfFile := jpPdf
    pdfPage := 11
    verbatim := "(3) The quorum for a meeting of the Commission shall not be less than one-half of the total membership of the Commission. (4) The Commission shall take decisions in accordance with the views of the majority of its members present and, in case of a deadlock, the member presiding the meeting shall have a casting vote." }

/-- Section 18(3): quorum of at least one-half of the **total membership** of the Commission
(`total ≤ 2 × present`). The total membership counts every member listed in s. 12(2), including
the Secretary of the Commission, who is a member but "shall not have a right to vote"
(s. 12(2)(viii)); the quorum test is about membership, not voting strength. -/
def jpQuorumMet (present total : Nat) : Bool :=
  decide (0 < total) && decide (present ≤ total) && decide (total ≤ 2 * present)

/-- Section 18(4): decisions follow "the views of the majority of its members **present**" (not
merely of the votes cast), with the presiding member's casting vote in a deadlock. On the
literal reading, `membersPresent` counts every member present, including the non-voting
Secretary when present and any abstainers. -/
def jpDecisionPasses (membersPresent votesFor votesAgainst : Nat) (presidingCastsFor : Bool) :
    Bool :=
  majorityWithCastingVote membersPresent votesFor votesAgainst presidingCastsFor

def jpAgencyDirectionText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Section 20(1), first proviso"
    pdfFile := jpPdf
    pdfPage := 12
    verbatim := "Provided that upon receipt of direction from the Commission, the concerned ministry, department, authority or law enforcement agency shall, within a period of fourteen days, take all necessary actions to investigate and prosecute such acts of abuse, violence or intolerant behaviour," }

/-- Section 20(1) proviso: directed ministry/agency must act within 14 days. -/
def jpAgencyDirectionDays : Nat := 14

def jpRulesAndDifficultiesText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Sections 21 and 24"
    pdfFile := jpPdf
    pdfPage := 13
    verbatim := "make rules for carrying out the purposes of this Act within six months of commencement of the Act. | the Government may, within a period of one year from the date of commencement of this Act make such order," }

/-- Section 21: the Commission "may" make rules "within six months of commencement" — a
**time-limited power** (the rule-making window), not a duty to make rules by that date. -/
def jpRulesDeadlineMonths : Nat := 6

/-- Section 24: removal-of-difficulties orders within 1 year of commencement. -/
def jpRemovalOfDifficultiesYears : Nat := 1

def jpWelfareSchemeText : StatutoryText :=
  { act := "Protection of Journalists and Media Professionals Act, 2021 (XXIII of 2021)"
    citation := "Schedule-I, Part A(1), A(3) and Part B(1)(a)"
    pdfFile := jpPdf
    pdfPage := 13
    verbatim := "(a) Has a long-term contract (for any period exceeding one year) with the media house; (b) Has entered into a short-term contract (for any period under one year) with the media house; or (c) Has been employed to work in a dangerous location even where no contract exists. | Media owners shall have a legal obligation to ensure that there is at least one female member in the management board or any governing body, | (a) Within the first month of recruitment; and | (b) Prior to engaging in any reporting or journalistic work in any location." }

/-- Schedule-I, Part A(1): contract boundary (in months) for "one year". -/
def jpOneYearMonths : Nat := 12

/-- Schedule-I, Part A(3): at least one female member in the management board. -/
def jpMinFemaleBoardMembers : Nat := 1

/-- Schedule-I, Part B(1)(a): mandatory safety training within the first month of recruitment.
Part B(1)(b) adds a second, independent timing requirement: training must also be received
*prior to* engaging in any reporting or journalistic work in any location — so a journalist
sent on assignment in week one must be trained before that assignment, not merely by month-end. -/
def jpSafetyTrainingMonths : Nat := 1

/-- Schedule-I, Part B(1)(a)-(b): safety training received on `trainingDay` (days from
recruitment; `none` if not yet trained) is timely for a journalist whose first reporting or
journalistic work begins on `firstReportingDay` (`none` if none yet), given the first month
lasts `firstMonthDays` days: training must fall within the first month **and** precede any
reporting work. -/
def jpSafetyTrainingTimely (firstMonthDays : Nat) (trainingDay firstReportingDay : Option Nat) :
    Bool :=
  match trainingDay, firstReportingDay with
  | some t, some r => decide (t ≤ firstMonthDays) && decide (t < r)
  | some t, none => decide (t ≤ firstMonthDays)
  | none, _ => false

theorem jp_safety_training_before_reporting :
    jpSafetyTrainingTimely 30 (some 10) (some 20) = true ∧
    jpSafetyTrainingTimely 30 (some 10) (some 5) = false ∧
    jpSafetyTrainingTimely 30 (some 31) none = false ∧
    jpSafetyTrainingTimely 30 none (some 40) = false := by
  decide +kernel

/-- Schedule-I, Part A(1): media owner's life and health insurance obligation is triggered by
a contract "exceeding one year" (a), a contract "under one year" (b), or work in a dangerous
location even without a contract (c). `contractMonths = none` means no contract. -/
def jpInsuranceMandatory (contractMonths : Option Nat) (dangerousLocation : Bool) : Bool :=
  dangerousLocation ||
    (match contractMonths with
     | some m => decide (jpOneYearMonths < m) || decide (m < jpOneYearMonths)
     | none => false)

theorem jp_clocks_exact :
    jpFreelanceMinYears = 3 ∧ jpComplaintDays = 14 ∧ jpCommissionActionDays = 14 ∧
    jpHarassmentComplaintDays = 14 ∧ jpOmbudsmanActionDays = 14 ∧
    jpAgencyDirectionDays = 14 ∧ jpChairMinExperienceYears = 20 ∧
    jpJournalistMemberExperienceExceeds = 25 ∧ jpClauseIIIJournalists = 4 ∧
    jpMinWomenMembers = 3 ∧ jpChairShortlistSize = 3 ∧ jpInitialTermYears = 2 ∧
    jpExtensionYears = 2 ∧ jpMaxExtensions = 1 ∧ jpMaxTenureYears = 4 ∧
    jpVacancyFillDays = 30 ∧ jpRemovalMinSentenceYears = 2 ∧ jpRulesDeadlineMonths = 6 ∧
    jpRemovalOfDifficultiesYears = 1 ∧ jpMinFemaleBoardMembers = 1 ∧
    jpSafetyTrainingMonths = 1 := by
  decide +kernel

/-- **Symmetric 14 + 14 = 28-day tracks** for abuse/violence (Commission, s. 7) and harassment
(Federal Ombudsman, s. 8): the statutory action clock is 14 days *from receipt of the
complaint*, so 28 days is the outer point *measured from the incident* only on the assumption
that the complaint is filed on the last permitted day (day 14) and received immediately; an
earlier filing brings the action deadline forward. The s. 20 agency direction clock is also
14 days. -/
theorem jp_parallel_fourteen_day_tracks :
    jpComplaintDays + jpCommissionActionDays = 28 ∧
    jpHarassmentComplaintDays + jpOmbudsmanActionDays = 28 ∧
    jpCommissionActionDays = jpAgencyDirectionDays := by
  decide +kernel

/-- **Experience thresholds (specific statutory routes):** on the experience route the
Chairperson qualifies at exactly 20 years but not 19 — yet a 19-year (or 0-year) candidate with
"demonstrable knowledge" qualifies; a journalist member with exactly 25 years does *not* qualify
("over 25 years"), 26 does; on the freelance route 3 years suffices and 2 does not — yet a
person professionally or regularly engaged by a news medium is a journalist with no minimum
period. -/
theorem jp_experience_thresholds :
    jpChairExperienceEligible 20 = true ∧ jpChairExperienceEligible 19 = false ∧
    jpChairEligible true 0 = true ∧ jpChairEligible false 19 = false ∧
    jpJournalistMemberEligible 25 = false ∧ jpJournalistMemberEligible 26 = true ∧
    jpFreelanceJournalist 3 = true ∧ jpFreelanceJournalist 2 = false ∧
    jpJournalist true 0 = true ∧ jpJournalist false 2 = false ∧ jpJournalist false 3 = true ∧
    jpWomenRequirementMet 3 = true ∧ jpWomenRequirementMet 2 = false := by
  decide +kernel

/-- **Tenure cap (s. 14(1)):** any permitted tenure is at most 4 years. -/
theorem jp_tenure_at_most_four {years extensions : Nat}
    (h : jpTenurePermitted years extensions = true) : years ≤ jpMaxTenureYears := by
  have hext : extensions ≤ 1 := of_decide_eq_true (z_and_left h)
  have hyrs : years ≤ 2 + extensions * 2 := of_decide_eq_true (z_and_right h)
  exact Nat.le_trans hyrs (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hext) 2)

theorem jp_tenure_boundaries :
    jpTenurePermitted 2 0 = true ∧ jpTenurePermitted 3 0 = false ∧
    jpTenurePermitted 4 1 = true ∧ jpTenurePermitted 5 1 = false ∧
    jpTenurePermitted 6 2 = false := by
  decide +kernel

/-- **One-half quorum (s. 18(3)):** exactly half of an even membership is a quorum. -/
theorem jp_quorum_exact_half (k : Nat) (hk : 0 < k) : jpQuorumMet k (2 * k) = true := by
  have hle : k ≤ 2 * k := by rw [z_two_mul]; exact Nat.le_add_right k k
  dsimp only [jpQuorumMet]
  rw [decide_eq_true (Nat.lt_of_lt_of_le hk hle), decide_eq_true hle,
    decide_eq_true (Nat.le_refl (2 * k))]
  rfl

/-- **One-half quorum examples (total membership incl. the non-voting Secretary):** reading
s. 12(2)(iii) as four journalists, s. 12(2)(i)-(viii) gives 11 voting members + the Secretary =
12 total, so 6 present is a quorum and 5 is not; reading it as the five listed union nominees
gives 13 total, so 7 is needed and 6 does not suffice. -/
theorem jp_quorum_examples :
    jpQuorumMet 6 12 = true ∧ jpQuorumMet 5 12 = false ∧
    jpQuorumMet 7 13 = true ∧ jpQuorumMet 6 13 = false := by
  decide +kernel

/-- **Deadlock (s. 18(4)):** with `2k` members present split `k`–`k`, the presiding member's
casting vote decides. -/
theorem jp_deadlock_casting_vote (k : Nat) :
    jpDecisionPasses (2 * k) k k true = true ∧ jpDecisionPasses (2 * k) k k false = false :=
  ⟨majorityWithCastingVote_tie k true, majorityWithCastingVote_tie k false⟩

/-- **Majority of members present (s. 18(4)):** with 7 present (say 6 voting members plus the
non-voting Secretary), a 3–3 split is not a majority of those present unless the casting vote
breaks it (3 + 1 = 4 of 7); 3–2 with one abstention is a majority of votes cast but not of
those present. -/
theorem jp_majority_of_members_present :
    jpDecisionPasses 7 3 3 true = true ∧ jpDecisionPasses 7 3 3 false = false ∧
    jpDecisionPasses 7 3 2 true = false ∧ jpDecisionPasses 7 4 2 false = true := by
  decide +kernel

/-- **Removal on conviction (s. 15(d)):** requires moral turpitude and a sentence of at least
2 years. -/
theorem jp_removal_conviction_threshold :
    jpRemovalOnConviction true 2 = true ∧ jpRemovalOnConviction true 1 = false ∧
    jpRemovalOnConviction false 10 = false := by
  decide +kernel

/-- **Schedule-I literal one-year gap:** read literally, clauses (a) "exceeding one year" and
(b) "under one year" do not cover a contract of exactly 12 months in a non-dangerous location;
11- and 13-month contracts, and any dangerous-location engagement (even without a contract),
are covered. -/
theorem jp_insurance_exactly_one_year_gap :
    jpInsuranceMandatory (some 12) false = false ∧
    jpInsuranceMandatory (some 11) false = true ∧
    jpInsuranceMandatory (some 13) false = true ∧
    jpInsuranceMandatory (some 12) true = true ∧
    jpInsuranceMandatory none true = true ∧
    jpInsuranceMandatory none false = false := by
  decide +kernel

/-! ## 3. Torture and Custodial Death (Prevention and Punishment) Act, 2022 (XXVIII of 2022)

Verified against the official PDF (RGN Date 04-11-2025). **Finding:** s. 13(4) fixes the
trial clock at "three weeks" (21 days) from submission of the challan, not three months.
Sections 8-10 cross-refer penalties to the Pakistan Penal Code (Chapter XVI, s. 302, and
the law of rape) rather than stating their own numeric ceilings; the only self-contained
numeric penalty is s. 3(2). -/

def tortureEvidenceMisuseText : StatutoryText :=
  { act := "Torture and Custodial Death (Prevention and Punishment) Act, 2022 (XXVIII of 2022)"
    citation := "Section 3(1)-(3)"
    pdfFile := torturePdf
    pdfPage := 5
    verbatim := "(1) Any statement, information or confession obtained by a public official as a result of torture or cruel, inhuman or degrading treatment shall be inadmissible evidence in any proceedings against the person making it. | (2) A public official who knowingly uses such information under sub-section (1) shall be liable for imprisonment which may not exceed one year or with fine which may not exceed hundred thousand rupees of both. | (3) Notwithstanding anything contained in sub-sections (l) and (2), any information or confession obtained as a result of torture or cruel, inhuman or degrading treatment shall be admitted as evidence against a person accused of committing the offence of torture." }

/-- Section 3(2): knowingly using torture-extracted information — imprisonment up to 1 year. -/
def tortureEvidenceMisuseMaxYears : Nat := 1

/-- Section 3(2): fine up to Rs. 100,000. -/
def tortureEvidenceMisuseMaxFineRs : Nat := 100000

/-- Section 3(1) and (3): torture-extracted material is inadmissible in proceedings **against the
person who made it**, but s. 3(3) ("Notwithstanding ... sub-sections (l) and (2)") expressly
admits it **against a person accused of the offence of torture**. -/
def tortureEvidenceInadmissible (againstMaker againstAccusedTorturer : Bool) : Bool :=
  againstMaker && !againstAccusedTorturer

/-- Section 3(2) scope: the s. 3(2) penalty is exposure of a **public official** who **knowingly**
uses "such information under sub-section (1)" — i.e. torture-extracted material used in
proceedings against its maker. Using it against an accused torturer is authorised by s. 3(3)
and is outside the penalty. -/
def tortureEvidenceMisusePenaltyApplies
    (publicOfficial knowingly againstMaker againstAccusedTorturer : Bool) : Bool :=
  publicOfficial && knowingly && tortureEvidenceInadmissible againstMaker againstAccusedTorturer

/-- **s. 3 scope:** the s. 3(2) penalty applies to a public official knowingly using the material
against its maker, never to use against an accused torturer (s. 3(3)), never to unknowing use,
and never to a non-official. -/
theorem torture_evidence_misuse_scope (official knowingly maker : Bool) :
    tortureEvidenceMisusePenaltyApplies official knowingly maker true = false ∧
    tortureEvidenceMisusePenaltyApplies true true true false = true ∧
    tortureEvidenceMisusePenaltyApplies true false true false = false ∧
    tortureEvidenceMisusePenaltyApplies false true true false = false := by
  refine ⟨?_, rfl, rfl, rfl⟩
  cases official <;> cases knowingly <;> cases maker <;> rfl

def tortureAdjournmentText : StatutoryText :=
  { act := "Torture and Custodial Death (Prevention and Punishment) Act, 2022 (XXVIII of 2022)"
    citation := "Section 6(2)"
    pdfFile := torturePdf
    pdfPage := 6
    verbatim := "(2) No adjournment shall be granted during the trial save for the interest of justice, provided that if such an adjournment is granted it shall be not more than thirty days." }

/-- Section 6(2): any adjournment granted may not exceed 30 days. -/
def tortureMaxAdjournmentDays : Nat := 30

def tortureIntimationText : StatutoryText :=
  { act := "Torture and Custodial Death (Prevention and Punishment) Act, 2022 (XXVIII of 2022)"
    citation := "Section 7(1)-(2)"
    pdfFile := torturePdf
    pdfPage := 6
    verbatim := "shall within twenty-four hours of arrest, inform the competent authority to which the public official is accountable, of the nature of the proceedings against him. | after completion of a departmental enquiry within 7 days, giving a finding that there is prima facie evidence of commission of offence under this Act by the public official. | (3) Notwithstanding anything contained in any other law for the time being in force, a public official when convicted of an offence under this Act shall not perform any public duty unless acquitted by the appellate court. | Explanation-II.—It is clarified that this section, except sub-section (3), shall only apply when a court of law finds a strong prima facie evidence against a public official with regard to the commission of an offence under this Act." }

/-- Section 7(1): intimation to the competent authority within 24 hours of arrest. -/
def tortureArrestIntimationHours : Nat := 24

/-- Section 7(2): departmental enquiry completed within 7 days before suspension/transfer. -/
def tortureDeptEnquiryDays : Nat := 7

/-- Section 7, Explanation-II gate: s. 7(1) (24-hour arrest intimation) and s. 7(2)
(suspension/transfer) apply **only when a court of law finds strong prima facie evidence**
against the public official; s. 7(3) is expressly excepted from this gate. -/
def tortureSection7Engaged (courtPrimaFacieFinding : Bool) : Bool :=
  courtPrimaFacieFinding

/-- Section 7(1) + Explanation-II: the 24-hour intimation duty after arrest is engaged only
after the court's strong-prima-facie finding; it is then met if the intimation is made within
24 hours of arrest. Returns `true` when no breach arises. -/
def tortureIntimationCompliant (courtPrimaFacieFinding : Bool) (hoursAfterArrest : Nat) : Bool :=
  !tortureSection7Engaged courtPrimaFacieFinding ||
    withinClock hoursAfterArrest tortureArrestIntimationHours

/-- Section 7(2) + Explanation-II: mandatory suspension or transfer requires **both** the court's
strong-prima-facie finding (Explanation-II) **and** a departmental enquiry, completed within
7 days, giving a prima facie finding against the official. -/
def tortureSuspensionOrTransferRequired
    (courtPrimaFacieFinding departmentalPrimaFacieFinding : Bool) (enquiryDays : Nat) : Bool :=
  tortureSection7Engaged courtPrimaFacieFinding && departmentalPrimaFacieFinding &&
    withinClock enquiryDays tortureDeptEnquiryDays

/-- Section 7(3) (outside the Explanation-II gate): a convicted official may not perform any
public duty unless acquitted on appeal — no court prima facie finding is needed. -/
def tortureConvictBarredFromDuty (convicted acquittedOnAppeal : Bool) : Bool :=
  convicted && !acquittedOnAppeal

/-- **Explanation-II gate (s. 7):** without a court's strong prima facie finding, neither the
24-hour intimation duty nor mandatory suspension/transfer arises (even after a departmental
prima facie finding); with it, both arise on their own terms; the s. 7(3) bar on a convict
applies regardless. -/
theorem torture_section7_gate (hours days : Nat) :
    tortureIntimationCompliant false hours = true ∧
    tortureSuspensionOrTransferRequired false true days = false ∧
    tortureIntimationCompliant true 24 = true ∧ tortureIntimationCompliant true 25 = false ∧
    tortureSuspensionOrTransferRequired true true 7 = true ∧
    tortureSuspensionOrTransferRequired true false 7 = false ∧
    tortureConvictBarredFromDuty true false = true ∧
    tortureConvictBarredFromDuty true true = false :=
  ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

def tortureOffenceClassText : StatutoryText :=
  { act := "Torture and Custodial Death (Prevention and Punishment) Act, 2022 (XXVIII of 2022)"
    citation := "Sections 8, 9 and 10 (Explanations)"
    pdfFile := torturePdf
    pdfPage := 6
    verbatim := "shall be punished with the same punishment as prescribed for the type of harm provided in Chapter XVI of the Pakistan Penal Code. Explanation. — The offence under this section shall be cognizable, non-compoundable and non-bailable within the meaning of the Code. | shall be punished with the same punishment as prescribed in section 302 of the Pakistan Penal Code. Explanation. — The offence under this section shall be cognizable, compoundable and non-bailable within the meaning of the Code. | The offences under this section shall be cognizable, compoundable and non-bailable within the meaning of the Code." }

/-- Procedural classification under the Explanations to ss. 8-10. `.torture` is the **s. 8**
offence only: s. 11 (malafide complaint) borrows s. 8's *punishment* ("the same punishment as
is prescribed under section 8") but not s. 8's Explanation, so the cognizable /
non-compoundable / non-bailable classification below is not asserted for s. 11. -/
inductive TortureOffence
  | torture         -- s. 8 only (s. 11 malafide complaints are not classified here)
  | custodialDeath  -- s. 9
  | custodialRape   -- s. 10
  deriving DecidableEq, Repr

inductive TorturePenaltySource
  | ppcChapterXVI   -- s. 8: "type of harm provided in Chapter XVI"
  | ppcSection302   -- s. 9: "section 302 of the Pakistan Penal Code"
  | lawOfRape       -- s. 10: "the law and procedure for rape"
  deriving DecidableEq, Repr

def torturePenaltySource : TortureOffence → TorturePenaltySource
  | .torture => .ppcChapterXVI
  | .custodialDeath => .ppcSection302
  | .custodialRape => .lawOfRape

def tortureCognizable : TortureOffence → Bool
  | _ => true

def tortureBailable : TortureOffence → Bool
  | _ => false

def tortureCompoundable : TortureOffence → Bool
  | .torture => false
  | .custodialDeath => true
  | .custodialRape => true

def tortureAppealText : StatutoryText :=
  { act := "Torture and Custodial Death (Prevention and Punishment) Act, 2022 (XXVIII of 2022)"
    citation := "Section 12(1)"
    pdfFile := torturePdf
    pdfPage := 7
    verbatim := "(1) An appeal against a conviction or acquittal of an offence under this Act shall be presented before the respective High Court within thirty days from the date on which copy of the order passed by the Court of Sessions is supplied to the appellant." }

/-- Section 12(1): appeal to the High Court within 30 days of supply of the order copy. -/
def tortureAppealFilingDays : Nat := 30

def tortureTimeLimitsText : StatutoryText :=
  { act := "Torture and Custodial Death (Prevention and Punishment) Act, 2022 (XXVIII of 2022)"
    citation := "Section 13(1), (2), (4), (5)"
    pdfFile := torturePdf
    pdfPage := 7
    verbatim := "(1) The investigation of the offences under this Act shall be completed within thirty days from the date of submission of the complaint. | may grant maximum five days for completion of the investigation | may transfer the investigation to another investigating officer who shall take up and complete the investigation from the same stage where it was left by his predecessor. | (3) If investigation of an offence is not completed with thirty days, the Agency shall also file an interim report before the Court of Session and the court may decide to initiate the trial on the basis of such information. | (4) The trial of offences under this Act shall be completed within three weeks from the date of submission of challan before the relevant court. (5) The appeal against the offences under this Act shall be decided within thirty days from the date of filing of such appeal." }

/-- Section 13(1): investigation within 30 days of submission of the complaint. -/
def tortureInvestigationDays : Nat := 30

/-- Section 13(2): maximum extension of 5 days if the Agency is satisfied with the delay. -/
def tortureInvestigationExtensionMaxDays : Nat := 5

/-- Section 13(4): trial clock of 3 weeks from submission of challan. -/
def tortureTrialWeeks : Nat := 3

/-- Section 13(4): trial clock in days (3 × 7 = 21). -/
def tortureTrialDays : Nat := tortureTrialWeeks * 7

/-- Section 13(5): appeal decided within 30 days of filing. -/
def tortureAppealDecisionDays : Nat := 30

/-- Section 13(1)-(2), **extension branch only**: investigation completed in `days` after the
Agency, satisfied with the causes of delay, grants an extension of `extensionDays` (at most 5).
Section 13(2) offers an alternative branch — if not satisfied, the Agency may transfer the
investigation to another officer, with no fixed further clock — and s. 13(3) requires an interim
report on which the court may begin trial; neither is captured by this predicate. -/
def tortureInvestigationTimely (days extensionDays : Nat) : Bool :=
  decide (extensionDays ≤ tortureInvestigationExtensionMaxDays) &&
    decide (days ≤ tortureInvestigationDays + extensionDays)

def tortureProtectionText : StatutoryText :=
  { act := "Torture and Custodial Death (Prevention and Punishment) Act, 2022 (XXVIII of 2022)"
    citation := "Section 14(2)"
    pdfFile := torturePdf
    pdfPage := 7
    verbatim := "(2) The court receiving the petition, after giving notice to the concerned parties, shall hear the matter and pass an order on the petition within three days." }

/-- Section 14(2): special-protection petition decided within 3 days. -/
def tortureProtectionOrderDays : Nat := 3

def tortureDifficultiesText : StatutoryText :=
  { act := "Torture and Custodial Death (Prevention and Punishment) Act, 2022 (XXVIII of 2022)"
    citation := "Section 19, proviso"
    pdfFile := torturePdf
    pdfPage := 8
    verbatim := "Provided that no such order shall be made after the expiry of a period of two years after the enactment of this Act." }

/-- Section 19 proviso: removal-of-difficulties orders barred after 2 years from enactment. -/
def tortureRemovalOfDifficultiesYears : Nat := 2

theorem torture_clocks_exact :
    tortureInvestigationDays = 30 ∧ tortureInvestigationExtensionMaxDays = 5 ∧
    tortureTrialWeeks = 3 ∧ tortureTrialDays = 21 ∧ tortureAppealFilingDays = 30 ∧
    tortureAppealDecisionDays = 30 ∧ tortureMaxAdjournmentDays = 30 ∧
    tortureArrestIntimationHours = 24 ∧ tortureDeptEnquiryDays = 7 ∧
    tortureProtectionOrderDays = 3 ∧ tortureEvidenceMisuseMaxYears = 1 ∧
    tortureEvidenceMisuseMaxFineRs = 100000 ∧ tortureRemovalOfDifficultiesYears = 2 := by
  decide +kernel

/-- **Investigation limit on the extension branch (s. 13(1)-(2)):** an investigation that is
timely under the 30-day clock plus a *granted* extension never exceeds 35 days (30 + at most 5).
This is not an absolute outer limit on investigation: on the s. 13(2) transfer branch the Act
sets no further clock, and under s. 13(3) an interim report is filed and the court may start
the trial before the investigation is complete. -/
theorem torture_investigation_at_most_35 {days ext : Nat}
    (h : tortureInvestigationTimely days ext = true) : days ≤ 35 := by
  have hext : ext ≤ 5 := of_decide_eq_true (z_and_left h)
  have hdays : days ≤ 30 + ext := of_decide_eq_true (z_and_right h)
  exact Nat.le_trans hdays (Nat.add_le_add_left hext 30)

theorem torture_investigation_boundaries :
    tortureInvestigationTimely 30 0 = true ∧ tortureInvestigationTimely 31 0 = false ∧
    tortureInvestigationTimely 35 5 = true ∧ tortureInvestigationTimely 36 5 = false ∧
    tortureInvestigationTimely 36 6 = false := by
  decide +kernel

/-- **Adjournment exceeds the whole trial clock:** a single permitted 30-day adjournment
(s. 6(2)) is longer than the entire 21-day trial clock (s. 13(4)). -/
theorem torture_adjournment_exceeds_trial_clock :
    tortureTrialDays < tortureMaxAdjournmentDays := by
  decide +kernel

/-- **Nominal end-to-end sum (not a guaranteed envelope):** 35 days' investigation *assuming a
granted 5-day extension* + 21-day trial + 30-day appeal filing + 30-day appeal decision =
116 days. It excludes the challan-submission gap and the time taken to supply the order copy
(which the Act does not fix), and it does not bound cases on the s. 13(2) transfer branch or
where the trial begins on the s. 13(3) interim report. -/
theorem torture_statutory_envelope :
    tortureInvestigationDays + tortureInvestigationExtensionMaxDays + tortureTrialDays +
      tortureAppealFilingDays + tortureAppealDecisionDays = 116 := by
  decide +kernel

/-- **Offence classification (ss. 8-10 Explanations; s. 11 not covered):** all three offences are
cognizable and non-bailable; s. 8 torture is non-compoundable while custodial death and
custodial rape are compoundable. -/
theorem torture_offence_classification (o : TortureOffence) :
    tortureCognizable o = true ∧ tortureBailable o = false ∧
    (tortureCompoundable o = false ↔ o = .torture) := by
  cases o
  · exact ⟨rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · exact ⟨rfl, rfl, ⟨fun h => Bool.noConfusion h, fun h => TortureOffence.noConfusion h⟩⟩
  · exact ⟨rfl, rfl, ⟨fun h => Bool.noConfusion h, fun h => TortureOffence.noConfusion h⟩⟩

theorem torture_penalty_sources :
    torturePenaltySource .torture = .ppcChapterXVI ∧
    torturePenaltySource .custodialDeath = .ppcSection302 ∧
    torturePenaltySource .custodialRape = .lawOfRape := by
  decide +kernel

/-! ## 4. Prevention of Trafficking in Persons Act, 2018 (XXXIV of 2018)

Verified against the official PDF (as amended by Act No. IX of 2025; RGN 23.04.2025).
Section 4 fixes only a minimum term ("not less than fourteen years") with no ceiling. -/

def tipChildText : StatutoryText :=
  { act := "Prevention of Trafficking in Persons Act, 2018 (XXXIV of 2018)"
    citation := "Section 2(a)"
    pdfFile := tipPdf
    pdfPage := 2
    verbatim := "(a) “child” means a person under eighteen years of age;" }

/-- Section 2(a): a child is a person under 18. -/
def tipChildAgeBelow : Nat := 18

def tipIsChild (ageYears : Nat) : Bool :=
  decide (ageYears < tipChildAgeBelow)

def tipBaseText : StatutoryText :=
  { act := "Prevention of Trafficking in Persons Act, 2018 (XXXIV of 2018)"
    citation := "Section 3(1) (as substituted by Act IX of 2025)"
    pdfFile := tipPdf
    pdfPage := 2
    verbatim := "commits an offence of trafficking in persons and shall be punished with imprisonment which may extend to ten years and fine which may extend to one million rupees." }

/-- Section 3(1): up to 10 years and fine up to Rs. 1,000,000. -/
def tipBaseBand : PenaltyBand :=
  { minYears := 0, maxYears := some 10, minFineRs := 0, maxFineRs := 1000000,
    requiresPositivePunishment := true }

def tipChildWomanText : StatutoryText :=
  { act := "Prevention of Trafficking in Persons Act, 2018 (XXXIV of 2018)"
    citation := "Section 3(2) (as substituted by Act IX of 2025)"
    pdfFile := tipPdf
    pdfPage := 3
    verbatim := "(2) If the offence of trafficking in persons under sub-section (1) is committed against a child or a woman, the person who commits the offence shall be punished with imprisonment which may extend to fourteen years and with fine which may extend upto two million rupees." }

/-- Section 3(2): child or woman victim — up to 14 years and fine up to Rs. 2,000,000. -/
def tipChildWomanBand : PenaltyBand :=
  { minYears := 0, maxYears := some 14, minFineRs := 0, maxFineRs := 2000000,
    requiresPositivePunishment := true }

def tipAggravatedText : StatutoryText :=
  { act := "Prevention of Trafficking in Persons Act, 2018 (XXXIV of 2018)"
    citation := "Section 4 and Explanation"
    pdfFile := tipPdf
    pdfPage := 4
    verbatim := "(b) activity of an organized criminal group; | the offender shall be punished with imprisonment of not less than fourteen years and fine which may extend to two million rupees. | ‘organized criminal group’ means a structured group of two or more persons," }

/-- Section 4: aggravated trafficking — not less than 14 years (no stated ceiling) and fine up to
Rs. 2,000,000. -/
def tipAggravatedBand : PenaltyBand :=
  { minYears := 14, maxYears := none, minFineRs := 0, maxFineRs := 2000000,
    requiresPositivePunishment := true }

/-- Section 4 Explanation: an organized criminal group has 2 or more persons. -/
def tipOrganizedGroupMinPersons : Nat := 2

/-- Applicable band: s. 4 aggravation overrides; otherwise s. 3(2) for a child/woman victim;
otherwise s. 3(1). -/
def tipBand (childOrWomanVictim aggravated : Bool) : PenaltyBand :=
  if aggravated then tipAggravatedBand
  else if childOrWomanVictim then tipChildWomanBand
  else tipBaseBand

theorem tip_bands_exact :
    tipChildAgeBelow = 18 ∧ tipOrganizedGroupMinPersons = 2 ∧
    tipBaseBand.maxYears = some 10 ∧ tipBaseBand.maxFineRs = 1000000 ∧
    tipChildWomanBand.maxYears = some 14 ∧ tipChildWomanBand.maxFineRs = 2000000 ∧
    tipAggravatedBand.minYears = 14 ∧ tipAggravatedBand.maxYears = none ∧
    tipAggravatedBand.maxFineRs = 2000000 := by
  decide +kernel

theorem tip_child_threshold :
    tipIsChild 17 = true ∧ tipIsChild 18 = false := by
  decide +kernel

/-- **Trafficking escalation ladder:** base ceiling 10 < child/woman ceiling 14 = aggravated
floor 14; fine ceilings Rs. 1M < Rs. 2M = Rs. 2M. -/
theorem tip_escalation_ladder :
    tipBand false false = tipBaseBand ∧ tipBand true false = tipChildWomanBand ∧
    tipBand false true = tipAggravatedBand ∧ tipBand true true = tipAggravatedBand ∧
    tipBaseBand.maxYears.getD 0 < tipChildWomanBand.maxYears.getD 0 ∧
    tipChildWomanBand.maxYears.getD 0 = tipAggravatedBand.minYears ∧
    tipBaseBand.maxFineRs < tipChildWomanBand.maxFineRs ∧
    tipChildWomanBand.maxFineRs = tipAggravatedBand.maxFineRs := by
  decide +kernel

/-- **Aggravated floor dominates:** every lawful s. 4 term (in months) is at least every lawful
s. 3(2) term. -/
theorem tip_aggravated_term_dominates_child_woman {m₁ f₁ m₂ f₂ : Nat}
    (hAgg : sentenceWithinBand tipAggravatedBand m₁ f₁ = true)
    (hCw : sentenceWithinBand tipChildWomanBand m₂ f₂ = true) : m₂ ≤ m₁ :=
  Nat.le_trans (sentenceWithinBand_max (rfl : tipChildWomanBand.maxYears = some 14) hCw)
    (sentenceWithinBand_min hAgg)

/-- **Sentence admissibility examples (terms in months; ss. 3-4 mandate imprisonment *and*
fine):** 10 years with a Rs. 1M fine is lawful under s. 3(1), 11 years or a Rs. 1,000,001 fine
is not; `(0, 0)`, a fine without a term, and a term without a fine are all rejected, while six
months with a Rs. 1 fine passes the band; s. 4 needs at least 14 years and has no ceiling. -/
theorem tip_sentence_examples :
    sentenceWithinBand tipBaseBand (10 * 12) 1000000 = true ∧
    sentenceWithinBand tipBaseBand (11 * 12) 1 = false ∧
    sentenceWithinBand tipBaseBand (5 * 12) 1000001 = false ∧
    sentenceWithinBand tipBaseBand 0 0 = false ∧
    sentenceWithinBand tipBaseBand 0 1000000 = false ∧
    sentenceWithinBand tipBaseBand (5 * 12) 0 = false ∧
    sentenceWithinBand tipBaseBand 6 1 = true ∧
    sentenceWithinBand tipChildWomanBand (14 * 12) 2000000 = true ∧
    sentenceWithinBand tipAggravatedBand (13 * 12) 1 = false ∧
    sentenceWithinBand tipAggravatedBand (25 * 12) 2000000 = true := by
  decide +kernel

/-- **No trafficking sentence (ss. 3-4) is lawful without both imprisonment and a fine.** -/
theorem tip_sentence_requires_term_and_fine (childOrWomanVictim aggravated : Bool)
    {termMonths fineRs : Nat}
    (h : sentenceWithinBand (tipBand childOrWomanVictim aggravated) termMonths fineRs = true) :
    0 < termMonths ∧ 0 < fineRs := by
  refine sentenceWithinBand_positive ?_ h
  cases aggravated <;> cases childOrWomanVictim <;> rfl

/-! ## 5. Prevention of Smuggling of Migrants Act, 2018 (XXVIII of 2018)

Verified against the official PDF (as amended by Act No. X of 2025; RGN Dated 21.04.2025). -/

def somGroupText : StatutoryText :=
  { act := "Prevention of Smuggling of Migrants Act, 2018 (XXVIII of 2018)"
    citation := "Section 2(g)"
    pdfFile := somPdf
    pdfPage := 2
    verbatim := "(g) ‘organized criminal group’ means a structured group of two or more persons acting in" }

/-- Section 2(g): organized criminal group has 2 or more persons. -/
def somOrganizedGroupMinPersons : Nat := 2

def somBaseText : StatutoryText :=
  { act := "Prevention of Smuggling of Migrants Act, 2018 (XXVIII of 2018)"
    citation := "Sections 3, 4(2) and 5 (as substituted by Act X of 2025)"
    pdfFile := somPdf
    pdfPage := 3
    verbatim := "Whoever intentionally engages in or attempts to engage in the smuggling of migrants shall be punished with imprisonment which may extend to ten years and with fine up to ten million rupees. | (2) Whoever commits or attempts to commit an offence under sub-section (1) shall be punished with imprisonment which may extend to ten years but shall not be less than three years and with fine up to five million rupees. | commits an offence and shall be punished with imprisonment which may extend to five years but shall not be less than two years and with fine up to two million rupees." }

inductive SmugglingOffence
  | smuggling   -- s. 3
  | documents   -- s. 4
  | harbouring  -- s. 5
  deriving DecidableEq, Repr

/-- Sections 3, 4(2), 5: base penalty bands. -/
def somBaseBand : SmugglingOffence → PenaltyBand
  | .smuggling => { minYears := 0, maxYears := some 10, minFineRs := 0, maxFineRs := 10000000,
                    requiresPositivePunishment := true }
  | .documents => { minYears := 3, maxYears := some 10, minFineRs := 0, maxFineRs := 5000000,
                    requiresPositivePunishment := true }
  | .harbouring => { minYears := 2, maxYears := some 5, minFineRs := 0, maxFineRs := 2000000,
                     requiresPositivePunishment := true }

def somAggravatedText : StatutoryText :=
  { act := "Prevention of Smuggling of Migrants Act, 2018 (XXVIII of 2018)"
    citation := "Section 6 (as substituted by Act X of 2025)"
    pdfFile := somPdf
    pdfPage := 4
    verbatim := "The offences under sections 3, 4, and 5 shall be punished with imprisonment for a term which may extend to fourteen years but which shall not be less than seven years and with fine up to ten million rupee in any of the following circumstances," }

/-- Section 6: aggravated band for ss. 3-5 — 7 to 14 years and fine up to Rs. 10,000,000. -/
def somAggravatedBand : PenaltyBand :=
  { minYears := 7, maxYears := some 14, minFineRs := 0, maxFineRs := 10000000,
    requiresPositivePunishment := true }

def somBand (o : SmugglingOffence) (aggravated : Bool) : PenaltyBand :=
  if aggravated then somAggravatedBand else somBaseBand o

theorem som_bands_exact :
    somOrganizedGroupMinPersons = 2 ∧
    somBaseBand .smuggling = ⟨0, some 10, 0, 10000000, true⟩ ∧
    somBaseBand .documents = ⟨3, some 10, 0, 5000000, true⟩ ∧
    somBaseBand .harbouring = ⟨2, some 5, 0, 2000000, true⟩ ∧
    somAggravatedBand = ⟨7, some 14, 0, 10000000, true⟩ := by
  decide +kernel

/-- **Aggravation never lowers a band (s. 6 vs ss. 3-5):** the aggravated floor, ceiling and
fine ceiling each weakly exceed every base band's. -/
theorem som_aggravation_dominates (o : SmugglingOffence) :
    (somBaseBand o).minYears ≤ somAggravatedBand.minYears ∧
    (somBaseBand o).maxYears.getD 0 ≤ somAggravatedBand.maxYears.getD 0 ∧
    (somBaseBand o).maxFineRs ≤ somAggravatedBand.maxFineRs := by
  cases o <;> decide +kernel

/-- **What aggravation actually changes:** for s. 3 the fine ceiling is unchanged (Rs. 10M),
while harbouring's term ceiling nearly triples (5 → 14 years) and its fine ceiling rises
five-fold (Rs. 2M → Rs. 10M). -/
theorem som_aggravation_effects :
    (somBand .smuggling true).maxFineRs = (somBand .smuggling false).maxFineRs ∧
    (somBand .harbouring false).maxYears = some 5 ∧
    (somBand .harbouring true).maxYears = some 14 ∧
    5 * (somBand .harbouring false).maxFineRs = (somBand .harbouring true).maxFineRs := by
  decide +kernel

/-- **Sentence admissibility examples (terms in months; mandatory term *and* fine):** for s. 4(2)
documents, 2 years is below the 3-year floor and 3 years with a Rs. 5M fine is lawful, but
3 years with *no* fine is not; for s. 5 harbouring, 6 years exceeds the 5-year ceiling; for s. 6,
6 years is below the 7-year floor, 14 years with a Rs. 10M fine is lawful, 15 years is too long;
and under s. 3, `(0, 0)` and a fine without imprisonment are rejected while six months with a
Rs. 1 fine passes the band. -/
theorem som_sentence_examples :
    sentenceWithinBand (somBaseBand .documents) (2 * 12) 1 = false ∧
    sentenceWithinBand (somBaseBand .documents) (3 * 12) 5000000 = true ∧
    sentenceWithinBand (somBaseBand .documents) (3 * 12) 0 = false ∧
    sentenceWithinBand (somBaseBand .harbouring) (6 * 12) 1 = false ∧
    sentenceWithinBand somAggravatedBand (6 * 12) 1 = false ∧
    sentenceWithinBand somAggravatedBand (14 * 12) 10000000 = true ∧
    sentenceWithinBand somAggravatedBand (15 * 12) 1 = false ∧
    sentenceWithinBand (somBaseBand .smuggling) 0 0 = false ∧
    sentenceWithinBand (somBaseBand .smuggling) 0 10000000 = false ∧
    sentenceWithinBand (somBaseBand .smuggling) 6 1 = true := by
  decide +kernel

/-- **No smuggling sentence (ss. 3-6) is lawful without both imprisonment and a fine.** -/
theorem som_sentence_requires_term_and_fine (o : SmugglingOffence) (aggravated : Bool)
    {termMonths fineRs : Nat} (h : sentenceWithinBand (somBand o aggravated) termMonths fineRs = true) :
    0 < termMonths ∧ 0 < fineRs := by
  refine sentenceWithinBand_positive ?_ h
  cases aggravated
  · cases o <;> rfl
  · rfl

/-! ## 6. Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)

Verified against the official PDF (as amended by Act No. XX of 2026; RGN Date 02-04-2026).
The single statutory discount rate is 20% (s. 11(3)(e)), applying to medicines and medical
supplies, physicians'/medical/diagnostic fees in designated private facilities, and domestic
fares by Airlines, Railways and Government transport. -/

def seniorAgeText : StatutoryText :=
  { act := "Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)"
    citation := "Section 2(1)(m)"
    pdfFile := seniorPdf
    pdfPage := 4
    verbatim := "(m) “Senior Citizen” means an elderly person who has attained sixty years of age or more and is residing in the Islamabad CapitalTerritory;" }

/-- Section 2(1)(m): senior citizen age threshold of 60 years. -/
def seniorCitizenAge : Nat := 60

def seniorIsSeniorCitizen (ageYears : Nat) (residesInIct : Bool) : Bool :=
  decide (seniorCitizenAge ≤ ageYears) && residesInIct

def seniorCouncilChairText : StatutoryText :=
  { act := "Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)"
    citation := "Section 4(1)(a)"
    pdfFile := seniorPdf
    pdfPage := 4
    verbatim := "4. Composition of the Council.-(1) The Council shall consist of the following: (a) Minister for Human Rights Division Chairperson" }

def seniorCouncilText : StatutoryText :=
  { act := "Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)"
    citation := "Section 4(1)(l), 4(3); Section 5(1)"
    pdfFile := seniorPdf
    pdfPage := 5
    verbatim := "(l) Secretary Human Rights Division Ex-officio | (3) The members of the Council, other than ex-officio members, shall be nominated for a term of three years which may be extended for another term of three years. | (1) The Council shall constitute an Executive Committee comprising of the Chairperson, two members and Secretary of the Council." }

/-- Section 4(1)(a)-(l): twelve enumerated seats (Chairperson through Member-cum-Secretary). -/
def seniorCouncilSize : Nat := 12

/-- Section 4(3): term of 3 years for non-ex-officio members. -/
def seniorTermYears : Nat := 3

/-- Section 4(3): extendable for one further 3-year term (maximum 6 years). -/
def seniorMaxTenureYears : Nat := seniorTermYears + seniorTermYears

/-- Section 5(1): Executive Committee = Chairperson + 2 members + Secretary. -/
def seniorExecutiveCommitteeSize : Nat := 1 + 2 + 1

def seniorMeetingsText : StatutoryText :=
  { act := "Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)"
    citation := "Section 9(1)-(3)"
    pdfFile := seniorPdf
    pdfPage := 7
    verbatim := "(1) The meetings of the Council shall be held quarterly, | The quorum shall be constituted by one-third of the total members of the Council. (2) All decisions of the Council shall be taken by simple majority of the members of the Council present in the meeting. The Chairperson shall have a casting vote in case of a tie. | within fifteen days of each meeting." }

/-- Section 9(1): quarterly meetings (4 per year). -/
def seniorMeetingsPerYear : Nat := 12 / 3

/-- Section 9(3): decisions circulated within 15 days of each meeting. -/
def seniorDecisionCirculationDays : Nat := 15

/-- Section 9(1): quorum of one-third of total members (`total ≤ 3 × present`). -/
def seniorQuorumMet (present total : Nat) : Bool :=
  decide (0 < total) && decide (present ≤ total) && decide (total ≤ 3 * present)

/-- Section 9(2): "simple majority of the members of the Council **present** in the meeting"
(not merely of votes cast); Chairperson's casting vote in case of a tie. -/
def seniorDecisionPasses (membersPresent votesFor votesAgainst : Nat) (chairCastsFor : Bool) :
    Bool :=
  majorityWithCastingVote membersPresent votesFor votesAgainst chairCastsFor

def seniorCardText : StatutoryText :=
  { act := "Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)"
    citation := "Section 11(1)-(2)"
    pdfFile := seniorPdf
    pdfPage := 7
    verbatim := "(1) A senior citizen may, on completion of his sixty years of age, apply for a senior citizen card. | (2) The procedure and criteria for obtaining the senior citizen card shall be prescribed in the" }

/-- Section 11(1): only a "senior citizen" may apply for the card, and by s. 2(1)(m) that means a
person aged 60 or more **residing in the Islamabad Capital Territory**; so the statutory
threshold for applying is age 60 *and* ICT residence. Section 11(2) delegates the procedure and
further criteria for obtaining the card to the Rules, which are not modelled here — this is a
necessary statutory condition, not a complete eligibility test. -/
def seniorCardEligible (ageYears : Nat) (ictResident : Bool) : Bool :=
  seniorIsSeniorCitizen ageYears ictResident

def seniorDiscountText : StatutoryText :=
  { act := "Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)"
    citation := "Section 11(3) and 11(3)(e)"
    pdfFile := seniorPdf
    pdfPage := 8
    verbatim := "(3) The senior citizen shall be allowed the following privileges upon obtaining the senior citizen card: | (e) grant of twenty percent discount on purchase of the following goods and services from all designated establishments, for the exclusive use and enjoyment of the senior citizens: (i) on purchase of medicines and such other medical supplies, accessories, and equipment as may be prescribed; | (iii) on domestic fare while travelling by Airlines, Railways and Government transport." }

/-- Section 11(3)(e): statutory discount of 20 percent. -/
def seniorDiscountPercent : Nat := 20

/-- Section 11(3)(e), amount test only. **Modelling choice:** a `discount` on a `price` (same
currency unit) is treated as compliant if it *meets or exceeds* the statutory 20% (compared
exactly without rounding, `20 × price ≤ 100 × discount`) and does not exceed the price; the Act
speaks of a grant "of twenty percent", and a more generous discount is treated as satisfying it.
Whether the privilege is owed at all depends on the separate conditions in
`seniorDiscountOwed`. -/
def seniorDiscountCompliant (price discount : Nat) : Bool :=
  decide (seniorDiscountPercent * price ≤ 100 * discount) && decide (discount ≤ price)

/-- Section 11(3) chapeau and (e): the 20% discount privilege is owed only to a senior citizen
**who has obtained the card**, on listed goods/services bought **from a designated
establishment**, **for the senior citizen's exclusive use and enjoyment**. -/
def seniorDiscountOwed (hasCard designatedEstablishment exclusiveUse : Bool) : Bool :=
  hasCard && designatedEstablishment && exclusiveUse

/-- Section 11(3)(e): a sale satisfies the discount privilege if the privilege is not owed, or the
discount meets or exceeds 20%. -/
def seniorDiscountObligationMet (hasCard designatedEstablishment exclusiveUse : Bool)
    (price discount : Nat) : Bool :=
  !seniorDiscountOwed hasCard designatedEstablishment exclusiveUse ||
    seniorDiscountCompliant price discount

def seniorGrievanceText : StatutoryText :=
  { act := "Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)"
    citation := "Sections 17(2) and 18(1)-(3)"
    pdfFile := seniorPdf
    pdfPage := 10
    verbatim := "(2) The Grievance Committee shall consist of three members appointed by Council. | the matter shall be decided by the Grievance Committee in such manner and within two weeks of receipt of such complaint, as may be prescribed. | direct such person to pay fine which may extend up to fifty thousand rupees. | impose fine of minimum one million rupees on the responsible entity." }

/-- Section 17(2): 3-member Grievance Committee. -/
def seniorGrievanceCommitteeSize : Nat := 3

/-- Section 18(1): complaint decided within 2 weeks (14 days) of receipt. -/
def seniorGrievanceDecisionDays : Nat := 2 * 7

def seniorDirectionsText : StatutoryText :=
  { act := "Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)"
    citation := "Section 19(1) and proviso"
    pdfFile := seniorPdf
    pdfPage := 10
    verbatim := "will be liable to a fine not exceeding fifty thousand rupees: Provided that no action shall be taken under this section, other than in cases of emergency, unless fifteen days’ notice has been given for compliance and such person has failed to comply." }

/-- Section 19(1) proviso: 15 days' compliance notice before action (except emergency). -/
def seniorComplianceNoticeDays : Nat := 15

/-- Section 19(1) proviso: outside an emergency, action is permitted only if **both** at least
15 days' notice for compliance has been given **and** the person has failed to comply. -/
def seniorDirectionsActionPermitted (noticeDaysGiven : Nat) (failedToComply emergency : Bool) :
    Bool :=
  emergency || (decide (seniorComplianceNoticeDays ≤ noticeDaysGiven) && failedToComply)

def seniorAbandonmentAppealText : StatutoryText :=
  { act := "Islamabad Capital Territory Senior Citizens Act, 2021 (IX of 2021)"
    citation := "Sections 20, 21(1) and 28 proviso"
    pdfFile := seniorPdf
    pdfPage := 11
    verbatim := "shall be punishable with a fine which may extend to one hundred thousand rupees by the Grievance Committee. | (1) Any person aggrieved from a decision of the Grievance Committee under section 19 or 20 may, within fifteen days from the date of decision, file an appeal before the Council whose decision against appeal shall be final. | Provided that no such order shall be made after the expiry of a period of two years from the date of commencement of this Act." }

/-- Section 21(1): appeal to the Council within 15 days of the decision. -/
def seniorAppealDays : Nat := 15

/-- Section 28 proviso: removal-of-difficulties orders barred after 2 years. -/
def seniorRemovalOfDifficultiesYears : Nat := 2

inductive SeniorViolation
  | contravention     -- s. 18(2): ceiling Rs. 50,000
  | healthNegligence  -- s. 18(3): floor Rs. 1,000,000
  | directionsOrCard  -- s. 19(1): ceiling Rs. 50,000
  | abandonment       -- s. 20: ceiling Rs. 100,000
  deriving DecidableEq, Repr

/-- Sections 18(2), 18(3), 19(1), 20: a fine of `fineRs` is lawful for the violation. -/
def seniorFineLawful : SeniorViolation → Nat → Bool
  | .contravention, f => decide (f ≤ 50000)
  | .healthNegligence, f => decide (1000000 ≤ f)
  | .directionsOrCard, f => decide (f ≤ 50000)
  | .abandonment, f => decide (f ≤ 100000)

/-- Section 21(1): the Council appeal lies only from a Grievance Committee decision **under
section 19 or 20**; s. 21(1) provides no appeal from s. 18(2)/(3) fines. -/
def seniorAppealLies : SeniorViolation → Bool
  | .directionsOrCard => true
  | .abandonment => true
  | .contravention => false
  | .healthNegligence => false

/-- Section 21(1): an appeal filed `daysAfterDecision` days after a decision on `v` is competent
and timely. -/
def seniorAppealTimely (v : SeniorViolation) (daysAfterDecision : Nat) : Bool :=
  seniorAppealLies v && withinClock daysAfterDecision seniorAppealDays

/-- **s. 21(1) scope:** appeals lie from s. 19 and s. 20 decisions (15-day clock), not from
s. 18 fines. -/
theorem senior_appeal_scope :
    seniorAppealTimely .directionsOrCard 15 = true ∧ seniorAppealTimely .abandonment 15 = true ∧
    seniorAppealTimely .abandonment 16 = false ∧
    seniorAppealLies .contravention = false ∧ seniorAppealLies .healthNegligence = false := by
  decide +kernel

theorem senior_numbers_exact :
    seniorCitizenAge = 60 ∧ seniorCouncilSize = 12 ∧ seniorTermYears = 3 ∧
    seniorMaxTenureYears = 6 ∧ seniorExecutiveCommitteeSize = 4 ∧
    seniorMeetingsPerYear = 4 ∧ seniorDecisionCirculationDays = 15 ∧
    seniorDiscountPercent = 20 ∧ seniorGrievanceCommitteeSize = 3 ∧
    seniorGrievanceDecisionDays = 14 ∧ seniorComplianceNoticeDays = 15 ∧
    seniorAppealDays = 15 ∧ seniorRemovalOfDifficultiesYears = 2 := by
  decide +kernel

theorem senior_age_threshold :
    seniorIsSeniorCitizen 60 true = true ∧ seniorIsSeniorCitizen 59 true = false ∧
    seniorIsSeniorCitizen 75 false = false ∧
    seniorCardEligible 60 true = true ∧ seniorCardEligible 59 true = false ∧
    seniorCardEligible 75 false = false := by
  decide +kernel

/-- **One-third quorum on the 12-seat Council (s. 9(1)):** exactly 4 members suffice; 3 do not. -/
theorem senior_council_quorum :
    seniorQuorumMet 4 seniorCouncilSize = true ∧ seniorQuorumMet 3 seniorCouncilSize = false := by
  decide +kernel

/-- **Senior Council quorum is laxer than the Journalists Commission's:** any half-quorum is
also a one-third quorum. -/
theorem senior_quorum_weaker_than_half {present total : Nat}
    (h : jpQuorumMet present total = true) : seniorQuorumMet present total = true := by
  have hpos : 0 < total := of_decide_eq_true (z_and_left (z_and_left h))
  have hle : present ≤ total := of_decide_eq_true (z_and_right (z_and_left h))
  have hhalf : total ≤ 2 * present := of_decide_eq_true (z_and_right h)
  have h23 : 2 * present ≤ 3 * present := Nat.mul_le_mul_right present (Nat.le_succ 2)
  dsimp only [seniorQuorumMet]
  rw [decide_eq_true hpos, decide_eq_true hle, decide_eq_true (Nat.le_trans hhalf h23)]
  rfl

/-- **Full-attendance tie (s. 9(2)):** with `2k` members present split `k`–`k`, the Chairperson's
casting vote decides. -/
theorem senior_tie_casting_vote (k : Nat) :
    seniorDecisionPasses (2 * k) k k true = true ∧
      seniorDecisionPasses (2 * k) k k false = false :=
  ⟨majorityWithCastingVote_tie k true, majorityWithCastingVote_tie k false⟩

/-- **Majority of members present (s. 9(2)):** at a quorate 4-member meeting of the 12-seat
Council, 2–1 with one abstention is not a majority of the members present; 3–1 is; 2–2 is
broken by the Chairperson's casting vote. -/
theorem senior_majority_of_members_present :
    seniorDecisionPasses 4 2 1 true = false ∧ seniorDecisionPasses 4 3 1 false = true ∧
    seniorDecisionPasses 4 2 2 true = true ∧ seniorDecisionPasses 4 2 2 false = false := by
  decide +kernel

/-- **Exact 20% discount boundary:** on Rs. 1,000 a Rs. 200 discount complies and Rs. 199 does
not; on Rs. 999 the exact rational threshold is Rs. 199.8, so Rs. 200 complies and Rs. 199
does not. -/
theorem senior_discount_boundaries :
    seniorDiscountCompliant 1000 200 = true ∧ seniorDiscountCompliant 1000 199 = false ∧
    seniorDiscountCompliant 999 200 = true ∧ seniorDiscountCompliant 999 199 = false ∧
    seniorDiscountCompliant 100 101 = false := by
  decide +kernel

/-- **Discount privilege is conditional (s. 11(3)):** without the card, outside a designated
establishment, or not for exclusive use, no discount is owed; when owed, a 15% discount fails
and 20% or more satisfies it. -/
theorem senior_discount_conditions :
    seniorDiscountObligationMet false true true 1000 0 = true ∧
    seniorDiscountObligationMet true false true 1000 0 = true ∧
    seniorDiscountObligationMet true true false 1000 0 = true ∧
    seniorDiscountObligationMet true true true 1000 150 = false ∧
    seniorDiscountObligationMet true true true 1000 200 = true ∧
    seniorDiscountObligationMet true true true 1000 250 = true := by
  decide +kernel

/-- **Discount monotonicity:** raising a compliant discount (up to the price) stays compliant. -/
theorem senior_discount_monotone {price d d' : Nat}
    (h : seniorDiscountCompliant price d = true) (hdd : d ≤ d') (hd' : d' ≤ price) :
    seniorDiscountCompliant price d' = true := by
  have h20 : 20 * price ≤ 100 * d := of_decide_eq_true (z_and_left h)
  dsimp only [seniorDiscountCompliant, seniorDiscountPercent]
  rw [decide_eq_true (Nat.le_trans h20 (Nat.mul_le_mul_left 100 hdd)), decide_eq_true hd']
  rfl

/-- **Health-negligence floor exceeds every other ceiling (ss. 18-20):** the Rs. 1,000,000
minimum is 20× the Rs. 50,000 ceilings and 10× the Rs. 100,000 abandonment ceiling; any lawful
health-negligence fine strictly exceeds any lawful fine of another kind. -/
theorem senior_health_negligence_floor_dominates {f g : Nat} {v : SeniorViolation}
    (hv : v ≠ .healthNegligence)
    (hf : seniorFineLawful .healthNegligence f = true) (hg : seniorFineLawful v g = true) :
    g < f := by
  have hf' : 1000000 ≤ f := of_decide_eq_true hf
  have hg' : g ≤ 100000 := by
    cases v with
    | contravention => exact Nat.le_trans (of_decide_eq_true hg) (Nat.le_add_right 50000 50000)
    | healthNegligence => exact absurd rfl hv
    | directionsOrCard => exact Nat.le_trans (of_decide_eq_true hg) (Nat.le_add_right 50000 50000)
    | abandonment => exact of_decide_eq_true hg
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hg' (by decide : 100000 < 1000000)) hf'

theorem senior_fine_examples :
    seniorFineLawful .contravention 50000 = true ∧ seniorFineLawful .contravention 50001 = false ∧
    seniorFineLawful .healthNegligence 999999 = false ∧
    seniorFineLawful .healthNegligence 1000000 = true ∧
    seniorFineLawful .abandonment 100000 = true ∧ seniorFineLawful .abandonment 100001 = false ∧
    20 * 50000 = 1000000 ∧ 10 * 100000 = 1000000 := by
  decide +kernel

/-- **s. 19(1) proviso:** outside an emergency, action needs at least 15 days' notice **and** a
failure to comply; 15 days' notice followed by compliance bars action; an emergency dispenses
with both. -/
theorem senior_notice_rule :
    seniorDirectionsActionPermitted 15 true false = true ∧
    seniorDirectionsActionPermitted 15 false false = false ∧
    seniorDirectionsActionPermitted 14 true false = false ∧
    seniorDirectionsActionPermitted 0 false true = true := by
  decide +kernel

/-! ## 7. Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)

Verified against the official PDF. **Findings:** the Act fixes no "annual leave" as such; its
leave entitlements are a weekly holiday (s. 6(1)), 8 days' sick leave (s. 6(2)), 10 days'
festival holidays (s. 6(3)) and 6 weeks' maternity leave (s. 6(4)). Two numbers are
formalized exactly as printed even though they read anomalously: s. 5(5)(b) compensates a
breakless 12-hour day "at a rate not less than ninety times the rate of pay", and s. 5(7)
literally caps "total hours **in a workday**" for seven consecutive workdays at 30 hours
alongside a 6-hour per-day cap. Because a 30-hour cap "in a workday" would be meaningless next to
a 6-hour daily cap, s. 5(7) is formalized under an **editorial reading** of that apparent misprint
as a 30-hour aggregate over the seven consecutive workdays; this is our reading, not the printed
text. -/

def dwMinAgeText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Section 3"
    pdfFile := dwPdf
    pdfPage := 5
    verbatim := "No child under the age of sixteen years shall be allowed to work in a household in any capacity." }

/-- Section 3: minimum age for work in a household is 16. -/
def dwMinEmploymentAge : Nat := 16

def dwEmploymentAgePermitted (ageYears : Nat) : Bool :=
  decide (dwMinEmploymentAge ≤ ageYears)

def dwLetterText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Section 5(3)"
    pdfFile := dwPdf
    pdfPage := 5
    verbatim := "(3) An employer shall, within sixty days of the commencement of this Act arrange for the" }

/-- Section 5(3): letters of employment for existing workers within 60 days of commencement. -/
def dwLetterTransitionDays : Nat := 60

def dwHoursText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Section 5(5)-(7)"
    pdfFile := dwPdf
    pdfPage := 6
    verbatim := "(5) A fulltime or live in domestic worker shall have at least a twelve hour period free of duty in a twenty four hours period, provided that in the twelve hours of duty performed, not less than three hours shall be for a rest or break, except- | (b) the domestic worker is required to work a twelve hours period without a break, the three hours period shall be compensated at a rate not less than ninety times the rate of pay or the wages paid by the employer to the domestic worker. (6) No full time or live in domestic worker shall be required to work more than a six days in any working week, provided that this may be mutually agreed to a seventh day paid at the rate of double the rate of pay or wages ordinarily paid by the employer to the domestic worker. (7) A domestic worker may be employed for consecutive seven workdays if the total hours in a workday of such employment do not exceed 30 hours and the total numbers of hours on any day do not exceed six hours." }

/-- Section 5(5): at least 12 hours free of duty in every 24 hours. -/
def dwMinFreeHoursPerDay : Nat := 12

/-- Section 5(5): hours in a day. -/
def dwHoursPerDay : Nat := 24

/-- Section 5(5): maximum duty span per day (24 - 12 = 12 hours). -/
def dwMaxDutySpanHours : Nat := dwHoursPerDay - dwMinFreeHoursPerDay

/-- Section 5(5): not less than 3 hours rest/break within a 12-hour duty span. -/
def dwMinRestHoursInFullSpan : Nat := 3

/-- Section 5(5)(b): compensation multiplier for a breakless 12-hour day, as printed ("ninety"). -/
def dwBreaklessCompensationMultiplierAsPrinted : Nat := 90

/-- Section 5(6): maximum ordinary working days per week. -/
def dwMaxOrdinaryWorkDaysPerWeek : Nat := 6

/-- Section 5(6): seventh day (by mutual agreement) is paid at double rate. -/
def dwSeventhDayPayMultiplier : Nat := 2

/-- Section 5(7): 30-hour cap for seven consecutive workdays. The PDF literally says "total hours
in a workday ... do not exceed 30 hours"; we read this (editorially) as a 30-hour aggregate over
the seven workdays, since a 30-hour single-workday cap would be vacuous beside the 6-hour
per-day cap. -/
def dwSevenDayAggregateHours : Nat := 30

/-- Section 5(7): per-day hour cap over seven consecutive workdays. -/
def dwSevenDayDailyCapHours : Nat := 6

/-- Section 5(5): a full-time/live-in worker's day with a duty span of `dutySpanHours`,
`restHours` of rest inside it, and `breakCompensated` (s. 5(5)(b)) is compliant. The 3-hour
rest rule bites on a full 12-hour span. The s. 5(5)(b) compensation substitute applies **only to
a twelve-hour period worked without a break** (`restHours = 0`): a full span with a partial
break (e.g. 1 or 2 hours) is non-compliant even if compensated, because (b) does not cover it. -/
def dwDailyScheduleCompliant (dutySpanHours restHours : Nat) (breakCompensated : Bool) : Bool :=
  decide (dutySpanHours ≤ dwMaxDutySpanHours) &&
    ((breakCompensated && decide (restHours = 0)) || decide (dutySpanHours < dwMaxDutySpanHours) ||
      decide (dwMinRestHoursInFullSpan ≤ restHours)) &&
    decide (restHours ≤ dutySpanHours)

/-- Section 5(6): the **consent gate** for working `days` in a week: up to six days always; a
seventh day only by mutual agreement (`seventhDayAgreed`). Agreement alone is not enough for a
lawful seventh day — s. 5(6) also requires it to be paid at double the ordinary rate; see
`dwSeventhDayLawful`. -/
def dwWeeklyDaysPermitted (days : Nat) (seventhDayAgreed : Bool) : Bool :=
  decide (days ≤ dwMaxOrdinaryWorkDaysPerWeek) || (decide (days = 7) && seventhDayAgreed)

/-- Section 5(6): a seventh working day is lawful only if mutually agreed **and** paid at not less
than double the ordinary rate (`ordinaryRate`, `paidRate` in the same unit). -/
def dwSeventhDayLawful (seventhDayAgreed : Bool) (ordinaryRate paidRate : Nat) : Bool :=
  seventhDayAgreed && decide (dwSeventhDayPayMultiplier * ordinaryRate ≤ paidRate)

/-- Section 5(7) (editorial 30-hour-aggregate reading, see `dwSevenDayAggregateHours`): seven
consecutive workdays totalling `totalHours` with longest day `maxDailyHours`. -/
def dwSevenConsecutiveDaysPermitted (totalHours maxDailyHours : Nat) : Bool :=
  decide (totalHours ≤ dwSevenDayAggregateHours) && decide (maxDailyHours ≤ dwSevenDayDailyCapHours)

def dwLeaveText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Section 6(1)-(4)"
    pdfFile := dwPdf
    pdfPage := 6
    verbatim := "(1) Every domestic worker engaged in domestic work shall be entitled to a holiday of at least one whole day in a week. (2) Every domestic worker shall be entitled to sick leave with full wages for a total period of eight days in a year and such leave, if not availed of by a domestic worker during a calendar year, may be carried forward, but the total accumulation of such leave shall not exceed sixteen days at one time. (3) Every domestic worker engaged in domestic work shall be entitled to ten days festival holidays with full wages in a year. | (4) A female domestic worker engaged in domestic work shall be entitled to six weeks maternity leave." }

/-- Section 6(1): weekly holiday of at least one whole day. -/
def dwWeeklyHolidayDays : Nat := 1

/-- Section 6(2): annual sick leave with full wages. -/
def dwSickLeaveDaysPerYear : Nat := 8

/-- Section 6(2): cap on accumulated sick leave. -/
def dwSickLeaveAccumulationCap : Nat := 16

/-- Section 6(3): festival holidays with full wages per year. -/
def dwFestivalHolidayDays : Nat := 10

/-- Section 6(4): maternity leave in weeks. -/
def dwMaternityLeaveWeeks : Nat := 6

/-- Section 6(2): sick-leave balance at the start of the next year, given an unused carried
balance — fresh 8 days added, accumulation capped at 16. -/
def dwSickLeaveNextBalance (unusedBalance : Nat) : Nat :=
  min (unusedBalance + dwSickLeaveDaysPerYear) dwSickLeaveAccumulationCap

def dwLeaveWagesText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Section 7(1)-(2)"
    pdfFile := dwPdf
    pdfPage := 6
    verbatim := "he must be paid at rate equivalent to the daily average amount, which, during the three months preceding the leave or holidays, was being earned by the domestic worker. | for any period not less than four days shall before the leave begins, be paid his wages for the period of the leave allowed." }

/-- Section 7(1): leave wages averaged over the preceding 3 months. -/
def dwLeaveWageAveragingMonths : Nat := 3

/-- Section 7(2): sick leave of at least 4 days is paid before the leave begins. -/
def dwLeavePrepaymentMinDays : Nat := 4

def dwLeavePrepaid (sickLeaveDays : Nat) : Bool :=
  decide (dwLeavePrepaymentMinDays ≤ sickLeaveDays)

def dwMaternityAccidentTerminationText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Sections 9, 12, 13 and 14(2)"
    pdfFile := dwPdf
    pdfPage := 7
    verbatim := "shall be entitled to maternity benefits with a minimum amount equivalent to six weeks wages in a prescribed manner but not less than the minimum wages notified by the Government. | during the forty-eight hours after the accident occurred or which is of any nature which may be prescribed in this behalf, the employer of the domestic worker shall send a notice thereof to such authorities, in such form and within such time, as may be prescribed. | The termination of employment shall be subject to one month’s prior notice in writing either by the domestic worker or by the employer and in lieu of notice, one month’s wages shall be paid calculated on the basis of average of wages earned during the preceding three months. | shall be liable, on conviction before a Magistrate, to a fine not exceeding ten thousand rupees" }

/-- Section 9: maternity benefit of at least 6 weeks' wages. -/
def dwMaternityBenefitWeeks : Nat := 6

/-- Section 9: the maternity benefit must be **at least six weeks' wages** *and* **not less than the
notified minimum wages** (modelled here as the notified minimum wage for the same six weeks,
`sixWeeksMinimumWage`). The s. 7(1) three-month daily-average rule governs leave/holidays under
s. 6(1)-(3) only, not s. 6(4) maternity leave or the s. 9 benefit. -/
def dwMaternityBenefitCompliant (benefit sixWeeksWages sixWeeksMinimumWage : Nat) : Bool :=
  decide (sixWeeksWages ≤ benefit) && decide (sixWeeksMinimumWage ≤ benefit)

/-- Section 12: accident-notice severity threshold — injury preventing the worker from resuming
work during the 48 hours after the accident. This is a **severity threshold, not a reporting
deadline**: the notice is to be sent "within such time, as may be prescribed". -/
def dwAccidentIncapacityHours : Nat := 48

/-- Section 13: termination notice of 1 month (either side). -/
def dwTerminationNoticeMonths : Nat := 1

/-- Section 13: in-lieu pay is 1 month's wages averaged over the preceding 3 months. -/
def dwInLieuAveragingMonths : Nat := 3

/-- Section 14(2): fine ceiling for failing to restore a worker's property. -/
def dwPropertyRestorationFineCapRs : Nat := 10000

/-- Section 13: termination is lawful with at least one month's **written** prior notice (oral
notice does not count, so only `writtenNoticeMonths` is credited) or one month's wages in lieu. -/
def dwTerminationLawful (writtenNoticeMonths inLieuMonthsPaid : Nat) : Bool :=
  decide (dwTerminationNoticeMonths ≤ writtenNoticeMonths) ||
    decide (dwTerminationNoticeMonths ≤ inLieuMonthsPaid)

/-- Section 13: one month's in-lieu wages = average of the preceding three months' wages.
**Integer floor:** Lean's `Nat` division truncates, so this may understate the exact average by
up to 2/3 of a rupee (e.g. Rs. 100 + 100 + 101 gives 100, not 100.33). Use
`dwInLieuPayTimes3` / `dwInLieuPaymentSufficient` for an exact comparison. -/
def dwInLieuPay (w₁ w₂ w₃ : Nat) : Nat :=
  (w₁ + w₂ + w₃) / dwInLieuAveragingMonths

/-- Section 13: three times the exact in-lieu amount (no rounding). -/
def dwInLieuPayTimes3 (w₁ w₂ w₃ : Nat) : Nat :=
  w₁ + w₂ + w₃

/-- Section 13: an in-lieu payment `paid` meets the exact three-month average
(`w₁ + w₂ + w₃ ≤ 3 × paid`). -/
def dwInLieuPaymentSufficient (paid w₁ w₂ w₃ : Nat) : Bool :=
  decide (dwInLieuPayTimes3 w₁ w₂ w₃ ≤ dwInLieuAveragingMonths * paid)

/-- Section 12: the accident-notice duty arises where the accident causes death, or bodily injury
preventing the worker from resuming work **during the 48 hours** after it (so an incapacity of
exactly 48 hours or more triggers the duty: `48 ≤ hoursPreventedFromResuming`), or the accident
is of a nature prescribed for this purpose (independent trigger). The time for sending the
notice is itself "as may be prescribed" — 48 hours is not the reporting deadline. -/
def dwAccidentNoticeRequired (death : Bool) (hoursPreventedFromResuming : Nat)
    (prescribedNature : Bool) : Bool :=
  death || decide (dwAccidentIncapacityHours ≤ hoursPreventedFromResuming) || prescribedNature

def dwWagePaymentText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Section 18(1)-(3)"
    pdfFile := dwPdf
    pdfPage := 8
    verbatim := "The wages of every domestic worker shall be paid before the expiry of the fifth day, after the last day of the wage-period in respect of which the wages are payable. (2) No wage period, so fixed, shall exceed one month. (3) Where the employment of any domestic worker is terminated by employer, the wages earned by him/her shall be paid before the expiry of the second working day from the day on which his employment is terminated." }

/-- Section 18(1): wages paid by the 5th day after the wage period ends. -/
def dwWagePaymentDays : Nat := 5

/-- Section 18(2): wage period may not exceed 1 month. -/
def dwMaxWagePeriodMonths : Nat := 1

/-- Section 18(3): final wages by the 2nd working day — **only where the employment is terminated
by the employer**. -/
def dwFinalWagesWorkingDays : Nat := 2

/-- Section 18(3): final-pay timing is compliant if the termination was not employer-initiated
(s. 18(3)'s 2-working-day rule does not apply to it), or if the earned wages are paid within
2 working days of an employer-initiated termination. -/
def dwFinalWagesTimely (terminatedByEmployer : Bool) (workingDaysAfterTermination : Nat) : Bool :=
  !terminatedByEmployer || withinClock workingDaysAfterTermination dwFinalWagesWorkingDays

theorem dw_final_wages_scope :
    dwFinalWagesTimely true 2 = true ∧ dwFinalWagesTimely true 3 = false ∧
    dwFinalWagesTimely false 3 = true := by
  decide +kernel

def dwMinWageEnforcementText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Section 19(2), (4), (5)"
    pdfFile := dwPdf
    pdfPage := 9
    verbatim := "conviction before a Magistrate of the first class, to a fine not exceeding ten thousand rupees, | may direct the applicant to pay a penalty not exceeding five thousand rupees to the employer. | may be preferred, within thirty days of the date on which the direction was made, | (a) by the employer, if the total sum directed to be paid by way of wages exceeds twenty thousand rupees:" }

/-- Section 19(2): fine ceiling for paying below minimum wage. -/
def dwBelowMinWageFineCapRs : Nat := 10000

/-- Section 19(4): penalty ceiling on a malicious or vexatious applicant. -/
def dwVexatiousClaimPenaltyCapRs : Nat := 5000

/-- Section 19(5): appeal to the Labour Court within 30 days. -/
def dwWageAppealDays : Nat := 30

/-- Section 19(5)(a): employer may appeal only if wages directed exceed Rs. 20,000. -/
def dwEmployerAppealThresholdRs : Nat := 20000

/-- Section 19(5)(a) and proviso: employer's appeal lies only above Rs. 20,000 and with the
deposit certificate. -/
def dwEmployerAppealLies (wagesDirectedRs : Nat) (depositCertified : Bool) : Bool :=
  decide (dwEmployerAppealThresholdRs < wagesDirectedRs) && depositCertified

def dwDisputesText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Section 23(3) proviso and 23(4)"
    pdfFile := dwPdf
    pdfPage := 10
    verbatim := "Provided that every such dispute shall be presented within 30 days from the date on which the dispute arises. (4) Any party aggrieved of the award made under sub-section (3), may, within thirty days of the date on which the award was made, prefer an appeal before the Appellate Authority." }

/-- Section 23(3) proviso: dispute presented to the Dispute Resolution Committee within 30 days. -/
def dwDisputePresentationDays : Nat := 30

/-- Section 23(4): appeal to the Appellate Authority within 30 days of the award. -/
def dwAwardAppealDays : Nat := 30

def dwGeneralPenaltyText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Section 29(1)"
    pdfFile := dwPdf
    pdfPage := 10
    verbatim := "(1) An employer who fails to comply with or contravenes any provisions of this Act other than section 3, shall, on conviction, be punishable with fine which for the first offence may extend to five thousand rupees, and for a second or subsequent offence with fine which may extend to ten thousand rupees." }

/-- Section 29(1): the general penalty covers an employer's contravention of any provision
**other than section 3** (child employment), which has its own penalty in s. 29(2). -/
def dwGeneralPenaltyCovers (contravenesSection3 : Bool) : Bool :=
  !contravenesSection3

/-- Section 29(1): fine ceiling by number of prior convictions (first: Rs. 5,000; second or
subsequent: Rs. 10,000). -/
def dwGeneralFineCapRs : Nat → Nat
  | 0 => 5000
  | _ + 1 => 10000

def dwChildPenaltyText : StatutoryText :=
  { act := "Islamabad Capital Territory Domestic Workers Act, 2022 (XXV of 2022)"
    citation := "Sections 29(2)-(3) and 30"
    pdfFile := dwPdf
    pdfPage := 11
    verbatim := "(2) Whoever knowingly contravenes the provisions of section 3, shall be liable to punishment with imprisonment for a term which may extend to one month if he employs a child under the age of twelve years and in case of a child under sixteen years by fine which may extend to rupees fifty thousand but which shall not be less than ten thousand rupees. | shall be punishable with fine which may extend to ten thousand rupees. | 30. Presumption.— A child present in a household along with one or both of his parents who are employed therein shall not be presumed to be in employment within the meaning of the Act unless proved." }

/-- Section 29(2): imprisonment exposure if the child is under 12. -/
def dwChildImprisonmentAgeBelow : Nat := 12

/-- Section 29(2): maximum imprisonment (months) for employing a child under 12. -/
def dwChildImprisonmentMaxMonths : Nat := 1

/-- Section 29(2): fine band for employing a child under 16. -/
def dwChildFineMinRs : Nat := 10000
def dwChildFineMaxRs : Nat := 50000

/-- Section 29(3): fine ceiling for obstructing local administration. -/
def dwObstructionFineCapRs : Nat := 10000

/-- Section 29(2), **age limb only**: imprisonment exposure if the child is under 12. This
presupposes a proved, *knowing* contravention of s. 3 — see `dwChildEmploymentOffence`. -/
def dwChildImprisonmentExposure (childAge : Nat) : Bool :=
  decide (childAge < dwChildImprisonmentAgeBelow)

/-- Section 29(2), **age limb only**: the Rs. 10,000-50,000 fine band for a child under 16.
This presupposes a proved, *knowing* contravention of s. 3 — see `dwChildEmploymentOffence`. -/
def dwChildFineBandApplies (childAge : Nat) : Bool :=
  decide (childAge < dwMinEmploymentAge)

/-- Sections 29(2) and 30: the child-employment offence requires a **knowing** contravention of
s. 3 and **proof of employment** of a child under 16. A child merely present in the household
with an employed parent is not presumed to be employed (s. 30), so `employmentProved` must be
established independently of that presence. -/
def dwChildEmploymentOffence (knowingContravention employmentProved : Bool) (childAge : Nat) :
    Bool :=
  knowingContravention && employmentProved && dwChildFineBandApplies childAge

/-- **Knowledge and proof gates (ss. 29(2), 30):** no offence without knowledge, and none where
employment is not proved (e.g. a child merely present with an employed parent); the s. 29(1)
general penalty does not cover s. 3 contraventions. -/
theorem dw_child_offence_gates (proved knowing : Bool) (age : Nat) :
    dwChildEmploymentOffence false proved age = false ∧
    dwChildEmploymentOffence knowing false age = false ∧
    dwChildEmploymentOffence true true 15 = true ∧
    dwChildEmploymentOffence true true 16 = false ∧
    dwGeneralPenaltyCovers true = false ∧ dwGeneralPenaltyCovers false = true := by
  refine ⟨rfl, ?_, by decide +kernel, by decide +kernel, rfl, rfl⟩
  cases knowing <;> rfl

def dwChildFineLawful (fineRs : Nat) : Bool :=
  decide (dwChildFineMinRs ≤ fineRs) && decide (fineRs ≤ dwChildFineMaxRs)

theorem dw_numbers_exact :
    dwMinEmploymentAge = 16 ∧ dwLetterTransitionDays = 60 ∧ dwMinFreeHoursPerDay = 12 ∧
    dwMaxDutySpanHours = 12 ∧ dwMinRestHoursInFullSpan = 3 ∧
    dwBreaklessCompensationMultiplierAsPrinted = 90 ∧ dwMaxOrdinaryWorkDaysPerWeek = 6 ∧
    dwSeventhDayPayMultiplier = 2 ∧ dwSevenDayAggregateHours = 30 ∧
    dwSevenDayDailyCapHours = 6 ∧ dwWeeklyHolidayDays = 1 ∧ dwSickLeaveDaysPerYear = 8 ∧
    dwSickLeaveAccumulationCap = 16 ∧ dwFestivalHolidayDays = 10 ∧
    dwMaternityLeaveWeeks = 6 ∧ dwLeaveWageAveragingMonths = 3 ∧
    dwLeavePrepaymentMinDays = 4 ∧ dwMaternityBenefitWeeks = 6 ∧
    dwAccidentIncapacityHours = 48 ∧ dwTerminationNoticeMonths = 1 ∧
    dwInLieuAveragingMonths = 3 ∧ dwPropertyRestorationFineCapRs = 10000 ∧
    dwWagePaymentDays = 5 ∧ dwMaxWagePeriodMonths = 1 ∧ dwFinalWagesWorkingDays = 2 ∧
    dwBelowMinWageFineCapRs = 10000 ∧ dwVexatiousClaimPenaltyCapRs = 5000 ∧
    dwWageAppealDays = 30 ∧ dwEmployerAppealThresholdRs = 20000 ∧
    dwDisputePresentationDays = 30 ∧ dwAwardAppealDays = 30 ∧
    dwChildImprisonmentAgeBelow = 12 ∧ dwChildImprisonmentMaxMonths = 1 ∧
    dwChildFineMinRs = 10000 ∧ dwChildFineMaxRs = 50000 ∧ dwObstructionFineCapRs = 10000 := by
  decide +kernel

/-- **Active-work ceiling on a full uncompensated 12-hour span (s. 5(5)):** at most 9 hours of
active work (12 − 3). -/
theorem dw_full_span_active_work_at_most_nine {rest active : Nat}
    (h : dwDailyScheduleCompliant 12 rest false = true) (hsplit : active + rest = 12) :
    active ≤ 9 := by
  have hrest : 3 ≤ rest := of_decide_eq_true (z_and_right (z_and_left h))
  have h2 : active + 3 ≤ active + rest := Nat.add_le_add_left hrest active
  rw [hsplit] at h2
  exact z_le_of_add_le_add_right (h2 : active + 3 ≤ 9 + 3)

theorem dw_daily_schedule_examples :
    dwDailyScheduleCompliant 12 3 false = true ∧
    dwDailyScheduleCompliant 12 2 false = false ∧
    dwDailyScheduleCompliant 12 0 true = true ∧
    dwDailyScheduleCompliant 12 1 true = false ∧
    dwDailyScheduleCompliant 12 2 true = false ∧
    dwDailyScheduleCompliant 13 3 false = false ∧
    dwDailyScheduleCompliant 8 0 false = true := by
  decide +kernel

/-- **Weekly rest (ss. 5(6), 6(1)):** six days always permitted; a seventh passes the consent gate
only by agreement and is lawful only if also paid at double rate; eight never. -/
theorem dw_weekly_days :
    dwWeeklyDaysPermitted 6 false = true ∧ dwWeeklyDaysPermitted 7 false = false ∧
    dwWeeklyDaysPermitted 7 true = true ∧ dwWeeklyDaysPermitted 8 true = false ∧
    dwSeventhDayLawful true 1000 2000 = true ∧ dwSeventhDayLawful true 1000 1999 = false ∧
    dwSeventhDayLawful false 1000 3000 = false ∧
    dwMaxOrdinaryWorkDaysPerWeek + dwWeeklyHolidayDays = 7 := by
  decide +kernel

/-- **Seven-consecutive-day rule (s. 5(7), editorial 30-hour-aggregate reading of the printed
"30 hours in a workday"):** the 30-hour aggregate binds before the 6-hour daily cap
(7 × 6 = 42 > 30). -/
theorem dw_seven_day_aggregate_binds :
    dwSevenDayAggregateHours < 7 * dwSevenDayDailyCapHours ∧
    dwSevenConsecutiveDaysPermitted 30 6 = true ∧
    dwSevenConsecutiveDaysPermitted 42 6 = false ∧
    dwSevenConsecutiveDaysPermitted 28 7 = false := by
  decide +kernel

/-- **Sick-leave accumulation cap (s. 6(2)):** the carried balance never exceeds 16 days. -/
theorem dw_sick_leave_capped (unused : Nat) : dwSickLeaveNextBalance unused ≤ 16 :=
  z_min_le_right _ _

theorem dw_sick_leave_examples :
    dwSickLeaveNextBalance 0 = 8 ∧ dwSickLeaveNextBalance 8 = 16 ∧
    dwSickLeaveNextBalance 16 = 16 ∧ dwSickLeaveNextBalance 5 = 13 := by
  decide +kernel

/-- **Maternity parity (ss. 6(4), 9):** 6 weeks' leave = 6 weeks' minimum benefit = 42 days; the
benefit must also be at least the notified minimum wage (both floors apply). -/
theorem dw_maternity_parity :
    dwMaternityLeaveWeeks = dwMaternityBenefitWeeks ∧ dwMaternityLeaveWeeks * 7 = 42 ∧
    dwMaternityBenefitCompliant 60000 60000 50000 = true ∧
    dwMaternityBenefitCompliant 40000 40000 50000 = false ∧
    dwMaternityBenefitCompliant 50000 60000 50000 = false := by
  decide +kernel

/-- **Nominal annual paid non-maternity leave entitlements (s. 6):** 8 sick + 10 festival + 52
weekly holidays = 70 in a 52-week year. This is a sum of nominal entitlements, not a guarantee
of 70 distinct days off: festival holidays may fall on weekly holidays, sick leave is used only
when sick (and carries over up to the 16-day cap), and a year has 52 weeks plus one or two days. -/
theorem dw_annual_paid_leave_total :
    dwSickLeaveDaysPerYear + dwFestivalHolidayDays + 52 * dwWeeklyHolidayDays = 70 := by
  decide +kernel

/-- **Termination, in-lieu pay, leave prepayment, accident notice and wage-payment examples:**
written notice or in-lieu pay suffices; the floored average of 100 + 100 + 101 is 100 (exact
average 100.33), so Rs. 100 is *not* an exact sufficient payment but Rs. 101 is; the s. 12
duty is triggered at exactly 48 hours (but not 47), by death, or by a prescribed-nature
accident. -/
theorem dw_termination_and_payment_examples :
    dwTerminationLawful 1 0 = true ∧ dwTerminationLawful 0 1 = true ∧
    dwTerminationLawful 0 0 = false ∧
    dwInLieuPay 30000 36000 33000 = 33000 ∧
    dwInLieuPay 100 100 101 = 100 ∧
    dwInLieuPaymentSufficient 100 100 100 101 = false ∧
    dwInLieuPaymentSufficient 101 100 100 101 = true ∧
    dwLeavePrepaid 4 = true ∧ dwLeavePrepaid 3 = false ∧
    dwAccidentNoticeRequired false 48 false = true ∧
    dwAccidentNoticeRequired false 47 false = false ∧
    dwAccidentNoticeRequired false 0 true = true ∧
    dwAccidentNoticeRequired true 0 false = true ∧
    withinClock 5 dwWagePaymentDays = true ∧ withinClock 6 dwWagePaymentDays = false := by
  decide +kernel

/-- **Employer's wage appeal threshold (s. 19(5)(a)):** no appeal at exactly Rs. 20,000;
an appeal lies at Rs. 20,001 only with the deposit certificate. -/
theorem dw_employer_appeal_threshold :
    dwEmployerAppealLies 20000 true = false ∧ dwEmployerAppealLies 20001 true = true ∧
    dwEmployerAppealLies 20001 false = false := by
  decide +kernel

/-- **General penalty escalation (s. 29(1)):** Rs. 5,000 first offence; Rs. 10,000 for any
second or subsequent offence (the ceiling doubles). -/
theorem dw_general_fine_escalation (priorConvictions : Nat) :
    dwGeneralFineCapRs 0 = 5000 ∧ dwGeneralFineCapRs (priorConvictions + 1) = 10000 ∧
    2 * dwGeneralFineCapRs 0 = dwGeneralFineCapRs (priorConvictions + 1) :=
  ⟨rfl, rfl, rfl⟩

/-- **Child-employment offence tracks the minimum age (ss. 3, 29(2)):** the s. 29(2) fine band's
age limb applies exactly when the child is below the s. 3 minimum employment age (liability still
requires a proved, knowing contravention — `dw_child_offence_gates`). -/
theorem dw_child_fine_band_iff_underage (age : Nat) :
    dwChildFineBandApplies age = !dwEmploymentAgePermitted age := by
  dsimp only [dwChildFineBandApplies, dwEmploymentAgePermitted]
  by_cases h : dwMinEmploymentAge ≤ age
  · rw [decide_eq_false (Nat.not_lt_of_ge h), decide_eq_true h]
    rfl
  · rw [decide_eq_true (Nat.lt_of_not_ge h), decide_eq_false h]
    rfl

/-- **Under-12 imprisonment exposure implies the under-16 fine band.** -/
theorem dw_imprisonment_implies_fine_band {age : Nat}
    (h : dwChildImprisonmentExposure age = true) : dwChildFineBandApplies age = true :=
  decide_eq_true (Nat.lt_trans (of_decide_eq_true h) (by decide : 12 < 16))

theorem dw_child_penalty_examples :
    dwChildImprisonmentExposure 11 = true ∧ dwChildImprisonmentExposure 12 = false ∧
    dwChildFineBandApplies 15 = true ∧ dwChildFineBandApplies 16 = false ∧
    dwChildFineLawful 9999 = false ∧ dwChildFineLawful 10000 = true ∧
    dwChildFineLawful 50000 = true ∧ dwChildFineLawful 50001 = false := by
  decide +kernel

/-! ## Cross-Act comparisons -/

/-- **Protective age ladder:** DW imprisonment threshold (under 12) < DW minimum employment
age (16) < trafficking child threshold (under 18) < senior-citizen age (60). -/
theorem protection_age_ladder :
    dwChildImprisonmentAgeBelow < dwMinEmploymentAge ∧
    dwMinEmploymentAge < tipChildAgeBelow ∧
    tipChildAgeBelow < seniorCitizenAge := by
  decide +kernel

/-- **A 16- or 17-year-old domestic worker** may lawfully be employed under the DW Act yet is
still a "child" under the Trafficking Act. -/
theorem dw_tip_age_overlap :
    dwEmploymentAgePermitted 16 = true ∧ tipIsChild 16 = true ∧
    dwEmploymentAgePermitted 17 = true ∧ tipIsChild 17 = true := by
  decide +kernel

/-- **Uniform 30-day review/representation clocks:** WPR representation to the President,
torture appeal filing and decision, DW dispute presentation, DW award appeal, DW wage appeal,
and the Journalists Commission vacancy-filling clock are all 30 days. -/
theorem thirty_day_clocks_uniform :
    wprRepresentationDays = 30 ∧ tortureAppealFilingDays = 30 ∧
    tortureAppealDecisionDays = 30 ∧ dwDisputePresentationDays = 30 ∧
    dwAwardAppealDays = 30 ∧ dwWageAppealDays = 30 ∧ jpVacancyFillDays = 30 := by
  decide +kernel

/-- **Short-clock ladder:** torture protection order (3 days) < WPR compliance report (7) =
torture departmental enquiry (7) < journalists' complaint (14) = senior grievance decision
(2 weeks) < WPR DC report (15) = senior appeal (15) < torture trial (21). -/
theorem short_clock_ladder :
    tortureProtectionOrderDays < wprComplianceReportDays ∧
    wprComplianceReportDays = tortureDeptEnquiryDays ∧
    tortureDeptEnquiryDays < jpComplaintDays ∧
    jpComplaintDays = seniorGrievanceDecisionDays ∧
    seniorGrievanceDecisionDays < wprDcReportDays ∧
    wprDcReportDays = seniorAppealDays ∧
    seniorAppealDays < tortureTrialDays := by
  decide +kernel

/-- **Trafficking vs. migrant smuggling:** the trafficking aggravated *floor* (14 years) equals
the smuggling aggravated *ceiling* (14 years) and doubles the smuggling aggravated floor (7);
but smuggling's base fine ceiling (Rs. 10M) is 10× trafficking's (Rs. 1M); both Acts define an
organized criminal group as 2 or more persons. -/
theorem trafficking_vs_smuggling :
    tipAggravatedBand.minYears = somAggravatedBand.maxYears.getD 0 ∧
    tipAggravatedBand.minYears = 2 * somAggravatedBand.minYears ∧
    (somBaseBand .smuggling).maxFineRs = 10 * tipBaseBand.maxFineRs ∧
    tipOrganizedGroupMinPersons = somOrganizedGroupMinPersons := by
  decide +kernel

/-- **Removal-of-difficulties sunsets:** Journalists Act 1 year < Torture Act 2 years =
Senior Citizens Act 2 years. -/
theorem removal_of_difficulties_sunsets :
    jpRemovalOfDifficultiesYears < tortureRemovalOfDifficultiesYears ∧
    tortureRemovalOfDifficultiesYears = seniorRemovalOfDifficultiesYears := by
  decide +kernel

end Statutes.ProtectionAndRights
