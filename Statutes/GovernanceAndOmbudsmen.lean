import Statutes.Source

/-! # Governance, public finance, civil service, and federal ombudsmen

Formalization of exact statutory governance ratios, terms, quorums, voting rules,
retirement ages, fiscal clocks, and ombudsman limitation/appeal deadlines across
six federal public-administration statutes, verified directly against the official
primary-source PDFs in `src-data/pdfs/`:

1. **State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)**
   (updated to Act XII of 2024) — 50% ownership test, 5-year policy cycle, 3-year
   business plan and statement of corporate intent, BPS-21 Finance nominee on Board
   Nominations Committee, age-18 independent director floor, strict majority-independent
   board, 5-SOE simultaneous directorship cap, 9-year / 2-consecutive-term / 3-year
   cooling-off rules, Chair/CEO separation, financially literate independent-majority
   Audit Committee excluding Board Chair and CEO, 2-month meeting cadence, ordinary majority (with
   Chair's casting vote) vs three-fourths reserved-matter supermajority requiring the
   Government nominee's vote, 10-year record retention, 3-year IFRS transition,
   reporting clocks (4 / 1 / 2 months, 2 weeks, 15 days, 10 working days), and 1-month
   PSO proposal response.
2. **Public Finance Management Act, 2019 (V of 2019, s. 18)**
   (updated to Finance Act, 2024) — rolling 3-year medium-term horizon, prohibition on
   cross-demand or charged/voted re-appropriation, default fiscal-year deadline chain
   (Feb 28 mid-year review < May 10 Budget Strategy Paper < May 31 re-appropriation
   and surrender of savings < Jun 30 financial-year lapse; the May dates are extendable
   under ss. 3(3), 11, and 12), 5-year impact assessment (on or after completion) for
   projects above the Planning Commission cost threshold, 18-month Chief Internal Auditor creation and 5-member Internal Audit
   Policy Board, 24-month pay/pension framework, 6-month year-end performance report
   and budget manual, 3-month public-entity accounts and 1-month parliamentary laying,
   and 90-day non-tax revenue arrears referral to Commissioner (Inland Revenue).
3. **Civil Servants Act, 1973 (LXXI of 1973)**
   (updated to Act XX of 2025 & Act LIII of 2026) — probation left to rules with
   mandatory character/antecedent verification, BPS-20 / BPS-21 senior promotion feeder
   grades and FPSC Selection Board gate, 14-day temporary/ad-hoc termination notice (or
   pay in lieu) and lien protection on probation, s. 13 retirement (20 years qualifying service with
   s. 13(2) due-process bar vs 60th year superannuation), 2-year / LPR post-retirement
   private employment approval, BS-17 digital asset declaration with FBR, 2/3
   compassionate allowance cap, 1-month anticipatory pension trigger, 3rd-month
   provident fund statement, and default 30-day appeal/review (from order date, where
   rules provide one and prescribe no other period) vs 30-day representation (from
   communication date, only where no appeal/review exists and never on fitness/promotion).
4. **Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)**
   (original Order text as updated to Ord. LXXII of 2002; the overriding 2013 Act is
   formalized separately in item 6) — single non-renewable 4-year term, 2-year
   post-office cooling-off, 30/90-day SJC removal evidentiary hearing clocks, 3-month
   complaint limitation (Art. 10(3)), 30-day agency notice reply, case-by-case
   implementation period, 30-day disciplinary reference report, 30-day Supreme Court
   contempt appeal, 3-month calendar-year annual report, 30-day representation to the
   President (Art. 32), and 10-day postal vs 0-day newspaper deemed service.
5. **Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)**
   (original Ordinance text; overriding 2013 Act formalized separately in item 6) —
   matching 4-year non-renewable term, 2-year cooling-off, 30/90-day SJC clocks,
   30-day reply/reference/contempt/representation clocks, 3-month annual report, and
   10/0-day deemed service, alongside the three divergences of the original texts from
   Wafaqi Mohtasib: 6-month complaint limitation (s. 10(3), double Wafaqi Mohtasib's 3
   months), 60-day clock for communicating a maladministration finding to the Revenue
   Division (s. 11(1)), and 30-day implementation clock running from communication to the
   concerned Tax Employee (s. 12(2)).
6. **Federal Ombudsmen Institutional Reforms Act, 2013 (XIV of 2013)** — overriding overlay
   on every "relevant legislation" listed in s. 2(c) (including the 1983 Order and the 2000
   Ordinance): 4-year non-extendable term with holdover until the successor enters upon
   office (s. 3), 15-day agency written comments extendable once by 7 days (s. 9(1),
   `15 + 7 = 22`), uniform 60-day complaint disposal (s. 9(5)), 30-day representation to
   the President with 60-day suspension and 90-day decision (s. 14), and overriding effect
   to the extent of inconsistency (s. 24).

Sections 4 and 5 formalize the original 1983 Order and 2000 Ordinance texts; section 6
formalizes the 2013 Act and how it overlays both. Every timeliness predicate carries a
chronological lower bound (`triggerDay ≤ actionDay`), so an action dated before its own
statutory trigger is never reported as timely.

Every formalized rule sits immediately below its verbatim `StatutoryText`. Every
public theorem is kernel-checked with zero axioms. -/

namespace Statutes.GovernanceAndOmbudsmen

private def soePdf : String :=
  "pdfs/administrator7d647915d9ac2e727b54f495d7933648-e3b9291b7379.pdf"

private def pfmPdf : String :=
  "pdfs/administrator287b29e01482380bde4a180b1fb33651-a00940ef7daa.pdf"

private def csaPdf : String :=
  "pdfs/administrator09f6f0996bae74d218dd6d1ecedd0318-753c7d092927.pdf"

private def wafaqiPdf : String :=
  "pdfs/administrator012621ac4e2ae2f63a4871b5325c9e60-7b889de925bb.pdf"

private def ftoPdf : String :=
  "pdfs/administratorf1aa61c341a174c3b06720c7c374b527-748644b29427.pdf"

private def reformPdf : String :=
  "pdfs/administrator16c9a44f416f5f1994dd678707b8d0c3-c615be04e03d.pdf"

/-! ### Private zero-axiom arithmetic and Boolean helpers -/

private theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

/-- A day `x` inside the closed window `[lo, hi]` passes the two-sided timeliness test. -/
private theorem z_window_true {lo x hi : Nat} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    (decide (lo ≤ x) && decide (x ≤ hi)) = true := by
  rw [decide_eq_true h1, decide_eq_true h2]
  rfl

/-- A day `x` strictly after the window's upper bound fails the timeliness test. -/
private theorem z_window_late {lo x hi : Nat} (h : hi < x) :
    (decide (lo ≤ x) && decide (x ≤ hi)) = false := by
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  cases decide (lo ≤ x) <;> rfl

/-- A day `x` strictly before the window's chronological anchor fails the timeliness test. -/
private theorem z_window_early {lo x hi : Nat} (h : x < lo) :
    (decide (lo ≤ x) && decide (x ≤ hi)) = false := by
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

/-- Both bounds recovered from a passed two-sided timeliness test. -/
private theorem z_window_bounds {lo x hi : Nat}
    (h : (decide (lo ≤ x) && decide (x ≤ hi)) = true) : lo ≤ x ∧ x ≤ hi :=
  ⟨of_decide_eq_true (z_and_left h), of_decide_eq_true (z_and_right h)⟩

private theorem z_lt_of_mul_lt_mul_left {a b k : Nat} (h : k * a < k * b) : a < b := by
  by_cases hab : b ≤ a
  · exact absurd (Nat.mul_le_mul_left k hab) (Nat.not_le_of_gt h)
  · exact Nat.lt_of_not_ge hab

private theorem z_two_mul (n : Nat) : 2 * n = n + n := by
  rw [Nat.succ_mul 1 n, Nat.one_mul]

private theorem z_four_mul (n : Nat) : 4 * n = 2 * (2 * n) :=
  z_mul_assoc 2 2 n

private theorem z_div_go2_bounds :
    ∀ f a (ha : a < f),
      2 * Nat.div.go 2 (Nat.zero_lt_succ 1) f a ha ≤ a ∧
      a < 2 * (Nat.div.go 2 (Nat.zero_lt_succ 1) f a ha + 1) := by
  intro f
  induction f with
  | zero => intro a ha; exact absurd ha (Nat.not_lt_zero a)
  | succ f ih =>
    intro a ha
    change 2 * (if h : 2 ≤ a then Nat.div.go 2 (Nat.zero_lt_succ 1) f (a - 2) _ + 1 else 0) ≤ a ∧
           a < 2 * ((if h : 2 ≤ a then Nat.div.go 2 (Nat.zero_lt_succ 1) f (a - 2) _ + 1 else 0) + 1)
    by_cases h2a : 2 ≤ a
    · rw [dif_pos h2a]
      have hsub : a - 2 + 2 = a := z_sub_add_cancel h2a
      have ha' : a - 2 < f := by
        have hlt1 : a - 2 + 1 < a - 2 + 2 := Nat.lt_succ_self (a - 2 + 1)
        have hlt2 : a - 2 + 1 < f + 1 := Nat.lt_trans hlt1 (hsub ▸ ha)
        exact Nat.lt_of_succ_lt_succ hlt2
      have hih := ih (a - 2) ha'
      constructor
      · rw [Nat.mul_add, Nat.mul_one]
        have h1 : 2 * Nat.div.go 2 (Nat.zero_lt_succ 1) f (a - 2) ha' + 2 ≤ a - 2 + 2 :=
          Nat.add_le_add_right hih.1 2
        rw [hsub] at h1
        exact h1
      · have h1 : a - 2 + 2 < 2 * (Nat.div.go 2 (Nat.zero_lt_succ 1) f (a - 2) ha' + 1) + 2 :=
          Nat.add_lt_add_right hih.2 2
        rw [hsub] at h1
        rw [Nat.mul_add 2 (Nat.div.go 2 (Nat.zero_lt_succ 1) f (a - 2) ha' + 1) 1, Nat.mul_one]
        exact h1
    · rw [dif_neg h2a]
      exact ⟨Nat.zero_le a, Nat.lt_of_not_ge h2a⟩

private theorem z_div2_bounds (n : Nat) :
    2 * (n / 2) ≤ n ∧ n < 2 * (n / 2 + 1) := by
  change 2 * n.div 2 ≤ n ∧ n < 2 * (n.div 2 + 1)
  rw [Nat.div.eq_def n 2, dif_pos (Nat.zero_lt_succ 1)]
  exact z_div_go2_bounds (n + 1) n (Nat.lt_succ_self n)

private theorem z_div2_succ_le {n : Nat} (hn : 0 < n) : n / 2 + 1 ≤ n := by
  have hle : 2 * (n / 2) ≤ n := (z_div2_bounds n).1
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    cases m with
    | zero => exact Nat.le_refl 1
    | succ k =>
      have hpos : 0 < (k + 2) / 2 := by
        have hlt : k + 2 < 2 * ((k + 2) / 2 + 1) := (z_div2_bounds (k + 2)).2
        cases hq : (k + 2) / 2 with
        | zero =>
          rw [hq] at hlt
          exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 2 k))
        | succ q => exact Nat.zero_lt_succ q
      rw [z_two_mul] at hle
      exact Nat.le_trans (Nat.add_le_add_left hpos _) hle

/-! ## 1. State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)

All provisions verified against the official PDF (updated to Act No. XII of 2024;
RGN Date 09-09-2024). Note: section 10(2)(c) and section 10(3A) (inserted by Act XII
of 2024) empower the Board Nominations Committee to evaluate ex-officio and independent
directors, without fixing a statutory numeric evaluation interval in the Act itself. -/

def soeOwnershipThresholdText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 2(j)(i)"
    pdfFile := soePdf
    pdfPage := 6
    verbatim := "(i) in the case of a company, an entity in which the Federal Government directly or indirectly holds fifty percent or more shareholding;" }

/-- Section 2(j)(i): a company is owned by the Federal Government when the Federal
Government holds at least 50% of total shares (`0 < totalShares ∧ totalShares ≤ 2 * govShares`),
compared exactly without rounding. -/
def soeGovOwnedCompany (govShares totalShares : Nat) : Bool :=
  decide (0 < totalShares) && decide (govShares ≤ totalShares) &&
    decide (totalShares ≤ 2 * govShares)

def soePolicyReviewText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 4(1) and first proviso"
    pdfFile := soePdf
    pdfPage := 7
    verbatim := "The Federal Government shall, at least once in every five years, prepare and prescribe a state-owned enterprise ownership and management policy for giving effect to the objectives of this Act | Provided that the first policy to be developed under this Act shall be notified no later than one year from the coming into effect of this Act:" }

/-- Section 4(1): ownership and management policy review cycle (at least once every 5 years). -/
def soePolicyReviewMaxYears : Nat := 5

/-- Section 4(1), first proviso: first ownership policy notified within 1 year of commencement. -/
def soeFirstPolicyMaxYears : Nat := 1

def soeBusinessPlanText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 8(1)"
    pdfFile := soePdf
    pdfPage := 11
    verbatim := "The Board of every state-owned enterprise shall, prior to the commencement of each financial year, adopt a business plan in respect of the following three financial years which shall contain information about the operations, strategic direction, and financial and non-financial performance measures of the state-owned enterprise and demonstrates how the state-owned enterprise shall achieve its primary objective:" }

/-- Section 8(1): annual business plan covers the following 3 financial years. -/
def soeBusinessPlanYears : Nat := 3

def soeCorporateIntentText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 8(4)"
    pdfFile := soePdf
    pdfPage := 12
    verbatim := "The board of every state-owned enterprise shall at the start of each financial year, adopt and cause to have published a statement of corporate intent for the state-owned enterprise or the group comprising the state-owned enterprise and its subsidiaries (if any), in respect of that year and the following two financial years in the manner and form set out in Schedule-III." }

/-- Section 8(4): statement of corporate intent covers the current year plus the following 2
financial years (`1 + 2 = 3` financial years). -/
def soeCorporateIntentYears : Nat := 1 + 2

def soeNominationsCommitteeText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 10(1)"
    pdfFile := soePdf
    pdfPage := 12
    verbatim := "There shall be a Board Nominations Committee comprising- (a) the Minister in Charge to which the business of the state-owned enterprise has been allocated under the Rules of Business, 1973, who shall also be the Chair of the Committee: | (b) the Secretary of the Division to which the business of the state-owned enterprise has been allocated under the Rules of Business, 1973; and (c) the Secretary of the Finance Division or his nominee of at least BPS 21." }

/-- Section 10(1): three statutory members on the Board Nominations Committee. -/
def soeNominationsCommitteeSize : Nat := 3

/-- Section 10(1)(c): minimum Basic Pay Scale (BPS 21) for the Finance Secretary's nominee. -/
def soeFinanceNomineeMinBps : Nat := 21

/-- Section 10(1)(c): eligibility check for the Finance Division Secretary's nominee. -/
def soeFinanceNomineeEligible (bps : Nat) : Bool :=
  decide (soeFinanceNomineeMinBps ≤ bps)

def soeIndependentMinAgeText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 11(a)"
    pdfFile := soePdf
    pdfPage := 13
    verbatim := "The following persons shall not be appointed or continue to hold office as an independent director, namely: (a) a person who is under eighteen years of age;" }

/-- Section 11(a): minimum age for an independent director (disqualified if under 18). -/
def soeIndependentDirectorMinAge : Nat := 18

/-- Section 11(a): age eligibility for appointment as an independent director. -/
def soeIndependentAgeEligible (ageYears : Nat) : Bool :=
  decide (soeIndependentDirectorMinAge ≤ ageYears)

def soeBoardMajorityText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 12(2)"
    pdfFile := soePdf
    pdfPage := 13
    verbatim := "(2) The majority of the board shall consist of independent directors." }

/-- Section 12(2): strict majority of the Board must be independent directors
(`totalDirectors < 2 * independentDirectors`, with `0 < totalDirectors` and
`independentDirectors ≤ totalDirectors`). -/
def soeBoardMajorityIndependent (independentDirectors totalDirectors : Nat) : Bool :=
  decide (0 < totalDirectors) && decide (independentDirectors ≤ totalDirectors) &&
    decide (totalDirectors < 2 * independentDirectors)

/-- Exact minimum number of independent directors needed for a strict majority of `totalDirectors`. -/
def soeMinIndependentDirectors (totalDirectors : Nat) : Nat :=
  totalDirectors / 2 + 1

def soeMaxSimultaneousBoardsText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 12(3)"
    pdfFile := soePdf
    pdfPage := 13
    verbatim := "(3) No person shall be appointed or nominated as a director of more than five state-owned enterprises simultaneously, including their subsidiaries." }

/-- Section 12(3): ceiling on simultaneous SOE directorships (including subsidiaries). -/
def soeMaxSimultaneousBoards : Nat := 5

/-- Section 12(3): simultaneous directorship cap check (`≤ 5`). -/
def soeDirectorshipCountPermitted (simultaneousBoards : Nat) : Bool :=
  decide (simultaneousBoards ≤ soeMaxSimultaneousBoards)

def soeIndependentTermLimitsText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 12(4)"
    pdfFile := soePdf
    pdfPage := 14
    verbatim := "(4) An independent member shall not serve for more than nine years on a Board, and shall not be appointed to the same Board after two consecutive terms unless a period of three years has lapsed." }

/-- Section 12(4): cumulative cap on an independent member's service on a Board (9 years). -/
def soeIndependentMaxTotalYears : Nat := 9

/-- Section 12(4): maximum consecutive terms before the mandatory cooling-off period (2). -/
def soeIndependentMaxConsecutiveTerms : Nat := 2

/-- Section 12(4): cooling-off period required before re-appointment to the same Board
after two consecutive terms (3 years). -/
def soeIndependentCoolingOffYears : Nat := 3

/-- Section 12(4): whether an independent member satisfies the cumulative year cap (`≤ 9`)
and, if they have already served `≥ 2` consecutive terms on the same Board, the 3-year
cooling-off period (`3 ≤ yearsSinceLastTerm`). -/
def soeIndependentTenurePermitted
    (totalYearsWithNewTerm consecutiveTermsCompleted yearsSinceLastTerm : Nat) : Bool :=
  decide (totalYearsWithNewTerm ≤ soeIndependentMaxTotalYears) &&
    (decide (consecutiveTermsCompleted < soeIndependentMaxConsecutiveTerms) ||
      decide (soeIndependentCoolingOffYears ≤ yearsSinceLastTerm))

def soeChairCeoSeparationText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 15(1)"
    pdfFile := soePdf
    pdfPage := 15
    verbatim := "No person can hold office as chairman and chief executive of a state-owned enterprise simultaneously, and the office of the chairman shall be separate and his responsibilities distinct, from those of the chief executive officer." }

/-- Section 15(1): mandatory separation of Board Chairman and Chief Executive Officer. -/
def soeChairCeoSeparationOk (holdsChairman holdsCeo : Bool) : Bool :=
  !(holdsChairman && holdsCeo)

def soeExistingInstructionsText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 17(1)"
    pdfFile := soePdf
    pdfPage := 15
    verbatim := "no administrative or standing instructions by any Division of the Federal Government shall be applicable to any state-owned enterprises unless prior approval of the Federal Government has been obtained and any such instructions already in field at the time of coming into effect of this Act shall require Federal Government ratification within a period of six months, failing which they shall be deemed to be rescinded." }

/-- Section 17(1): ratification window (6 months) for pre-existing standing instructions. -/
def soeExistingInstructionsRatificationMonths : Nat := 6

def soeCeoContractTransitionText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 18(1), proviso"
    pdfFile := soePdf
    pdfPage := 16
    verbatim := "Provided that the Board or the concerned authority shall bring their existing arrangements with the the appointment of chief executive officers in line with this provision within one year of coming into effect of this law." }

/-- Section 18(1), proviso: 1-year transition clock to align existing CEO appointments with
performance-based contracts. -/
def soeCeoContractTransitionYears : Nat := 1

def soeAuditCommitteeText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 21(1) and proviso"
    pdfFile := soePdf
    pdfPage := 16
    verbatim := "The Board of a state-owned enterprise shall establish an audit committee, whose members shall be financially literate and majority of them, including its chairman, shall be independent directors: Provided that the Chairman of the Board and the Chief Executive Officer of the state-owned enterprise shall not be members of the audit committee." }

/-- Section 21(1) (PDF p. 16): Audit Committee validity check — every member is financially
literate (`allFinanciallyLiterate = true`; "whose members shall be financially literate"),
a strict majority of members are independent directors, the Committee chairman is
independent, and neither the Board Chairman nor the CEO is a member. Financial literacy is
a caller-supplied finding about all members; the model does not grade it. -/
def soeAuditCommitteeValid
    (independentMembers totalMembers : Nat)
    (allFinanciallyLiterate committeeChairIsIndependent boardChairIsMember ceoIsMember : Bool) :
    Bool :=
  soeBoardMajorityIndependent independentMembers totalMembers &&
    allFinanciallyLiterate && committeeChairIsIndependent &&
    !boardChairIsMember && !ceoIsMember

def soeBoardMeetingFreqText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 22(1)(a)"
    pdfFile := soePdf
    pdfPage := 17
    verbatim := "The Board of a company shall meet-- (a) at least once in every two months;" }

/-- Section 22(1)(a): maximum interval between Board meetings (at least once every 2 months). -/
def soeBoardMeetingMaxIntervalMonths : Nat := 2

def soeBoardVotingText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 22(2)–(3)"
    pdfFile := soePdf
    pdfPage := 17
    verbatim := "(2) Notwithstanding anything contained in any other law for the time being in force, decisions of the Board shall be taken by majority, however the following decisions shall require a decision by three-fourth majority, which shall include the vote of the nominee director representing the Federal or Provincial Government, namely | (a) appointment and removal of chief executive officer of the state-owned enterprise; (b) approval of the statement of corporate intent and business plan; (c) proposals for sale of sizeable assets; (d) annual budget statement approval; and (e) sale of assets of the company. (3) The Chairman of the Board shall in case of equal number of votes, have a casting vote." }

/-- Section 22(2)–(3): ordinary Board decision passes by strict majority (`votesAgainst < votesFor`),
or on equal votes (`0 < votesFor ∧ votesFor = votesAgainst`) if the Chairman exercises the
casting vote in favour.

Modeling conventions (not statutory text): s. 22(2) says only that decisions "shall be taken
by majority" and does not name the denominator (directors voting, directors present, or the
whole Board). This predicate compares votes cast for and against, so abstentions and
absences are outside the count. The non-empty-vote guard `0 < votesFor + votesAgainst` is
likewise a convention: s. 22(3) speaks of an "equal number of votes" and is silent on a
vote in which nobody votes. Quorum is not modeled. -/
def soeOrdinaryDecisionPasses (votesFor votesAgainst : Nat) (chairCastingVoteFor : Bool) : Bool :=
  decide (0 < votesFor + votesAgainst) &&
    (decide (votesAgainst < votesFor) ||
      (decide (votesFor = votesAgainst) && chairCastingVoteFor))

/-- Section 22(2)(a)–(e): reserved-matter Board decision requires a three-fourths majority
(`3 * totalVotes ≤ 4 * votesFor` with `0 < totalVotes ∧ votesFor ≤ totalVotes`) AND must
include the vote of the nominee director representing the Federal or Provincial Government.

Modeling conventions (not statutory text): s. 22(2) does not say whether "three-fourth
majority" is measured against votes cast, directors present, or the total membership of
the Board, so `totalVotes` is the caller-supplied denominator under whichever reading
applies. The guard `0 < totalVotes` is a non-empty-vote convention the Act does not state. -/
def soeReservedDecisionPasses
    (votesFor totalVotes : Nat) (govNomineeVotedFor : Bool) : Bool :=
  decide (0 < totalVotes) && decide (votesFor ≤ totalVotes) &&
    decide (3 * totalVotes ≤ 4 * votesFor) && govNomineeVotedFor

def soeRecordRetentionText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 24(2)(a)"
    pdfFile := soePdf
    pdfPage := 18
    verbatim := "(a) shall be kept for at least ten years after the dates of the transactions to which they relate;" }

/-- Section 24(2)(a): minimum retention period for written financial records (10 years). -/
def soeFinancialRecordsMinYears : Nat := 10

def soeIfrsTransitionText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 25(2), proviso"
    pdfFile := soePdf
    pdfPage := 18
    verbatim := "Provided that where a state-owned enterprise is not following the International Financial Reporting Standards at the time of coming into effect of this Act, the Board shall ensure compliance with this provision within a period of three years from coming into effect of this Act." }

/-- Section 25(2), proviso: transition window for IFRS compliance (3 years). -/
def soeIfrsTransitionYears : Nat := 3

def soeAnnualReportText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 26(1)"
    pdfFile := soePdf
    pdfPage := 19
    verbatim := "A state-owned enterprise must submit to the Federal Government a report on its operations and its subsidiaries for the financial year to which it relates, not later than four months after the end of that financial year in the form prescribed in Schedule-VI." }

/-- Section 26(1): annual report submission deadline after financial-year end (4 months). -/
def soeAnnualReportMaxMonths : Nat := 4

def soeAnnualSummaryText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 27(2)"
    pdfFile := soePdf
    pdfPage := 19
    verbatim := "The summary of the annual report must be published under sub-section (1) within one month after the report is submitted to the Federal Government" }

/-- Section 27(2): annual report summary publication deadline after submission (1 month). -/
def soeAnnualSummaryPublishMaxMonths : Nat := 1

def soeHalfYearlyReportText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 28(1)"
    pdfFile := soePdf
    pdfPage := 19
    verbatim := "A state-owned enterprise must submit to the Federal Government a half-yearly report of the operations of the state-owned enterprise for the first half of the financial year to which it relates not later than two months after the end of the first half of that financial year." }

/-- Section 28(1): half-yearly report submission deadline after first-half end (2 months). -/
def soeHalfYearlyReportMaxMonths : Nat := 2

def soeAssetChangeDisclosureText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 30(1)"
    pdfFile := soePdf
    pdfPage := 20
    verbatim := "The directors and senior management officers of a state-owned enterprise shall annually submit their assets and beneficially held investments and properties to the Board, and any changes thereon shall be reported to the Board within two weeks of such change," }

/-- Section 30(1): window for reporting changes in directors' / senior officers' assets (2 weeks). -/
def soeAssetChangeReportMaxWeeks : Nat := 2

/-- Section 30(1): two weeks expressed in calendar days (`2 * 7 = 14`). -/
def soeAssetChangeReportMaxDays : Nat := 2 * 7

def soeCmuPeriodicReportText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 31(3)"
    pdfFile := soePdf
    pdfPage := 21
    verbatim := "(3) The central monitoring unit shall issue periodic reports on the performance of the state-owned enterprises and matters listed in sub-section (2), which shall not be less than once every half year, in such form and manner as may be prescribed, and such reports shall be submitted to the Federal Government." }

/-- Section 31(3): Central Monitoring Unit periodic reporting cadence (at least once every
half year, i.e., maximum interval 6 months). -/
def soeCmuPeriodicReportMaxMonths : Nat := 6

def soeCmuDisclosuresText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 32(1) proviso and Section 32(3)"
    pdfFile := soePdf
    pdfPage := 21
    verbatim := "Provided that if there is any change or error in the particulars already submitted to the state-owned enterprise monitoring unit, it shall be updated or corrected as the case may be, within fifteen days of such change or knowledge of error. | (3) A state-owned enterprise must comply with a notice under sub-section (2) within ten working days after receiving it." }

/-- Section 32(1), proviso: update/correction of CMU particulars within 15 days. -/
def soeCmuCorrectionMaxDays : Nat := 15

/-- Section 32(3): compliance with a CMU written disclosure notice within 10 working days. -/
def soeCmuNoticeComplianceMaxWorkingDays : Nat := 10

def soeStatutoryConformityText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 36(4)"
    pdfFile := soePdf
    pdfPage := 23
    verbatim := "(4) Within one year of the coming into effect of this Act, the Federal Government shall, in the case of any inconsistency, initiate legislation to bring the laws of statutory state-owned enterprises in conformity with the provisions of this Act." }

/-- Section 36(4): 1-year deadline to initiate harmonizing legislation for statutory SOEs. -/
def soeStatutoryConformityMaxYears : Nat := 1

def soePsoResponseText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Schedule-II, clause 2"
    pdfFile := soePdf
    pdfPage := 24
    verbatim := "2. Within one month of receiving the written proposal from the Federal Government, the State-owned enterprise must respond to the notice in writing, stating, with reasons," }

/-- Schedule-II, cl. 2: deadline for written SOE response to a PSO proposal (1 month). -/
def soePsoResponseMaxMonths : Nat := 1

/-- **SOE s. 12(2) exact minimum independent-director threshold:** for every non-empty Board
of `n` directors, `n / 2 + 1` independent directors satisfies the statutory majority rule,
whereas `n / 2` independent directors fails it. -/
theorem soe_board_majority_exact_minimum (n : Nat) (hn : 0 < n) :
    soeBoardMajorityIndependent (soeMinIndependentDirectors n) n = true ∧
    soeBoardMajorityIndependent (n / 2) n = false := by
  have ⟨hle, hlt⟩ := z_div2_bounds n
  have hminLe : n / 2 + 1 ≤ n := z_div2_succ_le hn
  have hhalfLe : n / 2 ≤ n := Nat.le_trans (Nat.le_succ (n / 2)) hminLe
  have hnotLt : ¬ (n < 2 * (n / 2)) := Nat.not_lt_of_ge hle
  constructor
  · dsimp only [soeBoardMajorityIndependent, soeMinIndependentDirectors]
    rw [decide_eq_true hn, decide_eq_true hminLe, decide_eq_true hlt]
    rfl
  · dsimp only [soeBoardMajorityIndependent]
    rw [decide_eq_true hn, decide_eq_true hhalfLe, decide_eq_false hnotLt]
    rfl

/-- **SOE s. 12(2):** any compliant majority-independent Board strictly has more independent
directors than non-independent directors (`total - indep < indep`). -/
theorem soe_board_majority_implies_indep_gt_nonindep (indep total : Nat)
    (h : soeBoardMajorityIndependent indep total = true) :
    total - indep < indep := by
  dsimp only [soeBoardMajorityIndependent] at h
  have hle : indep ≤ total := of_decide_eq_true (z_and_right (z_and_left h))
  have hlt : total < 2 * indep := of_decide_eq_true (z_and_right h)
  rw [z_two_mul] at hlt
  have hcancel : total - indep + indep = total := z_sub_add_cancel hle
  rw [← hcancel] at hlt
  by_cases hge : indep ≤ total - indep
  · exact absurd (Nat.add_le_add_right hge indep) (Nat.not_le_of_gt hlt)
  · exact Nat.lt_of_not_ge hge

/-- **SOE s. 21(1) proviso:** neither the Board Chairman nor the CEO may sit on the Audit
Committee, regardless of how many independent directors serve on the committee and
regardless of the members' financial literacy. -/
theorem soe_audit_committee_excludes_board_chair_and_ceo
    (indep total : Nat) (literate chairIndep : Bool) :
    soeAuditCommitteeValid indep total literate chairIndep true false = false ∧
    soeAuditCommitteeValid indep total literate chairIndep false true = false ∧
    soeAuditCommitteeValid indep total literate chairIndep true true = false := by
  dsimp only [soeAuditCommitteeValid]
  cases soeBoardMajorityIndependent indep total <;> cases literate <;> cases chairIndep <;>
    decide +kernel

/-- **SOE s. 21(1) financial literacy (PDF p. 16):** an Audit Committee with any member who
is not financially literate (`allFinanciallyLiterate = false`) is invalid whatever its
independence profile; e.g. a 3-member committee with 2 independent members, an independent
chairman, and no Board Chairman or CEO is valid only when all members are financially
literate. -/
theorem soe_audit_committee_requires_financial_literacy
    (indep total : Nat) (chairIndep boardChairIsMember ceoIsMember : Bool) :
    soeAuditCommitteeValid indep total false chairIndep boardChairIsMember ceoIsMember = false ∧
    soeAuditCommitteeValid 2 3 true true false false = true ∧
    soeAuditCommitteeValid 2 3 false true false false = false := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [soeAuditCommitteeValid]
    cases soeBoardMajorityIndependent indep total <;> cases chairIndep <;>
      cases boardChairIsMember <;> cases ceoIsMember <;> rfl
  · decide +kernel
  · decide +kernel

/-- **SOE s. 22(2)–(3) hierarchy:** every reserved-matter approval (3/4 supermajority with
Government nominee's vote) strictly exceeds a simple majority and therefore automatically
passes the ordinary-decision test, even without the Chairman's casting vote. The theorem
instantiates the three-fourths denominator as votes cast (`votesFor + votesAgainst`), the
same denominator the ordinary-majority predicate uses; s. 22(2) itself does not name the
denominator. -/
theorem soe_reserved_decision_implies_ordinary
    (votesFor votesAgainst : Nat) (govNominee chairCasting : Bool)
    (h : soeReservedDecisionPasses votesFor (votesFor + votesAgainst) govNominee = true) :
    soeOrdinaryDecisionPasses votesFor votesAgainst chairCasting = true := by
  dsimp only [soeReservedDecisionPasses] at h
  have h012 := z_and_left h
  have h01 := z_and_left h012
  have hpos : 0 < votesFor + votesAgainst := of_decide_eq_true (z_and_left h01)
  have h34 : 3 * (votesFor + votesAgainst) ≤ 4 * votesFor := of_decide_eq_true (z_and_right h012)
  have h2lt3 : 2 * (votesFor + votesAgainst) < 3 * (votesFor + votesAgainst) := by
    rw [Nat.succ_mul 2]
    exact Nat.lt_add_of_pos_right hpos
  have h2lt4 : 2 * (votesFor + votesAgainst) < 4 * votesFor := Nat.lt_of_lt_of_le h2lt3 h34
  rw [z_four_mul] at h2lt4
  have hmaj : votesFor + votesAgainst < 2 * votesFor := z_lt_of_mul_lt_mul_left h2lt4
  rw [z_two_mul] at hmaj
  have hlt : votesAgainst < votesFor := by
    by_cases hge : votesFor ≤ votesAgainst
    · exact absurd (Nat.add_le_add_left hge votesFor) (Nat.not_le_of_gt hmaj)
    · exact Nat.lt_of_not_ge hge
  dsimp only [soeOrdinaryDecisionPasses]
  rw [decide_eq_true hpos, decide_eq_true hlt]
  rfl

/-- **SOE s. 22(2) Government-nominee veto:** a reserved decision cannot pass without the
vote of the Government nominee director (`govNomineeVotedFor = false`), even when 4 of 5
directors (80% ≥ 75%) vote in favour. -/
theorem soe_reserved_decision_gov_nominee_veto (votesFor totalVotes : Nat) :
    soeReservedDecisionPasses votesFor totalVotes false = false ∧
    soeReservedDecisionPasses 4 5 false = false ∧
    soeReservedDecisionPasses 4 5 true = true := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [soeReservedDecisionPasses]
    cases decide (0 < totalVotes) <;> cases decide (votesFor ≤ totalVotes) <;>
      cases decide (3 * totalVotes ≤ 4 * votesFor) <;> rfl
  · decide +kernel
  · decide +kernel

/-- **SOE s. 22(3) casting vote:** on a non-empty tied vote (`k > 0`, `votesFor = votesAgainst = k`),
an ordinary Board decision passes if and only if the Chairman exercises the casting vote in
favour; a `0–0` vote fails even with a casting vote (the model's non-empty-vote convention;
s. 22(3) does not address a vote in which nobody votes). -/
theorem soe_ordinary_casting_vote_breaks_tie (k : Nat) (hk : 0 < k) :
    soeOrdinaryDecisionPasses k k true = true ∧
    soeOrdinaryDecisionPasses k k false = false ∧
    soeOrdinaryDecisionPasses 0 0 true = false := by
  have hpos : 0 < k + k := Nat.lt_of_lt_of_le hk (Nat.le_add_right k k)
  have hnotLt : ¬ (k < k) := Nat.lt_irrefl k
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [soeOrdinaryDecisionPasses]
    rw [decide_eq_true hpos, decide_eq_false hnotLt, decide_eq_true (Eq.refl k)]
    rfl
  · dsimp only [soeOrdinaryDecisionPasses]
    rw [decide_eq_true hpos, decide_eq_false hnotLt, decide_eq_true (Eq.refl k)]
    rfl
  · decide +kernel

/-- **SOE ss. 2(j), 11, 12, 15 boundary suite:** verifies exact statutory boundaries for
50% federal ownership, age 18, 5 simultaneous boards, 9-year / 2-term / 3-year cooling-off
tenure caps, and Chairman/CEO separation. -/
theorem soe_governance_thresholds_exact :
    soeGovOwnedCompany 50 100 = true ∧ soeGovOwnedCompany 49 100 = false ∧
    soeFinanceNomineeEligible 21 = true ∧ soeFinanceNomineeEligible 20 = false ∧
    soeIndependentAgeEligible 18 = true ∧ soeIndependentAgeEligible 17 = false ∧
    soeDirectorshipCountPermitted 5 = true ∧ soeDirectorshipCountPermitted 6 = false ∧
    soeIndependentTenurePermitted 9 1 0 = true ∧
    soeIndependentTenurePermitted 10 1 0 = false ∧
    soeIndependentTenurePermitted 9 2 2 = false ∧
    soeIndependentTenurePermitted 9 2 3 = true ∧
    soeChairCeoSeparationOk true true = false ∧
    soeChairCeoSeparationOk true false = true := by
  decide +kernel

/-- **SOE Act 2023 statutory clocks summary:** exact values for the modeled reporting,
review, retention, and transition clocks (the clocks formalized above, not an exhaustive
inventory of every period in the Act). -/
theorem soe_clocks_exact :
    soePolicyReviewMaxYears = 5 ∧ soeFirstPolicyMaxYears = 1 ∧
    soeBusinessPlanYears = 3 ∧ soeCorporateIntentYears = 3 ∧
    soeNominationsCommitteeSize = 3 ∧ soeExistingInstructionsRatificationMonths = 6 ∧
    soeCeoContractTransitionYears = 1 ∧ soeBoardMeetingMaxIntervalMonths = 2 ∧
    soeFinancialRecordsMinYears = 10 ∧ soeIfrsTransitionYears = 3 ∧
    soeAnnualReportMaxMonths = 4 ∧ soeAnnualSummaryPublishMaxMonths = 1 ∧
    soeHalfYearlyReportMaxMonths = 2 ∧ soeAssetChangeReportMaxWeeks = 2 ∧
    soeAssetChangeReportMaxDays = 14 ∧ soeCmuPeriodicReportMaxMonths = 6 ∧
    soeCmuCorrectionMaxDays = 15 ∧ soeCmuNoticeComplianceMaxWorkingDays = 10 ∧
    soeStatutoryConformityMaxYears = 1 ∧ soePsoResponseMaxMonths = 1 := by
  decide +kernel

/-! ## 2. Public Finance Management Act, 2019 (Act No. V of 2019, s. 18)

All provisions verified against the official PDF (updated to Finance Act, 2024;
RGN Date 24-11-2025). Calendar dates within the second half of Pakistan's July 1–June 30
financial year (Art. 260 of the Constitution) are represented as `(month, day)` pairs. -/

/-- A fixed month/day cutoff within the calendar year (e.g., `⟨5, 10⟩` = 10th May). -/
structure CalendarDay where
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr

/-- Chronological comparison of two calendar dates within the same calendar year
(and therefore within the Jan–Jun second half of a single July–June financial year). -/
def calendarDayLt (a b : CalendarDay) : Bool :=
  decide (a.month < b.month ∨ (a.month = b.month ∧ a.day < b.day))

def pfmMediumTermText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 2(m)"
    pdfFile := pfmPdf
    pdfPage := 4
    verbatim := "(m) “medium-term” means budgetary estimates for a rolling three-year budgetary horizon. This includes current estimates, which are to be appropriated by Parliament, and two additional or ‟outer” years’ estimates;" }

/-- Section 2(m): rolling medium-term budgetary horizon (`1` current + `2` outer = `3` years). -/
def pfmMediumTermHorizonYears : Nat := 1 + 2

/-- Expenditure classification under s. 2(u), s. 2(z), and Art. 82(2) of the Constitution. -/
inductive ExpenditureClass where
  | charged
  | voted
  deriving DecidableEq, Repr

def pfmReappropriationScopeText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 2(u) and proviso"
    pdfFile := pfmPdf
    pdfPage := 5
    verbatim := "(u) “re-appropriation” means transfer of funds from one head of account of appropriation to another such head of account | within one demand for grant; Provided that no re-appropriation shall be made between funds authorized for expenditure charged upon the Federal Consolidated Fund and other expenditure." }

/-- Section 2(u): re-appropriation is permitted only within the same demand for grant and
never between charged expenditure and voted (other) expenditure. -/
def pfmReappropriationPermitted
    (sameDemand : Bool) (fromClass toClass : ExpenditureClass) : Bool :=
  sameDemand && (fromClass == toClass)

def pfmBudgetStrategyPaperText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 3(1) as substituted by Finance Act, 2023 (XXXIV of 2023), s. 9"
    pdfFile := pfmPdf
    pdfPage := 6
    verbatim := "The Federal Government shall approve the budget strategy paper containing quantified macroeconomic and fiscal projections for the medium-term by tenth of May of each year. It shall be published as well as placed on the Finance Division’s official website." }

/-- Section 3(1): annual deadline for Federal Government approval of the Budget Strategy
Paper (10th May; extendable in extreme requirement under s. 3(3)). -/
def pfmBudgetStrategyPaperDeadline : CalendarDay := ⟨5, 10⟩

def pfmReappropriationDeadlineText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 11 as amended by Finance Act, 2020 (XIX of 2020), s. 9"
    pdfFile := pfmPdf
    pdfPage := 7
    verbatim := "Principal accounting officers may sanction, by thirty-first day of May each year, re-appropriation of funds from one expenditure item to another within a budget grant in the manner as may be prescribed : Provided that in an exceptional case of exigency, the Finance Division may extend the prescribed time limit before the close of the financial year." }

/-- Section 11: annual deadline for Principal Accounting Officers to sanction
re-appropriation of funds (31st May; extendable before FY close in exceptional exigency). -/
def pfmReappropriationDeadline : CalendarDay := ⟨5, 31⟩

def pfmSurrenderDeadlineText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 12(1) as amended by Finance Act, 2020 (XIX of 2020), s. 9"
    pdfFile := pfmPdf
    pdfPage := 7
    verbatim := "All Ministries and Divisions, their attached departments and sub-ordinate offices and autonomous organizations shall surrender to the Finance Division by thirty-first day of May each year, all anticipated savings in the grants or assignment accounts or grant-in-aid controlled by them :" }

/-- Section 12(1): annual deadline to surrender anticipated savings to Finance Division
(31st May; extendable before FY close in exceptional exigency). -/
def pfmSurrenderSavingsDeadline : CalendarDay := ⟨5, 31⟩

def pfmImpactAssessmentText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 18(1)(c)"
    pdfFile := pfmPdf
    pdfPage := 8
    verbatim := "(c) in case of the projects with a total cost exceeding a threshold to be set by the Planning Commission, an independent impact assessment within five years after completion of the projects." }

/-- Section 18(1)(c): outer window for independent impact assessment after completion
(5 years), for projects whose total cost exceeds the Planning Commission threshold. -/
def pfmProjectImpactAssessmentMaxYears : Nat := 5

/-- Section 18(1)(c): the independent impact assessment applies only to projects "with a
total cost exceeding a threshold to be set by the Planning Commission" — strictly above the
threshold. The Act fixes no figure; the threshold is caller-supplied. -/
def pfmImpactAssessmentRequired (totalCost planningCommissionThreshold : Nat) : Bool :=
  decide (planningCommissionThreshold < totalCost)

/-- Section 18(1)(c): timeliness check for the post-completion independent impact assessment
using caller-supplied calendar anniversary arithmetic. The assessment must fall on or after
completion (`completionDay ≤ assessmentDay`, "after completion of the projects") and no later
than the 5-year anniversary of completion. Applies only where
`pfmImpactAssessmentRequired` holds. -/
def pfmImpactAssessmentTimely
    (completionDay assessmentDay : Nat) (addCalendarYears : Nat → Nat → Nat) : Bool :=
  decide (completionDay ≤ assessmentDay) &&
    decide (assessmentDay ≤ addCalendarYears completionDay pfmProjectImpactAssessmentMaxYears)

def pfmAppropriationLapseText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 23(2) proviso and Section 23(3)"
    pdfFile := pfmPdf
    pdfPage := 10
    verbatim := "Provided that the principal accounting officer in respect of all the spending units under his control shall submit a certificate to the Finance Division on half yearly basis. | (3) Every grant approved by the National Assembly for a financial year and every other authority or sanction issued under this Act in respect of a financial year, shall lapse and cease to have any effect at the close of that financial year." }

/-- Section 23(2), proviso: PAO non-transfer certificate frequency (half-yearly = 6 months). -/
def pfmPaoCertificateIntervalMonths : Nat := 6

/-- Section 23(3) read with s. 2(k) and Constitution Art. 260 ("financial year" ends 30th June):
close of the financial year on which every annual grant and sanction lapses. -/
def pfmFinancialYearClose : CalendarDay := ⟨6, 30⟩

def pfmInternalAuditText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 29(1)–(2)"
    pdfFile := pfmPdf
    pdfPage := 11
    verbatim := "Within a period not exceeding eighteen months from the date of commencement of this Act, the position of chief internal auditor shall be created who shall work under the direct supervision of principal accounting officer. | (2) There shall be an internal audit policy board for over all policy making and setting scope and standards, approving internal audit manuals and charter of internal audit, monitoring the overall effectiveness of internal audit function for the Government institutions, comprising-" }

/-- Section 29(1): maximum period from commencement to create Chief Internal Auditor (18 months). -/
def pfmChiefInternalAuditorCreationMonths : Nat := 18

/-- Section 29(2)(a)–(e): five statutory members on the Internal Audit Policy Board. -/
def pfmInternalAuditPolicyBoardSize : Nat := 5

def pfmPayFrameworkText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 32(4) as added by Finance Act, 2023 (XXXIV of 2023), s. 9"
    pdfFile := pfmPdf
    pdfPage := 13
    verbatim := "(4) The legal framework of pay, allowances and retirement benefits may be promulgated through an Act of Parliament within a period not exceeding twenty-four months." }

/-- Section 32(4): outer period for promulgating the statutory pay/pension framework (24 months). -/
def pfmPayFrameworkPromulgationMonths : Nat := 24

def pfmMidYearReviewText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 34(1)"
    pdfFile := pfmPdf
    pdfPage := 14
    verbatim := "By twenty-eighth February each year, the Federal Government shall place mid-year review report before the National Assembly. The report shall provide budget and actual comparison of revenues, expenditure and financing." }

/-- Section 34(1): annual deadline to place the mid-year review report before the National
Assembly (28th February). -/
def pfmMidYearReviewDeadline : CalendarDay := ⟨2, 28⟩

def pfmYearEndPerformanceText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 35"
    pdfFile := pfmPdf
    pdfPage := 14
    verbatim := "Starting from the financial year 2021-22, the Federal Government shall place, within six months of close of financial year, before National Assembly, a government performance monitoring report detailing-" }

/-- Section 35: deadline after financial-year close to place the government performance
monitoring report before the National Assembly (6 months, starting FY 2021-22). -/
def pfmYearEndPerformanceReportMaxMonths : Nat := 6

/-- Section 35: starting financial year for the annual performance monitoring report (2021-22). -/
def pfmYearEndPerformanceStartFy : Nat := 2021

def pfmPublicEntityAccountsText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 38(1)–(3)"
    pdfFile := pfmPdf
    pdfPage := 15
    verbatim := "Copy of the audited financial statements shall be made available to the Finance Division within three months of their certification. | Copy of annual accounts shall be made available to the Finance Division within three months of their finalization. | Audited financial statements and annual accounts referred to in sub-section (1) and sub-section (2) shall be laid before Parliament by President of Pakistan along with other accounts of Federal Government not later than one month after the same are submitted by Auditor-General," }

/-- Section 38(1): GBE audited financial statements due to Finance Division within 3 months
of certification. -/
def pfmGbeAccountsToFinanceMaxMonths : Nat := 3

/-- Section 38(2): autonomous entities' annual accounts due to Finance Division within 3 months
of finalization. -/
def pfmAutonomousAccountsToFinanceMaxMonths : Nat := 3

/-- Section 38(3): audited statements / annual accounts laid before Parliament not later than
1 month after submission by the Auditor-General. The sub-section's exception — "if
Parliament is not in session, then the accounts shall be laid before it on the first day of
the following session" — displaces the 1-month clock and is not modeled as a number. -/
def pfmAccountsLaidBeforeParliamentMaxMonths : Nat := 1

def pfmNonTaxRecoveryReferralText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 40E(1) as inserted by Finance Act, 2020 (XIX of 2020), s. 9"
    pdfFile := pfmPdf
    pdfPage := 16
    verbatim := "If the amounts as per sections 40B and 40D are not paid within ninety days of having been due, the Finance Division, in consultation with the concerned Division may refer any defaulter’s case to the Commissioner (Inland Revenue) concerned for recovery as it were an arrear of income tax." }

/-- Section 40E(1): waiting period after due date before non-tax revenue arrears may be
referred to the Commissioner (Inland Revenue) for recovery (90 days). -/
def pfmNonTaxRecoveryWaitDays : Nat := 90

/-- Section 40E(1): whether arrears unpaid for `daysSinceDue` days are eligible for referral
to the Commissioner (Inland Revenue) — unpaid strictly beyond day 90. -/
def pfmNonTaxReferralEligible (daysSinceDue : Nat) : Bool :=
  decide (pfmNonTaxRecoveryWaitDays < daysSinceDue)

def pfmBudgetManualText : StatutoryText :=
  { act := "Public Finance Management Act, 2019 (V of 2019, s. 18)"
    citation := "Section 43"
    pdfFile := pfmPdf
    pdfPage := 18
    verbatim := "Within a period of six months from commencement of this Act, the Finance Division shall approve a budget manual, to be published as well as placed on the Federal Government’s website." }

/-- Section 43: deadline to approve and publish the Budget Manual (6 months from commencement). -/
def pfmBudgetManualMaxMonths : Nat := 6

/-- **PFM fiscal-year calendar chain (default dates):** within the Jan–Jun half of every
July–June financial year, the default statutory dates stand in strict chronological order:
Mid-Year Review (Feb 28) < Budget Strategy Paper (May 10) < Re-appropriation = Surrender of
Savings (May 31) < Financial Year Close / Grant Lapse (Jun 30). The ordering is of the dates
named in the Act; it does not survive an exercise of the extension powers, since s. 3(3)
lets the Federal Government extend the May 10 date "in case of extreme requirement" (no
outer limit stated) and the provisos to ss. 11 and 12(1) let the Finance Division extend
the May 31 dates "before the close of the financial year" in an exceptional case of
exigency. -/
theorem pfm_fiscal_calendar_strict_order :
    calendarDayLt pfmMidYearReviewDeadline pfmBudgetStrategyPaperDeadline = true ∧
    calendarDayLt pfmBudgetStrategyPaperDeadline pfmReappropriationDeadline = true ∧
    pfmReappropriationDeadline = pfmSurrenderSavingsDeadline ∧
    calendarDayLt pfmSurrenderSavingsDeadline pfmFinancialYearClose = true := by
  decide +kernel

/-- **PFM s. 2(u) proviso:** re-appropriation is barred across different demands for grant
and barred in either direction between charged expenditure and voted expenditure. -/
theorem pfm_reappropriation_bars_charged_voted_crossing (sameDemand : Bool)
    (c1 c2 : ExpenditureClass) :
    pfmReappropriationPermitted sameDemand .charged .voted = false ∧
    pfmReappropriationPermitted sameDemand .voted .charged = false ∧
    pfmReappropriationPermitted false c1 c2 = false := by
  cases sameDemand <;> cases c1 <;> cases c2 <;> decide +kernel

/-- **PFM s. 40E(1) non-tax recovery boundary:** payment on or before day 90 bars referral
(`false`); non-payment past day 90 (day 91 onward) permits referral (`true`). -/
theorem pfm_nontax_recovery_boundary :
    pfmNonTaxReferralEligible 90 = false ∧
    pfmNonTaxReferralEligible 91 = true ∧
    (∀ d, d ≤ 90 → pfmNonTaxReferralEligible d = false) ∧
    (∀ d, 90 < d → pfmNonTaxReferralEligible d = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro d hd
    dsimp only [pfmNonTaxReferralEligible, pfmNonTaxRecoveryWaitDays]
    exact decide_eq_false (Nat.not_lt_of_ge hd)
  · intro d hd
    dsimp only [pfmNonTaxReferralEligible, pfmNonTaxRecoveryWaitDays]
    exact decide_eq_true hd

/-- **PFM s. 18(1)(c) 5-year impact assessment boundary:** for any calendar anniversary
function that does not move backwards (`completionDay ≤ calendar completionDay 5`), an
assessment on the 5-year anniversary is timely (`true`), one day after is late (`false`),
and any assessment dated before completion is never timely (`false`). The duty attaches
only strictly above the Planning Commission cost threshold (cost 101 vs threshold 100 is
caught; cost equal to the threshold is not). -/
theorem pfm_impact_assessment_five_year_boundary
    (completionDay : Nat) (calendar : Nat → Nat → Nat)
    (hCal : completionDay ≤ calendar completionDay 5) :
    let deadline := calendar completionDay 5
    pfmImpactAssessmentTimely completionDay deadline calendar = true ∧
    pfmImpactAssessmentTimely completionDay (deadline + 1) calendar = false ∧
    (∀ assessmentDay, assessmentDay < completionDay →
      pfmImpactAssessmentTimely completionDay assessmentDay calendar = false) ∧
    pfmImpactAssessmentRequired 101 100 = true ∧
    pfmImpactAssessmentRequired 100 100 = false := by
  dsimp only [pfmImpactAssessmentTimely, pfmProjectImpactAssessmentMaxYears]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact z_window_true hCal (Nat.le_refl _)
  · exact z_window_late (Nat.lt_succ_self _)
  · intro assessmentDay hBefore
    exact z_window_early hBefore
  · decide +kernel
  · decide +kernel

/-- **PFM Act 2019 statutory clocks summary:** exact values for the modeled reporting,
impact, internal-audit, and entity-accounts clocks (the clocks formalized above, not an
exhaustive inventory of every period in the Act). These are default values: the May 10
Budget Strategy Paper date is extendable under s. 3(3), the May 31 re-appropriation and
surrender dates are extendable before the close of the financial year under the provisos to
ss. 11 and 12(1), and the 1-month laying clock in s. 38(3) gives way to the first day of the
following session when Parliament is not in session. -/
theorem pfm_clocks_exact :
    pfmMediumTermHorizonYears = 3 ∧
    pfmProjectImpactAssessmentMaxYears = 5 ∧
    pfmPaoCertificateIntervalMonths = 6 ∧
    pfmChiefInternalAuditorCreationMonths = 18 ∧
    pfmInternalAuditPolicyBoardSize = 5 ∧
    pfmPayFrameworkPromulgationMonths = 24 ∧
    pfmYearEndPerformanceReportMaxMonths = 6 ∧
    pfmYearEndPerformanceStartFy = 2021 ∧
    pfmGbeAccountsToFinanceMaxMonths = 3 ∧
    pfmAutonomousAccountsToFinanceMaxMonths = 3 ∧
    pfmAccountsLaidBeforeParliamentMaxMonths = 1 ∧
    pfmNonTaxRecoveryWaitDays = 90 ∧
    pfmBudgetManualMaxMonths = 6 := by
  decide +kernel

/-! ## 3. Civil Servants Act, 1973 (Act No. LXXI of 1973)

All provisions verified against the official PDF (updated to Act No. XX of 2025 &
Act No. LIII of 2026; RGN Dated 26-10-2026). -/

def csaProbationText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 6(1) and Section 6(3), proviso"
    pdfFile := csaPdf
    pdfPage := 5
    verbatim := "(1) An initial appointment to a service or post referred to in section 5, not being an ad hoc appointment, shall be on probation as may be prescribed. | Provided that, in the case of initial appointment to a service or post, a civil servant shall not be deemed to have completed his period of probation satisfactorily until his character and antecedents have been verified as satisfactory in the opinion of the appointing authority." }

/-- Section 6(1): the Act prescribes NO fixed numeric probation period — duration is delegated
to rules ("as may be prescribed"). -/
def csaProbationDurationInAct : Option Nat := none

/-- Section 6(3), proviso: an initial appointee has not satisfactorily completed probation
unless required exams/training are passed AND character and antecedents are verified. -/
def csaInitialProbationSatisfied
    (passedRequiredExamsOrTraining characterAndAntecedentsVerified : Bool) : Bool :=
  passedRequiredExamsOrTraining && characterAndAntecedentsVerified

def csaSeniorPromotionFeederBpsText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 9(1), proviso"
    pdfFile := csaPdf
    pdfPage := 6
    verbatim := "(a) Additional Secretary and Senior Joint Secretary may, in the public interest, be filled by promotion from amongst officers of regularly constituted Occupational Groups and services holding, on regular basis, posts in Basic Pay Scale 20; and (b) Secretary may, in the public interest, be filled by promotion from amongst officers of regularly constituted Occupational Groups and services holding, on regular basis, posts in Basic Pay Scale 21," }

/-- Section 9(1), proviso(a): feeder grade for Additional Secretary / Senior Joint Secretary. -/
def csaAddlSecretaryFeederBps : Nat := 20

/-- Section 9(1), proviso(b): feeder grade for Secretary. -/
def csaSecretaryFeederBps : Nat := 21

def csaFpscSelectionBoardBpsText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 9(3)"
    pdfFile := csaPdf
    pdfPage := 7
    verbatim := "(3) Promotion to posts in basic pay scales 20 and 21 and equivalent shall be made on the recommendations of a Selection Board which shall be headed by the Chairman, Federal Public Service Commission." }

/-- Section 9(3): promotions to BPS 20 and BPS 21 require a Selection Board headed by the
Chairman, Federal Public Service Commission. -/
def csaRequiresFpscChairedSelectionBoard (targetBps : Nat) : Bool :=
  decide (targetBps = 20 ∨ targetBps = 21)

def csaTerminationNoticeText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 11(1)(i) proviso and Section 11(3)"
    pdfFile := csaPdf
    pdfPage := 7
    verbatim := "The service of a civil servant may be terminated without notice__ (i) during the initial or extended period of his probation: Provided that, where such civil servant is appointed by promotion on probation or, as the case may be, is transferred from one service, cadre or post to another service, cadre or post, his service shall not be so terminated so long as he holds a lien against his former post in such service, cadre or post as the case may be; | (3) Notwithstanding the provisions of sub-section (1), but subject to the provisions of sub-section (2), the service of a civil servant in temporary employment or appointed ad hoc shall be liable to termination on fourteen days’ notice or pay in lieu thereof." }

/-- Section 11(3): statutory notice period for terminating a temporary or ad hoc civil
servant (14 days' notice or pay in lieu thereof). -/
def csaTempOrAdHocTerminationNoticeDays : Nat := 14

/-- Section 11(3): a civil servant in temporary employment or appointed ad hoc is liable to
termination only "on fourteen days' notice or pay in lieu thereof" (subject to s. 11(2)). -/
def csaTempOrAdHocTerminationNoticeSatisfied (noticeDaysGiven : Nat) (payInLieuGiven : Bool) :
    Bool :=
  decide (csaTempOrAdHocTerminationNoticeDays ≤ noticeDaysGiven) || payInLieuGiven

/-- Section 11(1)(i), its proviso, and s. 11(3): termination without notice during the
initial or extended period of probation is barred (a) whenever a promoted/transferred
probationer holds a lien against their former post, and (b) whenever the civil servant is
in temporary employment or appointed ad hoc (`isTemporaryOrAdHoc = true`), because s. 11(3)
applies "notwithstanding the provisions of sub-section (1)" and requires fourteen days'
notice or pay in lieu. Only the probation limb s. 11(1)(i) is modeled; limbs (ii) and (iii)
are not. -/
def csaProbationTerminationWithoutNoticeAllowed
    (onProbation holdsLienOnFormerPost isTemporaryOrAdHoc : Bool) : Bool :=
  onProbation && !holdsLienOnFormerPost && !isTemporaryOrAdHoc

def csaRetirementText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 13(1)–(2)"
    pdfFile := csaPdf
    pdfPage := 9
    verbatim := "(1) A civil servant shall retire from service__ (i) on such date after he has completed twenty years of service qualifying for pension or other retirement benefits as the competent authority may, in public interest, direct; or (ii) where no direction is given under clause (i), on the completion of the sixtieth year of his age. (2) No direction under clause (i) of sub-section (1) shall be made until the civil servant has been informed in writing of the grounds on which it is proposed to make the direction, and has been given a reasonable opportunity of showing cause against the said direction." }

/-- Section 13(1)(ii): mandatory superannuation age (completion of the 60th year of age). -/
def csaSuperannuationAge : Nat := 60

/-- Section 13(1)(i): minimum qualifying service for public-interest retirement (20 years). -/
def csaPublicInterestRetirementMinServiceYears : Nat := 20

/-- Section 13(1)(ii): whether superannuation age (60) has been reached. -/
def csaSuperannuationReached (ageYears : Nat) : Bool :=
  decide (csaSuperannuationAge ≤ ageYears)

/-- Section 13(1)(i) & (2): whether a public-interest retirement direction is lawful —
requires `≥ 20` years qualifying service, public-interest direction, written grounds,
AND a reasonable opportunity of showing cause. -/
def csaPublicInterestRetirementLawful
    (qualifyingServiceYears : Nat)
    (directedInPublicInterest writtenGroundsGiven showCauseOpportunityGiven : Bool) : Bool :=
  decide (csaPublicInterestRetirementMinServiceYears ≤ qualifyingServiceYears) &&
    directedInPublicInterest && writtenGroundsGiven && showCauseOpportunityGiven

/-- Section 13(1)–(2): combined statutory retirement trigger (either mandatory superannuation
at age 60 OR a procedurally lawful public-interest direction after 20 years' service). -/
def csaRetirementTriggered
    (ageYears qualifyingServiceYears : Nat)
    (directedInPublicInterest writtenGroundsGiven showCauseOpportunityGiven : Bool) : Bool :=
  csaSuperannuationReached ageYears ||
    csaPublicInterestRetirementLawful
      qualifyingServiceYears directedInPublicInterest writtenGroundsGiven showCauseOpportunityGiven

def csaPostRetirementEmploymentText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 14(2), proviso"
    pdfFile := csaPdf
    pdfPage := 9
    verbatim := "Provided that, where employment is sought by a civil servant while on leave preparatory to retirement or within two years of the date of his retirement, he shall obtain the prior approval of the prescribed authority." }

/-- Section 14(2), proviso: post-retirement cooling-off period requiring prior approval for
private employment (2 years). -/
def csaPrivateEmploymentApprovalYears : Nat := 2

/-- Section 14(2), proviso: prior approval is required where private employment is sought
during LPR, or on or after the date of retirement (`retirementDay ≤ employmentDay`) and
within 2 calendar years of it. `employmentDay` is the day the employment is sought. Off LPR
and before retirement the proviso is simply not engaged (`false` means "this proviso does
not require approval", not that a serving civil servant may take private employment). -/
def csaPrivateEmploymentNeedsPriorApproval
    (onLpr : Bool) (retirementDay employmentDay : Nat)
    (addCalendarYears : Nat → Nat → Nat) : Bool :=
  onLpr ||
    (decide (retirementDay ≤ employmentDay) &&
      decide (employmentDay ≤ addCalendarYears retirementDay csaPrivateEmploymentApprovalYears))

def csaAssetDeclarationText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 15A (inserted by Act No. XX of 2025, s. 2)"
    pdfFile := csaPdf
    pdfPage := 9
    verbatim := "the declaration of assets of a Civil Servant of BS-17 and above, his spouse and dependent children, including domestic and foreign assets" }

def csaAssetDeclarationFilingText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 15A (cont.)"
    pdfFile := csaPdf
    pdfPage := 10
    verbatim := "and liabilities, as may be prescribed, shall be digitally filed with the Federal Board of Revenue and same shall be publicly available, through Federal Board of Revenue, in accordance with the rules as may be prescribed:" }

/-- Section 15A: minimum Basic Scale threshold (BS-17) for public digital asset declaration
with the Federal Board of Revenue. -/
def csaAssetDeclarationMinBps : Nat := 17

/-- Section 15A: whether a civil servant in pay scale `bps` must file public digital asset
declarations with FBR. -/
def csaMustFileDigitalAssets (bps : Nat) : Bool :=
  decide (csaAssetDeclarationMinBps ≤ bps)

def csaCompassionateAllowanceText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 19(3) as amended by Act No. LIII of 2026, s. 6"
    pdfFile := csaPdf
    pdfPage := 10
    verbatim := "(3) No pension shall be admissible to a civil servant who is dismissed or removed from service for reasons of discipline, but appointing authority with concurrence of Finance Division may sanction compassionate allowance to such a civil servant, not exceeding two-thirds of the pension or gratuity which would have been admissible to him had he been invalided from service on the date of such dismissal or removal." }

/-- Section 19(3): compassionate allowance for a dismissed/removed civil servant may not
exceed `2/3` of the invalided pension or gratuity (`3 * allowance ≤ 2 * invalidedPension`),
compared exactly without rounding. -/
def csaCompassionateAllowanceWithinCap (allowance invalidedPension : Nat) : Bool :=
  decide (3 * allowance ≤ 2 * invalidedPension)

def csaAnticipatoryPensionText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 19(4)"
    pdfFile := csaPdf
    pdfPage := 10
    verbatim := "(4) If the determination of the amount of pension or gratuity admissible to a civil servant is delayed beyond one month of the date of his retirement or death, he or his family, as the case may be, shall be paid provisionally such anticipatory pension or gratuity as may be determined by the prescribed authority," }

/-- Section 19(4): delay threshold triggering mandatory provisional anticipatory pension or
gratuity (beyond 1 month of retirement or death). -/
def csaPensionDeterminationGraceMonths : Nat := 1

def csaProvidentFundStatementText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 20(1)"
    pdfFile := csaPdf
    pdfPage := 10
    verbatim := "(1) Before the expiry of the third month of every financial year, the accounts officer or other officer required to maintain provident fund accounts shall furnish to every civil servant subscribing to a provident fund the account of which he is required to maintain a statement under his hand" }

/-- Section 20(1): annual provident-fund statement must be furnished before the expiry of
the 3rd month of every financial year. -/
def csaProvidentFundStatementMaxFyMonth : Nat := 3

def csaAppealRepresentationText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 22(1)–(2) and proviso to Section 22(2)"
    pdfFile := csaPdf
    pdfPage := 11
    verbatim := "(1) Where a right to prefer an appeal or apply for review in respect of any order relating to the terms and conditions of his service is provided to a civil servant under any rules applicable to him, such appeal or application shall, except as may be otherwise prescribed, be made within thirty days of the date of such order. (2) Where no provision for appeal or review exists under the rules in respect of any order or class of orders, a civil servant aggrieved by any such order may, within thirty days of the communication to him of such order, make a representation against it to the authority next above the authority which made the order: Provided that no representation shall lie on matters relating to the determination of fitness of a person to hold a particular post or to be promoted to a higher post or grade." }

/-- Section 22(1): default limitation for departmental appeal or review (30 days from the
date of the order). It applies only where rules applicable to the civil servant provide a
right of appeal or review, and only "except as may be otherwise prescribed" — rules may
prescribe another period, which this default constant does not capture. -/
def csaAppealOrReviewMaxDays : Nat := 30

/-- Section 22(2): limitation for representation (30 days from communication of the order
to the civil servant). It applies only where no provision for appeal or review exists under
the rules. -/
def csaRepresentationMaxDays : Nat := 30

/-- Section 22(1): timeliness of an appeal or review under the default 30-day window,
measured from `orderDay`; the filing cannot precede the order (`orderDay ≤ filingDay`). -/
def csaAppealTimely (orderDay filingDay : Nat) : Bool :=
  decide (orderDay ≤ filingDay) && decide (filingDay ≤ orderDay + csaAppealOrReviewMaxDays)

/-- Section 22(2): timeliness of a representation measured from `communicationDay`; the
filing cannot precede communication of the order (`communicationDay ≤ filingDay`). -/
def csaRepresentationTimely (communicationDay filingDay : Nat) : Bool :=
  decide (communicationDay ≤ filingDay) &&
    decide (filingDay ≤ communicationDay + csaRepresentationMaxDays)

/-- Section 22(2) and proviso: a representation lies only where the rules provide no appeal
or review in respect of the order, and never on matters relating to the determination of
fitness to hold a particular post or to be promoted to a higher post or grade. -/
def csaRepresentationLies
    (appealOrReviewProvidedByRules fitnessOrPromotionMatter : Bool) : Bool :=
  !appealOrReviewProvidedByRules && !fitnessOrPromotionMatter

def csaRemovalOfDifficultiesText : StatutoryText :=
  { act := "Civil Servants Act, 1973 (LXXI of 1973)"
    citation := "Section 24, proviso"
    pdfFile := csaPdf
    pdfPage := 11
    verbatim := "Provided that no such power shall be exercised after the expiry of one year from the coming into force of this Act." }

/-- Section 24, proviso: sunset period for removal-of-difficulties orders (1 year). -/
def csaRemovalOfDifficultiesYears : Nat := 1

/-- **CSA s. 13(1) dual protection:** a civil servant who is under 60 years of age AND has
fewer than 20 years of qualifying service cannot be retired under either limb of s. 13(1),
regardless of any administrative direction. -/
theorem csa_retirement_protected_below_both_thresholds
    (age service : Nat) (hAge : age < 60) (hSvc : service < 20)
    (directed grounds showCause : Bool) :
    csaRetirementTriggered age service directed grounds showCause = false := by
  dsimp only [csaRetirementTriggered, csaSuperannuationReached, csaPublicInterestRetirementLawful,
    csaSuperannuationAge, csaPublicInterestRetirementMinServiceYears]
  rw [decide_eq_false (Nat.not_le_of_gt hAge), decide_eq_false (Nat.not_le_of_gt hSvc)]
  rfl

/-- **CSA s. 13(2) due-process bar:** even after 20+ years of qualifying service, a
public-interest retirement direction is unlawful without written grounds OR without a
reasonable opportunity of showing cause. -/
theorem csa_public_interest_retirement_requires_due_process
    (service : Nat) (directed : Bool) :
    csaPublicInterestRetirementLawful service directed false true = false ∧
    csaPublicInterestRetirementLawful service directed true false = false ∧
    csaPublicInterestRetirementLawful service directed false false = false := by
  dsimp only [csaPublicInterestRetirementLawful]
  cases decide (csaPublicInterestRetirementMinServiceYears ≤ service) <;> cases directed <;>
    decide +kernel

/-- **CSA s. 13(1)(ii) mandatory superannuation:** reaching age 60 triggers retirement
unconditionally, irrespective of qualifying service or administrative direction. -/
theorem csa_superannuation_mandatory_at_sixty
    (age service : Nat) (hAge : 60 ≤ age) (directed grounds showCause : Bool) :
    csaRetirementTriggered age service directed grounds showCause = true := by
  dsimp only [csaRetirementTriggered, csaSuperannuationReached, csaSuperannuationAge]
  rw [decide_eq_true hAge]
  rfl

/-- **CSA s. 11(1)(i) proviso:** holding a lien against a former post bars no-notice
termination during probation. -/
theorem csa_lien_blocks_no_notice_probation_termination (onProbation tempOrAdHoc : Bool) :
    csaProbationTerminationWithoutNoticeAllowed onProbation true tempOrAdHoc = false := by
  cases onProbation <;> cases tempOrAdHoc <;> rfl

/-- **CSA s. 11(3) temporary / ad hoc guard:** a civil servant in temporary employment or
appointed ad hoc can never be terminated without notice under the probation limb, whatever
the probation and lien position; termination requires at least 14 days' notice or pay in
lieu (13 days without pay in lieu fails; 14 days, or pay in lieu, satisfies s. 11(3)). A
regular probationer with no lien and not temporary/ad hoc remains terminable without
notice under s. 11(1)(i). -/
theorem csa_temporary_or_adhoc_requires_notice_or_pay (onProbation holdsLien : Bool) :
    csaProbationTerminationWithoutNoticeAllowed onProbation holdsLien true = false ∧
    csaProbationTerminationWithoutNoticeAllowed true false false = true ∧
    csaTempOrAdHocTerminationNoticeSatisfied 13 false = false ∧
    csaTempOrAdHocTerminationNoticeSatisfied 14 false = true ∧
    csaTempOrAdHocTerminationNoticeSatisfied 0 true = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases onProbation <;> cases holdsLien <;> rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- **CSA s. 19(3) strict discount:** for any positive invalided pension, a lawful
compassionate allowance (`≤ 2/3`) is strictly less than the full invalided pension. -/
theorem csa_compassionate_allowance_strictly_below_full_pension
    (allowance invalidedPension : Nat) (hpos : 0 < invalidedPension)
    (hcap : csaCompassionateAllowanceWithinCap allowance invalidedPension = true) :
    allowance < invalidedPension := by
  dsimp only [csaCompassionateAllowanceWithinCap] at hcap
  have hle : 3 * allowance ≤ 2 * invalidedPension := of_decide_eq_true hcap
  have hlt : 2 * invalidedPension < 3 * invalidedPension := by
    rw [Nat.succ_mul 2]
    exact Nat.lt_add_of_pos_right hpos
  exact z_lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hle hlt)

/-- **CSA s. 22(1) vs s. 22(2) anchor divergence (default 30-day windows only):** both
default clocks are 30 days, but s. 22(1) runs from the date of the order whereas s. 22(2)
runs from communication of the order to the civil servant. For any filing made on or after
the communication day (`communicationDay ≤ filingDay`), more than 30 days after the order
(`orderDay + 30 < filingDay`) and within 30 days of communication
(`filingDay ≤ communicationDay + 30`): communication necessarily came strictly after the
order date, the filing is out of time on the s. 22(1) order-date anchor, and it is timely
on the s. 22(2) communication anchor. Example: order on day 0, communicated on day 5, filed
on day 33. A filing dated before communication (communicated day 40, filed day 33) is never
a timely representation.

Scope: this compares the two anchors on the same dates; it does not say both remedies are
open for one order. Section 22(1) applies where rules give a right of appeal or review and
only "except as may be otherwise prescribed" (rules may fix another period), while
s. 22(2) applies only where no appeal or review exists and, under its proviso, never to
fitness or promotion determinations (`csaRepresentationLies`). -/
theorem csa_representation_trigger_advantage (orderDay communicationDay filingDay : Nat)
    (hAfterComm : communicationDay ≤ filingDay)
    (hPastAppeal : orderDay + 30 < filingDay)
    (hWithinRep : filingDay ≤ communicationDay + 30) :
    orderDay < communicationDay ∧
    csaAppealTimely orderDay filingDay = false ∧
    csaRepresentationTimely communicationDay filingDay = true ∧
    csaAppealTimely 0 33 = false ∧
    csaRepresentationTimely 5 33 = true ∧
    csaRepresentationTimely 40 33 = false := by
  have hlt : orderDay + 30 < communicationDay + 30 := Nat.lt_of_lt_of_le hPastAppeal hWithinRep
  have hComm : orderDay < communicationDay := by
    by_cases hge : communicationDay ≤ orderDay
    · exact absurd (Nat.add_le_add_right hge 30) (Nat.not_le_of_gt hlt)
    · exact Nat.lt_of_not_ge hge
  refine ⟨hComm, ?_, ?_, ?_, ?_, ?_⟩
  · exact z_window_late hPastAppeal
  · exact z_window_true hAfterComm hWithinRep
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- **CSA s. 22(2) and proviso:** a representation lies only where the rules provide no
appeal or review and the matter is not a fitness or promotion determination. -/
theorem csa_representation_lies_only_without_appeal_and_outside_fitness
    (appealProvided fitnessOrPromotion : Bool) :
    csaRepresentationLies true fitnessOrPromotion = false ∧
    csaRepresentationLies appealProvided true = false ∧
    csaRepresentationLies false false = true := by
  cases appealProvided <;> cases fitnessOrPromotion <;> decide +kernel

/-- **CSA s. 14(2) proviso:** prior approval for private employment is required throughout
leave preparatory to retirement (LPR), and — for any calendar anniversary function that
does not move backwards (`retirementDay ≤ calendar retirementDay 2`) — from the day of
retirement up to the 2-year post-retirement anniversary. Off LPR it ceases one day after
that anniversary, and the proviso is not engaged for a day before retirement. -/
theorem csa_post_retirement_employment_boundaries
    (retirementDay employmentDay : Nat) (calendar : Nat → Nat → Nat)
    (hCal : retirementDay ≤ calendar retirementDay 2) :
    let cutoff := calendar retirementDay 2
    csaPrivateEmploymentNeedsPriorApproval true retirementDay employmentDay calendar = true ∧
    csaPrivateEmploymentNeedsPriorApproval false retirementDay retirementDay calendar = true ∧
    csaPrivateEmploymentNeedsPriorApproval false retirementDay cutoff calendar = true ∧
    csaPrivateEmploymentNeedsPriorApproval false retirementDay (cutoff + 1) calendar = false ∧
    (employmentDay < retirementDay →
      csaPrivateEmploymentNeedsPriorApproval false retirementDay employmentDay calendar
        = false) := by
  dsimp only [csaPrivateEmploymentNeedsPriorApproval, csaPrivateEmploymentApprovalYears]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · exact z_window_true (Nat.le_refl _) hCal
  · exact z_window_true hCal (Nat.le_refl _)
  · exact z_window_late (Nat.lt_succ_self _)
  · intro hBefore
    exact z_window_early hBefore

/-- **Civil Servants Act 1973 exact thresholds and clocks summary.** -/
theorem csa_thresholds_and_clocks_exact :
    csaProbationDurationInAct = none ∧
    csaInitialProbationSatisfied true false = false ∧
    csaInitialProbationSatisfied true true = true ∧
    csaAddlSecretaryFeederBps = 20 ∧ csaSecretaryFeederBps = 21 ∧
    csaRequiresFpscChairedSelectionBoard 19 = false ∧
    csaRequiresFpscChairedSelectionBoard 20 = true ∧
    csaRequiresFpscChairedSelectionBoard 21 = true ∧
    csaTempOrAdHocTerminationNoticeDays = 14 ∧
    csaSuperannuationAge = 60 ∧ csaPublicInterestRetirementMinServiceYears = 20 ∧
    csaPrivateEmploymentApprovalYears = 2 ∧
    csaMustFileDigitalAssets 16 = false ∧ csaMustFileDigitalAssets 17 = true ∧
    csaCompassionateAllowanceWithinCap 200 300 = true ∧
    csaCompassionateAllowanceWithinCap 201 300 = false ∧
    csaPensionDeterminationGraceMonths = 1 ∧
    csaProvidentFundStatementMaxFyMonth = 3 ∧
    csaAppealOrReviewMaxDays = 30 ∧ csaRepresentationMaxDays = 30 ∧
    csaRepresentationLies false false = true ∧
    csaRemovalOfDifficultiesYears = 1 := by
  decide +kernel

/-! ## 4. Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)

All provisions verified against the official PDF (updated to Ordinance LXXII of 2002;
Update on 06.05.2023). Note that provisions of the 1983 President's Order are designated
as Articles. This section formalizes the text of the 1983 Order itself. The Order is
"relevant legislation" under s. 2(c) of the Federal Ombudsmen Institutional Reforms Act,
2013, whose provisions prevail over it to the extent of inconsistency (s. 24); that overlay
(60-day disposal, 15 + 7-day agency comments, holdover) is formalized in section 6. -/

def wafaqiTenureText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 4(1)"
    pdfFile := wafaqiPdf
    pdfPage := 4
    verbatim := "(1) The Mohtasib shall hold office for a period of four years and shall not be eligible for any extension of tenure or for re-appointment as Mohtasib under any circumstances." }

/-- Article 4(1): Wafaqi Mohtasib's fixed single term (4 years). -/
def wafaqiTermYears : Nat := 4

/-- Article 4(1): tenure extension is strictly barred under all circumstances. -/
def wafaqiExtensionAllowed : Bool := false

/-- Article 4(1): re-appointment as Mohtasib is strictly barred under all circumstances. -/
def wafaqiReappointmentAllowed : Bool := false

def wafaqiCoolingOffText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 5(2)"
    pdfFile := wafaqiPdf
    pdfPage := 4
    verbatim := "(2) The Mohtasib shall not hold any office of profit in the service of Pakistan before the expiration of two years after he has ceased to hold that office; nor shall be eligible during the tenure of office and for a period of two years thereafter for election as a member of Parliament or a Provincial Assembly or any local body or take part in any political activity." }

/-- Article 5(2): post-office disqualification period (2 years). -/
def wafaqiPostOfficeCoolingOffYears : Nat := 2

def wafaqiSjcHearingText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 6(2), proviso"
    pdfFile := wafaqiPdf
    pdfPage := 4
    verbatim := "Provided that the Mohtasib may, if he sees fit and appropriate to refute any charges, request an open public evidentiary hearing before the Supreme Judicial Council and, if such a hearing is not held within thirty days of the receipt of such request or not concluded with in ninety days of its receipt, the Mohtasib will be absolved of any and all stigma whatever." }

/-- Article 6(2), proviso: SJC hearing must be held within 30 days of receipt of request. -/
def wafaqiSjcHearingHoldMaxDays : Nat := 30

/-- Article 6(2), proviso: SJC hearing must be concluded within 90 days of receipt of request. -/
def wafaqiSjcHearingConcludeMaxDays : Nat := 90

/-- Article 6(2), proviso: automatic absolution of stigma if the SJC hearing is not held
within 30 days OR not concluded within 90 days of receipt of the Mohtasib's request. -/
def wafaqiAbsolvedOfStigma (daysToHold daysToConclude : Nat) : Bool :=
  decide (wafaqiSjcHearingHoldMaxDays < daysToHold ∨
    wafaqiSjcHearingConcludeMaxDays < daysToConclude)

def wafaqiComplaintLimitText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 10(3)"
    pdfFile := wafaqiPdf
    pdfPage := 6
    verbatim := "(3) A complaint shall be made not later than three months from the day on which the person aggrieved first had the notice of the matter alleged in the complaint, but the Mohtasib may conduct an investigation pursuant to a complaint which is not within time if he considers that there are special circumstances which make it proper fro him to do so." }

/-- Article 10(3): ordinary limitation period for lodging a complaint (3 months from first
notice; discretionary condonation in special circumstances is not modeled as a right). -/
def wafaqiComplaintLimitMonths : Nat := 3

/-- Article 10(3): whether a complaint is timely as of right using caller-supplied calendar
month arithmetic (`addCalendarMonths`): made on or after the day of first notice
(`noticeDay ≤ filingDay`) and not later than 3 months from it. -/
def wafaqiComplaintTimelyAsOfRight
    (noticeDay filingDay : Nat) (addCalendarMonths : Nat → Nat → Nat) : Bool :=
  decide (noticeDay ≤ filingDay) &&
    decide (filingDay ≤ addCalendarMonths noticeDay wafaqiComplaintLimitMonths)

def wafaqiAgencyReplyText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 10(4), proviso"
    pdfFile := wafaqiPdf
    pdfPage := 6
    verbatim := "Provided that the Mohtasib may proceed with the investigation if no response to the notice is received by him from such principal officer or other person within thirty days of the receipt of the notice or within such longer period as may have been allowed by the Mohtasib." }

/-- Article 10(4), proviso: agency reply period before Mohtasib may proceed (30 days from
receipt of the notice, "or within such longer period as may have been allowed by the
Mohtasib"). Original Order text; see s. 9(1) of the 2013 Act in section 6. -/
def wafaqiAgencyNoticeReplyDays : Nat := 30

def wafaqiImplementationText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 11(1)–(2)"
    pdfFile := wafaqiPdf
    pdfPage := 7
    verbatim := "(2) The Agency shall, within such time as may be specified by the Mohtasib, inform him about the action taken on his recommendations or the reasons for not complying with the same." }

/-- Article 11(1): no fixed statutory decision day-limit is prescribed in the 1983 Order
itself (the 2013 Act, s. 9(5), supplies a 60-day disposal period; see section 6). -/
def wafaqiDecisionStatutoryDays : Option Nat := none

/-- Article 11(2): no fixed statutory implementation day-limit; time is specified case-by-case
by the Mohtasib. -/
def wafaqiImplementationStatutoryDays : Option Nat := none

def wafaqiReferenceReportText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 13"
    pdfFile := wafaqiPdf
    pdfPage := 8
    verbatim := "the Mohtasib may refer the case to the concerned authority for appropriate corrective or disciplinary action, or both corrective and disciplinary action, and the said authority shall inform the Mohtasib within thirty days of receipt of reference of the action taken." }

/-- Article 13: report-back clock on corrective/disciplinary reference (30 days). -/
def wafaqiDisciplinaryReferenceReportDays : Nat := 30

def wafaqiContemptAppealText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 16(2)"
    pdfFile := wafaqiPdf
    pdfPage := 10
    verbatim := "(2) Any person sentenced under clause (1) may, notwithstanding anything herein contained, within thirty days of the order, appeal to the Supreme Court." }

/-- Article 16(2): limitation for appealing a contempt sentence to the Supreme Court (30 days). -/
def wafaqiContemptAppealScDays : Nat := 30

def wafaqiAnnualReportText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 28(1)"
    pdfFile := wafaqiPdf
    pdfPage := 12
    verbatim := "Within three months of the conclusion of the calendar year to which the report pertains, the Mohtasib shall submit an Annual Report to the President." }

/-- Article 28(1): Annual Report due to President within 3 months of calendar-year end. -/
def wafaqiAnnualReportMaxMonths : Nat := 3

def wafaqiRepresentationPresidentText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 32"
    pdfFile := wafaqiPdf
    pdfPage := 13
    verbatim := "Any person aggrieved by a decision or order of the Mohtasib may, within thirty days of the decision or order, make a representation to the President, who may pass such order thereon as he may deem fit." }

/-- Article 32: representation to the President must be made within 30 days of the decision
or order. -/
def wafaqiRepresentationToPresidentDays : Nat := 30

/-- Article 32: timeliness check for a representation to the President: made on or after the
day of the decision or order (`decisionDay ≤ filingDay`) and within 30 days of it. -/
def wafaqiRepresentationTimely (decisionDay filingDay : Nat) : Bool :=
  decide (decisionDay ≤ filingDay) &&
    decide (filingDay ≤ decisionDay + wafaqiRepresentationToPresidentDays)

def wafaqiDeemedServiceText : StatutoryText :=
  { act := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. I of 1983)"
    citation := "Article 34(1)(ii) and (iv)"
    pdfFile := wafaqiPdf
    pdfPage := 13
    verbatim := "in which case service shall be deemed to have been effected ten days after the aforesaid mailing; | in which case service shall be deemed to been effected on the day of the publication of the newspaper." }

/-- Article 34(1)(ii): deemed postal service offset (10 days after mailing). -/
def wafaqiPostalDeemedServiceDays : Nat := 10

/-- Article 34(1)(iv): deemed newspaper-publication service offset (0 days — same day). -/
def wafaqiNewspaperDeemedServiceDays : Nat := 0

/-- **Wafaqi Mohtasib Art. 6(2) proviso:** exact boundaries for automatic absolution of
stigma when SJC hearing holding (30 days) or conclusion (90 days) clocks are exceeded. -/
theorem wafaqi_sjc_hearing_absolution_boundaries :
    wafaqiAbsolvedOfStigma 30 90 = false ∧
    wafaqiAbsolvedOfStigma 31 90 = true ∧
    wafaqiAbsolvedOfStigma 30 91 = true ∧
    wafaqiAbsolvedOfStigma 31 91 = true := by
  decide +kernel

/-- **Wafaqi Mohtasib Art. 32 boundary:** day `d + 30` is timely; day `d + 31` is out of time;
a representation dated before the decision or order is never timely. -/
theorem wafaqi_representation_boundary (d : Nat) :
    wafaqiRepresentationTimely d (d + 30) = true ∧
    wafaqiRepresentationTimely d (d + 31) = false ∧
    (∀ filingDay, filingDay < d → wafaqiRepresentationTimely d filingDay = false) :=
  ⟨z_window_true (Nat.le_add_right d 30) (Nat.le_refl _),
   z_window_late (Nat.lt_succ_self _),
   fun _ hBefore => z_window_early hBefore⟩

/-- **Wafaqi Mohtasib Order, 1983 exact clocks (original Order text) and five-way 30-day
procedural convergence.** -/
theorem wafaqi_clocks_exact :
    wafaqiTermYears = 4 ∧ wafaqiExtensionAllowed = false ∧ wafaqiReappointmentAllowed = false ∧
    wafaqiPostOfficeCoolingOffYears = 2 ∧
    wafaqiSjcHearingHoldMaxDays = 30 ∧ wafaqiSjcHearingConcludeMaxDays = 90 ∧
    wafaqiComplaintLimitMonths = 3 ∧
    wafaqiAgencyNoticeReplyDays = 30 ∧
    wafaqiDecisionStatutoryDays = none ∧ wafaqiImplementationStatutoryDays = none ∧
    wafaqiDisciplinaryReferenceReportDays = 30 ∧
    wafaqiContemptAppealScDays = 30 ∧
    wafaqiAnnualReportMaxMonths = 3 ∧
    wafaqiRepresentationToPresidentDays = 30 ∧
    wafaqiPostalDeemedServiceDays = 10 ∧ wafaqiNewspaperDeemedServiceDays = 0 := by
  decide +kernel

/-! ## 5. Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)

All provisions verified directly against the official primary-source PDF. This section
formalizes the text of the 2000 Ordinance itself. The Ordinance is "relevant legislation"
under s. 2(c) of the Federal Ombudsmen Institutional Reforms Act, 2013, whose provisions
prevail over it to the extent of inconsistency (s. 24); that overlay is formalized in
section 6. -/

def ftoTenureText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 4(1)"
    pdfFile := ftoPdf
    pdfPage := 5
    verbatim := "The Federal Tax Ombudsman shall hold office for a period of four years and shall not be eligible for any extension of tenure or reappointment as Federal Tax Ombudsman." }

/-- Section 4(1): Federal Tax Ombudsman's fixed single term (4 years). -/
def ftoTermYears : Nat := 4

/-- Section 4(1): tenure extension is strictly barred. -/
def ftoExtensionAllowed : Bool := false

/-- Section 4(1): reappointment as Federal Tax Ombudsman is strictly barred. -/
def ftoReappointmentAllowed : Bool := false

def ftoCoolingOffText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 5(2)"
    pdfFile := ftoPdf
    pdfPage := 6
    verbatim := "(2) The Federal Tax Ombudsman shall not hold any office of profit in the service of Pakistan before the expiration of two years after he has ceased to hold that office; nor shall he be eligible during the tenure of office and for a period of two years thereafter for election as a member of Majlis-e-Shoora (Parliament) or a Provincial Assembly or any local body or take part in any political activity." }

/-- Section 5(2): post-office disqualification period (2 years). -/
def ftoPostOfficeCoolingOffYears : Nat := 2

def ftoSjcHearingText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 6(2), proviso"
    pdfFile := ftoPdf
    pdfPage := 6
    verbatim := "Provided that the Federal Tax Ombudsman may, if he sees fit and appropriate to refute any charges, request an open public evidentiary hearing before the Supreme Judicial Council and, if such a hearing is not held within thirty days of the receipt of such request or not concluded within ninety days of its receipts, the Federal Tax Ombudsman well be absolved of any charge whatever." }

/-- Section 6(2), proviso: SJC hearing must be held within 30 days of receipt of request. -/
def ftoSjcHearingHoldMaxDays : Nat := 30

/-- Section 6(2), proviso: SJC hearing must be concluded within 90 days of receipt of request. -/
def ftoSjcHearingConcludeMaxDays : Nat := 90

/-- Section 6(2), proviso: automatic absolution of charge if either SJC clock is missed. -/
def ftoAbsolvedOfCharge (daysToHold daysToConclude : Nat) : Bool :=
  decide (ftoSjcHearingHoldMaxDays < daysToHold ∨
    ftoSjcHearingConcludeMaxDays < daysToConclude)

def ftoComplaintLimitText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 10(3)"
    pdfFile := ftoPdf
    pdfPage := 7
    verbatim := "(3) A complaint shall be made not later than six months from the day on which the person aggrieved first had the notice of the matter alleged in the complaint, but the Federal Tax Ombudsman may conduct any investigation pursuant to a complaint which is not within time if he considers that there are special circumstances which he deems proper in he interest of justice to entertain the complaint." }

/-- Section 10(3): ordinary complaint limitation (6 months from first notice — double
Wafaqi Mohtasib's 3-month clock). -/
def ftoComplaintLimitMonths : Nat := 6

/-- Section 10(3): whether a complaint is timely as of right using caller-supplied calendar
month arithmetic (`addCalendarMonths`): made on or after the day of first notice
(`noticeDay ≤ filingDay`) and not later than 6 months from it. -/
def ftoComplaintTimelyAsOfRight
    (noticeDay filingDay : Nat) (addCalendarMonths : Nat → Nat → Nat) : Bool :=
  decide (noticeDay ≤ filingDay) &&
    decide (filingDay ≤ addCalendarMonths noticeDay ftoComplaintLimitMonths)

def ftoAgencyReplyText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 10(4), proviso"
    pdfFile := ftoPdf
    pdfPage := 7
    verbatim := "Provided that the Federal Tax Ombudsman may proceed with the investigation if no response to the notice is received by him from the Secretary or other person within thirty days of the receipt of" }

/-- Section 10(4), proviso: Revenue Division reply period before FTO may proceed (30 days
from receipt of the notice). Original Ordinance text; see s. 9(1) of the 2013 Act in
section 6. -/
def ftoRevenueReplyDays : Nat := 30

def ftoDecisionClockText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 11(1)"
    pdfFile := ftoPdf
    pdfPage := 8
    verbatim := "If the Federal Tax Ombudsman is of opinion that the matter considered amounts to maladministration, he shall communicate his finding with a recommendation to the Revenue Division within a period of sixty days from the date of receipt of the complaint, reference or motion, as the case may be." }

/-- Section 11(1): fixed 60-day clock for the positive case only — where the FTO "is of
opinion that the matter considered amounts to maladministration", the finding with a
recommendation must be communicated to the Revenue Division within 60 days from receipt of
the complaint, reference or motion. Section 11(1) is not a general decision clock: the
Ordinance fixes no period for closing a matter without a maladministration finding (the
2013 Act, s. 9(5), separately requires every complaint to be disposed of within 60 days;
see section 6). -/
def ftoDecisionStatutoryDays : Option Nat := some 60

/-- Section 11(1): timeliness check for communicating a maladministration finding and
recommendation to the Revenue Division: on or after receipt of the complaint, reference or
motion (`receiptDay ≤ revenueCommunicationDay`) and within 60 days of it. -/
def ftoFindingTimely (receiptDay revenueCommunicationDay : Nat) : Bool :=
  decide (receiptDay ≤ revenueCommunicationDay) &&
    decide (revenueCommunicationDay ≤ receiptDay + 60)

def ftoImplementationClockText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 12(2)"
    pdfFile := ftoPdf
    pdfPage := 9
    verbatim := "(2) It shall be the duty of the Revenue Division and the Tax Employee to implement the finding made under sections 11 and 12 within thirty days of such decision being communicated to the concerned Tax Employee." }

/-- Section 12(2): fixed statutory implementation clock for the Revenue Division and the Tax
Employee (30 days from the decision "being communicated to the concerned Tax Employee").
The trigger is communication to the Tax Employee, a different event from the s. 11(1)
communication to the Revenue Division; the Ordinance does not require the two to happen on
the same day. -/
def ftoImplementationStatutoryDays : Option Nat := some 30

/-- Section 12(2): timeliness check for implementation: on or after the day the decision is
communicated to the concerned Tax Employee
(`taxEmployeeCommunicationDay ≤ implementationDay`) and within 30 days of it. -/
def ftoImplementationTimely (taxEmployeeCommunicationDay implementationDay : Nat) : Bool :=
  decide (taxEmployeeCommunicationDay ≤ implementationDay) &&
    decide (implementationDay ≤ taxEmployeeCommunicationDay + 30)

def ftoReferenceReportText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 13"
    pdfFile := ftoPdf
    pdfPage := 9
    verbatim := "and the Revenue Division shall inform the Federal Tax Ombudsman within thirty days of the receipt of reference of the action taken." }

/-- Section 13: Revenue Division report-back clock on corrective/disciplinary reference (30 days). -/
def ftoDisciplinaryReferenceReportDays : Nat := 30

def ftoContemptAppealText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 16(2)"
    pdfFile := ftoPdf
    pdfPage := 11
    verbatim := "(2) Any person sentenced under sub-section (1) may, notwithstanding anything herein contained, within thirty days of the passing of the order, appeal to the Supreme Court." }

/-- Section 16(2): limitation for appealing a contempt sentence to the Supreme Court (30 days). -/
def ftoContemptAppealScDays : Nat := 30

def ftoAnnualReportText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 28(1)"
    pdfFile := ftoPdf
    pdfPage := 13
    verbatim := "Within three months of the conclusion of the calendar year to which the report pertains, the Federal Tax Ombudsman shall submit an Annual Report to the President." }

/-- Section 28(1): Annual Report due to President within 3 months of calendar-year end. -/
def ftoAnnualReportMaxMonths : Nat := 3

def ftoRepresentationPresidentText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 32"
    pdfFile := ftoPdf
    pdfPage := 14
    verbatim := "The Revenue Division or any person aggrieved by a recommendation of the Federal Tax Ombudsman may, within thirty days of the recommendation, make a representation to the President who may pass such order thereon as he may deem fit." }

/-- Section 32: representation to the President within 30 days of the FTO recommendation. -/
def ftoRepresentationToPresidentDays : Nat := 30

/-- Section 32: timeliness check for a representation to the President: made on or after the
day of the recommendation (`recommendationDay ≤ filingDay`) and within 30 days of it. -/
def ftoRepresentationTimely (recommendationDay filingDay : Nat) : Bool :=
  decide (recommendationDay ≤ filingDay) &&
    decide (filingDay ≤ recommendationDay + ftoRepresentationToPresidentDays)

def ftoDeemedServiceText : StatutoryText :=
  { act := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000)"
    citation := "Section 34(1)(b) and (d)"
    pdfFile := ftoPdf
    pdfPage := 15
    verbatim := "in which case service shall be deemed to have been effected ten days after the aforesaid mailing; | in which case service shall be deemed to have been effected on the day of the publication of the newspaper." }

/-- Section 34(1)(b): deemed postal service offset (10 days after mailing). -/
def ftoPostalDeemedServiceDays : Nat := 10

/-- Section 34(1)(d): deemed newspaper-publication service offset (0 days — same day). -/
def ftoNewspaperDeemedServiceDays : Nat := 0

/-- **FTO ss. 11(1), 12(2), 32 exact boundaries:** maladministration finding communicated to
the Revenue Division within 60 days of receipt, implementation within 30 days of
communication to the concerned Tax Employee, and representation to the President within 30
days of the recommendation. -/
theorem fto_core_clock_boundaries (d : Nat) :
    ftoFindingTimely d (d + 60) = true ∧ ftoFindingTimely d (d + 61) = false ∧
    ftoImplementationTimely d (d + 30) = true ∧ ftoImplementationTimely d (d + 31) = false ∧
    ftoRepresentationTimely d (d + 30) = true ∧ ftoRepresentationTimely d (d + 31) = false :=
  ⟨z_window_true (Nat.le_add_right d 60) (Nat.le_refl _),
   z_window_late (Nat.lt_succ_self _),
   z_window_true (Nat.le_add_right d 30) (Nat.le_refl _),
   z_window_late (Nat.lt_succ_self _),
   z_window_true (Nat.le_add_right d 30) (Nat.le_refl _),
   z_window_late (Nat.lt_succ_self _)⟩

/-- **FTO end-to-end redress with a communication gap:** s. 11(1) gives 60 days to
communicate a maladministration finding to the Revenue Division, and s. 12(2) gives 30 days
to implement, running from communication to the concerned Tax Employee. If the Tax Employee
is informed at most `gap` days after the Revenue Division, implementation completes within
`60 + gap + 30` days of receipt. The Ordinance fixes no value for `gap`. -/
theorem fto_end_to_end_redress_with_communication_gap
    (receiptDay revenueCommunicationDay taxEmployeeCommunicationDay implDay gap : Nat)
    (hFind : ftoFindingTimely receiptDay revenueCommunicationDay = true)
    (hGap : taxEmployeeCommunicationDay ≤ revenueCommunicationDay + gap)
    (hImpl : ftoImplementationTimely taxEmployeeCommunicationDay implDay = true) :
    implDay ≤ receiptDay + 60 + gap + 30 := by
  have h1 : revenueCommunicationDay ≤ receiptDay + 60 := (z_window_bounds hFind).2
  have h2 : implDay ≤ taxEmployeeCommunicationDay + 30 := (z_window_bounds hImpl).2
  have h3 : revenueCommunicationDay + gap ≤ receiptDay + 60 + gap := Nat.add_le_add_right h1 gap
  have h4 : taxEmployeeCommunicationDay + 30 ≤ receiptDay + 60 + gap + 30 :=
    Nat.add_le_add_right (Nat.le_trans hGap h3) 30
  exact Nat.le_trans h2 h4

/-- **FTO end-to-end statutory redress envelope (same-day communication only):** the
`60 + 30 = 90`-day envelope holds when the s. 11(1) communication of the finding to the
Revenue Division and the s. 12(2) communication of the decision to the concerned Tax
Employee occur on the same day (`hSameDay`). Then a finding communicated within 60 days of
receipt and implemented within 30 days of that communication is implemented no earlier than
receipt and no later than 90 days after it.

The same-day premise is an assumption, not a statutory rule: s. 12(2) starts its 30 days on
communication to the Tax Employee, and nothing in the Ordinance requires that to coincide
with communication to the Revenue Division (see
`fto_ninety_day_envelope_needs_same_day_communication`). The envelope also concerns only
the s. 11(1) case of a positive maladministration finding with a recommendation, not every
decision on a complaint. -/
theorem fto_end_to_end_redress_ninety_days
    (receiptDay revenueCommunicationDay taxEmployeeCommunicationDay implDay : Nat)
    (hSameDay : taxEmployeeCommunicationDay = revenueCommunicationDay)
    (hFind : ftoFindingTimely receiptDay revenueCommunicationDay = true)
    (hImpl : ftoImplementationTimely taxEmployeeCommunicationDay implDay = true) :
    receiptDay ≤ implDay ∧ implDay ≤ receiptDay + 90 := by
  have hF := z_window_bounds hFind
  have hI := z_window_bounds hImpl
  rw [hSameDay] at hI
  refine ⟨Nat.le_trans hF.1 hI.1, ?_⟩
  have h3 : revenueCommunicationDay + 30 ≤ (receiptDay + 60) + 30 := Nat.add_le_add_right hF.2 30
  rw [Nat.add_assoc] at h3
  exact Nat.le_trans hI.2 h3

/-- **FTO 90-day envelope fails without same-day communication:** with receipt on day 0, a
finding communicated to the Revenue Division on day 60 (timely under s. 11(1)), the Tax
Employee informed on day 70, and implementation on day 100 (timely under s. 12(2)), both
statutory clocks are met yet implementation falls after day 90. -/
theorem fto_ninety_day_envelope_needs_same_day_communication :
    ftoFindingTimely 0 60 = true ∧
    ftoImplementationTimely 70 100 = true ∧
    ¬ (100 ≤ 0 + 90) := by
  decide +kernel

/-- **FTO Ordinance, 2000 exact clocks summary (original Ordinance text).** -/
theorem fto_clocks_exact :
    ftoTermYears = 4 ∧ ftoExtensionAllowed = false ∧ ftoReappointmentAllowed = false ∧
    ftoPostOfficeCoolingOffYears = 2 ∧
    ftoSjcHearingHoldMaxDays = 30 ∧ ftoSjcHearingConcludeMaxDays = 90 ∧
    ftoComplaintLimitMonths = 6 ∧
    ftoRevenueReplyDays = 30 ∧
    ftoDecisionStatutoryDays = some 60 ∧ ftoImplementationStatutoryDays = some 30 ∧
    ftoDisciplinaryReferenceReportDays = 30 ∧
    ftoContemptAppealScDays = 30 ∧
    ftoAnnualReportMaxMonths = 3 ∧
    ftoRepresentationToPresidentDays = 30 ∧
    ftoPostalDeemedServiceDays = 10 ∧ ftoNewspaperDeemedServiceDays = 0 := by
  decide +kernel

/-! ## 6. Federal Ombudsmen Institutional Reforms Act, 2013 (XIV of 2013) — overriding overlay

All provisions verified directly against the official primary-source PDF (Act No. XIV of
2013, 20th March, 2013; 7 pages). The Act's short title in s. 1(1) is the "Federal Ombudsmen
Institutional Reforms Act, 2013". It standardizes the laws on the federal ombudsmen: its
provisions apply to every Ombudsman appointed under the "relevant legislation" of s. 2(c)
— which names both the 1983 Wafaqi Mohtasib Order (section 4 above) and the 2000 Federal
Tax Ombudsman Ordinance (section 5 above) — and prevail over that legislation to the extent
of inconsistency (s. 24).

Modeled here: ss. 2(c), 3, 9(1), 9(5), 14(1)/(2)/(5), and 24. Not modeled: the s. 9(2)
7-day adjournment cap, the s. 9(4) 15-day report on disciplinary action, the s. 11 60-day
stay, the s. 13 review (30 days to file, 45 days to decide), and the s. 16 15-day supply of
copies. -/

def reformRelevantLegislationText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013 (XIV of 2013)"
    citation := "Section 2(c)"
    pdfFile := reformPdf
    pdfPage := 3
    verbatim := "(c) “relevant legislation” means, the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. No.l of 1983), the Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000), the Insurance Ordinance, 2000 (Ordinance No. XXXIX of 2000), the Banking Companies Ordinance, 1962 (LVII of 1962), and the Protection against Harassment of Women at the Workplace Act, 2010 (IV of 2010)." }

/-- Section 2(c): the five enactments that are "relevant legislation". (The PDF text layer
prints the 1983 Order's number as `P.O. No.l of 1983`, reproduced verbatim above.) -/
inductive RelevantLegislation where
  | wafaqiMohtasibOrder1983
  | federalTaxOmbudsmanOrdinance2000
  | insuranceOrdinance2000
  | bankingCompaniesOrdinance1962
  | harassmentOfWomenAtWorkplaceAct2010
  deriving DecidableEq, Repr

/-- Section 2(c): the exhaustive list of relevant legislation, in statutory order. -/
def reformRelevantLegislation : List RelevantLegislation :=
  [.wafaqiMohtasibOrder1983, .federalTaxOmbudsmanOrdinance2000, .insuranceOrdinance2000,
   .bankingCompaniesOrdinance1962, .harassmentOfWomenAtWorkplaceAct2010]

/-- Section 2(c): whether an enactment is "relevant legislation" overlaid by the 2013 Act. -/
def reformIsRelevantLegislation (law : RelevantLegislation) : Bool :=
  reformRelevantLegislation.contains law

def reformTenureText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013 (XIV of 2013)"
    citation := "Section 3"
    pdfFile := reformPdf
    pdfPage := 3
    verbatim := "The Ombudsman shall hold office for a period of four years and shall not be eligible for any extension of tenure or re-appointment as Ombudsman under any circumstances:" }

/-- Section 3: every Ombudsman's fixed term under the 2013 Act (4 years). -/
def reformTermYears : Nat := 4

/-- Section 3: extension of tenure is barred "under any circumstances". -/
def reformExtensionAllowed : Bool := false

/-- Section 3: re-appointment as Ombudsman is barred "under any circumstances". -/
def reformReappointmentAllowed : Bool := false

def reformHoldoverText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013 (XIV of 2013)"
    citation := "Section 3, proviso"
    pdfFile := reformPdf
    pdfPage := 4
    verbatim := "Provided that the Ombudsman shall continue to hold office after expiry of his tenure till his successor enters upon the office." }

/-- Section 3 and proviso: whether the Ombudsman holds office. During the 4-year tenure the
Ombudsman holds office; after its expiry the Ombudsman continues to hold office until, and
only until, the successor enters upon the office. Neither the 1983 Order (Art. 4) nor the
2000 Ordinance (s. 4) contains a holdover clause. Resignation (s. 6) and removal (s. 5) are
not modeled. -/
def reformOmbudsmanHoldsOffice (tenureExpired successorEnteredOffice : Bool) : Bool :=
  !tenureExpired || !successorEnteredOffice

def reformAgencyCommentsText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013 (XIV of 2013)"
    citation := "Section 9(1)"
    pdfFile := reformPdf
    pdfPage := 4
    verbatim := "The Agency shall, if so required by the Ombudsman submit written comments in a complaint within fifteen days, and this period may be extended for a further period of seven days on a sufficient cause." }

/-- Section 9(1): period for the Agency's written comments when required by the Ombudsman
(15 days). -/
def reformAgencyCommentsDays : Nat := 15

/-- Section 9(1): single further extension available "on a sufficient cause" (7 days). -/
def reformAgencyCommentsExtensionDays : Nat := 7

/-- Section 9(1): outer limit for the Agency's written comments with the extension
(`15 + 7 = 22` days). -/
def reformAgencyCommentsMaxDays : Nat :=
  reformAgencyCommentsDays + reformAgencyCommentsExtensionDays

/-- Section 9(1): the applicable comments window — 15 days, or 22 days where the 7-day
extension has been granted on a sufficient cause. -/
def reformAgencyCommentsWindowDays : Bool → Nat
  | false => reformAgencyCommentsDays
  | true  => reformAgencyCommentsMaxDays

/-- Section 9(1): timeliness of the Agency's written comments: submitted on or after the day
the Ombudsman requires them (`requisitionDay ≤ submissionDay`) and within the applicable
window. Section 9(1) does not name the event from which the fifteen days run; the model
anchors them on the caller-supplied day of the Ombudsman's requirement. -/
def reformAgencyCommentsTimely
    (requisitionDay submissionDay : Nat) (extensionGrantedOnSufficientCause : Bool) : Bool :=
  decide (requisitionDay ≤ submissionDay) &&
    decide (submissionDay ≤
      requisitionDay + reformAgencyCommentsWindowDays extensionGrantedOnSufficientCause)

def reformDisposalText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013 (XIV of 2013)"
    citation := "Section 9(5)"
    pdfFile := reformPdf
    pdfPage := 4
    verbatim := "(5) The Ombudsman shall dispose of the complaint within a period of sixty days." }

/-- Section 9(5): uniform period within which every Ombudsman under the relevant legislation
shall dispose of a complaint (60 days). -/
def reformDisposalDays : Nat := 60

/-- Section 9(5): timeliness of disposal: on or after the start of the period
(`complaintDay ≤ disposalDay`) and within 60 days of it. Section 9(5) does not name the
event from which the sixty days run; the model anchors them on the caller-supplied
`complaintDay`. -/
def reformDisposalTimely (complaintDay disposalDay : Nat) : Bool :=
  decide (complaintDay ≤ disposalDay) && decide (disposalDay ≤ complaintDay + reformDisposalDays)

def reformRepresentationText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013 (XIV of 2013)"
    citation := "Section 14(1), (2) and (5)"
    pdfFile := reformPdf
    pdfPage := 5
    verbatim := "(1) Any person or party aggrieved by a decision, order, findings or recommendations of an Ombudsman may file representation to the President within thirty days of the decision, order, findings or recommendations. | (2) The operation of the impugned order, decision, findings or recommendation shall remain suspended for period of sixty days, if the representation is made as per sub-section (1). | (5) The representation shall be decided within ninety days." }

/-- Section 14(1): representation to the President within 30 days of the decision, order,
findings or recommendations. -/
def reformRepresentationToPresidentDays : Nat := 30

/-- Section 14(2): suspension of the impugned order, decision, findings or recommendation
where a representation is made as per s. 14(1) (60 days). -/
def reformRepresentationSuspensionDays : Nat := 60

/-- Section 14(5): period within which the representation shall be decided (90 days). -/
def reformRepresentationDecisionDays : Nat := 90

/-- Section 14(1): timeliness of a representation to the President: filed on or after the
day of the decision, order, findings or recommendations (`decisionDay ≤ filingDay`) and
within 30 days of it. -/
def reformRepresentationTimely (decisionDay filingDay : Nat) : Bool :=
  decide (decisionDay ≤ filingDay) &&
    decide (filingDay ≤ decisionDay + reformRepresentationToPresidentDays)

def reformOverridingEffectText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013 (XIV of 2013)"
    citation := "Section 24(1)–(2)"
    pdfFile := reformPdf
    pdfPage := 6
    verbatim := "(1) The Provisions of this Act shall have effect notwithstanding anything contained in any other law for the time being in force. (2) In case there is a conflict between the provisions of this Act and the relevant legislation, the provisions of this Act to the extent of inconsistency, shall prevail." }

/-- Section 24: rule of precedence between a clock prescribed by the 2013 Act
(`actProvision`) and the clock, if any, in the relevant legislation on the same matter
(`originalProvision`). Where the Act prescribes a clock (`some v`) it has effect
notwithstanding the other law and prevails to the extent of inconsistency; where the Act is
silent (`none`) the relevant legislation continues to govern. Deciding which original
provision deals with the same matter as a provision of the Act is a legal characterization
made by the caller in pairing the two arguments. -/
def reformPrevails (actProvision originalProvision : Option Nat) : Option Nat :=
  match actProvision with
  | some v => some v
  | none => originalProvision

/-- Wafaqi Mohtasib disposal clock once s. 9(5) of the 2013 Act is overlaid on Art. 11 of
the 1983 Order (which fixes none). -/
def wafaqiDisposalDaysUnder2013Act : Option Nat :=
  reformPrevails (some reformDisposalDays) wafaqiDecisionStatutoryDays

/-- Federal Tax Ombudsman disposal clock once s. 9(5) of the 2013 Act is overlaid on
s. 11(1) of the 2000 Ordinance. The two are numerically the same (60 days) but s. 9(5)
covers the disposal of every complaint, whereas s. 11(1) covers only communication of a
positive maladministration finding. -/
def ftoDisposalDaysUnder2013Act : Option Nat :=
  reformPrevails (some reformDisposalDays) ftoDecisionStatutoryDays

/-- Outer limit for an Agency's required written comments to the Wafaqi Mohtasib once
s. 9(1) of the 2013 Act is overlaid on the 30-day notice-reply proviso to Art. 10(4). The
pairing is a modeling reading: Art. 10(4) is framed as the point after which the Mohtasib
"may proceed with the investigation" absent a response (30 days or a longer period he
allows), while s. 9(1) is framed as the Agency's duty, backed by disciplinary action under
s. 9(3). The model records s. 9(1) as the operative limit for comments required under it;
it does not assert a textual repeal of the proviso. -/
def wafaqiAgencyCommentsMaxDaysUnder2013Act : Option Nat :=
  reformPrevails (some reformAgencyCommentsMaxDays) (some wafaqiAgencyNoticeReplyDays)

/-- Outer limit for the Revenue Division's required written comments to the Federal Tax
Ombudsman once s. 9(1) of the 2013 Act is overlaid on the 30-day notice-reply proviso to
s. 10(4), on the same modeling reading as `wafaqiAgencyCommentsMaxDaysUnder2013Act`. -/
def ftoAgencyCommentsMaxDaysUnder2013Act : Option Nat :=
  reformPrevails (some reformAgencyCommentsMaxDays) (some ftoRevenueReplyDays)

/-- **2013 Act s. 2(c):** exactly five enactments are relevant legislation, and both the
1983 Wafaqi Mohtasib Order and the 2000 Federal Tax Ombudsman Ordinance are among them. -/
theorem reform_relevant_legislation_covers_both_ombudsmen :
    reformRelevantLegislation.length = 5 ∧
    reformIsRelevantLegislation .wafaqiMohtasibOrder1983 = true ∧
    reformIsRelevantLegislation .federalTaxOmbudsmanOrdinance2000 = true ∧
    (∀ law, reformIsRelevantLegislation law = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro law
    cases law <;> decide +kernel

/-- **2013 Act s. 3 and proviso:** an Ombudsman holds office during the tenure and, after its
expiry, until the successor enters upon the office and no longer. The holdover is neither an
extension of tenure nor a re-appointment, both of which remain barred. -/
theorem reform_holdover_until_successor_enters :
    reformOmbudsmanHoldsOffice false false = true ∧
    reformOmbudsmanHoldsOffice true false = true ∧
    reformOmbudsmanHoldsOffice true true = false ∧
    reformTermYears = 4 ∧
    reformExtensionAllowed = false ∧ reformReappointmentAllowed = false := by
  decide +kernel

/-- **2013 Act s. 9(1) agency comments window (`15 + 7 = 22` days):** without an extension,
comments on day `d + 15` are timely and on day `d + 16` late; with the 7-day extension on a
sufficient cause, day `d + 16` and day `d + 22` are timely and day `d + 23` is late. -/
theorem reform_agency_comments_fifteen_plus_seven (d : Nat) :
    reformAgencyCommentsDays = 15 ∧ reformAgencyCommentsExtensionDays = 7 ∧
    reformAgencyCommentsMaxDays = 22 ∧
    reformAgencyCommentsWindowDays false = 15 ∧ reformAgencyCommentsWindowDays true = 22 ∧
    reformAgencyCommentsTimely d (d + 15) false = true ∧
    reformAgencyCommentsTimely d (d + 16) false = false ∧
    reformAgencyCommentsTimely d (d + 16) true = true ∧
    reformAgencyCommentsTimely d (d + 22) true = true ∧
    reformAgencyCommentsTimely d (d + 23) true = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact z_window_true (Nat.le_add_right d 15) (Nat.le_refl (d + 15))
  · exact z_window_late (Nat.lt_succ_self (d + 15))
  · exact z_window_true (Nat.le_add_right d 16)
      (Nat.add_le_add_left (Nat.le_of_ble_eq_true (Eq.refl true) : 16 ≤ 22) d)
  · exact z_window_true (Nat.le_add_right d 22) (Nat.le_refl (d + 22))
  · exact z_window_late (Nat.lt_succ_self (d + 22))

/-- **2013 Act ss. 9(5) and 14(1) boundaries:** disposal on day `d + 60` is timely and on day
`d + 61` late; a representation to the President on day `d + 30` is timely and on day
`d + 31` late. -/
theorem reform_disposal_and_representation_boundaries (d : Nat) :
    reformDisposalTimely d (d + 60) = true ∧
    reformDisposalTimely d (d + 61) = false ∧
    reformRepresentationTimely d (d + 30) = true ∧
    reformRepresentationTimely d (d + 31) = false :=
  ⟨z_window_true (Nat.le_add_right d 60) (Nat.le_refl _),
   z_window_late (Nat.lt_succ_self _),
   z_window_true (Nat.le_add_right d 30) (Nat.le_refl _),
   z_window_late (Nat.lt_succ_self _)⟩

/-- **2013 Act s. 24 rule of precedence:** a clock prescribed by the Act governs whatever the
relevant legislation says on the same matter, and where the Act is silent the relevant
legislation is left untouched. -/
theorem reform_prevails_to_extent_of_inconsistency (v : Nat) (original : Option Nat) :
    reformPrevails (some v) original = some v ∧
    reformPrevails none original = original :=
  ⟨rfl, rfl⟩

/-- **2013 Act uniform 60-day disposal overlay (ss. 9(5), 24):** the original texts diverge
— the 1983 Order fixes no decision clock and the 2000 Ordinance fixes 60 days for a
maladministration finding — but once s. 9(5) is overlaid both the Wafaqi Mohtasib and the
Federal Tax Ombudsman are under the same 60-day disposal period. The last conjunct shows the
result does not depend on the original clock at all, so it holds for every relevant
legislation. -/
theorem reform_uniform_sixty_day_disposal_overlay :
    wafaqiDecisionStatutoryDays = none ∧ ftoDecisionStatutoryDays = some 60 ∧
    wafaqiDisposalDaysUnder2013Act = some 60 ∧
    ftoDisposalDaysUnder2013Act = some 60 ∧
    wafaqiDisposalDaysUnder2013Act = ftoDisposalDaysUnder2013Act ∧
    (∀ original : Option Nat, reformPrevails (some reformDisposalDays) original = some 60) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro original
    rfl

/-- **2013 Act uniform `15 + 7`-day agency comments overlay (ss. 9(1), 24):** both original
texts give a 30-day notice-reply window, and under s. 9(1) the outer limit for required
written comments before either Ombudsman is 22 days (15 plus a 7-day extension), strictly
shorter than the original 30 days. -/
theorem reform_uniform_agency_comments_overlay :
    wafaqiAgencyNoticeReplyDays = 30 ∧ ftoRevenueReplyDays = 30 ∧
    wafaqiAgencyCommentsMaxDaysUnder2013Act = some 22 ∧
    ftoAgencyCommentsMaxDaysUnder2013Act = some 22 ∧
    wafaqiAgencyCommentsMaxDaysUnder2013Act = ftoAgencyCommentsMaxDaysUnder2013Act ∧
    reformAgencyCommentsMaxDays < wafaqiAgencyNoticeReplyDays ∧
    reformAgencyCommentsMaxDays < ftoRevenueReplyDays := by
  decide +kernel

/-- **Federal Ombudsmen Institutional Reforms Act, 2013 exact modeled clocks summary.** -/
theorem reform_clocks_exact :
    reformTermYears = 4 ∧ reformExtensionAllowed = false ∧ reformReappointmentAllowed = false ∧
    reformAgencyCommentsDays = 15 ∧ reformAgencyCommentsExtensionDays = 7 ∧
    reformAgencyCommentsMaxDays = 22 ∧
    reformDisposalDays = 60 ∧
    reformRepresentationToPresidentDays = 30 ∧
    reformRepresentationSuspensionDays = 60 ∧
    reformRepresentationDecisionDays = 90 := by
  decide +kernel

/-! ## 7. Cross-Statute Comparative Theorems -/

/-- **Shared Ombudsman statutory architecture (original 1983 Order vs original 2000
Ordinance):** in the texts of the Wafaqi Mohtasib Order, 1983 and the Federal Tax Ombudsman
Ordinance, 2000 as formalized in sections 4 and 5 — before the 2013 Act overlay — the
thirteen modeled constants and flags below coincide (term, extension bar, re-appointment
bar, cooling-off, two SJC hearing clocks, notice reply, reference report, contempt appeal,
annual report, representation, and two deemed-service offsets).

The theorem equates those thirteen modeled values only. It does not assert that the
underlying provisions are worded identically. For example, Art. 10(4) addresses the notice
to the principal officer of the Agency while s. 10(4) addresses it to the Secretary of the
Revenue Division; Art. 13 has the concerned authority report back while s. 13 has the
Revenue Division report back and adds contempt action under s. 16; and Art. 32 runs from a
"decision or order" and is open to any person aggrieved, while s. 32 runs from a
"recommendation" and is also open to the Revenue Division. -/
theorem ombudsman_shared_statutory_architecture :
    wafaqiTermYears = ftoTermYears ∧
    wafaqiExtensionAllowed = ftoExtensionAllowed ∧
    wafaqiReappointmentAllowed = ftoReappointmentAllowed ∧
    wafaqiPostOfficeCoolingOffYears = ftoPostOfficeCoolingOffYears ∧
    wafaqiSjcHearingHoldMaxDays = ftoSjcHearingHoldMaxDays ∧
    wafaqiSjcHearingConcludeMaxDays = ftoSjcHearingConcludeMaxDays ∧
    wafaqiAgencyNoticeReplyDays = ftoRevenueReplyDays ∧
    wafaqiDisciplinaryReferenceReportDays = ftoDisciplinaryReferenceReportDays ∧
    wafaqiContemptAppealScDays = ftoContemptAppealScDays ∧
    wafaqiAnnualReportMaxMonths = ftoAnnualReportMaxMonths ∧
    wafaqiRepresentationToPresidentDays = ftoRepresentationToPresidentDays ∧
    wafaqiPostalDeemedServiceDays = ftoPostalDeemedServiceDays ∧
    wafaqiNewspaperDeemedServiceDays = ftoNewspaperDeemedServiceDays := by
  decide +kernel

/-- **Three exact divergences between the original Wafaqi Mohtasib Order (1983) and the
original FTO Ordinance (2000) texts:**
(1) FTO complaint limitation is 6 months — strictly longer and exactly double Wafaqi
Mohtasib's 3 months; (2) the FTO Ordinance has a 60-day clock for communicating a
maladministration finding (`some 60`) while the Wafaqi Mohtasib Order has none (`none`);
(3) the FTO Ordinance has a 30-day statutory implementation clock (`some 30`) while the
Wafaqi Mohtasib Order leaves implementation time to case-by-case specification (`none`).

These are comparisons of the two original texts. Divergence (2) is no longer the operative
position: s. 9(5) of the 2013 Act puts both offices under a uniform 60-day disposal period
(`reform_uniform_sixty_day_disposal_overlay`,
`ombudsman_2013_overlay_on_original_divergences`). -/
theorem ombudsman_three_statutory_divergences :
    ftoComplaintLimitMonths = 2 * wafaqiComplaintLimitMonths ∧
    wafaqiComplaintLimitMonths < ftoComplaintLimitMonths ∧
    wafaqiDecisionStatutoryDays = none ∧ ftoDecisionStatutoryDays = some 60 ∧
    wafaqiImplementationStatutoryDays = none ∧ ftoImplementationStatutoryDays = some 30 := by
  decide +kernel

/-- **2013 Act overlay on the three original divergences:** s. 9(5) removes the
decision-clock divergence (both offices: 60 days) and s. 9(1) puts both under the same
`15 + 7 = 22`-day comments window. The 2013 Act prescribes no complaint-limitation period
and no implementation period, so on those two matters the Act is silent (`none`) and the
original 3-month vs 6-month limitation and the `none` vs 30-day implementation clocks
continue to differ. The overlay also carries the same 4-year non-extendable,
non-renewable term and 30-day representation period that both original texts share. -/
theorem ombudsman_2013_overlay_on_original_divergences :
    wafaqiDisposalDaysUnder2013Act = ftoDisposalDaysUnder2013Act ∧
    wafaqiDisposalDaysUnder2013Act = some 60 ∧
    wafaqiAgencyCommentsMaxDaysUnder2013Act = ftoAgencyCommentsMaxDaysUnder2013Act ∧
    wafaqiAgencyCommentsMaxDaysUnder2013Act = some 22 ∧
    reformPrevails none (some wafaqiComplaintLimitMonths) = some 3 ∧
    reformPrevails none (some ftoComplaintLimitMonths) = some 6 ∧
    reformPrevails none wafaqiImplementationStatutoryDays = none ∧
    reformPrevails none ftoImplementationStatutoryDays = some 30 ∧
    reformTermYears = wafaqiTermYears ∧ reformTermYears = ftoTermYears ∧
    reformExtensionAllowed = wafaqiExtensionAllowed ∧
    reformReappointmentAllowed = ftoReappointmentAllowed ∧
    reformRepresentationToPresidentDays = wafaqiRepresentationToPresidentDays ∧
    reformRepresentationToPresidentDays = ftoRepresentationToPresidentDays := by
  decide +kernel

/-- **Ombudsman 3-to-6-month complaint limitation gap:** for any calendar month-addition
function, a complaint lodged on or after the day of first notice (`noticeDay ≤ filingDay`),
strictly after the 3-month anniversary and on or before the 6-month anniversary is
time-barred as of right before the Wafaqi Mohtasib (Art. 10(3)), yet timely as of right
before the Federal Tax Ombudsman (s. 10(3)). The 2013 Act does not alter either period. -/
theorem ombudsman_complaint_limitation_gap
    (noticeDay filingDay : Nat) (addCalendarMonths : Nat → Nat → Nat)
    (hNotice : noticeDay ≤ filingDay)
    (hAfter3 : addCalendarMonths noticeDay 3 < filingDay)
    (hWithin6 : filingDay ≤ addCalendarMonths noticeDay 6) :
    wafaqiComplaintTimelyAsOfRight noticeDay filingDay addCalendarMonths = false ∧
    ftoComplaintTimelyAsOfRight noticeDay filingDay addCalendarMonths = true :=
  ⟨z_window_late hAfter3, z_window_true hNotice hWithin6⟩

/-- **Chronological lower-bound anchors:** every timeliness predicate in this file rejects
an action dated strictly before its own statutory trigger (`actionDay < triggerDay`),
whatever the calendar function — PFM s. 18(1)(c) assessment before completion; CSA s. 14(2)
employment before retirement (off LPR); CSA s. 22(1) appeal before the order and s. 22(2)
representation before communication; Wafaqi Mohtasib Art. 10(3) complaint before notice and
Art. 32 representation before the decision; FTO s. 10(3) complaint, s. 11(1) finding,
s. 12(2) implementation and s. 32 representation before their triggers; and 2013 Act
s. 9(1) comments, s. 9(5) disposal and s. 14(1) representation before theirs. -/
theorem timeliness_predicates_reject_actions_before_trigger
    (triggerDay actionDay : Nat) (calendar : Nat → Nat → Nat) (extended : Bool)
    (hBefore : actionDay < triggerDay) :
    pfmImpactAssessmentTimely triggerDay actionDay calendar = false ∧
    csaPrivateEmploymentNeedsPriorApproval false triggerDay actionDay calendar = false ∧
    csaAppealTimely triggerDay actionDay = false ∧
    csaRepresentationTimely triggerDay actionDay = false ∧
    wafaqiComplaintTimelyAsOfRight triggerDay actionDay calendar = false ∧
    wafaqiRepresentationTimely triggerDay actionDay = false ∧
    ftoComplaintTimelyAsOfRight triggerDay actionDay calendar = false ∧
    ftoFindingTimely triggerDay actionDay = false ∧
    ftoImplementationTimely triggerDay actionDay = false ∧
    ftoRepresentationTimely triggerDay actionDay = false ∧
    reformAgencyCommentsTimely triggerDay actionDay extended = false ∧
    reformDisposalTimely triggerDay actionDay = false ∧
    reformRepresentationTimely triggerDay actionDay = false :=
  ⟨z_window_early hBefore, z_window_early hBefore, z_window_early hBefore,
   z_window_early hBefore, z_window_early hBefore, z_window_early hBefore,
   z_window_early hBefore, z_window_early hBefore, z_window_early hBefore,
   z_window_early hBefore, z_window_early hBefore, z_window_early hBefore,
   z_window_early hBefore⟩

/-- **Five-year review and impact parity:** SOE Act s. 4(1) ownership policy cycle and
PFM Act s. 18(1)(c) major development-project independent impact assessment share the
exact same 5-year statutory period. -/
theorem five_year_review_and_impact_parity :
    soePolicyReviewMaxYears = 5 ∧
    pfmProjectImpactAssessmentMaxYears = 5 ∧
    soePolicyReviewMaxYears = pfmProjectImpactAssessmentMaxYears := by
  decide +kernel

/-- **Three-year rolling planning parity:** PFM Act s. 2(m) medium-term budgetary horizon,
SOE Act s. 8(1) business plan, and SOE Act s. 8(4) statement of corporate intent all
specify an identical 3-year rolling horizon. -/
theorem three_year_rolling_planning_parity :
    pfmMediumTermHorizonYears = 3 ∧
    soeBusinessPlanYears = 3 ∧
    soeCorporateIntentYears = 3 ∧
    pfmMediumTermHorizonYears = soeBusinessPlanYears ∧
    soeBusinessPlanYears = soeCorporateIntentYears := by
  decide +kernel

/-- **Cross-statute post-office cooling-off hierarchy:** civil servants (CSA s. 14(2) proviso),
Wafaqi Mohtasib (Art. 5(2)), and Federal Tax Ombudsman (s. 5(2)) all share a 2-year
post-office cooling-off period, strictly shorter than the 3-year board cooling-off period
imposed on independent SOE directors after two consecutive terms (SOE Act s. 12(4)). -/
theorem post_office_cooling_off_hierarchy :
    csaPrivateEmploymentApprovalYears = 2 ∧
    wafaqiPostOfficeCoolingOffYears = 2 ∧
    ftoPostOfficeCoolingOffYears = 2 ∧
    soeIndependentCoolingOffYears = 3 ∧
    csaPrivateEmploymentApprovalYears < soeIndependentCoolingOffYears := by
  decide +kernel

/-- **Thirty-day administrative review and presidential representation convergence (default
windows):** the default CSA s. 22(1) appeal/review window, the CSA s. 22(2) representation
window, the Wafaqi Mohtasib Art. 32 and FTO s. 32 representations to the President, and the
2013 Act s. 14(1) representation to the President are all 30 days.

The convergence is of the 30-day figures only. The CSA s. 22(1) figure is a default that
rules may displace ("except as may be otherwise prescribed") and applies only where rules
provide an appeal or review; s. 22(2) applies only where none exists and, by its proviso,
not to fitness or promotion determinations. The triggers also differ: date of the order
(s. 22(1)), communication of the order (s. 22(2)), decision or order (Art. 32),
recommendation (s. 32), and decision, order, findings or recommendations (s. 14(1)). -/
theorem thirty_day_administrative_review_convergence :
    csaAppealOrReviewMaxDays = 30 ∧
    csaRepresentationMaxDays = 30 ∧
    wafaqiRepresentationToPresidentDays = 30 ∧
    ftoRepresentationToPresidentDays = 30 ∧
    reformRepresentationToPresidentDays = 30 := by
  decide +kernel

/-- **Public-entity and fiscal reporting ladder:** strict ascending ordering from SOE
half-yearly reporting (2 months) through GBE/autonomous accounts & Ombudsman annual reports
(3 months), SOE annual report (4 months), SOE annual report + summary publication outer
envelope (5 months), up to PFM year-end government performance monitoring report (6 months). -/
theorem public_entity_reporting_ladder :
    soeHalfYearlyReportMaxMonths < pfmGbeAccountsToFinanceMaxMonths ∧
    pfmGbeAccountsToFinanceMaxMonths = pfmAutonomousAccountsToFinanceMaxMonths ∧
    pfmAutonomousAccountsToFinanceMaxMonths = wafaqiAnnualReportMaxMonths ∧
    wafaqiAnnualReportMaxMonths = ftoAnnualReportMaxMonths ∧
    ftoAnnualReportMaxMonths < soeAnnualReportMaxMonths ∧
    soeAnnualReportMaxMonths < soeAnnualReportMaxMonths + soeAnnualSummaryPublishMaxMonths ∧
    soeAnnualReportMaxMonths + soeAnnualSummaryPublishMaxMonths <
      pfmYearEndPerformanceReportMaxMonths := by
  decide +kernel

/-- **Senior civil-service and SOE nomination BPS seniority ladder:**
BS-17 digital asset declaration (CSA s. 15A) < BPS-20 Additional Secretary feeder grade
(CSA s. 9(1) proviso(a)) < BPS-21 Secretary feeder grade (CSA s. 9(1) proviso(b)) =
BPS-21 Finance Secretary nominee minimum grade on SOE Board Nominations Committee
(SOE Act s. 10(1)(c)). -/
theorem bps_seniority_ladder :
    csaAssetDeclarationMinBps < csaAddlSecretaryFeederBps ∧
    csaAddlSecretaryFeederBps < csaSecretaryFeederBps ∧
    csaSecretaryFeederBps = soeFinanceNomineeMinBps := by
  decide +kernel

end Statutes.GovernanceAndOmbudsmen
