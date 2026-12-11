import Statutes.Source

/-! # Regulatory & Public-Safety Statutes
Formalization of exact penalty caps, governance thresholds and mandatory clocks from the official
primary-source PDFs:
1. Competition Act, 2010 — s. 38 penalty caps (with exact flat/percentage crossover) and
   s. 11 merger-review clocks (30-day Phase I, 90-day Phase II, deemed clearance)
2. State Bank of Pakistan Act, 1956 — Board & Monetary Policy Committee composition, quorum,
   s. 9C monetary-financing prohibition, s. 14 terms of office
3. Zainab Alert, Response and Recovery Act, 2020 — 2-hour police notification, 3-month trial
   completion, s. 9 punishment range

All theorems are kernel-checked with zero axioms. -/

namespace Statutes.Regulatory

private def competitionPdf : String :=
  "pdfs/administratore1b5ab79c2c1975670e6aa7fe57e57d6-97e55e81c085.pdf"

private def sbpPdf : String :=
  "pdfs/administrator156987c962fa6c15532c4e3a382980b8-ee798e800d11.pdf"

private def zainabPdf : String :=
  "pdfs/administratorb8b9391ce414b63eac5c68627f6704ef-7d729648e7dc.pdf"

/-! ## 0. Constructive `Nat` division helpers (zero-axiom)
`Nat.div` lemmas in `Init` rely on `propext`; these are proved directly from `Nat.div.go`. -/

private theorem z_go_irrel (k : Nat) (hk : 0 < k) :
    ∀ f1 f2 a (ha : a < f1) (hb : a < f2),
      Nat.div.go k hk f1 a ha = Nat.div.go k hk f2 a hb := by
  intro f1
  induction f1 with
  | zero => intro f2 a ha; exact absurd ha (Nat.not_lt_zero a)
  | succ f1 ih =>
    intro f2 a ha hb
    cases f2 with
    | zero => exact absurd hb (Nat.not_lt_zero a)
    | succ f2 =>
      change (if h : k ≤ a then Nat.div.go k hk f1 (a - k) _ + 1 else 0) =
             (if h : k ≤ a then Nat.div.go k hk f2 (a - k) _ + 1 else 0)
      by_cases hka : k ≤ a
      · rw [dif_pos hka, dif_pos hka]
        exact congrArg (· + 1) (ih f2 (a - k) _ _)
      · rw [dif_neg hka, dif_neg hka]

/-- `(x + 10) / 10 = x / 10 + 1`. -/
private theorem z_div10_step (x : Nat) : (x + 10) / 10 = x / 10 + 1 := by
  have hk : 0 < 10 := by decide
  change (x + 10).div 10 = x.div 10 + 1
  rw [Nat.div.eq_def (x + 10) 10, Nat.div.eq_def x 10, dif_pos hk, dif_pos hk]
  change (if h : 10 ≤ x + 10 then Nat.div.go 10 hk (x + 10) (x + 10 - 10) _ + 1 else 0) = _
  have h10 : 10 ≤ x + 10 := Nat.le_add_left 10 x
  rw [dif_pos h10]
  have hx : x + 10 - 10 = x := rfl
  exact congrArg (· + 1) (by
    have := z_go_irrel 10 hk (x + 10) (x + 1) (x + 10 - 10) (by rw [hx]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_add_right _ 9)) (by rw [hx]; exact Nat.lt_succ_self x)
    exact this)

private theorem z_ten_mul_div_le_aux (n : Nat) : ∀ t, t ≤ n → 10 * (t / 10) ≤ t := by
  induction n with
  | zero =>
    intro t ht
    have h0 : t = 0 := Nat.le_antisymm ht (Nat.zero_le t)
    rw [h0]; decide +kernel
  | succ n ih =>
    intro t ht
    by_cases h10 : 10 ≤ t
    · have e : t - 10 + 10 = t := z_sub_add_cancel h10
      have hle : t - 10 ≤ n := by
        have h1 : (t - 10) + 9 + 1 ≤ n + 1 := Nat.le_trans (Nat.le_of_eq e) ht
        exact Nat.le_trans (Nat.le_add_right _ 9) (Nat.le_of_succ_le_succ h1)
      have h2 := ih (t - 10) hle
      rw [← e, z_div10_step, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right h2 10
    · have h9 : t ≤ 9 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h10)
      have h0 : t / 10 ≤ 9 / 10 := z_div_le_div_right 10 h9
      have h0' : t / 10 = 0 := Nat.le_antisymm h0 (Nat.zero_le _)
      rw [h0']; exact Nat.zero_le _

theorem z_ten_mul_div_le (t : Nat) : 10 * (t / 10) ≤ t :=
  z_ten_mul_div_le_aux t t (Nat.le_refl t)

theorem z_le_div_of_ten_mul_le : ∀ (p t : Nat), 10 * p ≤ t → p ≤ t / 10 := by
  intro p
  induction p with
  | zero => intro t _; exact Nat.zero_le _
  | succ p ih =>
    intro t ht
    have h10 : 10 ≤ t := Nat.le_trans (by rw [Nat.mul_succ]; exact Nat.le_add_left 10 _) ht
    have e : t - 10 + 10 = t := z_sub_add_cancel h10
    have h1 : 10 * p ≤ t - 10 := by
      rw [Nat.mul_succ] at ht
      rw [← e] at ht
      exact z_le_of_add_le_add_right ht
    have h2 := ih (t - 10) h1
    rw [← e, z_div10_step]
    exact Nat.succ_le_succ h2

/-! ## 1. Competition Act, 2010 — Section 38(2): penalty caps -/

def comp38Sub2Text : StatutoryText :=
  { act := "Competition Act, 2010"
    citation := "Section 38(2)"
    pdfFile := competitionPdf
    pdfPage := 21
    verbatim := "(2) The Commission may impose penalties at the following rates, namely:___ (a) for a contravention of any provision of Chapter II of the Act, an amount not exceeding seventy-five million rupees or an amount not exceeding ten percent of the annual turnover of the undertaking, as may be decided in the circumstances of the case by the Commission; or (b) for non-compliance of any order, notice or requisition of the Commission an amount not exceeding one million rupees, as may be decided in the circumstances of the case by the Commission; and (c) for clause (e) in sub-section (1), an amount not exceeding one million rupees as may be decided in the circumstances of the case by the Commission." }

/-- Flat Chapter II cap: Rs. 75,000,000. -/
def chapterIIFlatCap : Nat := 75000000

/-- Chapter II penalty `p` is within s. 38(2)(a) iff `p ≤ Rs. 75m` or `p ≤ 10%` of turnover. -/
def chapterIIPenaltyAllowed (p turnover : Nat) : Bool :=
  decide (p ≤ chapterIIFlatCap) || decide (10 * p ≤ turnover)

/-- Effective maximum Chapter II penalty (whole rupees): the greater of the two caps. -/
def chapterIICap (turnover : Nat) : Nat := max chapterIIFlatCap (turnover / 10)

/-- Non-compliance (38(2)(b)) and obstruction (38(2)(c)) cap: Rs. 1,000,000. -/
def nonComplianceCap : Nat := 1000000

theorem s38_nonCompliance_cap : nonComplianceCap = 1000000 := rfl

theorem s38_flat_cap : chapterIIFlatCap = 75000000 := rfl

/-- Flat cap and 10% cap coincide exactly at turnover Rs. 750,000,000. -/
theorem s38_crossover_point : 750000000 / 10 = chapterIIFlatCap := by decide +kernel

/-- Up to turnover Rs. 750m (inclusive) the flat Rs. 75m cap governs. -/
theorem s38_cap_flat_regime (t : Nat) (h : t ≤ 750000000) : chapterIICap t = chapterIIFlatCap := by
  dsimp only [chapterIICap]
  have h1 : t / 10 ≤ 750000000 / 10 := z_div_le_div_right 10 h
  have h2 : t / 10 ≤ chapterIIFlatCap := h1
  rw [Nat.max_def]
  by_cases hh : chapterIIFlatCap ≤ t / 10
  · rw [if_pos hh]; exact Nat.le_antisymm h2 hh
  · rw [if_neg hh]

/-- From turnover Rs. 750m (inclusive) the 10%-of-turnover cap governs. -/
theorem s38_cap_percent_regime (t : Nat) (h : 750000000 ≤ t) : chapterIICap t = t / 10 := by
  dsimp only [chapterIICap]
  have h1 : 750000000 / 10 ≤ t / 10 := z_div_le_div_right 10 h
  have h2 : chapterIIFlatCap ≤ t / 10 := h1
  rw [Nat.max_def, if_pos h2]

/-- Once turnover reaches Rs. 750,000,010 (so `t / 10 ≥ 75,000,001`), the whole-rupee
10% cap strictly exceeds the Rs. 75m flat cap. -/
theorem s38_percent_strictly_larger (t : Nat) (h : 750000010 ≤ t) : chapterIIFlatCap < t / 10 := by
  have h1 : 750000010 / 10 ≤ t / 10 := z_div_le_div_right 10 h
  exact Nat.lt_of_lt_of_le (by decide +kernel) h1

/-- Concrete witnesses at the crossover. -/
theorem s38_cap_examples :
    chapterIICap 0 = 75000000 ∧ chapterIICap 750000000 = 75000000 ∧
    chapterIICap 760000000 = 76000000 ∧ chapterIICap 10000000000 = 1000000000 := by
  decide +kernel

/-- Every penalty permitted by the "flat OR percentage" wording is `≤ chapterIICap`, and conversely
for whole-rupee amounts at or below the cap when the percentage branch is used. -/
theorem s38_allowed_le_cap (p t : Nat) (h : chapterIIPenaltyAllowed p t = true) :
    p ≤ chapterIICap t := by
  dsimp only [chapterIIPenaltyAllowed] at h
  by_cases h1 : p ≤ chapterIIFlatCap
  · exact Nat.le_trans h1 (z_le_max_left _ _)
  · rw [decide_eq_false h1, Bool.false_or] at h
    exact Nat.le_trans (z_le_div_of_ten_mul_le p t (of_decide_eq_true h)) (z_le_max_right _ _)

theorem s38_cap_le_allowed (p t : Nat) (h : p ≤ chapterIICap t) :
    chapterIIPenaltyAllowed p t = true := by
  dsimp only [chapterIICap] at h
  dsimp only [chapterIIPenaltyAllowed]
  rw [Nat.max_def] at h
  by_cases h1 : chapterIIFlatCap ≤ t / 10
  · rw [if_pos h1] at h
    by_cases h2 : p ≤ chapterIIFlatCap
    · rw [decide_eq_true h2]; rfl
    · have h3 : 10 * p ≤ 10 * (t / 10) := Nat.mul_le_mul_left 10 h
      have h4 : 10 * (t / 10) ≤ t := z_ten_mul_div_le t
      rw [decide_eq_true (Nat.le_trans h3 h4)]
      exact Bool.or_true _
  · rw [if_neg h1] at h
    rw [decide_eq_true h]; rfl

def comp38Sub3Text : StatutoryText :=
  { act := "Competition Act, 2010"
    citation := "Section 38(3)"
    pdfFile := competitionPdf
    pdfPage := 21
    verbatim := "(3) If the violation of the order of the Commission is a continuing one, the Commission may also direct the undertaking guilty of such violation shall pay by way of penalty a further sum which may extend to one million rupees for every day after the first such violation." }

/-- Maximum further continuing-violation penalty for `d` days after the first violation. -/
def continuingPenaltyCap (d : Nat) : Nat := 1000000 * d

theorem s38_3_continuing_30_days : continuingPenaltyCap 30 = 30000000 := by decide +kernel

def comp38Sub5Text : StatutoryText :=
  { act := "Competition Act, 2010"
    citation := "Section 38(5)"
    pdfFile := competitionPdf
    pdfPage := 21
    verbatim := "(5) Notwithstanding anything contained in this Act or any other law for the time being in force, failure to comply with an order of the Commission shall constitute a criminal offence punishable with imprisonment for a term which may extend to one year or with fine which may extend to twenty five million rupees and the Commission may, in addition to, or in lieu of, the penalties prescribed in this Act, initiate proceedings in a Court of competent jurisdiction." }

/-- s. 38(5): criminal fine cap Rs. 25m, imprisonment cap 1 year. -/
def criminalFineCap : Nat := 25000000
def criminalImprisonmentYears : Nat := 1

theorem s38_5_criminal_caps :
    criminalFineCap = 25000000 ∧ criminalImprisonmentYears = 1 ∧
    nonComplianceCap < criminalFineCap ∧ criminalFineCap < chapterIIFlatCap := by
  decide +kernel

/-! ## 2. Competition Act, 2010 — Section 11: merger review clocks -/

def comp11Phase1Text : StatutoryText :=
  { act := "Competition Act, 2010"
    citation := "Section 11(5)"
    pdfFile := competitionPdf
    pdfPage := 9
    verbatim := "Such order shall be made within thirty days of receipt of the application." }

def comp11Phase2Text : StatutoryText :=
  { act := "Competition Act, 2010"
    citation := "Section 11(8)"
    pdfFile := competitionPdf
    pdfPage := 10
    verbatim := "(8) On initiation of the second phase review the Commission shall, within ninety days of receipt of the requested information under sub-section (6), review the merger to assess whether it substantially lessens competition by creating or strengthening a dominant position in the relevant market, and shall give its decision on the proposed transaction." }

def phase1Days : Nat := 30
def phase2Days : Nat := 90

/-- s. 11(7): no determination within the 30-day Phase I period ⇒ deemed no objection. -/
def phase1DeemedCleared (daysElapsed : Nat) (determined : Bool) : Bool :=
  !determined && decide (phase1Days < daysElapsed)

/-- s. 11(8)–(9): once requested information under s. 11(6) has been received, no decision
within the 90-day Phase II period ⇒ deemed no objection. -/
def phase2DeemedCleared (infoReceived : Bool) (daysSinceInfo : Nat) (decided : Bool) : Bool :=
  infoReceived && !decided && decide (phase2Days < daysSinceInfo)

theorem s11_phase1_boundary :
    phase1DeemedCleared 30 false = false ∧ phase1DeemedCleared 31 false = true ∧
    phase1DeemedCleared 31 true = false := by decide +kernel

theorem s11_phase2_boundary :
    phase2DeemedCleared true 90 false = false ∧ phase2DeemedCleared true 91 false = true ∧
    phase2DeemedCleared true 91 true = false ∧ phase2DeemedCleared false 91 false = false := by
  decide +kernel

theorem s11_phase_days : phase1Days = 30 ∧ phase2Days = 90 ∧ phase1Days < phase2Days := by
  decide +kernel

/-! ## 3. State Bank of Pakistan Act, 1956 -/

def sbpBoardCompositionText : StatutoryText :=
  { act := "State Bank of Pakistan Act, 1956"
    citation := "Section 9(2)(b)-(c) (Board of Directors)"
    pdfFile := sbpPdf
    pdfPage := 11
    verbatim := "(b) Secretary, Finance Division, Government of Pakistan without the right to vote; and (c) eight non-executive Directors, including at least one from each Province." }

def sbpBoardQuorumText : StatutoryText :=
  { act := "State Bank of Pakistan Act, 1956"
    citation := "Section 9B(3) (Board quorum)"
    pdfFile := sbpPdf
    pdfPage := 11
    verbatim := "(3) The quorum for a Board meeting shall be four members, including the Chairperson." }

/-- Voting Board members: Governor + 8 non-executive Directors (Secretary Finance non-voting). -/
def boardVotingMembers : Nat := 1 + 8
def boardQuorum : Nat := 4

/-- Board quorum is met iff at least four members (including the Chairperson) attend. -/
def boardQuorumMet (attending : Nat) (chairpersonPresent : Bool) : Bool :=
  decide (boardQuorum ≤ attending) && chairpersonPresent

theorem sbp_board_quorum_facts :
    boardVotingMembers = 9 ∧ boardQuorum = 4 ∧ boardQuorum < boardVotingMembers := by
  decide +kernel

/-- The Chairperson's presence is indispensable for a Board quorum. -/
theorem sbp_board_quorum_needs_chair (n : Nat) : boardQuorumMet n false = false := by
  dsimp only [boardQuorumMet]
  exact Bool.and_false _

theorem sbp_board_quorum_boundary :
    boardQuorumMet 3 true = false ∧ boardQuorumMet 4 true = true := by decide +kernel

def sbp9CText : StatutoryText :=
  { act := "State Bank of Pakistan Act, 1956"
    citation := "Section 9C(1) (prohibition on Government borrowing)"
    pdfFile := sbpPdf
    pdfPage := 12
    verbatim := "(1) The Bank shall not extend any direct credits to or guarantee any obligations of the Government, or any government-owned entity or any other public entity." }

def sbp9C3Text : StatutoryText :=
  { act := "State Bank of Pakistan Act, 1956"
    citation := "Section 9C(3) (primary vs. secondary market)"
    pdfFile := sbpPdf
    pdfPage := 12
    verbatim := "(3) The Bank shall not purchase securities issued by the Government or, any government-owned entity or any other public entity on the primary market. Nonetheless the Bank may purchase such securities in the secondary market." }

def sbp9C6Text : StatutoryText :=
  { act := "State Bank of Pakistan Act, 1956"
    citation := "Section 9C(6) (Pakistan Railways overdraft)"
    pdfFile := sbpPdf
    pdfPage := 12
    verbatim := "(6) The amount of overdraft outstanding against Pakistan Railways shall be converted into long term debt with a duration of eight years and remunerated at market interest rates." }

inductive Market where
  | primary
  | secondary
  deriving DecidableEq, Repr

/-- s. 9C(3): the Bank may buy public-entity securities only on the secondary market. -/
def sbpMayPurchasePublicSecurities : Market → Bool
  | .primary   => false
  | .secondary => true

theorem sbp_9C3_primary_barred_secondary_allowed :
    sbpMayPurchasePublicSecurities .primary = false ∧
    sbpMayPurchasePublicSecurities .secondary = true := ⟨rfl, rfl⟩

def railwaysOverdraftTermYears : Nat := 8

theorem sbp_9C6_railways_term : railwaysOverdraftTermYears = 8 := rfl

def sbpMpcCompositionText : StatutoryText :=
  { act := "State Bank of Pakistan Act, 1956"
    citation := "Section 9D(1)(a)-(c) (Monetary Policy Committee)"
    pdfFile := sbpPdf
    pdfPage := 13
    verbatim := "(a) Governor, or in his absence, a Deputy Governor nominated by him Chairperson (b) three senior executives of the Bank to be nominated by the Governor Members (c) three members of the Board, to be nominated by the Board Members" }

def sbpMpcQuorumText : StatutoryText :=
  { act := "State Bank of Pakistan Act, 1956"
    citation := "Section 9D(6) (MPC quorum)"
    pdfFile := sbpPdf
    pdfPage := 13
    verbatim := "(6) The quorum for the Monetary Policy Committee meeting shall be four members including at least one of whom shall be the Governor as Chairperson, or in his absence, the relevant Deputy Governor as nominated by the Governor, one non-executive member of the Board, one external member and one senior executive of the Bank. The decision shall be taken by a majority of members present and voting, with the Chairperson having a casting vote." }

/-- MPC seats: Chairperson 1 + executives 3 + Board members 3 + external 3. -/
def mpcSeats : Nat := 1 + 3 + 3 + 3
def mpcQuorum : Nat := 4

/-- MPC quorum: ≥ 4 members, with Chair, a non-executive Board member, an external member and a
senior executive each present. -/
def mpcQuorumMet (chair nonExec external executive : Nat) : Bool :=
  decide (1 ≤ chair) && decide (1 ≤ nonExec) && decide (1 ≤ external) && decide (1 ≤ executive)
    && decide (mpcQuorum ≤ chair + nonExec + external + executive)

theorem sbp_mpc_seat_facts : mpcSeats = 10 ∧ mpcQuorum = 4 ∧ mpcQuorum < mpcSeats := by
  decide +kernel

theorem sbp_mpc_minimal_quorum :
    mpcQuorumMet 1 1 1 1 = true ∧ mpcQuorumMet 1 1 1 0 = false ∧
    mpcQuorumMet 2 1 1 0 = false ∧ mpcQuorumMet 0 2 1 1 = false := by decide +kernel

private theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

/-- Every valid MPC quorum has at least 4 total members AND at least 1 member from each
of the four mandatory roles (Chairperson, non-executive Board, external, senior executive). -/
theorem sbp_mpc_quorum_four_roles (c n e x : Nat) (h : mpcQuorumMet c n e x = true) :
    1 ≤ c ∧ 1 ≤ n ∧ 1 ≤ e ∧ 1 ≤ x ∧ 4 ≤ c + n + e + x := by
  dsimp only [mpcQuorumMet] at h
  have h4 := of_decide_eq_true (z_and_right h)
  have h3 := z_and_left h
  have hx := of_decide_eq_true (z_and_right h3)
  have h2 := z_and_left h3
  have he := of_decide_eq_true (z_and_right h2)
  have h1 := z_and_left h2
  have hn := of_decide_eq_true (z_and_right h1)
  have hc := of_decide_eq_true (z_and_left h1)
  exact ⟨hc, hn, he, hx, h4⟩

def sbp14Text : StatutoryText :=
  { act := "State Bank of Pakistan Act, 1956"
    citation := "Section 14(1)-(3) (Terms of Office)"
    pdfFile := sbpPdf
    pdfPage := 16
    verbatim := "(1)The Governor, the Deputy Governors, the non-executive directors shall be appointed for a term of five years and shall be eligible for re-appointment only for one term of five years. (2) The external members of the Monetary Policy Committee shall be appointed for a term of five years and shall be eligible for one re-appointment for another term of five years. (3) No person shall hold the office of the Governor or Deputy Governor after attaining the age of sixty-five years." }

def termYears : Nat := 5
def maxTermsServed : Nat := 2
def governorAgeLimit : Nat := 65

/-- A tenure of `n` consecutive terms is permitted iff `n ≤ 2` (initial plus one re-appointment). -/
def tenureAllowed (n : Nat) : Bool := decide (n ≤ maxTermsServed)

theorem sbp14_max_tenure_ten_years :
    termYears * maxTermsServed = 10 ∧ tenureAllowed 2 = true ∧ tenureAllowed 3 = false := by
  decide +kernel

/-- Under s. 14(3) (and s. 13(i)), a person appointed at exact integer age `a` can serve
a full 5-year term without exceeding age 65 iff `a + 5 ≤ 65` (i.e., `a ≤ 60` on birthday). -/
def fullTermBeforeAgeLimit (ageAtAppointment : Nat) : Bool :=
  decide (ageAtAppointment + termYears ≤ governorAgeLimit)

theorem sbp14_full_term_age_boundary :
    fullTermBeforeAgeLimit 60 = true ∧ fullTermBeforeAgeLimit 61 = false := by decide +kernel

/-! ## 4. Zainab Alert, Response and Recovery Act, 2020 -/

def zainab7Text : StatutoryText :=
  { act := "Zainab Alert, Response and Recovery Act, 2020"
    citation := "Section 7(1) (police station notification of ZARRA)"
    pdfFile := zainabPdf
    pdfPage := 7
    verbatim := "The police station where a case of missing or abducted child is reported shall, immediately and not later than two hours after the complaint is lodged," }

def zainab15Text : StatutoryText :=
  { act := "Zainab Alert, Response and Recovery Act, 2020"
    citation := "Section 15 (completion of trial)"
    pdfFile := zainabPdf
    pdfPage := 8
    verbatim := "all such trials shall be concluded in not more than three months:" }

def zainab9Text : StatutoryText :=
  { act := "Zainab Alert, Response and Recovery Act, 2020"
    citation := "Section 9 (punishment)"
    pdfFile := zainabPdf
    pdfPage := 8
    verbatim := "shall be punished with imprisonment of either description not less than 1 year and up to 2 years and a fine of not less than Rs. 50,000/- and up to Rs. 100,000/-." }

def zarraNotifyHours : Nat := 2
def trialMonths : Nat := 3

/-- s. 7(1): notification is timely iff made within two hours of the complaint. -/
def zarraNotificationTimely (hoursAfterComplaint : Nat) : Bool :=
  decide (hoursAfterComplaint ≤ zarraNotifyHours)

/-- s. 15: trial concluded in time iff it took at most three months. -/
def trialTimely (monthsTaken : Nat) : Bool := decide (monthsTaken ≤ trialMonths)

theorem zainab_clocks :
    zarraNotifyHours = 2 ∧ trialMonths = 3 ∧
    zarraNotificationTimely 2 = true ∧ zarraNotificationTimely 3 = false ∧
    trialTimely 3 = true ∧ trialTimely 4 = false := by decide +kernel

/-- s. 9 sentence is within the statutory band (years of imprisonment 1–2, fine Rs. 50,000–100,000). -/
def zainab9SentenceValid (years fine : Nat) : Bool :=
  decide (1 ≤ years) && decide (years ≤ 2) && decide (50000 ≤ fine) && decide (fine ≤ 100000)

theorem zainab9_band_boundaries :
    zainab9SentenceValid 1 50000 = true ∧ zainab9SentenceValid 2 100000 = true ∧
    zainab9SentenceValid 0 50000 = false ∧ zainab9SentenceValid 3 100000 = false ∧
    zainab9SentenceValid 1 49999 = false ∧ zainab9SentenceValid 2 100001 = false := by
  decide +kernel

end Statutes.Regulatory
