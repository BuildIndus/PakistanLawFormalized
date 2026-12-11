import Statutes.Source

/-! # Federal banking, microfinance, credit-bureau, payment-system, foreign-exchange, and deposit-protection rules

Formalization of exact statutory capital, reserve, liquidity, shareholding,
unclaimed-deposit, moratorium, notice, error-resolution, adjudication, appeal,
and deposit-protection rules across six federal statutes, verified directly
against the supplied official Pakistan Code PDFs:

1. **Banking Companies Ordinance, 1962 (LVII of 1962)** (consolidated through
   Act XXIX of 2024): capital proportions (s. 14(1)(i)), 5% shareholder voting
   cap & 5% unapproved-holding divestment trigger (s. 14(1)(iv), (5); compared
   only as numeric ratios on a common base — voting rights and shares may
   diverge under s. 14(1)(ii), and actual divestment needs an SBP written,
   reasoned order after an opportunity of representation), director election
   notice & SBP nominee cap (ss. 15(1), 15A), 2.5% share-commission cap (s. 16),
   20% common-director voting ceiling (s. 20(1)(ii)), tiered 20%/10% statutory
   reserve transfer & 21-day appropriation report (s. 21), non-scheduled bank
   cash reserve 2%/5% (s. 22), 30% non-subsidiary shareholding cap of
   `min(target paid-up, own capital & reserves)` (s. 23(2)), 20% minimum liquid
   assets in cash, gold or approved securities (s. 29(1); its required minimum
   is compared with, not substituted for, the s. 22 cash minimum), 85% ceiling
   on the minimum assets-in-Pakistan percentage SBP may specify (s. 30(1)),
   **15-year** unclaimed-deposit dormancy on the standard domestic s. 31(1)(a)
   route (amended from 10 years by Act XXIX of 2024, s. 14) with 3-month notice
   / 15-day deemed service / 30-day returns & 1-month appeal (s. 31), 50%
   Islamic-subsidiary trigger
   (s. 39I(2)), 6-month resolution moratorium & stay-order caps (ss. 42F(1),
   45(1); s. 47 omitted by Act XXIX of 2024, s. 29), amalgamation double
   majority (s. 48(1)), deemed inability to pay debts after 2/5 working days'
   refusal plus SBP written certification (s. 49(4)), and
   appeal / Banking Mohtasib clocks (ss. 18(3), 27(5), 82D(2), 82E(4)–(5),
   83(5B)).
2. **Microfinance Institutions Ordinance, 2001 (LV of 2001)** (consolidated
   through Finance Act, 2007): four licensed area tiers including regional
   tier up to 5 adjacent districts and SBP-delegated capital tiers (ss. 9(aa),
   10(1)), 51% promoter/sponsor paid-up capital floor (s. 10(2)), 30-day
   advance branch/agent notice & deemed licensing (s. 8(3)–(4)), 15-day
   show-cause & 30-day Central Board appeals/reviews (ss. 7(6), 12(5), 13A),
   5-year auditor tenure floor/cap & 3+1 month audit submission (s. 16), 5%
   cash reserve floor & SBP-prescribed statutory reserve fund (s. 18(2)–(3)),
   Depositors' Protection Fund 5% after-tax profit + fund investment profits,
   Rs. 10,000 cap & 5-year operative delay (s. 19), 3-year Board supersession
   cap (s. 22B(2)), and 5-year minimum unlicensed imprisonment / 1%-per-day
   shortfall fine (s. 23(1), (5)).
3. **Credit Bureaus Act, 2015 (XI of 2015)** (updated till 3.8.2022): 6-month
   overdue-loan disqualification (s. 5(1)(b)(ii)), PKR 250,000,000 statutory
   paid-up capital floor binding SBP (s. 6), 10% shareholding cap (s. 7),
   12-month transitional licensing window (s. 8(1)), mandatory membership of
   ≥ 1 bureau & continuing daily penalty (s. 11), 3-month audit filing
   (s. 13(2)), 12-month Board supersession & 2-month prior reconstitution EGM
   (s. 16), offence/residual penalty ceilings (ss. 25–27, 34), and 30-day High
   Court appeals (ss. 38, 40). Note: data-retention years (s. 22) and dispute
   re-investigation clocks (Schedule para. 6) are delegated to prescribed rules
   rather than fixed numerically in the Act.
4. **Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007)**:
   10-year bankruptcy staff disqualification (s. 8(1)(i)), 15 Business Days
   Clearing House change notice (s. 19), 21-day consumer material-change notice
   with security exception (s. 31(1)), conditional consumer error-resolution
   clock bounds in Business Days — 10-day investigation & written report /
   written confirmation, 1-day correction, 3-day no-error explanation
   (ss. 36–38), triple damages in a s. 50 case (s. 39), court adjournment &
   90-day judgment caps (s. 55), e-commerce Rs. 5,000 threshold for s. 57(1)–(2)
   (none for s. 57(3) transport tickets) & offence penalty floors/caps
   (ss. 14(3), 56–58, 69, 74).
5. **Foreign Exchange Regulation Act, 1947 (VII of 1947)** (updated till
   14.10.2021): 5-year rigorous imprisonment cap (s. 23(1), amended by Act X
   of 2020), 6+6 month Tribunal trial clock & 3-month High Court appeal
   (ss. 23(3B), 23A(6); extension only on cogent written reasons),
   adjudication penalty cap `max (5 * value) 5000` +
   Rs. 2,000/day continuing fine (s. 23B(4)), Adjudicating Officer pecuniary
   jurisdiction tiers (s. 23B(8)), Appellate Board 30-day filing as of right /
   discretionary sufficient-cause condonation up to day 60 & full
   penalty pre-deposit / excess refund (s. 23C(3)–(5)), 2-year prejudicial
   clerical-correction bar (s. 23I), and SBP administrative penalty & 30/90-day
   Deputy Governor appeal (s. 23K).
6. **Deposit Protection Corporation Act, 2016 (XXXVII of 2016)** (consolidated
   through Act XXVII of 2024): protected deposit guarantee & 90-day newspaper
   publication (s. 7), Rs. 1 billion authorized capital = 1,000 × Rs. 1 million
   shares & paid-up capital preservation (s. 9), 7-director Board, 3-director
   default quorum, majority + Chairman casting vote, 3+3 / 5+5 year terms, and
   removal thresholds (ss. 10, 12, 14), deposit aggregation & equal joint-share
   default (s. 20), protected entitlement (`min deposit cap`) vs. actual payout
   (s. 20(4) postpones payment on encumbered / collateral deposits),
   **s. 21(6)** reimbursement clock (7 working days target / 30 working days
   outer ceiling; s. 22 governs priority of claims) & subrogation liability
   conservation by amounts actually paid (s. 21(9)), least-cost resolution support
   cap (s. 22B(1)(d), s. 22C(2)(e)), and 21-day review / penalty caps
   (ss. 25, 26).

All ratios and percentages are expressed by exact cross-multiplication or exact
numerators over 100 without inventing rounding rules. Calendar days, working /
business days, months, and years remain in their statutory units. All public
theorems are kernel-checked with **zero axioms**. -/

namespace Statutes.BankingAndPayments

private def bcoPdf : String :=
  "pdfs/administrator53b33d7c0ff80d13e0b8f5e4bd578970-e6a29cfa56b9.pdf"

private def mfiPdf : String :=
  "pdfs/administratord00b32a62b4b597a9c1d5b3fd0b22c95-81b6ddc3574e.pdf"

private def cbaPdf : String :=
  "pdfs/administrator4967ed8b014d6cfa3161155697d89949-20be0c532d30.pdf"

private def pseftPdf : String :=
  "pdfs/administrator9e50d2bf17dfbb768e37f4561c16e859-6cdb1c5128dc.pdf"

private def feraPdf : String :=
  "pdfs/administrator4ef414a2433e9cd3ebe6b05800627920-7211f8cc28b5.pdf"

private def dpcPdf : String :=
  "pdfs/administratorea1cbf75b338a5ac16eddfe7dfcfd4a3-800c3f1887b6.pdf"

/-! ### Constructive zero-axiom `Nat` helpers -/

private theorem z_mul_le_cancel_left {a b k : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b < a := Nat.lt_of_not_ge hab
    have hstep : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k hba
    rw [Nat.mul_add, Nat.mul_one] at hstep
    have hlt : k * b < k * a := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) hstep
    exact absurd h (Nat.not_le_of_gt hlt)

private theorem z_mul_lt_mul_left {a b k : Nat} (hk : 0 < k) (h : a < b) : k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) h1

private theorem z_mul_lt_mul_right {a b k : Nat} (hk : 0 < k) (h : a < b) : a * k < b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact z_mul_lt_mul_left hk h

private theorem z_max_eq_left {a b : Nat} (h : b ≤ a) : max a b = a := by
  rw [Nat.max_def]
  by_cases hab : a ≤ b
  · rw [if_pos hab]; exact Nat.le_antisymm h hab
  · rw [if_neg hab]

private theorem z_max_eq_right {a b : Nat} (h : a ≤ b) : max a b = b := by
  rw [Nat.max_def, if_pos h]

private theorem z_min_eq_left {a b : Nat} (h : a ≤ b) : min a b = a := by
  rw [Nat.min_def, if_pos h]

private theorem z_min_eq_right {a b : Nat} (h : b ≤ a) : min a b = b := by
  rw [Nat.min_def]
  by_cases hab : a ≤ b
  · rw [if_pos hab]; exact Nat.le_antisymm hab h
  · rw [if_neg hab]

private theorem z_max_le_max {a b c d : Nat} (hac : a ≤ c) (hbd : b ≤ d) :
    max a b ≤ max c d := by
  rw [Nat.max_def]
  by_cases hab : a ≤ b
  · rw [if_pos hab]; exact Nat.le_trans hbd (z_le_max_right c d)
  · rw [if_neg hab]; exact Nat.le_trans hac (z_le_max_left c d)

private theorem z_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

private theorem z_sub_self (a : Nat) : a - a = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.succ_sub_succ_eq_sub]; exact ih

/-! ## 1. Banking Companies Ordinance, 1962 (LVII of 1962) -/

def bcoCapitalProportionsText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 14(1)(i)"
    pdfFile := bcoPdf
    pdfPage := 19
    verbatim := "that the subscribed capital of the company is not less than one half of the authorized capital and the paid-up capital is not less than one half of the subscribed capital and that if the capital is increased it complies with the conditions prescribed in this clause within such period not exceeding two years as the State Bank may allow;" }

/-- Section 14(1)(i) capital ratios for a banking company incorporated in Pakistan:
`subscribed ≥ authorized / 2` and `paidUp ≥ subscribed / 2`, expressed without
integer truncation. -/
def bcoCapitalProportionsCompliant (authorized subscribed paidUp : Nat) : Prop :=
  authorized ≤ 2 * subscribed ∧ subscribed ≤ 2 * paidUp

/-- Maximum grace period (in years) SBP may allow for compliance after a capital increase. -/
def bcoCapitalIncreaseMaxGraceYears : Nat := 2

/-- Every compliant capital structure has paid-up capital at least one quarter of
authorized capital (`authorized ≤ 4 * paidUp`). -/
theorem bco_paidUp_at_least_quarter_authorized (authorized subscribed paidUp : Nat)
    (h : bcoCapitalProportionsCompliant authorized subscribed paidUp) :
    authorized ≤ 4 * paidUp := by
  have h1 : 2 * subscribed ≤ 2 * (2 * paidUp) := Nat.mul_le_mul_left 2 h.2
  have h2 : authorized ≤ 2 * (2 * paidUp) := Nat.le_trans h.1 h1
  rw [← z_mul_assoc 2 2 paidUp] at h2
  exact h2

/-- Tightness of the 1/4 floor: `authorized = 4 * paidUp` is achieved with
`subscribed = 2 * paidUp`, whereas `4 * paidUp + 1` admits no compliant `subscribed`. -/
theorem bco_capital_quarter_tight (paidUp : Nat) :
    bcoCapitalProportionsCompliant (4 * paidUp) (2 * paidUp) paidUp ∧
      ∀ subscribed, ¬ bcoCapitalProportionsCompliant (4 * paidUp + 1) subscribed paidUp := by
  refine ⟨?_, ?_⟩
  · constructor
    · rw [← z_mul_assoc 2 2 paidUp]; exact Nat.le_refl (4 * paidUp)
    · exact Nat.le_refl (2 * paidUp)
  · intro subscribed h
    have hq := bco_paidUp_at_least_quarter_authorized (4 * paidUp + 1) subscribed paidUp h
    exact Nat.not_succ_le_self (4 * paidUp) hq

def bcoVotingCapText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 14(1)(iv)"
    pdfFile := bcoPdf
    pdfPage := 19
    verbatim := "that the voting rights of any one shareholder, except those of the Federal Government or a Provincial Government or such shareholder who has been permitted by the State Bank do not exceed five per cent of the total voting rights of all the shareholders." }

/-- Voting-rights compliance under s. 14(1)(iv): either the shareholder is the
Federal/Provincial Government or SBP-permitted, or its voting rights do not
exceed 5% (`100 * votes ≤ 5 * totalVotes`). -/
def bcoVotingRightsCompliant (votes totalVotes : Nat)
    (isGovOrSbpPermitted : Bool) : Prop :=
  isGovOrSbpPermitted = true ∨ 100 * votes ≤ 5 * totalVotes

def bcoDivestmentTriggerText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 14(5)(a)"
    pdfFile := bcoPdf
    pdfPage := 20
    verbatim := "if the State Bank has determined that a person is holding or is a beneficial owner of five percent or more shares of a banking company without prior approval of the State Bank" }

/-- Unapproved shareholding divestment trigger under s. 14(5)(a): holding or
beneficially owning 5% or more (`5 * totalShares ≤ 100 * shares`) without prior
SBP approval. -/
def bcoUnapprovedHoldingTrigger (shares totalShares : Nat)
    (hasSbpApproval : Bool) : Prop :=
  hasSbpApproval = false ∧ 5 * totalShares ≤ 100 * shares

def bcoDivestmentProceedsText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 14(5)(d)"
    pdfFile := bcoPdf
    pdfPage := 21
    verbatim := "The sale proceeds of such shares, after deduction of any expenses incurred by the State Bank, shall be paid to the respective shareholders within a period of three months." }

/-- Months within which SBP must pay net divestment sale proceeds under s. 14(5)(d). -/
def bcoDivestmentProceedsMonths : Nat := 3

/-- For a non-exempt shareholder, the s. 14(1)(iv) 5% voting cap is equivalent to
`20 * votes ≤ totalVotes`. -/
theorem bco_voting_cap_iff_twenty_times (votes totalVotes : Nat) :
    bcoVotingRightsCompliant votes totalVotes false ↔ 20 * votes ≤ totalVotes := by
  dsimp only [bcoVotingRightsCompliant]
  constructor
  · intro h
    cases h with
    | inl hf => exact absurd hf (by decide)
    | inr hle =>
      have h1 : 5 * (20 * votes) ≤ 5 * totalVotes := by
        rw [← z_mul_assoc 5 20 votes]
        exact hle
      exact z_mul_le_cancel_left (by decide) h1
  · intro h
    right
    have h1 : 5 * (20 * votes) ≤ 5 * totalVotes := Nat.mul_le_mul_left 5 h
    rw [← z_mul_assoc 5 20 votes] at h1
    exact h1

/-- **Numeric ratio comparison only.** Boundary contrast between the s. 14(1)(iv)
voting-rights ratio ("do not exceed five per cent", `≤ 5%`) and the s. 14(5)(a)
shareholding ratio ("five percent or more", `≥ 5%`) when both are measured on the
same base (`5 / 100`): the exact-5% figure is within the voting cap yet meets the
s. 14(5)(a) threshold. Legally the two measures can differ — s. 14(1)(ii) permits
shares of different kinds and classes, so voting % and share % need not coincide —
and s. 14(1)(iv) SBP voting permission is distinct from s. 14(5)(a) prior approval
of the acquisition. Meeting the threshold only opens the SBP power: actual
divestment requires an SBP determination and an order in writing stating reasons
(s. 14(5)(a)) after a reasonable opportunity of representation (s. 14(5)(c)). -/
theorem bco_five_percent_exact_overlap :
    bcoVotingRightsCompliant 5 100 false ∧ bcoUnapprovedHoldingTrigger 5 100 false := by
  unfold bcoVotingRightsCompliant bcoUnapprovedHoldingTrigger
  decide

/-- **Numeric ratio comparison only.** When voting rights and shareholding are
measured on the same base, a ratio strictly above 5% (`total < 20 * shares`)
without SBP permission/approval both exceeds the s. 14(1)(iv) voting cap and meets
the s. 14(5)(a) 5%-or-more threshold. This does not itself effect divestment:
s. 14(1)(ii) allows share classes whose voting % differs from share %, the
s. 14(1)(iv) voting permission and s. 14(5)(a) acquisition approval are distinct,
and any divestment requires an SBP determination, a written order stating reasons,
and a reasonable opportunity of representation (s. 14(5)(a), (c)). -/
theorem bco_above_five_percent_fails_voting_and_triggers_divestment (shares total : Nat)
    (h : total < 20 * shares) :
    ¬ bcoVotingRightsCompliant shares total false ∧
      bcoUnapprovedHoldingTrigger shares total false := by
  constructor
  · intro hc
    have hle := (bco_voting_cap_iff_twenty_times shares total).mp hc
    exact Nat.not_le_of_gt h hle
  · refine ⟨rfl, ?_⟩
    have hle : total ≤ 20 * shares := Nat.le_of_lt h
    have h5 : 5 * total ≤ 5 * (20 * shares) := Nat.mul_le_mul_left 5 hle
    rw [← z_mul_assoc 5 20 shares] at h5
    exact h5

def bcoFreshDirectorElectionText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 15(1)"
    pdfFile := bcoPdf
    pdfPage := 21
    verbatim := "The State Bank may, by order, require any banking company to call a general meeting of the shareholders of the company within such time, not less than two months from the date of the order, as may be specified therein" }

/-- Minimum time window (in months) an SBP order under s. 15(1) must allow to
call a general meeting to elect fresh directors. -/
def bcoFreshElectionMinMonths : Nat := 2

def bcoSbpDirectorCapText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 15A"
    pdfFile := bcoPdf
    pdfPage := 21
    verbatim := "the State Bank may appoint not more than one person to be a director of a banking company, whether or not he holds any qualification shares." }

/-- Maximum number of directors SBP may appoint to a banking company under s. 15A. -/
def bcoSbpAppointedDirectorCap : Nat := 1

def bcoShareCommissionCapText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 16"
    pdfFile := bcoPdf
    pdfPage := 22
    verbatim := "no banking company shall pay out directly or indirectly by way of commission, brokerage, discount or remuneration in any form in respect of any shares issued by it, any amount exceeding in the aggregate two and one-half per cent of the paid-up value of the said shares." }

/-- Share-issue commission/brokerage/discount cap under s. 16: `≤ 2.5%`
(`200 * commission ≤ 5 * paidUpValue`). -/
def bcoShareCommissionCompliant (commission paidUpValue : Nat) : Prop :=
  200 * commission ≤ 5 * paidUpValue

/-- Section 16's 2.5% ceiling is equivalent to `40 * commission ≤ paidUpValue`. -/
theorem bco_share_commission_cap_iff_forty (commission paidUpValue : Nat) :
    bcoShareCommissionCompliant commission paidUpValue ↔ 40 * commission ≤ paidUpValue := by
  dsimp only [bcoShareCommissionCompliant]
  constructor
  · intro h
    have h1 : 5 * (40 * commission) ≤ 5 * paidUpValue := by
      rw [← z_mul_assoc 5 40 commission]
      exact h
    exact z_mul_le_cancel_left (by decide) h1
  · intro h
    have h1 : 5 * (40 * commission) ≤ 5 * paidUpValue := Nat.mul_le_mul_left 5 h
    rw [← z_mul_assoc 5 40 commission] at h1
    exact h1

def bcoCommonDirectorCapText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 20(1)(ii)"
    pdfFile := bcoPdf
    pdfPage := 24
    verbatim := "in excess of twenty per cent of the total voting rights of all the shareholders of the banking company." }

/-- Common-director voting-rights ceiling under s. 20(1)(ii): without SBP
permission, the other companies on whose boards a bank director sits may not
collectively exercise more than 20% of the bank's voting rights. -/
def bcoCommonDirectorAllowed (combinedVotes totalVotes : Nat)
    (hasSbpPermission : Bool) : Prop :=
  hasSbpPermission = true ∨ 100 * combinedVotes ≤ 20 * totalVotes

/-- Without SBP permission, s. 20(1)(ii) is equivalent to `5 * combinedVotes ≤ totalVotes`. -/
theorem bco_common_director_cap_iff_five_times (combinedVotes totalVotes : Nat) :
    bcoCommonDirectorAllowed combinedVotes totalVotes false ↔ 5 * combinedVotes ≤ totalVotes := by
  dsimp only [bcoCommonDirectorAllowed]
  constructor
  · intro h
    cases h with
    | inl hf => exact absurd hf (by decide)
    | inr hle =>
      have h1 : 20 * (5 * combinedVotes) ≤ 20 * totalVotes := by
        rw [← z_mul_assoc 20 5 combinedVotes]
        exact hle
      exact z_mul_le_cancel_left (by decide) h1
  · intro h
    right
    have h1 : 20 * (5 * combinedVotes) ≤ 20 * totalVotes := Nat.mul_le_mul_left 20 h
    rw [← z_mul_assoc 20 5 combinedVotes] at h1
    exact h1

/-- Any non-exempt single shareholder within s. 14(1)(iv)'s 5% voting cap is
automatically within s. 20(1)(ii)'s 20% common-director voting ceiling. -/
theorem bco_single_shareholder_cap_implies_common_director_cap (votes totalVotes : Nat)
    (h : bcoVotingRightsCompliant votes totalVotes false) :
    bcoCommonDirectorAllowed votes totalVotes false := by
  have h20 : 20 * votes ≤ totalVotes := (bco_voting_cap_iff_twenty_times votes totalVotes).mp h
  have h5 : 5 * votes ≤ 20 * votes := Nat.mul_le_mul_right votes (by decide)
  exact (bco_common_director_cap_iff_five_times votes totalVotes).mpr (Nat.le_trans h5 h20)

def bcoReserveFundText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 21(1)–(2)"
    pdfFile := bcoPdf
    pdfPage := 24
    verbatim := "Every banking company incorporated in Pakistan shall create a reserve fund to which shall be credited- (a) if the amount in such fund together with the amount in the share premium account is less than the paid-up capital of the banking company, a sum equivalent to not less than twenty per cent of the balance of profit of each year as disclosed in the profit and loss account prepared under section 34 and before any dividend is declared; and (b) if the amount in such fund together with the amount in the share premium account is equal to or exceeds the paid-up capital of the banking company, a sum equivalent to not less than ten per cent of the balance of profit disclosed as aforesaid and before any dividend is declared. | Where a banking company appropriates any sum or sums from the reserve fund or the share premium account, it shall, within twenty-one days from the date of such appropriation, report the fact to the State Bank explaining the circumstances relating to such appropriation:" }

/-- Statutory reserve transfer rate (%) under s. 21(1): 20% while
`reserveFund + sharePremium < paidUpCapital`, stepping down to 10% once
`reserveFund + sharePremium ≥ paidUpCapital`. -/
def bcoReserveRatePercent (reserveFund sharePremium paidUpCapital : Nat) : Nat :=
  if reserveFund + sharePremium < paidUpCapital then 20 else 10

/-- Compliance of an annual pre-dividend transfer to the statutory reserve fund
under s. 21(1), without rounding. -/
def bcoReserveTransferCompliant
    (reserveFund sharePremium paidUpCapital annualProfit transfer : Nat) : Prop :=
  bcoReserveRatePercent reserveFund sharePremium paidUpCapital * annualProfit ≤ 100 * transfer

/-- Days within which appropriation from the reserve fund or share premium
account must be reported to SBP under s. 21(2) (subject to SBP extension). -/
def bcoReserveAppropriationReportDays : Nat := 21

/-- Below parity (`reserveFund + sharePremium < paidUpCapital`), s. 21(1)(a)
requires at least 20% of annual profit (`annualProfit ≤ 5 * transfer`). -/
theorem bco_reserve_tier_below_iff (reserveFund sharePremium paidUpCapital annualProfit transfer : Nat)
    (h : reserveFund + sharePremium < paidUpCapital) :
    bcoReserveTransferCompliant reserveFund sharePremium paidUpCapital annualProfit transfer ↔
      annualProfit ≤ 5 * transfer := by
  dsimp only [bcoReserveTransferCompliant, bcoReserveRatePercent]
  rw [if_pos h]
  constructor
  · intro hle
    have h1 : 20 * annualProfit ≤ 20 * (5 * transfer) := by
      rw [← z_mul_assoc 20 5 transfer]
      exact hle
    exact z_mul_le_cancel_left (by decide) h1
  · intro hle
    have h1 : 20 * annualProfit ≤ 20 * (5 * transfer) := Nat.mul_le_mul_left 20 hle
    rw [← z_mul_assoc 20 5 transfer] at h1
    exact h1

/-- At or above parity (`paidUpCapital ≤ reserveFund + sharePremium`), s. 21(1)(b)
requires at least 10% of annual profit (`annualProfit ≤ 10 * transfer`). -/
theorem bco_reserve_tier_parity_iff (reserveFund sharePremium paidUpCapital annualProfit transfer : Nat)
    (h : paidUpCapital ≤ reserveFund + sharePremium) :
    bcoReserveTransferCompliant reserveFund sharePremium paidUpCapital annualProfit transfer ↔
      annualProfit ≤ 10 * transfer := by
  dsimp only [bcoReserveTransferCompliant, bcoReserveRatePercent]
  rw [if_neg (Nat.not_lt_of_ge h)]
  constructor
  · intro hle
    have h1 : 10 * annualProfit ≤ 10 * (10 * transfer) := by
      rw [← z_mul_assoc 10 10 transfer]
      exact hle
    exact z_mul_le_cancel_left (by decide) h1
  · intro hle
    have h1 : 10 * annualProfit ≤ 10 * (10 * transfer) := Nat.mul_le_mul_left 10 hle
    rw [← z_mul_assoc 10 10 transfer] at h1
    exact h1

/-- A 20% transfer (`20 * annualProfit ≤ 100 * transfer`) satisfies s. 21(1) in
both reserve tiers. -/
theorem bco_reserve_twenty_percent_always_compliant
    (reserveFund sharePremium paidUpCapital annualProfit transfer : Nat)
    (h20 : 20 * annualProfit ≤ 100 * transfer) :
    bcoReserveTransferCompliant reserveFund sharePremium paidUpCapital annualProfit transfer := by
  dsimp only [bcoReserveTransferCompliant, bcoReserveRatePercent]
  by_cases h : reserveFund + sharePremium < paidUpCapital
  · rw [if_pos h]; exact h20
  · rw [if_neg h]
    exact Nat.le_trans (Nat.mul_le_mul_right annualProfit (by decide)) h20

/-- Share premium counts toward the s. 21(1) parity threshold: even if
`reserveFund < paidUpCapital`, adding `sharePremium` bringing the sum to
`paidUpCapital` steps the mandatory rate down from 20% to 10%. -/
theorem bco_reserve_share_premium_steps_down_rate (reserveFund sharePremium paidUpCapital : Nat)
    (hLow : reserveFund < paidUpCapital)
    (hWithPrem : paidUpCapital ≤ reserveFund + sharePremium) :
    bcoReserveRatePercent reserveFund 0 paidUpCapital = 20 ∧
      bcoReserveRatePercent reserveFund sharePremium paidUpCapital = 10 := by
  dsimp only [bcoReserveRatePercent]
  rw [Nat.add_zero, if_pos hLow, if_neg (Nat.not_lt_of_ge hWithPrem)]
  exact ⟨rfl, rfl⟩

def bcoCashReserveText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 22"
    pdfFile := bcoPdf
    pdfPage := 25
    verbatim := "a sum equivalent to at least two per cent of its time liabilities in Pakistan and five per cent of its demand liabilities in Pakistan and shall submit to the State Bank before the fifteenth day of every month" }

/-- Non-scheduled bank cash-reserve requirement under s. 22: at least 2% of
time liabilities plus 5% of demand liabilities in Pakistan. -/
def bcoNonScheduledCashReserveCompliant (cashReserve timeLiab demandLiab : Nat) : Prop :=
  2 * timeLiab + 5 * demandLiab ≤ 100 * cashReserve

/-- Monthly s. 22 return filing day: strictly before the 15th day of the month. -/
def bcoCashReserveReturnDayTimely (dayOfMonth : Nat) : Prop :=
  1 ≤ dayOfMonth ∧ dayOfMonth < 15

/-- Reclassifying `delta > 0` from time liabilities to demand liabilities
strictly increases the s. 22 cash-reserve numerator by `3 * delta`. -/
theorem bco_cash_reserve_demand_stricter_than_time (timeLiab demandLiab delta : Nat)
    (hpos : 0 < delta) :
    2 * (timeLiab + delta) + 5 * demandLiab < 2 * timeLiab + 5 * (demandLiab + delta) := by
  rw [Nat.mul_add 2 timeLiab delta, Nat.mul_add 5 demandLiab delta]
  rw [Nat.add_assoc (2 * timeLiab) (2 * delta) (5 * demandLiab)]
  rw [Nat.add_comm (2 * delta) (5 * demandLiab)]
  rw [← Nat.add_assoc (2 * timeLiab) (5 * demandLiab) (2 * delta)]
  rw [← Nat.add_assoc (2 * timeLiab) (5 * demandLiab) (5 * delta)]
  exact Nat.add_lt_add_left (z_mul_lt_mul_right hpos (by decide)) (2 * timeLiab + 5 * demandLiab)

def bcoShareholdingLimitText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 23(2)"
    pdfFile := bcoPdf
    pdfPage := 25
    verbatim := "no banking company shall hold shares in any company whether as pledgee, mortgagee or absolute owner, of an amount exceeding thirty percent of the paid-up share capital of that company or thirty per cent of its own paid-up share capital and reserves, whichever is less:" }

/-- Non-subsidiary shareholding cap under s. 23(2): at most 30% of
`min targetPaidUp ownCapitalAndReserves`. -/
def bcoNonSubsidiaryShareholdingCompliant
    (holding targetPaidUp ownCapitalAndReserves : Nat) : Prop :=
  100 * holding ≤ 30 * min targetPaidUp ownCapitalAndReserves

/-- Section 23(2)'s "whichever is less" ceiling holds iff the holding is within
30% of the target's paid-up capital AND within 30% of the bank's own paid-up
capital and reserves. -/
theorem bco_shareholding_limit_iff_both (holding targetPaidUp ownCapRes : Nat) :
    bcoNonSubsidiaryShareholdingCompliant holding targetPaidUp ownCapRes ↔
      100 * holding ≤ 30 * targetPaidUp ∧ 100 * holding ≤ 30 * ownCapRes := by
  dsimp only [bcoNonSubsidiaryShareholdingCompliant]
  constructor
  · intro h
    exact ⟨Nat.le_trans h (Nat.mul_le_mul_left 30 (z_min_le_left targetPaidUp ownCapRes)),
           Nat.le_trans h (Nat.mul_le_mul_left 30 (z_min_le_right targetPaidUp ownCapRes))⟩
  · intro ⟨h1, h2⟩
    by_cases hle : targetPaidUp ≤ ownCapRes
    · rw [z_min_eq_left hle]; exact h1
    · rw [z_min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hle))]; exact h2

def bcoLiquidAssetsText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 29(1)"
    pdfFile := bcoPdf
    pdfPage := 33
    verbatim := "Every banking company shall maintain in Pakistan in cash, gold or unencumbered approved securities valued at a price not exceeding the current market price, an amount which shall not at the close of business on any day be less than twenty per cent of the total of its time and demand liabilities in Pakistan" }

/-- Statutory baseline liquid-assets floor under s. 29(1) (subject to Federal
Government Gazette variation): at least 20% of total time and demand liabilities
in Pakistan. -/
def bcoLiquidAssetsCompliant (liquidAssets timeLiab demandLiab : Nat) : Prop :=
  20 * (timeLiab + demandLiab) ≤ 100 * liquidAssets

/-- Section 29(1)'s 20% floor is equivalent to `timeLiab + demandLiab ≤ 5 * liquidAssets`. -/
theorem bco_liquid_assets_iff_five_times (liquidAssets timeLiab demandLiab : Nat) :
    bcoLiquidAssetsCompliant liquidAssets timeLiab demandLiab ↔
      timeLiab + demandLiab ≤ 5 * liquidAssets := by
  dsimp only [bcoLiquidAssetsCompliant]
  constructor
  · intro h
    have h1 : 20 * (timeLiab + demandLiab) ≤ 20 * (5 * liquidAssets) := by
      rw [← z_mul_assoc 20 5 liquidAssets]
      exact h
    exact z_mul_le_cancel_left (by decide) h1
  · intro h
    have h1 : 20 * (timeLiab + demandLiab) ≤ 20 * (5 * liquidAssets) :=
      Nat.mul_le_mul_left 20 h
    rw [← z_mul_assoc 20 5 liquidAssets] at h1
    exact h1

/-- Comparison of **statutory required minimums only** (in hundredths of a rupee
of liabilities): for any positive total liabilities, the s. 29(1) required
liquid-assets minimum (`20 * (time + demand)`) strictly exceeds the s. 22
non-scheduled required cash-reserve minimum (`2 * time + 5 * demand`).

This does **not** say that s. 29(1) compliance implies s. 22 compliance: the
s. 29(1) eligible assets include gold and unencumbered approved securities,
whereas s. 22 requires a cash reserve, so a bank holding mostly securities may
satisfy s. 29(1) while failing s. 22. -/
theorem bco_liquid_assets_dominates_cash_reserve (timeLiab demandLiab : Nat)
    (hpos : 0 < timeLiab + demandLiab) :
    2 * timeLiab + 5 * demandLiab < 20 * (timeLiab + demandLiab) := by
  rw [Nat.mul_add 20 timeLiab demandLiab]
  cases timeLiab with
  | zero =>
    rw [Nat.zero_add] at hpos
    have h2 : 5 * demandLiab < 20 * demandLiab := z_mul_lt_mul_right hpos (by decide)
    rw [Nat.zero_add, Nat.zero_add]
    exact h2
  | succ n =>
    have h1 : 2 * (n + 1) < 20 * (n + 1) := z_mul_lt_mul_right (Nat.succ_pos n) (by decide)
    have h2 : 5 * demandLiab ≤ 20 * demandLiab := Nat.mul_le_mul_right demandLiab (by decide)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 (5 * demandLiab))
      (Nat.add_le_add_left h2 (20 * (n + 1)))

def bcoAssetsInPakistanCapText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 30(1)"
    pdfFile := bcoPdf
    pdfPage := 34
    verbatim := "At the close of business on any day the assets in Pakistan of every banking company shall not be less in value than an amount representing such percentage of its time and demand liabilities in Pakistan as may be specified by the State Bank from time to time provided that the percentage so specified shall not exceed eighty five per cent." }

/-- Ceiling (85%) on the minimum assets-in-Pakistan percentage SBP may specify
under s. 30(1): SBP prescribes the minimum percentage, which may not exceed 85%. -/
def bcoAssetsInPakistanMaxPercent : Nat := 85

def bcoUnclaimedDormancyText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 31(1)(a)–(b) (as amended by Act XXIX of 2024, s. 14)"
    pdfFile := bcoPdf
    pdfPage := 34
    verbatim := "not being a deposit in the name of a minor or a Government or a court of law, at a branch of the banking company * * in respect of which no transaction has taken place and no statement of account has been requested or acknowledged by the creditor during a period of fifteen years | remained unpaid or unacknowledged by the creditor for period of fifteen years reckoned from the date on which the dividend, bonus, profit or other sum of money, as the case may be, became due and payable; or" }

/-- Statutory dormancy period (in years) for unclaimed deposits and instruments
under s. 31(1) as amended by Act XXIX of 2024, s. 14 (increased from 10 to 15 years). -/
def bcoUnclaimedDormancyYears : Nat := 15

/-- Whether a deposit satisfies the dormancy and non-exemption preconditions of
the standard domestic s. 31(1)(a) route. Deposits in the name of a minor,
Government, or court of law are excluded. Not modelled: the s. 31(14) carve-out
(SBP-determined procedure where the person is not residing in Pakistan) and the
separate s. 31(15B) route (transfer of suspended/blocked/frozen accounts of
designated or proscribed persons with SBP prior written permission). -/
def bcoUnclaimedDepositEligible (dormantYears : Nat) (isMinorOrGovOrCourt : Bool) : Prop :=
  isMinorOrGovOrCourt = false ∧ bcoUnclaimedDormancyYears ≤ dormantYears

def bcoUnclaimedNoticeText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 31(1), (2)(d) (as amended by Act XXIX of 2024, s. 14)"
    pdfFile := bcoPdf
    pdfPage := 35
    verbatim := "the banking company shall give forthwith a three months’ notice in writing by registered post acknowledgement due to the creditor or the beneficiary of the cheque, draft or bill of exchange on his address last made known by him to the banking company, and if on the expiry of the three months’ period no acknowledgement or reply is received from the addressee, the banking company shall pay to the State Bank | be deemed to have been served on the fifteenth day following the day on which the envelope * * in which it is contained is posted" }

/-- Mandatory registered-post notice period (in months) prior to transfer to SBP. -/
def bcoUnclaimedNoticeMonths : Nat := 3

/-- Day following posting on which a properly posted s. 31 notice is deemed served. -/
def bcoUnclaimedDeemedServiceDay : Nat := 15

/-- Readiness to transfer an unclaimed deposit to SBP on the standard domestic
s. 31(1)(a) route: eligible after 15 dormant years, full 3-month notice expired,
and no acknowledgement/reply received. Assumes the notice was validly served:
s. 31(2)(d) deems service on the 15th day after posting only if the notice is
properly addressed, prepaid and posted and the bank has had no notice of the
addressee's death, insanity or insolvency. Not applicable to the s. 31(14)
overseas-resident procedure or s. 31(15B) blocked-account transfers. -/
def bcoUnclaimedTransferReady (dormantYears noticeElapsedMonths : Nat)
    (isMinorOrGovOrCourt replyReceived : Bool) : Prop :=
  bcoUnclaimedDepositEligible dormantYears isMinorOrGovOrCourt ∧
    bcoUnclaimedNoticeMonths ≤ noticeElapsedMonths ∧
    replyReceived = false

def bcoUnclaimedReturnAndClaimText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 31(7), (9) (as amended by Act XXIX of 2024, s. 14)"
    pdfFile := bcoPdf
    pdfPage := 36
    verbatim := "within thirty days after the close of each calendar year, submit to the State Bank a return in the specified form and manner of all unclaimed amounts remaining unpaid in the books of the banking company, after the expiry of fifteen years as reckoned under sub-section (1). | within thirty days from the date of such payment, submit to the State Bank its claim as regards lien, counter-claim or right of set-off in relation to the amount so paid." }

/-- Days after calendar-year close for the s. 31(7) unclaimed-amounts return,
and days after payment for a bank's s. 31(9) lien/set-off claim. -/
def bcoUnclaimedReturnDays : Nat := 30
def bcoUnclaimedBankLienClaimDays : Nat := 30

def bcoUnclaimedAppealText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 31(16)"
    pdfFile := bcoPdf
    pdfPage := 37
    verbatim := "within one month from the date of the decision, prefer an appeal to such officer of the State Bank superior in rank to the officer by whom the decision appealed against was given as may be authorised in this behalf by the Governor of the State Bank." }

/-- Appeal window (in months) under s. 31(16) against an SBP decision on a
claim under s. 31(11). -/
def bcoUnclaimedAppealMonths : Nat := 1

/-- Deposits held in the name of a minor, Government, or court of law are never
eligible on the s. 31(1)(a) route regardless of dormancy duration. -/
theorem bco_unclaimed_exempt_never_eligible (dormantYears : Nat) :
    ¬ bcoUnclaimedDepositEligible dormantYears true := by
  intro h
  exact absurd h.1 (by decide)

/-- Under the 2024-amended text of s. 31(1), the pre-2024 10-year threshold (and
14 years) is no longer sufficient; eligibility begins at 15 dormant years. -/
theorem bco_unclaimed_fifteen_year_boundary :
    ¬ bcoUnclaimedDepositEligible 10 false ∧
      ¬ bcoUnclaimedDepositEligible 14 false ∧
      bcoUnclaimedDepositEligible 15 false := by
  unfold bcoUnclaimedDepositEligible bcoUnclaimedDormancyYears
  decide

/-- Transfer to SBP on the standard domestic s. 31(1)(a) route is blocked if
either the 3-month notice has not expired or the addressee replied. -/
theorem bco_unclaimed_transfer_requires_notice_and_silence
    (dormantYears noticeMonths : Nat) (exempt : Bool) :
    (noticeMonths < 3 → ¬ bcoUnclaimedTransferReady dormantYears noticeMonths exempt false) ∧
      ¬ bcoUnclaimedTransferReady dormantYears noticeMonths exempt true := by
  constructor
  · intro hlt hready
    exact Nat.not_le_of_gt hlt hready.2.1
  · intro hready
    exact absurd hready.2.2 (by decide)

def bcoIslamicSubsidiaryText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 39I(2) (inserted by Act XXIX of 2024, s. 18)"
    pdfFile := bcoPdf
    pdfPage := 44
    verbatim := "A banking company shall establish an Islamic banking subsidiary or shall convert it into a full-fledged Islamic bank if: (a) its Islamic banking branches exceeds 50% of the number of the total branches; or (b) the share of its Islamic banking assets exceeds 50% of its total assets; or" }

/-- Trigger under s. 39I(2) requiring a banking company to establish an Islamic
banking subsidiary or convert to a full-fledged Islamic bank: strictly more than
50% branches, strictly more than 50% assets, or meeting SBP's attributable capital threshold. -/
def bcoIslamicSubsidiaryRequired (islamicBranches totalBranches islamicAssets totalAssets : Nat)
    (meetsCapitalTrigger : Bool) : Prop :=
  totalBranches < 2 * islamicBranches ∨
    totalAssets < 2 * islamicAssets ∨
    meetsCapitalTrigger = true

/-- Exact 50% branches and exact 50% assets (without the capital trigger) do NOT
trigger s. 39I(2) because both clauses require "exceeds 50%"; adding one branch
strictly triggers it. -/
theorem bco_islamic_subsidiary_strict_half_boundary (b a : Nat) :
    ¬ bcoIslamicSubsidiaryRequired b (2 * b) a (2 * a) false ∧
      bcoIslamicSubsidiaryRequired (b + 1) (2 * b + 1) a (2 * a) false := by
  dsimp only [bcoIslamicSubsidiaryRequired]
  constructor
  · intro h
    cases h with
    | inl hb => exact Nat.lt_irrefl (2 * b) hb
    | inr h2 =>
      cases h2 with
      | inl ha => exact Nat.lt_irrefl (2 * a) ha
      | inr hc => exact absurd hc (by decide)
  · left
    rw [Nat.mul_add 2 b 1, Nat.mul_one]
    exact Nat.lt_succ_self (2 * b + 1)

def bcoMoratoriumText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 42F(1) (inserted by Act XXIX of 2024; s. 47 omitted)"
    pdfFile := bcoPdf
    pdfPage := 58
    verbatim := "the State Bank may make an order of moratorium in respect of a banking company, staying the commencement or continuance of all actions and proceedings against the banking company for a fixed period of time on such terms and conditions as it deems fit and proper and may from time to time extend the period so that the total period of moratorium, including extension thereof, shall not exceed six months." }

/-- Maximum aggregate duration (in months), including extensions, of an SBP
resolution moratorium under s. 42F(1). Note: former s. 47 is omitted by
Act XXIX of 2024, s. 29. -/
def bcoMoratoriumMaxMonths : Nat := 6

/-- Combined initial + extension period (in months) compliant with s. 42F(1). -/
def bcoMoratoriumDurationValid (initialMonths extensionMonths : Nat) : Prop :=
  initialMonths + extensionMonths ≤ bcoMoratoriumMaxMonths

def bcoStayOrderText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 45(1) (substituted by Act XXIX of 2024, s. 27)"
    pdfFile := bcoPdf
    pdfPage := 71
    verbatim := "make an order staying for a fixed period on such terms and conditions as it may think fit the commencement or continuance of all proceedings against the company and may from time to time extend the period, so that the total period shall not exceed six months:" }

/-- Maximum aggregate duration (in months), including extensions, of a High Court
stay order under s. 45(1). -/
def bcoStayOrderMaxMonths : Nat := 6

/-- Combined initial + extension period (in months) compliant with s. 45(1). -/
def bcoStayOrderDurationValid (initialMonths extensionMonths : Nat) : Prop :=
  initialMonths + extensionMonths ≤ bcoStayOrderMaxMonths

/-- Once an initial moratorium lasts `initialMonths`, any extension is strictly
capped by `6 - initialMonths` (and an initial 6-month order allows zero extension). -/
theorem bco_moratorium_extension_cap (initialMonths extensionMonths : Nat)
    (h : bcoMoratoriumDurationValid initialMonths extensionMonths) :
    extensionMonths ≤ bcoMoratoriumMaxMonths - initialMonths := by
  have h1 : initialMonths + extensionMonths ≤ bcoMoratoriumMaxMonths := h
  have hi : initialMonths ≤ bcoMoratoriumMaxMonths :=
    Nat.le_trans (Nat.le_add_right initialMonths extensionMonths) h1
  have h2 : extensionMonths + initialMonths ≤
      (bcoMoratoriumMaxMonths - initialMonths) + initialMonths := by
    rw [Nat.add_comm extensionMonths initialMonths, z_sub_add_cancel hi]
    exact h1
  exact z_le_of_add_le_add_right h2

def bcoAmalgamationResolutionText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 48(1)"
    pdfFile := bcoPdf
    pdfPage := 72
    verbatim := "approved by a resolution passed by a majority in number representing two thirds in value of the shareholders of each of the said companies, present either in person or by proxy at a meeting called for the purpose." }

/-- Dual-threshold amalgamation approval under s. 48(1): strict majority in
headcount (`totalCount < 2 * yesCount`) AND at least two-thirds in shareholding
value (`2 * totalValue ≤ 3 * yesValue`, with `0 < totalValue`). -/
def bcoAmalgamationApproved (yesCount totalCount yesValue totalValue : Nat) : Prop :=
  totalCount < 2 * yesCount ∧ 0 < totalValue ∧ 2 * totalValue ≤ 3 * yesValue

/-- Independence of the two s. 48(1) conditions: a 60% headcount majority with
60% value fails the 2/3 value test, and a 90% value block with 50% headcount
fails the headcount-majority test; passing both succeeds. -/
theorem bco_amalgamation_dual_threshold_independence :
    ¬ bcoAmalgamationApproved 6 10 60 100 ∧
      ¬ bcoAmalgamationApproved 5 10 90 100 ∧
      bcoAmalgamationApproved 6 10 67 100 := by
  unfold bcoAmalgamationApproved
  decide

def bcoDeemedInsolventText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 49(4)"
    pdfFile := bcoPdf
    pdfPage := 75
    verbatim := "a banking company shall be deemed to be unable to pay its debts if it has refused to meet any lawful demand made at any of its offices or branches within two working days, if such demand is made at a place where there is an office, branch or agency of the State Bank, or, within five working days, if such demand is made elsewhere, and if the State Bank certifies in writing that the banking company is unable to pay its debts" }

/-- Refusal-period threshold (in working days) of an unmet lawful demand under
s. 49(4): 2 working days where SBP has an office/branch/agency, 5 elsewhere.
This is only one limb; see `bcoDeemedUnableToPayDebts` for the SBP written
certification also required. -/
def bcoDeemedInsolventWorkingDays (hasSbpPresence : Bool) : Nat :=
  if hasSbpPresence then 2 else 5

/-- Deemed inability to pay debts under s. 49(4): the refusal-period threshold is
met **and** SBP certifies in writing that the bank is unable to pay its debts. -/
def bcoDeemedUnableToPayDebts (hasSbpPresence : Bool) (elapsedWorkingDays : Nat)
    (sbpCertifiedInWriting : Bool) : Prop :=
  bcoDeemedInsolventWorkingDays hasSbpPresence ≤ elapsedWorkingDays ∧
    sbpCertifiedInWriting = true

/-- Without SBP written certification, no refusal period, however long, makes a
bank deemed unable to pay its debts under s. 49(4). -/
theorem bco_deemed_unable_requires_sbp_certification (hasSbpPresence : Bool)
    (elapsedWorkingDays : Nat) :
    ¬ bcoDeemedUnableToPayDebts hasSbpPresence elapsedWorkingDays false :=
  fun h => absurd h.2 (by decide)

/-- Comparison of the s. 49(4) **refusal-period thresholds** only: any refusal
duration meeting the 5-working-day threshold elsewhere strictly exceeds the
2-working-day threshold at an SBP location. Deemed inability to pay additionally
requires SBP written certification (`bcoDeemedUnableToPayDebts`). -/
theorem bco_deemed_insolvent_sbp_city_stricter (elapsedWorkingDays : Nat)
    (h : bcoDeemedInsolventWorkingDays false ≤ elapsedWorkingDays) :
    bcoDeemedInsolventWorkingDays true < elapsedWorkingDays := by
  dsimp only [bcoDeemedInsolventWorkingDays] at h ⊢
  exact Nat.lt_of_lt_of_le (by decide) h

def bcoFloatingChargeAppealText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 18(3)"
    pdfFile := bcoPdf
    pdfPage := 22
    verbatim := "within ninety days from the date on which such refusal is communicated to it, appeal to the Federal Government." }

/-- Appeal window (in days) to the Federal Government against floating-charge certificate refusal. -/
def bcoFloatingChargeAppealDays : Nat := 90

def bcoLicenceReviewText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 27(5)"
    pdfFile := bcoPdf
    pdfPage := 31
    verbatim := "within thirty days from the date on which such decision is communicated to it, apply for review to the * Board of Directors of the State Bank." }

/-- Review window (in days) to the SBP Board against licence cancellation under s. 27(5). -/
def bcoLicenceCancellationReviewDays : Nat := 30

def bcoMohtasibFilingText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 82D(2) (substituted by Act XXIX of 2024, s. 35)"
    pdfFile := bcoPdf
    pdfPage := 91
    verbatim := "Prior to making a complaint, the complainant shall request the concerned banking company to redress the complainant’s grievances and if the banking company either fails to respond or makes a reply which is un-satisfactory to the complainant within a period of thirty days, the complainant may file a complaint at any time thereafter within a further period of thirty days:" }

/-- Banking Mohtasib pre-complaint bank redress window (30 days) and subsequent
complaint filing window (30 days) under s. 82D(2). -/
def bcoMohtasibBankRedressDays : Nat := 30
def bcoMohtasibComplaintWindowDays : Nat := 30

def bcoMohtasibAppealAndImplText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 82E(4)–(5)"
    pdfFile := bcoPdf
    pdfPage := 92
    verbatim := "within thirty days of the order, prefer an appeal to the Governor State Bank who shall decide the appeal within sixty days. (5) The findings of Banking Mohtasib shall be implemented by the concerned bank or financial institution within forty days and compliance thereof shall be submitted accordingly." }

/-- Banking Mohtasib appeal to Governor SBP (30 days), Governor decision clock
(60 days), and bank implementation clock (40 days) under s. 82E(4)–(5). -/
def bcoMohtasibAppealDays : Nat := 30
def bcoMohtasibGovernorDecisionDays : Nat := 60
def bcoMohtasibImplementationDays : Nat := 40

def bcoPenaltyAppealText : StatutoryText :=
  { act := "Banking Companies Ordinance, 1962 (LVII of 1962)"
    citation := "Section 83(5B) (inserted by Act XXIX of 2024, s. 36)"
    pdfFile := bcoPdf
    pdfPage := 95
    verbatim := "within thirty days from the date of intimation of the penalty, prefer an appeal to such officer of the State Bank superior in rank to the officer by whom the decision appealed against was given as may be authorized in this behalf by the Governor State Bank" }

/-- Penalty appeal window (30 days) under s. 83(5B). -/
def bcoPenaltyAppealDays : Nat := 30

/-! ## 2. Microfinance Institutions Ordinance, 2001 (LV of 2001) -/

def mfiAreaAndCapitalTiersText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Sections 9(aa), 10(1) (amended by Finance Acts 2006 & 2007)"
    pdfFile := mfiPdf
    pdfPage := 8
    verbatim := "a region comprising up to five adjacent districts within the same Province | Power to prescribe paid-up capital reuirements for microfinance banks shall vest in State Bank of Pakistan and no microfinance bank shall operate unless it has a minimum paid-up capital as state Bank may, from time to time, prescribe. The State Bank may prescribe different minimum paid-up capital requirements for microfinance banks operating at district, regional, provincial, and national level." }

/-- Licensed operational tiers under ss. 9 and 10(1). Under the Finance Act,
2007 substitution of s. 10(1), specific rupee minimums for each tier are
prescribed by SBP rather than hardcoded in the Ordinance text. -/
inductive MfiAreaTier where
  | district
  | regional (adjacentDistricts : Nat)
  | provincial
  | national
  deriving DecidableEq, Repr

/-- Maximum number of adjacent districts in a regional microfinance license (s. 9(aa)). -/
def mfiRegionalMaxDistricts : Nat := 5

/-- Statutory validity of an `MfiAreaTier`: a regional tier must cover between
1 and 5 adjacent districts within the same Province. -/
def mfiAreaTierValid : MfiAreaTier → Prop
  | .district => True
  | .regional n => 1 ≤ n ∧ n ≤ mfiRegionalMaxDistricts
  | .provincial => True
  | .national => True

/-- Boundary check on the s. 9(aa) regional tier: 1 and 5 adjacent districts are
valid, while 0 and 6 are outside the statutory definition. -/
theorem mfi_regional_tier_boundary :
    ¬ mfiAreaTierValid (.regional 0) ∧
      mfiAreaTierValid (.regional 1) ∧
      mfiAreaTierValid (.regional 5) ∧
      ¬ mfiAreaTierValid (.regional 6) := by
  unfold mfiAreaTierValid mfiRegionalMaxDistricts
  decide

def mfiPromoterCapitalText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Section 10(2)"
    pdfFile := mfiPdf
    pdfPage := 9
    verbatim := "Not less than fifty-one per cent of the paid up capital of a microfinance institution shall be subscribed by the promoters or sponsor members" }

/-- Promoter/sponsor paid-up capital floor under s. 10(2): at least 51%
(`51 * paidUpCapital ≤ 100 * promoterCapital`). -/
def mfiPromoterCapitalCompliant (promoterCapital paidUpCapital : Nat) : Prop :=
  51 * paidUpCapital ≤ 100 * promoterCapital

/-- For any positive paid-up capital, s. 10(2)'s 51% floor guarantees that
promoters/sponsors hold a strict majority (`paidUpCapital < 2 * promoterCapital`). -/
theorem mfi_promoter_capital_strict_majority (promoterCapital paidUpCapital : Nat)
    (hpos : 0 < paidUpCapital)
    (h : mfiPromoterCapitalCompliant promoterCapital paidUpCapital) :
    paidUpCapital < 2 * promoterCapital := by
  dsimp only [mfiPromoterCapitalCompliant] at h
  have hlt : 50 * paidUpCapital < 51 * paidUpCapital := z_mul_lt_mul_right hpos (by decide)
  have h100 : 50 * paidUpCapital < 50 * (2 * promoterCapital) := by
    rw [← z_mul_assoc 50 2 promoterCapital]
    exact Nat.lt_of_lt_of_le hlt h
  by_cases hge : 2 * promoterCapital ≤ paidUpCapital
  · exact absurd (Nat.mul_le_mul_left 50 hge) (Nat.not_le_of_gt h100)
  · exact Nat.lt_of_not_ge hge

def mfiBranchNoticeAndFloatingAppealText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Sections 7(6), 8(3)–(4)"
    pdfFile := mfiPdf
    pdfPage := 8
    verbatim := "within thirty days from the date on which such refusal is communicated to it, prefer an appeal to the Central Board of the State Bank whose decision thereon shall be final. | give at least thirty days’ advance notice to the State Bank for opening of a new branch or appointment of an agent. (4) Unless otherwise advised by the State Bank, the opening of the new branch or appointment of an agent shall be deemed to be licensed at the expiry of thirty days of the notice given to the State Bank under sub-section (3)." }

/-- Advance notice (in days) to SBP for opening a new branch or appointing an
agent, after which licensing is deemed unless SBP advises otherwise (s. 8(3)–(4)). -/
def mfiBranchAdvanceNoticeDays : Nat := 30

/-- Deemed licensing predicate under s. 8(4). -/
def mfiBranchDeemedLicensed (elapsedNoticeDays : Nat) (sbpAdvisedOtherwise : Bool) : Prop :=
  mfiBranchAdvanceNoticeDays ≤ elapsedNoticeDays ∧ sbpAdvisedOtherwise = false

def mfiLicenceAppealsText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Section 13A(2), (5)"
    pdfFile := mfiPdf
    pdfPage := 10
    verbatim := "show cause within fifteen days as to why its licence should not be suspended or cancelled | within thirty days from the date on which such decision is communicated to it, apply for review to the Central Board of the State Bank." }

/-- Show-cause notice window (15 days, s. 13A(2)) and Central Board appeal /
review window (30 days, ss. 7(6), 12(5), 13A(5)). -/
def mfiShowCauseDays : Nat := 15
def mfiCentralBoardAppealDays : Nat := 30

def mfiAuditorTenureText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Proviso to Section 16(2) (amended by Finance Act, 2006)"
    pdfFile := mfiPdf
    pdfPage := 11
    verbatim := "shall not be removed before five years without the prior approval of the State Bank and no auditor shall serve as external auditor of a microfinance institution consecutively for more than five years." }

/-- Auditor tenure rules under s. 16(2): removal before 5 years requires prior
SBP approval, and consecutive service cannot exceed 5 years. -/
def mfiAuditorRemovalAllowed (yearsServed : Nat) (hasSbpApproval : Bool) : Prop :=
  hasSbpApproval = true ∨ 5 ≤ yearsServed

def mfiAuditorConsecutiveServiceAllowed (consecutiveYears : Nat) : Prop :=
  consecutiveYears ≤ 5

/-- Without prior SBP approval, the only integer tenure `y` that is both
eligible for removal (`5 ≤ y`) and within the consecutive-service ceiling
(`y ≤ 5`) is exactly `y = 5` years. -/
theorem mfi_auditor_exact_five_year_window (y : Nat) :
    (mfiAuditorRemovalAllowed y false ∧ mfiAuditorConsecutiveServiceAllowed y) ↔ y = 5 := by
  dsimp only [mfiAuditorRemovalAllowed, mfiAuditorConsecutiveServiceAllowed]
  constructor
  · intro ⟨hrem, hcap⟩
    cases hrem with
    | inl hf => exact absurd hf (by decide)
    | inr h5 => exact Nat.le_antisymm hcap h5
  · intro heq
    rw [heq]
    exact ⟨Or.inr (Nat.le_refl 5), Nat.le_refl 5⟩

def mfiAuditSubmissionText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Section 16(6) (amended by Finance Act, 2006)"
    pdfFile := mfiPdf
    pdfPage := 12
    verbatim := "A microfinance institution shall submit audited financial statements along with auditors’ report to the State Bank within three months of the close of its financial year.1 Provided that in exceptional circumstances the State Bank may, for the reasons to be recorded, extend such period up to a period of another one month.." }

/-- Audited financial statements submission clock under s. 16(6): 3 months,
extendable by SBP up to 1 additional month (maximum 4 months). -/
def mfiAuditBaseMonths : Nat := 3
def mfiAuditMaxExtensionMonths : Nat := 1

def mfiAuditSubmissionTimely (elapsedMonths extensionMonths : Nat) : Prop :=
  extensionMonths ≤ mfiAuditMaxExtensionMonths ∧
    elapsedMonths ≤ mfiAuditBaseMonths + extensionMonths

/-- Any timely s. 16(6) audited-statements submission falls within 4 months. -/
theorem mfi_audit_submission_at_most_four_months (elapsed ext : Nat)
    (h : mfiAuditSubmissionTimely elapsed ext) : elapsed ≤ 4 :=
  Nat.le_trans h.2 (Nat.add_le_add_left h.1 3)

def mfiCashAndStatutoryReserveText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Section 18(2)–(3) (amended by Finance Act, 2006)"
    pdfFile := mfiPdf
    pdfPage := 13
    verbatim := "A microfinance bank shall maintain by way of cash reserve in cash in current account, opened with the State Bank or its agent, a sum equivalent to five per cent of its deposits or such percentage as State Bank may from time to time notify. | A microfinance institution shall create and maintain a Statutory Reserve Fund to which shall be credited each year, a sum equivalent to such percentage of its aftertax profit as may be prescribed." }

/-- Statutory default cash-reserve floor for a microfinance bank under s. 18(2):
5% of deposits (`5 * deposits ≤ 100 * cashReserve`). Note: s. 18(3) leaves the
Statutory Reserve Fund profit percentage to SBP prescription rather than
hardcoding a percentage in the Ordinance. -/
def mfiCashReserveCompliant (cashReserve deposits : Nat) : Prop :=
  5 * deposits ≤ 100 * cashReserve

/-- Section 18(2)'s 5% cash-reserve floor is equivalent to `deposits ≤ 20 * cashReserve`. -/
theorem mfi_cash_reserve_iff_twenty_times (cashReserve deposits : Nat) :
    mfiCashReserveCompliant cashReserve deposits ↔ deposits ≤ 20 * cashReserve := by
  dsimp only [mfiCashReserveCompliant]
  constructor
  · intro h
    have h1 : 5 * deposits ≤ 5 * (20 * cashReserve) := by
      rw [← z_mul_assoc 5 20 cashReserve]
      exact h
    exact z_mul_le_cancel_left (by decide) h1
  · intro h
    have h1 : 5 * deposits ≤ 5 * (20 * cashReserve) := Nat.mul_le_mul_left 5 h
    rw [← z_mul_assoc 5 20 cashReserve] at h1
    exact h1

def mfiDpfContributionText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Section 19(2)"
    pdfFile := mfiPdf
    pdfPage := 13
    verbatim := "Five per cent of the annual after tax profits of a microfinance institution and profits earned on the investments of the fund shall be credited to the depositors’ protection fund" }

/-- Required annual credit to the Depositors' Protection Fund under s. 19(2):
5% of annual after-tax profits plus 100% of profits earned on fund investments,
expressed as an exact numerator over 100. -/
def mfiDpfRequiredCreditNumerator (afterTaxProfit fundInvestmentProfit : Nat) : Nat :=
  5 * afterTaxProfit + 100 * fundInvestmentProfit

/-- Compliance of an annual credit `credited` to the Depositors' Protection Fund. -/
def mfiDpfCreditCompliant (afterTaxProfit fundInvestmentProfit credited : Nat) : Prop :=
  mfiDpfRequiredCreditNumerator afterTaxProfit fundInvestmentProfit ≤ 100 * credited

def mfiDpfCoverageAndOperativeText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Section 19(3)–(4)"
    pdfFile := mfiPdf
    pdfPage := 14
    verbatim := "The depositors’ protection fund shall be used to make payment to the individual depositors with aggregate deposits of up to ten thousand rupees in case of liquidation of the microfinance institution. (4) The depositors’ protection fund shall be operative with effect from the expiry of five years from the date of first Annual Balance Sheet of the microfinance institution and shall remain unencumbered at all times." }

/-- Maximum aggregate deposit (in rupees) of an eligible individual depositor
under s. 19(3), and years from first Annual Balance Sheet until the fund becomes
operative under s. 19(4). -/
def mfiDpfMaxDepositorAggregateRupees : Nat := 10000
def mfiDpfOperativeAfterYears : Nat := 5

/-- Whether a depositor and institution qualify for s. 19(3)–(4) DPF payout on liquidation. -/
def mfiDpfPayoutEligible (aggregateDepositRupees yearsSinceFirstBalanceSheet : Nat) : Prop :=
  aggregateDepositRupees ≤ mfiDpfMaxDepositorAggregateRupees ∧
    mfiDpfOperativeAfterYears ≤ yearsSinceFirstBalanceSheet

/-- Exact boundaries of s. 19(3)–(4): aggregate deposits up to Rs. 10,000 qualify
once 5 years have elapsed from the first Annual Balance Sheet; Rs. 10,001 or
year 4 do not. -/
theorem mfi_dpf_eligibility_boundaries :
    mfiDpfPayoutEligible 10000 5 ∧
      ¬ mfiDpfPayoutEligible 10001 5 ∧
      ¬ mfiDpfPayoutEligible 10000 4 := by
  unfold mfiDpfPayoutEligible mfiDpfMaxDepositorAggregateRupees mfiDpfOperativeAfterYears
  decide

/-- Monotonicity of the s. 19(2) DPF credit obligation in both operating profit
and fund investment profit. -/
theorem mfi_dpf_credit_monotone (p1 p2 f1 f2 : Nat) (hp : p1 ≤ p2) (hf : f1 ≤ f2) :
    mfiDpfRequiredCreditNumerator p1 f1 ≤ mfiDpfRequiredCreditNumerator p2 f2 :=
  z_add_le_add (Nat.mul_le_mul_left 5 hp) (Nat.mul_le_mul_left 100 hf)

def mfiSupersessionCapText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Section 22B(2)"
    pdfFile := mfiPdf
    pdfPage := 17
    verbatim := "The period of supersession specified in an order under sub-section (1) may from time to time be extended by the State Bank and the total period of supersession shall in no case exceed three years." }

/-- Maximum aggregate Board supersession period (in years) under s. 22B(2). -/
def mfiSupersessionMaxYears : Nat := 3

def mfiPenaltiesText : StatutoryText :=
  { act := "Microfinance Institutions Ordinance, 2001 (LV of 2001)"
    citation := "Section 23(1), (5)"
    pdfFile := mfiPdf
    pdfPage := 18
    verbatim := "which shall not be less than five years. | A microfinance institution, which fails to maintain liquid assets and reserves in accordance with the provisions of this Ordinance, shall be punished with a fine equivalent to one per cent of the shortfall for every day in which the failure occurs." }

/-- Minimum imprisonment (in years) for operating an unlicensed microfinance
institution under s. 23(1) (a statutory floor, not a ceiling). -/
def mfiUnlicensedMinImprisonmentYears : Nat := 5

/-- Exact numerator (over 100) of the cumulative s. 23(5) daily fine of 1% of
the liquid-asset/reserve shortfall for `defaultDays` days. -/
def mfiShortfallFineNumerator (shortfall defaultDays : Nat) : Nat :=
  shortfall * defaultDays

/-- Over 100 days of continuous shortfall, the cumulative 1%-per-day fine under
s. 23(5) equals 100% of the shortfall itself. -/
theorem mfi_shortfall_fine_equals_principal_at_hundred_days (shortfall : Nat) :
    mfiShortfallFineNumerator shortfall 100 = 100 * shortfall :=
  Nat.mul_comm shortfall 100

/-! ## 3. Credit Bureaus Act, 2015 (XI of 2015)

Note: in the official Act text (updated till 3.8.2022), data-retention duration
(s. 22: "the number of years as may be prescribed by rules") and dispute
acknowledgement / re-investigation periods (Schedule para. 6(2)–(3): "within the
period of time as prescribed") are delegated to subordinate rules/regulations
rather than hardcoded as numeric limits in the Act itself. -/

def cbaOverdueDisqualText : StatutoryText :=
  { act := "Credit Bureaus Act, 2015 (XI of 2015)"
    citation := "Section 5(1)(b)(ii)"
    pdfFile := cbaPdf
    pdfPage := 7
    verbatim := "has overdue loan against any credit institutions that has not been settled within last six months;" }

/-- Lookback period (in months) for unsettled overdue loans disqualifying a
promoter, sponsor, director, officer, or employee under s. 5(1)(b)(ii). -/
def cbaOverdueLoanWindowMonths : Nat := 6

def cbaPaidUpCapitalText : StatutoryText :=
  { act := "Credit Bureaus Act, 2015 (XI of 2015)"
    citation := "Section 6"
    pdfFile := cbaPdf
    pdfPage := 8
    verbatim := "The minimum paid up capital of a credit bureau shall be a minimum of PKR 250,000,000 or as may be prescribed by the State Bank of Pakistan from time to time but not less than 250,000,000/- should be fully subscribed and deposited as paid up capital of the company." }

/-- Statutory floor (in rupees) on a credit bureau's minimum paid-up capital,
which binds even SBP prescriptions under s. 6. -/
def cbaCapitalStatutoryFloorRupees : Nat := 250000000

/-- Effective minimum paid-up capital given an SBP-prescribed figure `sbpPrescribed`:
SBP may raise the floor above PKR 250,000,000, but cannot lower it below PKR 250,000,000. -/
def cbaEffectiveMinPaidUpCapital (sbpPrescribed : Nat) : Nat :=
  max cbaCapitalStatutoryFloorRupees sbpPrescribed

/-- Section 6's statutory floor binds SBP: regardless of `sbpPrescribed`, any
compliant credit bureau must hold at least PKR 250,000,000 in paid-up capital. -/
theorem cba_capital_floor_binds_sbp (sbpPrescribed paidUp : Nat)
    (h : cbaEffectiveMinPaidUpCapital sbpPrescribed ≤ paidUp) :
    cbaCapitalStatutoryFloorRupees ≤ paidUp :=
  Nat.le_trans (z_le_max_left cbaCapitalStatutoryFloorRupees sbpPrescribed) h

def cbaShareholdingAndTransitionText : StatutoryText :=
  { act := "Credit Bureaus Act, 2015 (XI of 2015)"
    citation := "Sections 7(1)–(2), 8(1)"
    pdfFile := cbaPdf
    pdfPage := 8
    verbatim := "No person shall acquire more than ten percent shares of a credit bureau either directly or indirectly, except with prior written approval of the State Bank of Pakistan. (2) Anyone who knowingly contravenes the provisions of sub-section(1) shall be punishable with a fine not exceeding one million rupees. | before the expiry of the twelve months from such commencement, apply in writing to the State Bank of Pakistan for obtaining a licence to continue to carry on business of a credit bureau." }

/-- Shareholding cap under s. 7(1): without prior written SBP approval, no person
may acquire more than 10% (`100 * shares ≤ 10 * totalShares`). -/
def cbaShareholdingAllowed (shares totalShares : Nat) (hasSbpApproval : Bool) : Prop :=
  hasSbpApproval = true ∨ 100 * shares ≤ 10 * totalShares

/-- Fine ceiling (in rupees) for knowing contravention of s. 7(1), and
transitional licensing window (in months) for pre-existing bureaus under s. 8(1). -/
def cbaShareholdingFineCapRupees : Nat := 1000000
def cbaExistingBureauApplicationMonths : Nat := 12

/-- Without SBP approval, s. 7(1)'s 10% ceiling is equivalent to `10 * shares ≤ totalShares`. -/
theorem cba_shareholding_cap_iff_ten_times (shares totalShares : Nat) :
    cbaShareholdingAllowed shares totalShares false ↔ 10 * shares ≤ totalShares := by
  dsimp only [cbaShareholdingAllowed]
  constructor
  · intro h
    cases h with
    | inl hf => exact absurd hf (by decide)
    | inr hle =>
      have h1 : 10 * (10 * shares) ≤ 10 * totalShares := by
        rw [← z_mul_assoc 10 10 shares]
        exact hle
      exact z_mul_le_cancel_left (by decide) h1
  · intro h
    right
    have h1 : 10 * (10 * shares) ≤ 10 * totalShares := Nat.mul_le_mul_left 10 h
    rw [← z_mul_assoc 10 10 shares] at h1
    exact h1

def cbaMembershipPenaltyText : StatutoryText :=
  { act := "Credit Bureaus Act, 2015 (XI of 2015)"
    citation := "Section 11(1), (5)"
    pdfFile := cbaPdf
    pdfPage := 9
    verbatim := "Every credit institution shall become a member of at least one credit bureau within a period as may be prescribed by regulations. | such credit institution shall be liable to a fine not exceeding one million rupees and, where the contravention is a continuing one, with a further fine which may extend to fifty thousand rupees for every day during which the violation continues" }

/-- Minimum credit bureaus of which every credit institution must be a member (s. 11(1)). -/
def cbaMinBureauMemberships : Nat := 1

/-- Maximum cumulative fine (in rupees) under s. 11(5) for non-membership over
`continuingDays` continuing days: `1,000,000 + 50,000 * continuingDays`. -/
def cbaMembershipMaxFineRupees (continuingDays : Nat) : Nat :=
  1000000 + 50000 * continuingDays

def cbaAuditDeadlineText : StatutoryText :=
  { act := "Credit Bureaus Act, 2015 (XI of 2015)"
    citation := "Section 13(2)"
    pdfFile := cbaPdf
    pdfPage := 10
    verbatim := "Credit bureaus shall submit duly audited accounts to the State Bank of Pakistan within a period not exceeding three months of the date of closing of each calendar year." }

/-- Months after calendar-year close within which audited accounts must be submitted (s. 13(2)). -/
def cbaAuditSubmissionMaxMonths : Nat := 3

def cbaSupersessionText : StatutoryText :=
  { act := "Credit Bureaus Act, 2015 (XI of 2015)"
    citation := "Section 16(1), (2), (5)"
    pdfFile := cbaPdf
    pdfPage := 11
    verbatim := "remove from office, with effect from such date as may be specified in the order, or may hold the same liable to a fine not exceeding five million rupees: | supersede the board of directors of the credit bureau for such period as may be specified in the order or extended subsequently, however, the total period shall not exceed twelve months: | On or before the expiration of two months prior to the expiry of the period of supersession specified in the order of the State Bank of Pakistan issued under sub-section (3), the administrator shall call a general meeting of the credit bureau to elect new directors and to reconstitute its board of directors." }

/-- Section 16 ceilings: officer fine ≤ Rs. 5,000,000; total Board supersession
≤ 12 months; reconstitution EGM called at least 2 months before expiry. -/
def cbaDirectorFineCapRupees : Nat := 5000000
def cbaSupersessionMaxMonths : Nat := 12
def cbaReconstitutionLeadMonths : Nat := 2

/-- Valid supersession duration and timely EGM call month under s. 16(2), (5). -/
def cbaSupersessionAndEgmValid (totalMonths egmCallMonth : Nat) : Prop :=
  totalMonths ≤ cbaSupersessionMaxMonths ∧
    egmCallMonth + cbaReconstitutionLeadMonths ≤ totalMonths

/-- Under s. 16(2) and (5), the reconstitution general meeting must always be
called by month 10 at the latest (`egmCallMonth ≤ 10`), and month 10 is tight
for a full 12-month supersession. -/
theorem cba_reconstitution_egm_at_most_month_ten (totalMonths egmCallMonth : Nat)
    (h : cbaSupersessionAndEgmValid totalMonths egmCallMonth) :
    egmCallMonth ≤ 10 := by
  have hle : egmCallMonth + 2 ≤ 12 := Nat.le_trans h.2 h.1
  exact z_le_of_add_le_add_right (c := 2) hle

def cbaOffencePenaltiesP14Text : StatutoryText :=
  { act := "Credit Bureaus Act, 2015 (XI of 2015)"
    citation := "Sections 25(2), 26(2)"
    pdfFile := cbaPdf
    pdfPage := 14
    verbatim := "A credit bureau or credit institution which contravenes sub-section (1) shall be punishable with a fine not exceeding five million rupees. | punishable with a fine not exceeding five million rupees or by imprisonment not exceeding three months or with both:" }

/-- Penalty ceilings for false/misleading credit information (s. 25(2)) and
unauthorized access or disclosure (s. 26(2)). -/
def cbaFalseInfoFineCapRupees : Nat := 5000000
def cbaUnauthAccessFineCapRupees : Nat := 5000000
def cbaUnauthAccessImprisonmentMaxMonths : Nat := 3

def cbaFalsePretencesText : StatutoryText :=
  { act := "Credit Bureaus Act, 2015 (XI of 2015)"
    citation := "Section 27"
    pdfFile := cbaPdf
    pdfPage := 15
    verbatim := "liable to be punished with a fine, not exceeding one million rupees or by imprisonment not exceeding three months or with both." }

/-- Penalty ceilings for obtaining access by false pretences under s. 27. -/
def cbaFalsePretencesFineCapRupees : Nat := 1000000
def cbaFalsePretencesImprisonmentMaxMonths : Nat := 3

def cbaGeneralPenaltyText : StatutoryText :=
  { act := "Credit Bureaus Act, 2015 (XI of 2015)"
    citation := "Section 34"
    pdfFile := cbaPdf
    pdfPage := 16
    verbatim := "be punishable with fine which may extend to five million rupees and where a contravention, default or obstruction is a continuing one, with a further fine which may extend to fifty thousand rupees for every day during which the contravention or default or obstruction continues." }

/-- Maximum cumulative fine (in rupees) under the residual penalty clause s. 34:
`5,000,000 + 50,000 * continuingDays`. -/
def cbaGeneralMaxFineRupees (continuingDays : Nat) : Nat :=
  5000000 + 50000 * continuingDays

/-- Section 34's residual fine ceiling exceeds s. 11(5)'s non-membership fine
ceiling by exactly Rs. 4,000,000 for every number of continuing days (both share
the Rs. 50,000/day continuing rate). -/
theorem cba_general_penalty_exceeds_membership_by_four_million (continuingDays : Nat) :
    cbaMembershipMaxFineRupees continuingDays + 4000000 = cbaGeneralMaxFineRupees continuingDays := by
  dsimp only [cbaMembershipMaxFineRupees, cbaGeneralMaxFineRupees]
  rw [Nat.add_assoc 1000000 (50000 * continuingDays) 4000000]
  rw [Nat.add_comm (50000 * continuingDays) 4000000]
  rw [← Nat.add_assoc 1000000 4000000 (50000 * continuingDays)]

def cbaHighCourtAppealsText : StatutoryText :=
  { act := "Credit Bureaus Act, 2015 (XI of 2015)"
    citation := "Sections 38, 40"
    pdfFile := cbaPdf
    pdfPage := 17
    verbatim := "Any person aggrieved by decision of the Court under this Part, may within thirty days of date of the decision, prefer an appeal to the High Court. | Any person aggrieved by decision, of the State Bank of Pakistan may, within thirty days of date of the decision, prefer an appeal to the High Court." }

/-- Appeal window (in days) to the High Court from both Court decisions (s. 38)
and SBP decisions (s. 40). -/
def cbaHighCourtAppealDays : Nat := 30

/-! ## 4. Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007) -/

def pseftBankruptcyDisqualText : StatutoryText :=
  { act := "Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007)"
    citation := "Section 8(1)(i)"
    pdfFile := pseftPdf
    pdfPage := 9
    verbatim := "such person has been adjudged a bankrupt, or has suspended payments, or has compounded a debt with his creditors, whether in or outside Pakistan, within ten years prior to the date of the appointment; or" }

/-- Lookback period (in years) disqualifying a bankrupt or compounding debtor
from serving an operator of a Designated Payment System (s. 8(1)(i)). -/
def pseftBankruptcyDisqualYears : Nat := 10

def pseftInspectionObstructionText : StatutoryText :=
  { act := "Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007)"
    citation := "Section 14(3)"
    pdfFile := pseftPdf
    pdfPage := 11
    verbatim := "liable to punishment which may extend to three years imprisonment of either description or with fine which may extend to five million rupees or with both." }

/-- Maximum imprisonment (years) and fine (rupees) for obstructing SBP payment-instrument
inspection under s. 14(3). -/
def pseftObstructionMaxYears : Nat := 3
def pseftObstructionFineCapRupees : Nat := 5000000

def pseftClearingNoticeText : StatutoryText :=
  { act := "Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007)"
    citation := "Section 19"
    pdfFile := pseftPdf
    pdfPage := 12
    verbatim := "Every Clearing House shall, in respect of its Designated Payment System, provide the State Bank with reasonable notice of not less than fifteen Business Days in advance of any change to be made by the Clearing House that is of a significant nature in relation to the Designated Payment System" }

/-- Minimum advance notice (in Business Days) a Clearing House must give SBP
before making a significant change to a Designated Payment System (s. 19). -/
def pseftClearingChangeMinBusinessDays : Nat := 15

def pseftMaterialChangeNoticeText : StatutoryText :=
  { act := "Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007)"
    citation := "Section 31(1)"
    pdfFile := pseftPdf
    pdfPage := 16
    verbatim := "at least twenty-one days prior to the effective date of any material change in any term or condition of the Consumer’s Account required to be disclosed under sub-section (1) of section 29, unless such change is immediately necessary to maintain or restore the security of an Electronic Fund Transfer system or a Consumer’s Account." }

/-- Minimum advance notice (in calendar days) to a consumer before a material
change in EFT account terms takes effect, absent immediate security necessity (s. 31(1)). -/
def pseftMaterialChangeMinDays : Nat := 21

def pseftMaterialChangeNoticeCompliant (advanceDays : Nat)
    (immediateSecurityNecessary : Bool) : Prop :=
  immediateSecurityNecessary = true ∨ pseftMaterialChangeMinDays ≤ advanceDays

/-- Exact boundary of s. 31(1): absent immediate security necessity, 20 days'
notice is non-compliant and 21 days complies; under immediate security necessity,
even 0 days' advance notice complies. -/
theorem pseft_material_change_notice_boundary :
    ¬ pseftMaterialChangeNoticeCompliant 20 false ∧
      pseftMaterialChangeNoticeCompliant 21 false ∧
      pseftMaterialChangeNoticeCompliant 0 true := by
  unfold pseftMaterialChangeNoticeCompliant pseftMaterialChangeMinDays
  decide

def pseftErrorResolutionClocksText : StatutoryText :=
  { act := "Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007)"
    citation := "Sections 36(2)–(3), 37, 38"
    pdfFile := pseftPdf
    pdfPage := 17
    verbatim := "investigate the alleged error to determine whether an error has occurred, and report in writing the result of such investigation to the consumer within ten Business Days. (3) The Financial Institution may require written confirmation to be provided to it within ten Business Days of an oral notification of error. | in no event later than one Business Day after such determination, correct the error, including the crediting of a Consumer’s Account with mark up where applicable: Provided that such investigation shall be concluded not later than ten Business Days after receipt of notice of the error. | deliver or mail to the consumer an explanation of its findings within three Business Days after the conclusion of its investigation" }

/-- Consumer EFT error-resolution clocks (all in Business Days) under ss. 36–38. -/
def pseftErrorInvestMaxBusinessDays : Nat := 10
def pseftOralConfirmMaxBusinessDays : Nat := 10
def pseftErrorCorrectionMaxBusinessDays : Nat := 1
def pseftNoErrorExplainMaxBusinessDays : Nat := 3

/-- Statutory clocks met on the error-found path: `investBD` Business Days from
notice of error to conclude the investigation (s. 37 proviso; s. 36(2) also
requires a written report to the consumer within 10 Business Days) and
`correctBD` Business Days after determination to correct/credit (s. 37). Applies
only where the obligation to investigate and credit arises: under s. 36(4) there
is no liability to credit where the institution required written confirmation of
an oral notification (s. 36(3)) and did not receive it within 10 days. -/
def pseftErrorFoundClocksMet (investBD correctBD : Nat) : Prop :=
  investBD ≤ pseftErrorInvestMaxBusinessDays ∧
    correctBD ≤ pseftErrorCorrectionMaxBusinessDays

/-- Statutory clocks met on the no-error path: `investBD` Business Days to
conclude the investigation and `explainBD` Business Days after conclusion to
deliver or mail the explanation of findings (s. 38). Clock bounds only; does not
capture the s. 38 duty to supply relied-on documents on request. -/
def pseftNoErrorClocksMet (investBD explainBD : Nat) : Prop :=
  investBD ≤ pseftErrorInvestMaxBusinessDays ∧
    explainBD ≤ pseftNoErrorExplainMaxBusinessDays

/-- **Conditional statutory clock bounds** under ss. 36–38 (not a full
error-resolution compliance test): *if* the investigation and correction clocks
are met, error correction falls within 10 + 1 = 11 Business Days of notice; *if*
the investigation and explanation clocks are met, the no-error explanation falls
within 10 + 3 = 13 Business Days; both bounds are attained. Separate duties not
captured: the s. 36(2) written report within 10 Business Days, and the s. 36(4)
relief from crediting where required written confirmation is not timely received. -/
theorem pseft_error_clocks_conditional_total_bounds (investBD correctBD explainBD : Nat) :
    (pseftErrorFoundClocksMet investBD correctBD → investBD + correctBD ≤ 11) ∧
      (pseftNoErrorClocksMet investBD explainBD → investBD + explainBD ≤ 13) ∧
      (pseftErrorFoundClocksMet 10 1 ∧ pseftNoErrorClocksMet 10 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact z_add_le_add h.1 h.2
  · intro h; exact z_add_le_add h.1 h.2
  · unfold pseftErrorFoundClocksMet pseftNoErrorClocksMet
      pseftErrorInvestMaxBusinessDays pseftErrorCorrectionMaxBusinessDays
      pseftNoErrorExplainMaxBusinessDays
    decide

def pseftTripleDamagesText : StatutoryText :=
  { act := "Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007)"
    citation := "Section 39(1)–(3)"
    pdfFile := pseftPdf
    pdfPage := 18
    verbatim := "be further liable to pay to the Consumer, triple damages determined under section. (2) The Financial Institution or the Authorized Party shall be liable to pay damages, provided for in sub-section (1), if it did not re-credit a Consumer’s Account within the ten days period specified in section 37 and the Financial Institution and or the Authorized Party did not make a good faith investigation of the alleged error or it did not have reasonable basis for believing that the Consumer’s Account was not in error. (3) The Financial Institution or the Authorized Party shall also be liable to pay damages, provided in sub-section (1), if it knowingly and willfully concluded that the Consumer’s Account was not in error when such conclusion could not reasonably have been drawn from the evidence available to the Financial Institution or the Authorized Party at the time of its investigation." }

/-- Statutory damages under s. 50 / s. 39 (excluding litigation costs): actual
damages in ordinary non-compliance, tripled (`3 * actualDamages`) when a s. 39(2)
or s. 39(3) bad-faith / unreasonable error-handling trigger is found. Assumes an
underlying s. 50 case in which liability for `actualDamages` is established;
s. 39(1) applies only "in any case filed under section 50". -/
def pseftDamagesAward (actualDamages : Nat) (tripleTrigger : Bool) : Nat :=
  if tripleTrigger then 3 * actualDamages else actualDamages

/-- Whenever actual damages are positive, s. 39 triple damages strictly exceed
actual damages by exactly `2 * actualDamages`. -/
theorem pseft_triple_damages_exceeds_actual (actualDamages : Nat) (hpos : 0 < actualDamages) :
    actualDamages < pseftDamagesAward actualDamages true ∧
      pseftDamagesAward actualDamages true = actualDamages + 2 * actualDamages := by
  dsimp only [pseftDamagesAward]
  have heq : 3 * actualDamages = actualDamages + 2 * actualDamages := by
    rw [Nat.succ_mul 2 actualDamages, Nat.add_comm (2 * actualDamages) actualDamages]
  refine ⟨?_, heq⟩
  rw [heq]
  have h2pos : 0 < 2 * actualDamages := Nat.mul_pos (by decide) hpos
  exact Nat.lt_add_of_pos_right h2pos

def pseftCourtAndCriminalText : StatutoryText :=
  { act := "Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007)"
    citation := "Sections 55(2)–(3), 56, 57, 58"
    pdfFile := pseftPdf
    pdfPage := 21
    verbatim := "The court exercising jurisdiction shall not adjourn the case for more than ten days at a time; provided that the aggregate of adjournments granted to the defendant shall not exceed three. (3) The court shall announce its judgment within ninety days after notice upon the defendant in the case was first served. | punished with imprisonment of either description which may extend to three years, or with fine which may extend to three million rupees, or with both. | aggregating five thousand rupees or more | punished with imprisonment of either description for a term which may extend to seven years, or with fine which may extend to one million rupees, or with both. | punished with imprisonment of either description for a term which may extend to seven years, or with fine which shall not be less than the wrongful loss caused to any person, or with both." }

/-- Court procedure clocks (s. 55(2)–(3)): max 10 days per adjournment, max 3
adjournments to defendant, judgment within 90 days of first service on defendant. -/
def pseftMaxAdjournmentDays : Nat := 10
def pseftMaxDefendantAdjournments : Nat := 3
def pseftJudgmentMaxDays : Nat := 90

/-- Criminal & e-commerce penalty parameters under ss. 56, 57, and 58. The
Rs. 5,000 aggregate-value threshold applies only to s. 57(1)–(2); the s. 57(3)
offence (transport tickets obtained with a fraudulent Debit Instrument) has no
monetary floor. -/
def pseftCriminalMaxYears : Nat := 3
def pseftCriminalFineCapRupees : Nat := 3000000
def pseftEcommerceThresholdRupees : Nat := 5000
def pseftEcommerceMaxYears : Nat := 7
def pseftEcommerceFineCapRupees : Nat := 1000000
def pseftImpersonationMaxYears : Nat := 7

/-- Section 58 electronic impersonation fine floor: fine must be at least the
wrongful loss caused. -/
def pseftImpersonationFineValid (fineRupees wrongfulLossRupees : Nat) : Prop :=
  wrongfulLossRupees ≤ fineRupees

/-- Under s. 55(2), `k ≤ 3` adjournments granted to the defendant, each lasting
at most `10` days, consume at most `30` days in aggregate (leaving at least 60
days within the 90-day s. 55(3) judgment clock). -/
theorem pseft_defendant_adjournments_bounded (adjournments : List Nat)
    (hcount : adjournments.length ≤ pseftMaxDefendantAdjournments)
    (heach : ∀ d, d ∈ adjournments → d ≤ pseftMaxAdjournmentDays) :
    adjournments.sum ≤ 30 := by
  have hsum : ∀ (l : List Nat), (∀ d, d ∈ l → d ≤ 10) → l.sum ≤ l.length * 10 := by
    intro l
    induction l with
    | nil => intro _; exact Nat.le_refl 0
    | cons x xs ih =>
      intro hall
      have hx : x ≤ 10 := hall x (List.mem_cons_self ..)
      have hxs : xs.sum ≤ xs.length * 10 :=
        ih (fun d hd => hall d (List.mem_cons_of_mem x hd))
      change x + xs.sum ≤ (xs.length + 1) * 10
      rw [z_add_mul xs.length 1 10, Nat.one_mul, Nat.add_comm (xs.length * 10) 10]
      exact z_add_le_add hx hxs
  have h1 := hsum adjournments heach
  have h2 : adjournments.length * 10 ≤ 3 * 10 := Nat.mul_le_mul_right 10 hcount
  exact Nat.le_trans h1 h2

def pseftInfoAppealText : StatutoryText :=
  { act := "Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007)"
    citation := "Section 69(2)–(3)"
    pdfFile := pseftPdf
    pdfPage := 24
    verbatim := "liable to get its license under section 24 withdrawn by the State Bank and to pay it fine which may extend to one million rupees. (3) Any party or person aggrieved by an order passed under sub-section (2) may appeal within fifteen days of such order to the Governor of the State Bank, who shall dispose of the appeal within sixty days." }

/-- Information-default fine cap and SBP Governor appeal clocks under s. 69(2)–(3). -/
def pseftInfoDefaultFineCapRupees : Nat := 1000000
def pseftInfoAppealDays : Nat := 15
def pseftInfoGovernorDisposalDays : Nat := 60

def pseftWilfulPenaltyText : StatutoryText :=
  { act := "Payment Systems and Electronic Fund Transfers Act, 2007 (IV of 2007)"
    citation := "Section 74(1)"
    pdfFile := pseftPdf
    pdfPage := 25
    verbatim := "liable to pay fine to the State Bank which may, extend to one million rupees." }

/-- Wilful non-compliance fine ceiling payable to SBP under s. 74(1). -/
def pseftWilfulDefaultFineCapRupees : Nat := 1000000

/-! ## 5. Foreign Exchange Regulation Act, 1947 (VII of 1947) -/

def feraCriminalPenaltyText : StatutoryText :=
  { act := "Foreign Exchange Regulation Act, 1947 (VII of 1947)"
    citation := "Section 23(1) (amended by Act X of 2020, s. 2)"
    pdfFile := feraPdf
    pdfPage := 27
    verbatim := "punishable with rigorous imprisonment for a term which may extend to five years or with fine or with both" }

/-- Maximum rigorous imprisonment (in years) under s. 23(1) as amended by Act X of 2020. -/
def feraCriminalMaxImprisonmentYears : Nat := 5

def feraTrialAndHighCourtAppealText : StatutoryText :=
  { act := "Foreign Exchange Regulation Act, 1947 (VII of 1947)"
    citation := "Sections 23(3B), 23A(6) (s. 23(3B) inserted by Act X of 2020)"
    pdfFile := feraPdf
    pdfPage := 28
    verbatim := "A Tribunal taking cognizance under sub-section (1) shall conclude the proceedings within six months. The Tribunal may, by giving cogent reason in writing, extend the said period by six months further. | The State Bank of Pakistan or any other person aggrieved by a judgment of a Tribunal may, within three months from the date of judgment, appeal to the High Court." }

/-- Tribunal trial clock (6 months base + up to 6 months extension) and High
Court appeal window (3 months) under ss. 23(3B) and 23A(6). The extension is
available only where the Tribunal gives cogent reason in writing; this numeric
model takes `extensionMonths` as already validly granted. -/
def feraTribunalBaseMonths : Nat := 6
def feraTribunalMaxExtensionMonths : Nat := 6
def feraTribunalAppealMonths : Nat := 3

def feraTribunalTrialTimely (elapsedMonths extensionMonths : Nat) : Prop :=
  extensionMonths ≤ feraTribunalMaxExtensionMonths ∧
    elapsedMonths ≤ feraTribunalBaseMonths + extensionMonths

/-- Any Tribunal trial compliant with s. 23(3B) concludes within 12 months. -/
theorem fera_tribunal_trial_at_most_twelve_months (elapsed ext : Nat)
    (h : feraTribunalTrialTimely elapsed ext) : elapsed ≤ 12 :=
  Nat.le_trans h.2 (Nat.add_le_add_left h.1 6)

def feraAdjudicationPenaltyText : StatutoryText :=
  { act := "Foreign Exchange Regulation Act, 1947 (VII of 1947)"
    citation := "Section 23B(4)"
    pdfFile := feraPdf
    pdfPage := 29
    verbatim := "liable to such penalty not exceeding five times the amount or value involved in such contravention or five thousand rupees, whichever is more, as may be adjudged by the Director or Senior Joint Director of Adjudication or any other Adjudicating Officer having jurisdiction under sub-section (8) to take cognizance of such contravention, and, if he persists in such contravention, or where the contravention or default is continuing one, to a further penalty which may extend to two thousand rupees for every day during which the offence or, as the case may be, the contravention or default continues." }

/-- Base adjudication penalty ceiling (in rupees) under s. 23B(4):
`max (5 * valueRupees) 5000`. -/
def feraAdjudicationBaseCapRupees (valueRupees : Nat) : Nat :=
  max (5 * valueRupees) 5000

/-- Total adjudication penalty ceiling (in rupees) under s. 23B(4) including
continuing daily penalty up to Rs. 2,000/day. -/
def feraAdjudicationTotalCapRupees (valueRupees continuingDays : Nat) : Nat :=
  feraAdjudicationBaseCapRupees valueRupees + 2000 * continuingDays

/-- Exact piecewise characterization of the s. 23B(4) base cap around the
Rs. 1,000 crossover: below/at Rs. 1,000 the Rs. 5,000 statutory floor governs;
at/above Rs. 1,000 the 5× value multiplier governs. -/
theorem fera_adjudication_cap_crossover (valueRupees : Nat) :
    (valueRupees ≤ 1000 → feraAdjudicationBaseCapRupees valueRupees = 5000) ∧
      (1000 ≤ valueRupees → feraAdjudicationBaseCapRupees valueRupees = 5 * valueRupees) := by
  dsimp only [feraAdjudicationBaseCapRupees]
  constructor
  · intro hle
    exact z_max_eq_right (Nat.mul_le_mul_left 5 hle)
  · intro hge
    exact z_max_eq_left (Nat.mul_le_mul_left 5 hge)

/-- Monotonicity of the s. 23B(4) total penalty ceiling in both contravention
value and continuing default days. -/
theorem fera_adjudication_cap_monotone (v1 v2 d1 d2 : Nat) (hv : v1 ≤ v2) (hd : d1 ≤ d2) :
    feraAdjudicationTotalCapRupees v1 d1 ≤ feraAdjudicationTotalCapRupees v2 d2 := by
  dsimp only [feraAdjudicationTotalCapRupees, feraAdjudicationBaseCapRupees]
  exact z_add_le_add
    (z_max_le_max (Nat.mul_le_mul_left 5 hv) (Nat.le_refl 5000))
    (Nat.mul_le_mul_left 2000 hd)

def feraJurisdictionTiersText : StatutoryText :=
  { act := "Foreign Exchange Regulation Act, 1947 (VII of 1947)"
    citation := "Section 23B(8)"
    pdfFile := feraPdf
    pdfPage := 30
    verbatim := "the Director of Adjudication and an Senior Joint Director of Adjudication may deal with all cases without any limit on the amount or value involved in any contravention; (b) a Joint Director of Adjudication and a Junior Joint Director of Adjudication may deal with a case where the amount or value involved in any contravention on the date referred to in clause (a) of sub-section (7) does not exceed twenty thousand rupees ; and (c) an Assistant Director of Adjudication may deal with a case where the amount or value involved in any contravention on the date referred to in clause (a) of sub-section (7) does not exceed ten thousand rupees;" }

/-- Adjudicating Officer ranks under s. 23B(8). -/
inductive FeraAdjudicatingOfficer where
  | directorOrSeniorJointDirector
  | jointOrJuniorJointDirector
  | assistantDirector
  deriving DecidableEq, Repr

/-- Default statutory pecuniary jurisdiction under s. 23B(8) (subject to SBP
Gazette notification under the proviso). -/
def feraOfficerHasJurisdiction : FeraAdjudicatingOfficer → Nat → Prop
  | .directorOrSeniorJointDirector, _ => True
  | .jointOrJuniorJointDirector, valueRupees => valueRupees ≤ 20000
  | .assistantDirector, valueRupees => valueRupees ≤ 10000

/-- Nested pecuniary jurisdiction hierarchy under s. 23B(8): any case cognizable
by an Assistant Director is cognizable by a Joint/Junior Joint Director, and
every case is cognizable by the Director / Senior Joint Director. -/
theorem fera_jurisdiction_nested_hierarchy (valueRupees : Nat) :
    (feraOfficerHasJurisdiction .assistantDirector valueRupees →
        feraOfficerHasJurisdiction .jointOrJuniorJointDirector valueRupees) ∧
      feraOfficerHasJurisdiction .directorOrSeniorJointDirector valueRupees := by
  refine ⟨?_, trivial⟩
  intro h
  exact Nat.le_trans h (by decide)

/-- Strict boundary separation between the three s. 23B(8) tiers at Rs. 10,000,
Rs. 10,001, Rs. 20,000, and Rs. 20,001. -/
theorem fera_jurisdiction_tier_boundaries :
    feraOfficerHasJurisdiction .assistantDirector 10000 ∧
      ¬ feraOfficerHasJurisdiction .assistantDirector 10001 ∧
      feraOfficerHasJurisdiction .jointOrJuniorJointDirector 10001 ∧
      feraOfficerHasJurisdiction .jointOrJuniorJointDirector 20000 ∧
      ¬ feraOfficerHasJurisdiction .jointOrJuniorJointDirector 20001 ∧
      feraOfficerHasJurisdiction .directorOrSeniorJointDirector 20001 := by
  unfold feraOfficerHasJurisdiction
  decide

def feraAppellateBoardFilingText : StatutoryText :=
  { act := "Foreign Exchange Regulation Act, 1947 (VII of 1947)"
    citation := "Section 23C(3)–(4)"
    pdfFile := feraPdf
    pdfPage := 31
    verbatim := "within thirty days of such order, prefer an appeal to the Appellate Board within whose jurisdiction the order is passed: | Provided further that the Appellate Board may entertain an appeal after the expiry of the said period of thirty days but not later than sixty days from the date of the aforesaid order if it is satisfied that the appellant was prevented by sufficient cause from filing the appeal in time. | No appeal shall be admitted for hearing unless the appellant deposits in cash with the Appellate Board the amount of penalty or, at the discretion of the Appellate Board, furnishes security equal in value to such amount of penalty." }

/-- Appellate Board filing clocks (in days) under s. 23C(3): 30 days as of right;
days 31–60 are only *eligible* for condonation — the Board "may entertain" the
appeal if satisfied of sufficient cause (discretionary) — and day 60 is a hard
ceiling. `feraAppellateFilingTimely` models eligibility, not the Board's
exercise of discretion. -/
def feraAppellateStandardDays : Nat := 30
def feraAppellateMaxCondonedDays : Nat := 60

def feraAppellateFilingTimely (elapsedDays : Nat) (sufficientCause : Bool) : Prop :=
  elapsedDays ≤ feraAppellateStandardDays ∨
    (sufficientCause = true ∧ elapsedDays ≤ feraAppellateMaxCondonedDays)

/-- Pre-deposit / security condition for admission of a s. 23C appeal (s. 23C(4)):
cash deposit or approved security equal in value to the imposed penalty. -/
def feraAppellatePreDepositMet (penaltyRupees cashOrSecurityRupees : Nat) : Prop :=
  cashOrSecurityRupees = penaltyRupees

def feraAppellateRefundText : StatutoryText :=
  { act := "Foreign Exchange Regulation Act, 1947 (VII of 1947)"
    citation := "Second Proviso to Section 23C(5)"
    pdfFile := feraPdf
    pdfPage := 32
    verbatim := "Provided further, that if the sum deposited by way of penalty under sub-section (3) exceeds the amount directed to be paid by the Appellate Board, the excess amount shall be refunded to the appellant." }

/-- Refund payable to the appellant under s. 23C(5) when the Appellate Board
reduces or annuls the penalty below the deposited sum. -/
def feraAppellateExcessRefund (deposited directed : Nat) : Nat :=
  deposited - directed

/-- Section 23C(3) imposes an absolute jurisdictional bar after day 60 even if
the appellant shows sufficient cause, while days 31–60 depend exactly on
sufficient cause. -/
theorem fera_appellate_window_characterization (elapsedDays : Nat) (sufficientCause : Bool) :
    (60 < elapsedDays → ¬ feraAppellateFilingTimely elapsedDays sufficientCause) ∧
      (30 < elapsedDays → elapsedDays ≤ 60 →
        (feraAppellateFilingTimely elapsedDays sufficientCause ↔ sufficientCause = true)) := by
  dsimp only [feraAppellateFilingTimely, feraAppellateStandardDays, feraAppellateMaxCondonedDays]
  constructor
  · intro hgt h
    cases h with
    | inl h30 => exact Nat.not_le_of_gt hgt (Nat.le_trans h30 (by decide))
    | inr h60 => exact Nat.not_le_of_gt hgt h60.2
  · intro hgt30 hle60
    constructor
    · intro h
      cases h with
      | inl h30 => exact absurd h30 (Nat.not_le_of_gt hgt30)
      | inr h60 => exact h60.1
    · intro hsc
      exact Or.inr ⟨hsc, hle60⟩

/-- Exact accounting conservation on penalty reduction under s. 23C(5): the
amount retained plus the refunded excess equals the pre-deposit. -/
theorem fera_appellate_refund_conservation (deposited directed : Nat)
    (h : directed ≤ deposited) :
    directed + feraAppellateExcessRefund deposited directed = deposited := by
  dsimp only [feraAppellateExcessRefund]
  rw [Nat.add_comm directed (deposited - directed)]
  exact z_sub_add_cancel h

def feraClericalCorrectionText : StatutoryText :=
  { act := "Foreign Exchange Regulation Act, 1947 (VII of 1947)"
    citation := "Proviso (i) to Section 23I"
    pdfFile := feraPdf
    pdfPage := 33
    verbatim := "where any correction proposed to be made under this section will have the result of prejudicially affecting any person, no such correction shall be made __ (i) after the expiry of two years from the date of such decision or order; and" }

/-- Maximum window (in years) within which a clerical-error correction that
prejudicially affects any person may be made under s. 23I. -/
def feraPrejudicialCorrectionMaxYears : Nat := 2

def feraSbpAdminPenaltyText : StatutoryText :=
  { act := "Foreign Exchange Regulation Act, 1947 (VII of 1947)"
    citation := "Section 23K(1), (5) (inserted by Act XXXIII of 2016, s. 5)"
    pdfFile := feraPdf
    pdfPage := 35
    verbatim := "upto five hundred thousand rupees for each contravention, and where the contravention is a continuing one with a further penalty which may extend to ten thousand rupees for each day during which such contravention continues: | Any person aggrieved by an order passed and penalty imposed under this section may, within thirty days of the order, prefer appeal to the Deputy Governor, State Bank to be designated by the Governor, State Bank who shall decide the appeal within ninety days." }

/-- Maximum SBP administrative penalty (in rupees) under s. 23K(1) for
`contraventions` contraventions and `continuingDays` continuing days. -/
def feraSbpAdminPenaltyCapRupees (contraventions continuingDays : Nat) : Nat :=
  500000 * contraventions + 10000 * continuingDays

/-- Section 23K(5) appeal clocks (in days): 30 days to appeal to the designated
Deputy Governor, who must decide within 90 days. -/
def feraSbpAdminAppealDays : Nat := 30
def feraSbpAdminAppealDecisionDays : Nat := 90

/-- Exact additivity of the s. 23K(1) administrative penalty ceiling across
independent contraventions and continuing days. -/
theorem fera_sbp_admin_penalty_additive (c1 c2 d1 d2 : Nat) :
    feraSbpAdminPenaltyCapRupees (c1 + c2) (d1 + d2) =
      feraSbpAdminPenaltyCapRupees c1 d1 + feraSbpAdminPenaltyCapRupees c2 d2 := by
  dsimp only [feraSbpAdminPenaltyCapRupees]
  rw [Nat.mul_add 500000 c1 c2, Nat.mul_add 10000 d1 d2]
  rw [Nat.add_assoc (500000 * c1) (500000 * c2) (10000 * d1 + 10000 * d2)]
  rw [← Nat.add_assoc (500000 * c2) (10000 * d1) (10000 * d2)]
  rw [Nat.add_comm (500000 * c2) (10000 * d1)]
  rw [Nat.add_assoc (10000 * d1) (500000 * c2) (10000 * d2)]
  rw [← Nat.add_assoc (500000 * c1) (10000 * d1) (500000 * c2 + 10000 * d2)]

/-! ## 6. Deposit Protection Corporation Act, 2016 (XXXVII of 2016) -/

def dpcProtectedDepositText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Section 7(1)–(2), (4) (amended by Act XXVII of 2024, s. 7)"
    pdfFile := dpcPdf
    pdfPage := 7
    verbatim := "The Corporation shall guarantee * payment of funds held in an eligible depositor’s accounts with a member institution, regardless of the number and size of the deposit accounts, up to an amount and in the manner as prescribed by the Corporation from time to time. (2) The above amount shall be inclusive of any interest accrued or return due as at the date of the notification of the State Bank under sub-section (1) of section 21. | Within ninety days of its commencement of business, the Corporation shall publish, in at least two daily newspapers having wide circulation, the amount of protected deposit as provided under sub-section (1)." }

/-- Statutory publication window (90 days) and minimum daily newspapers (2) for
announcing the prescribed protected-deposit limit under s. 7(4). -/
def dpcProtectedLimitPublishDays : Nat := 90
def dpcMinNewspapers : Nat := 2

def dpcShareCapitalText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Section 9(1), (6) (s. 9(6) inserted by Act XXVII of 2024, s. 9)"
    pdfFile := dpcPdf
    pdfPage := 8
    verbatim := "The authorized share capital of the Corporation shall be one billion rupees or such other amount as the State Bank may, from time to time, determine by order in writing and shall be divided into shares of one million rupees each. | An amount equal to the paid-up capital of the Corporation contributed under sub-section (2) shall always remain preserved and shall not be used for payment to eligible depositors or providing financial support for resolution or for any other purpose except for making investments as specified under section 19." }

/-- Initial authorized share capital (Rs. 1,000,000,000), share face value
(Rs. 1,000,000), and implied share count (1,000) under s. 9(1). -/
def dpcAuthorizedCapitalRupees : Nat := 1000000000
def dpcShareFaceValueRupees : Nat := 1000000
def dpcAuthorizedShareCount : Nat := 1000

/-- Paid-up capital preservation invariant under s. 9(6): funds available for
reimbursement or resolution cannot draw total resources below `paidUpCapital`. -/
def dpcAvailableDistributableResources (totalResources paidUpCapital : Nat) : Nat :=
  totalResources - paidUpCapital

/-- Authorized capital divides exactly into 1,000 shares of Rs. 1,000,000 each,
and disbursing at most `dpcAvailableDistributableResources` preserves paid-up capital. -/
theorem dpc_capital_division_and_preservation (totalResources paidUpCapital disbursement : Nat)
    (hres : paidUpCapital ≤ totalResources)
    (hdisb : disbursement ≤ dpcAvailableDistributableResources totalResources paidUpCapital) :
    dpcAuthorizedShareCount * dpcShareFaceValueRupees = dpcAuthorizedCapitalRupees ∧
      paidUpCapital + disbursement ≤ totalResources := by
  refine ⟨rfl, ?_⟩
  dsimp only [dpcAvailableDistributableResources] at hdisb
  have h1 : paidUpCapital + disbursement ≤ paidUpCapital + (totalResources - paidUpCapital) :=
    Nat.add_le_add_left hdisb paidUpCapital
  rw [Nat.add_comm paidUpCapital (totalResources - paidUpCapital), z_sub_add_cancel hres] at h1
  exact h1

def dpcBoardGovernanceText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Section 10(2), (3), (7), (8), (10)"
    pdfFile := dpcPdf
    pdfPage := 9
    verbatim := "The Board shall consist of the following seven directors, namely:- (a) a Deputy Governor of the State Bank as nominated by the State Bank; (b) four directors to be appointed on nomination by the Federal Government in consultation with the State Bank | (c) one director, an official of the Ministry of Finance, to be appointed on the recommendation of the Federal Government; and (d) the Managing Director. (3) The directors appointed under clause (b) of sub-section (2) shall hold office for a term of three years and shall be eligible for re-appointment for an additional term of three years on the basis of their performance in the first term. | The quorum of meetings of the Board shall be as may be prescribed or, until so prescribed, shall be three directors. (8) All decisions of the Board shall be taken by majority of the directors present and voting at a meeting duly convened and held and in the event of an equality of votes the Chairman may exercise a casting vote. | Till such time the Board is constituted or three months of the commencement of this Act, whichever is earlier, all powers of the Board shall vest in the State Bank." }

/-- Board composition counts under s. 10(2): 1 Deputy Governor + 4 nominated
directors + 1 Ministry of Finance official + 1 Managing Director = 7 directors. -/
def dpcBoardSize : Nat := 7
def dpcBoardDeputyGovernorCount : Nat := 1
def dpcBoardNominatedCount : Nat := 4
def dpcBoardFinanceOfficialCount : Nat := 1
def dpcBoardManagingDirectorCount : Nat := 1

/-- Default quorum (3 directors, s. 10(7)), nominated director single-term
length (3 years, re-appointable once, s. 10(3)), and interim SBP vesting cap
(3 months, s. 10(10)). -/
def dpcDefaultQuorum : Nat := 3
def dpcNominatedDirectorTermYears : Nat := 3
def dpcInterimSbpVestingMonths : Nat := 3

/-- Board quorum under s. 10(7): at least 3 directors present, and no more
directors present than the 7 seats of the Board (s. 10(2)). -/
def dpcBoardQuorumMet (present : Nat) : Prop :=
  dpcDefaultQuorum ≤ present ∧ present ≤ dpcBoardSize

/-- Board resolution voting rule under s. 10(7)–(8): quorum met
(`3 ≤ present ≤ 7`), `votesFor + votesAgainst ≤ present`, and either a strict
majority (`votesAgainst < votesFor`) or an exact tie resolved by the Chairman's
casting vote (`votesFor = votesAgainst ∧ chairmanCastingVoteFor = true`). -/
def dpcBoardResolutionPasses (present votesFor votesAgainst : Nat)
    (chairmanCastingVoteFor : Bool) : Prop :=
  dpcBoardQuorumMet present ∧
    votesFor + votesAgainst ≤ present ∧
    (votesAgainst < votesFor ∨ (votesFor = votesAgainst ∧ chairmanCastingVoteFor = true))

/-- The four statutory seat categories of s. 10(2) sum to exactly 7 directors. -/
theorem dpc_board_composition_sums_to_seven :
    dpcBoardDeputyGovernorCount + dpcBoardNominatedCount +
      dpcBoardFinanceOfficialCount + dpcBoardManagingDirectorCount = dpcBoardSize :=
  rfl

/-- Below the 3-director default quorum, no Board decision can pass even with
unanimous votes and the Chairman's casting vote. -/
theorem dpc_board_below_quorum_never_passes (present votesFor votesAgainst : Nat)
    (casting : Bool) (h : present < dpcDefaultQuorum) :
    ¬ dpcBoardResolutionPasses present votesFor votesAgainst casting :=
  fun hp => Nat.not_le_of_gt h hp.1.1

/-- More directors present than the 7 Board seats is not a valid quorum. -/
theorem dpc_board_quorum_bounded_by_seats (present : Nat) (h : dpcBoardSize < present) :
    ¬ dpcBoardQuorumMet present :=
  fun hq => Nat.not_le_of_gt h hq.2

/-- At a quorate meeting with tied votes (`votesFor = votesAgainst`), the
decision passes iff the Chairman exercises a casting vote in favour; with a
strict majority (`votesAgainst < votesFor`), the casting vote is irrelevant. -/
theorem dpc_board_tie_and_majority_rules (present votesFor votesAgainst : Nat)
    (casting : Bool)
    (hq : dpcBoardQuorumMet present)
    (hvalid : votesFor + votesAgainst ≤ present) :
    (votesFor = votesAgainst →
      (dpcBoardResolutionPasses present votesFor votesAgainst casting ↔ casting = true)) ∧
    (votesAgainst < votesFor →
      dpcBoardResolutionPasses present votesFor votesAgainst casting) := by
  dsimp only [dpcBoardResolutionPasses]
  refine ⟨?_, ?_⟩
  · intro heq
    constructor
    · intro hp
      cases hp.2.2 with
      | inl hlt =>
        rw [heq] at hlt
        exact absurd hlt (Nat.lt_irrefl votesAgainst)
      | inr htie => exact htie.2
    · intro hc
      exact ⟨hq, hvalid, Or.inr ⟨heq, hc⟩⟩
  · intro hlt
    exact ⟨hq, hvalid, Or.inl hlt⟩

def dpcManagingDirectorTermText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Section 12(1)"
    pdfFile := dpcPdf
    pdfPage := 10
    verbatim := "as Managing Director of the Corporation for a term of five years and he shall be eligible for re-appointment for another term of five years on the basis of his performance in the first term: | if the office of Managing Director is vacant, the State Bank may appoint any of its senior executives as acting Managing Director for a period not exceeding three months." }

/-- Managing Director term (5 years, re-appointable for another 5 years) and
acting Managing Director vacancy limit (3 months) under s. 12(1). -/
def dpcManagingDirectorTermYears : Nat := 5
def dpcActingManagingDirectorMaxMonths : Nat := 3

def dpcRemovalThresholdsText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Section 14(b), (e)"
    pdfFile := dpcPdf
    pdfPage := 11
    verbatim := "he has become physically or mentally incapable of carrying out his responsibilities for a continuous period of six months or more; | he has been absent from three or more successive meetings of the Board without reasonable ground; or" }

/-- Quantitative removal grounds for a director or MD under s. 14(b), (e):
continuous incapacity ≥ 6 months, or absence from ≥ 3 successive Board meetings
without reasonable ground. -/
def dpcRemovalIncapacityMinMonths : Nat := 6
def dpcRemovalSuccessiveAbsencesMin : Nat := 3

def dpcRemovalTriggeredByIncapacityOrAbsence
    (continuousIncapacityMonths successiveAbsencesWithoutReasonableGround : Nat) : Prop :=
  dpcRemovalIncapacityMinMonths ≤ continuousIncapacityMonths ∨
    dpcRemovalSuccessiveAbsencesMin ≤ successiveAbsencesWithoutReasonableGround

def dpcDepositAggregationText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Sections 20(1)–(2), 21(2) (amended by Act XXVII of 2024)"
    pdfFile := dpcPdf
    pdfPage := 13
    verbatim := "The total amount of a member institution’s liability to an eligible depositor shall be determined by adding up all the eligible depositor’s deposits, including interest accrued or return due as at the date of notification under sub-section (1) of section 21. | In the event of a joint deposit, each person’s portion shall be taken into account in establishing the total amount of that person’s deposits held by a member institution. If it is not otherwise provided for in the deposit contract, it shall be assumed that the depositors’ portions are equal. | The Corporation shall pay eligible depositors of the failed institution up to the amount protected, in the cases where the State Bank has issued a notification under sub-section (1)." }

/-- Total eligible deposit of a single depositor across all accounts under s. 20(1). -/
def dpcAggregateEligibleDeposit (accountBalancesWithAccruedReturn : List Nat) : Nat :=
  accountBalancesWithAccruedReturn.sum

/-- Equal-share default predicate for a joint deposit under s. 20(2) when the
contract is silent: `jointHolders` co-depositors (`0 < jointHolders`) each have
exact share `shareNum / jointHolders` where `shareNum = jointBalance`. -/
def dpcJointDefaultEqualShare (jointBalance jointHolders shareNumerator : Nat) : Prop :=
  0 < jointHolders ∧ shareNumerator = jointBalance

/-- Protected **entitlement** under ss. 7(1) and 21(2): the depositor's
aggregated eligible deposit capped at the prescribed limit. This is what the
depositor is entitled to, not necessarily what has actually been paid (see
`dpcFullUnencumberedPayoutMade`). -/
def dpcProtectedEntitlement (totalEligibleDeposit protectedCap : Nat) : Nat :=
  min totalEligibleDeposit protectedCap

def dpcEncumberedDepositText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Section 20(4)"
    pdfFile := dpcPdf
    pdfPage := 13
    verbatim := "A deposit which is encumbered or serves as collateral shall be included in the adding up under sub-section (1) and the amount due on the deposit shall not be paid to the titleholder of the deposit until the said encumbrance or security has been lifted." }

/-- The Corporation has actually paid the depositor the full protected
entitlement (`amountPaid = dpcProtectedEntitlement …`) on an unencumbered,
non-collateral deposit. Under s. 20(4), an encumbered or collateral deposit
counts towards aggregation but is not paid to the titleholder until the
encumbrance or security is lifted (or is paid to a person designated by an
effective court order), so no full payout to the titleholder is yet made. -/
def dpcFullUnencumberedPayoutMade (totalEligibleDeposit protectedCap amountPaid : Nat)
    (encumberedOrCollateral : Bool) : Prop :=
  encumberedOrCollateral = false ∧
    amountPaid = dpcProtectedEntitlement totalEligibleDeposit protectedCap

/-- While a deposit remains encumbered or serves as collateral, no full payout
to the titleholder has been made (s. 20(4) postponement). -/
theorem dpc_encumbered_deposit_payout_postponed
    (totalEligibleDeposit protectedCap amountPaid : Nat) :
    ¬ dpcFullUnencumberedPayoutMade totalEligibleDeposit protectedCap amountPaid true :=
  fun h => absurd h.1 (by decide)

def dpcReimbursementClockAndSubrogationText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Section 21(6), (9) (substituted by Act XXVII of 2024, s. 16)"
    pdfFile := dpcPdf
    pdfPage := 14
    verbatim := "The Corporation shall ensure that payments to most of the eligible depositors are made or tendered within seven working days and that all payments are made or tendered within thirty working days at the latest, if there is no dispute as to the entitlement to, or ownership of, the deposit or where such deposit is not withheld or blocked in accordance with any law for the time being in force or under any order of Court. | A member institution's liability towards its eligible depositors shall be reduced proportionally by the amounts paid by the Corporation to them under sub-section (2) and shall be replaced by an equivalent liability to the Corporation." }

/-- Guarantee reimbursement clocks (in working days) under **s. 21(6)** (note:
s. 22 governs priority of claims): 7 working days target for most eligible
depositors, and 30 working days outer ceiling for all undisputed, unblocked
eligible deposits. -/
def dpcReimbursementTargetWorkingDays : Nat := 7
def dpcReimbursementMaxWorkingDays : Nat := 30

/-- Remaining liability of the failed member institution to the eligible depositor
under s. 21(9) after the Corporation has **actually paid** `amountPaid`: the
liability is reduced by the amounts paid (not by the entitlement). -/
def dpcResidualDepositorClaim (totalEligibleDeposit amountPaid : Nat) : Nat :=
  totalEligibleDeposit - amountPaid

/-- The protected entitlement never exceeds either the depositor's total eligible
balance or the prescribed protected cap. -/
theorem dpc_entitlement_le_deposit_and_cap (totalDeposit protectedCap : Nat) :
    dpcProtectedEntitlement totalDeposit protectedCap ≤ totalDeposit ∧
      dpcProtectedEntitlement totalDeposit protectedCap ≤ protectedCap :=
  ⟨z_min_le_left totalDeposit protectedCap, z_min_le_right totalDeposit protectedCap⟩

/-- Exact liability conservation under s. 21(9), **conditioned on a full
unencumbered payout actually made**: the failed institution's remaining
liability to the depositor plus its replacement liability to the Corporation
(equal to the amount paid) equals the original deposit liability. -/
theorem dpc_subrogation_liability_conservation
    (totalDeposit protectedCap amountPaid : Nat) (encumbered : Bool)
    (hpaid : dpcFullUnencumberedPayoutMade totalDeposit protectedCap amountPaid encumbered) :
    dpcResidualDepositorClaim totalDeposit amountPaid + amountPaid = totalDeposit := by
  dsimp only [dpcResidualDepositorClaim]
  rw [hpaid.2]
  exact z_sub_add_cancel (z_min_le_left totalDeposit protectedCap)

/-- Small-depositor full protection, **conditioned on a full unencumbered payout
actually made**: whenever `totalDeposit ≤ protectedCap`, the amount paid is 100%
of the deposit and the depositor's residual claim against the failed bank is
zero. (For an encumbered/collateral deposit, s. 20(4) postpones payment, so the
entitlement alone does not extinguish the claim.) -/
theorem dpc_small_depositor_fully_reimbursed
    (totalDeposit protectedCap amountPaid : Nat) (encumbered : Bool)
    (h : totalDeposit ≤ protectedCap)
    (hpaid : dpcFullUnencumberedPayoutMade totalDeposit protectedCap amountPaid encumbered) :
    amountPaid = totalDeposit ∧
      dpcResidualDepositorClaim totalDeposit amountPaid = 0 := by
  have hamt : amountPaid = totalDeposit := by
    rw [hpaid.2]
    exact z_min_eq_left h
  dsimp only [dpcResidualDepositorClaim]
  rw [hamt, z_sub_self]
  exact ⟨rfl, rfl⟩

/-- Any payout made within the 7-working-day target automatically satisfies the
30-working-day statutory outer ceiling under s. 21(6). -/
theorem dpc_reimbursement_target_implies_outer_ceiling (workingDays : Nat)
    (h : workingDays ≤ dpcReimbursementTargetWorkingDays) :
    workingDays ≤ dpcReimbursementMaxWorkingDays :=
  Nat.le_trans h (by decide)

def dpcResolutionLeastCostText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Section 22B(1)(d) (inserted by Act XXVII of 2024, s. 18)"
    pdfFile := dpcPdf
    pdfPage := 16
    verbatim := "any financial support by the Corporation under sub-section (1) shall not exceed the estimated amount needed to reimburse eligible depositors under sub-section 2 of section 21 and any direct costs associated for such reimbursement: Provided that where all assets and liabilities of a member institution are transferred under a scheme of amalgamation, the estimated recoveries of the Corporation in the event of the winding-up of the member institution shall be deducted from the amount provided by the Corporation for such financial support." }

/-- Gross least-cost ceiling under s. 22B(1)(d): resolution support cannot
exceed estimated reimbursement plus direct reimbursement costs. -/
def dpcResolutionGrossCapCompliant (support estReimbursement directCosts : Nat) : Prop :=
  support ≤ estReimbursement + directCosts

/-- Net least-cost ceiling under the proviso to s. 22B(1)(d) (and s. 22C(2)(e))
for full-transfer amalgamation / liquidation transfer: support plus estimated
winding-up recoveries cannot exceed estimated reimbursement plus direct costs. -/
def dpcResolutionNetCapCompliant
    (support estReimbursement directCosts estRecoveries : Nat) : Prop :=
  support + estRecoveries ≤ estReimbursement + directCosts

/-- The net-of-recoveries amalgamation ceiling implies the gross ceiling, and
strictly tightens it whenever estimated winding-up recoveries are positive. -/
theorem dpc_resolution_net_cap_stricter (support estReimb directCosts estRec : Nat)
    (h : dpcResolutionNetCapCompliant support estReimb directCosts estRec) :
    dpcResolutionGrossCapCompliant support estReimb directCosts ∧
      (0 < estRec → support < estReimb + directCosts) := by
  dsimp only [dpcResolutionNetCapCompliant] at h
  dsimp only [dpcResolutionGrossCapCompliant]
  refine ⟨Nat.le_trans (Nat.le_add_right support estRec) h, ?_⟩
  intro hpos
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) h

def dpcPenaltyAndReviewText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Section 25(2), (4)"
    pdfFile := dpcPdf
    pdfPage := 18
    verbatim := "a fine which may extend to two hundred thousand Rupees, and where a contravention or default is a continuing one, a further fine may be imposed which may extend to ten thousand Rupees for every day during which such contravention or default continues. | Any member institution or other person aggrieved by imposition of the fine under this section may, within twenty - one days from the date on which such decision is communicated to it, apply for review to the State Bank." }

/-- Maximum cumulative fine (in rupees) under s. 25(2) over `continuingDays`
continuing days, and SBP review window (21 days) under s. 25(4). -/
def dpcMaxFineRupees (continuingDays : Nat) : Nat :=
  200000 + 10000 * continuingDays

def dpcFineReviewDays : Nat := 21

def dpcSecrecyOffenceText : StatutoryText :=
  { act := "Deposit Protection Corporation Act, 2016 (XXXVII of 2016)"
    citation := "Section 26(2)"
    pdfFile := dpcPdf
    pdfPage := 19
    verbatim := "punishable with imprisonment of either description for a term which may extend to three years, or with fine which may extend to one hundred thousand Rupees, or with both." }

/-- Maximum imprisonment (3 years) and fine (Rs. 100,000) for breach of secrecy
under s. 26(2). -/
def dpcSecrecyMaxYears : Nat := 3
def dpcSecrecyFineCapRupees : Nat := 100000

/-- Crossover point of s. 25(2): after 20 continuing days, the cumulative daily
fine (`20 * 10,000`) equals the Rs. 200,000 base fine, doubling the total cap to
Rs. 400,000. -/
theorem dpc_penalty_twenty_day_doubling :
    dpcMaxFineRupees 20 = 2 * dpcMaxFineRupees 0 :=
  rfl

/-! ## 7. Cross-Statute Comparative Theorems -/

/-- Comparison of statutory administrative-review / appeal windows across all
six banking and payment statutes (in calendar days):
PSEFT s. 69 (15d) < DPC s. 25(4) (21d) < BCO / MFI / CBA / FERA standard (30d)
< FERA Appellate Board condoned outer ceiling (60d) < BCO s. 18(3) floating
charge refusal (90d). -/
theorem cross_statute_appeal_window_ordering :
    pseftInfoAppealDays < dpcFineReviewDays ∧
      dpcFineReviewDays < bcoLicenceCancellationReviewDays ∧
      bcoLicenceCancellationReviewDays = mfiCentralBoardAppealDays ∧
      mfiCentralBoardAppealDays = cbaHighCourtAppealDays ∧
      cbaHighCourtAppealDays = feraAppellateStandardDays ∧
      feraAppellateStandardDays = feraSbpAdminAppealDays ∧
      feraAppellateStandardDays < feraAppellateMaxCondonedDays ∧
      feraAppellateMaxCondonedDays < bcoFloatingChargeAppealDays := by
  unfold pseftInfoAppealDays dpcFineReviewDays bcoLicenceCancellationReviewDays
    mfiCentralBoardAppealDays cbaHighCourtAppealDays feraAppellateStandardDays
    feraSbpAdminAppealDays feraAppellateMaxCondonedDays bcoFloatingChargeAppealDays
  decide

/-- **Numeric ratio comparison only**, with every percentage measured on the
same base (`holding / total`): 5% (BCO s. 14(1)(iv) voting cap) ⇒ 10% (CBA
s. 7(1) acquisition cap) ⇒ 20% (BCO s. 20(1)(ii) common-director voting ceiling)
⇒ 30% (BCO s. 23(2)). These provisions measure different things — voting rights
vs. shares (which may diverge under s. 14(1)(ii) share classes), in different
companies — so this is not a legal implication between compliance regimes. In
particular, s. 23(2) caps at 30% of `min(target paid-up, own capital &
reserves)`; the third conjunct instantiates both bases as `total`. -/
theorem cross_statute_shareholding_cap_hierarchy (holding total : Nat) :
    (bcoVotingRightsCompliant holding total false →
        cbaShareholdingAllowed holding total false) ∧
      (cbaShareholdingAllowed holding total false →
        bcoCommonDirectorAllowed holding total false) ∧
      (bcoCommonDirectorAllowed holding total false →
        bcoNonSubsidiaryShareholdingCompliant holding total total) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h20 := (bco_voting_cap_iff_twenty_times holding total).mp h
    have h10 : 10 * holding ≤ 20 * holding := Nat.mul_le_mul_right holding (by decide)
    exact (cba_shareholding_cap_iff_ten_times holding total).mpr (Nat.le_trans h10 h20)
  · intro h
    have h10 := (cba_shareholding_cap_iff_ten_times holding total).mp h
    have h5 : 5 * holding ≤ 10 * holding := Nat.mul_le_mul_right holding (by decide)
    exact (bco_common_director_cap_iff_five_times holding total).mpr (Nat.le_trans h5 h10)
  · intro h
    have h5 := (bco_common_director_cap_iff_five_times holding total).mp h
    dsimp only [bcoNonSubsidiaryShareholdingCompliant]
    rw [z_min_eq_left (Nat.le_refl total)]
    have h100 : 100 * holding ≤ 20 * total := by
      have hm : 20 * (5 * holding) ≤ 20 * total := Nat.mul_le_mul_left 20 h5
      rw [← z_mul_assoc 20 5 holding] at hm
      exact hm
    exact Nat.le_trans h100 (Nat.mul_le_mul_right total (by decide))

/-- Numeric equivalence of the 5% cash-reserve figure for demand deposits in
BCO s. 22 (non-scheduled banks, zero time liabilities) and the default figure in
MFI s. 18(2) (microfinance banks). Textual difference: BCO s. 22 requires "at
least" 5% of demand liabilities, whereas MFI s. 18(2) requires a sum "equivalent
to five per cent of its deposits or such percentage as State Bank may from time
to time notify", so the MFI figure is an SBP-variable default; both are modelled
here as floors at the 5% figure. -/
theorem cross_statute_five_percent_demand_cash_reserve_equiv (cash demandDeposits : Nat) :
    bcoNonScheduledCashReserveCompliant cash 0 demandDeposits ↔
      mfiCashReserveCompliant cash demandDeposits := by
  dsimp only [bcoNonScheduledCashReserveCompliant, mfiCashReserveCompliant]
  rw [Nat.mul_zero, Nat.zero_add]

end Statutes.BankingAndPayments
