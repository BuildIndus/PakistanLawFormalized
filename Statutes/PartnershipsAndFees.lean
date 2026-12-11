import Statutes.Source

/-! # Partnerships, marine insurance, stamp duty and court-fees
Five federal commercial and fee statutes, every figure checked against the official
primary-source PDF in `src-data/`:

1. **Partnership Act, 1932 (IX of 1932)** — s. 13(b) equal sharing, s. 13(c) interest on capital
   only out of profits, s. 13(d) six per cent per annum on advances beyond agreed capital,
   s. 30(5) the minor's six-month election (and the default of becoming a partner), s. 37 the
   outgoing partner's option (profit share or six per cent), s. 48(b) the order of application
   of assets on dissolution, s. 69(4)(b) the one-hundred-rupee exemption.
2. **Limited Liability Partnership Act, 2017 (XV of 2017)** — s. 5(1)(a) / s. 9(1) two partners,
   s. 9(2) personal liability after *more than* six months below two, s. 10 designated partners
   (one, or two where a partner is a body corporate; "resident" = *not less than* six months in
   the preceding year; vacancy filled within thirty days), s. 13(1) thirty days' notice, the
   filing clocks of ss. 5(1)(b), 10(6), 14(1), 24(1), s. 20(2) accounts within four months,
   s. 30(b)/(e) winding-up grounds, s. 36 default fee, s. 41 sixty-day appeal, and First Schedule
   paras 2 and 7.
3. **Marine Insurance Act, 2018** — ss. 28–29 valued / unvalued policies, s. 61(2) constructive
   total loss, ss. 68–72 measure of indemnity (proportion rules), s. 78 successive losses,
   s. 81 rateable contribution, s. 82 under-insurance.
4. **Stamp Act, 1899 (II of 1899)** — s. 24 (Illustrations 1–3), s. 25 annuity valuation
   (twenty / twelve years), s. 35(a) ten-times penalty with its five-rupee floor, s. 39(1)–(2),
   s. 40(1)(b) and proviso, the windows of ss. 41, 45, 50, 52, 54, 55, and the one-anna-per-rupee deduction.
5. **Court-Fees Act, 1870 (VII of 1870)** — s. 7 valuation multipliers, Schedule I Article 1
   (the ad valorem slab scale and its three-thousand-rupee maximum), s. 35A (the fifteen per
   cent reduction / increase), ss. 13–14 refunds with Schedule I Articles 4–5, s. 19(viii) and
   Schedule I Article 11 (probate duty), ss. 19E and 19G penalties.

**What the PDFs actually say (and do not say).**
* Court-Fees Act Schedule I Article 1 is a *slab scale* in annas and rupees with a maximum of
  three thousand rupees. The PDF contains no "7.5%" figure and no "Rs. 15,000 ceiling". The
  scale's two lowest slabs (six annas per five rupees, twelve annas per ten rupees) *work out* to
  7.5 per cent, and Rs. 15,000 is the s. 35A threshold between a 15% reduction and a 15%
  increase — both are proved below.
* The LLP Act fixes *fifteen* days for a change of registered office (s. 5(1)(b) proviso) and for
  changes of partners (s. 14(1)); thirty days is the designated-partner clock (s. 10(4), (6)).
  The minimum-partner rule is s. 9 (s. 8 is eligibility to be a partner).
* In the Marine Insurance Act, 2018 the valued / unvalued policy sections are ss. 28–29 (s. 27 is
  designation of subject-matter), total loss is s. 69, partial losses are ss. 70–72, and return
  of premium is ss. 83–85. The Act prescribes no numeric time-policy limit and no numeric notice
  period for abandonment (s. 63(3): "reasonable diligence"); none is formalized.
* Partnership Act s. 13(c) concerns interest on *capital* (payable only out of profits); the six
  per cent rule is s. 13(d) alone.

**Modelling conventions.**
* Money is a `Nat` in a single unit chosen by the caller. Functions named `…Times100` (or
  `…Times1000`, `…Times10`) return unrounded exact integer multiples of the amount. By contrast,
  `proportionOf` (as well as `s13bEqualShare` and `llpDefaultShare`) uses `Nat` integer division,
  which floors non-exact quotients; theorems asserting exact conservation therefore state
  divisibility explicitly.
* The Stamp Act penalty rules take `unitsPerRupee` as a parameter, so "five rupees" is
  `5 * unitsPerRupee` in whatever sub-unit the duty is expressed.
* The Court-Fees scale mixes annas and rupees. Adding them needs the pre-decimal coinage
  convention **1 rupee = 16 annas** (`annasPerRupee`). That conversion is *not* printed in the
  PDF; it is the only constant in this file that is not a statutory figure.
* Elapsed time is a `Nat` count of the unit the provision itself uses (days, months or years);
  no conversion between units is made.
* The text layer of the Partnership Act and LLP Act PDFs prints some semicolons as U+037E (`;`,
  the Greek question mark, visually identical to `;`). The quotations from those two PDFs keep
  that character so that they match the PDF byte-for-byte.

All hand-written theorems are kernel-checked with zero axioms. (Lean's auto-generated `injEq`
lemmas for the structures here are not hand-written and do depend on `propext`.) -/

namespace Statutes.PartnershipsAndFees

private def partnershipPdf : String :=
  "pdfs/administratorbbc0b5b0d78c35e99e3b94f6b77b69db-9ea6ed75adf4.pdf"

private def llpPdf : String :=
  "pdfs/administrator81272ed8b97eeaada3d76b4575e1d49f-c6cd521e753e.pdf"

private def marinePdf : String :=
  "pdfs/administrator3830db6dbeb3025eb9086d20c25f912f-c44c932c5ca8.pdf"

private def stampPdf : String :=
  "pdfs/administrator999043d9ce6f33fcbb5ecd8a58f5c79d-dca0103783c7.pdf"

private def courtFeesPdf : String :=
  "pdfs/administrator9d60b89fa3dd51147d677e764c8772e3-e4b9dc232516.pdf"

/-! ## 0. Constructive `Nat` helpers (zero-axiom)
`Init`'s subtraction and division lemmas rely on `propext`; these are proved directly. -/

private theorem z_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

private theorem z_sub_eq_zero {a b : Nat} (h : a ≤ b) : a - b = 0 :=
  Nat.eq_zero_of_le_zero
    (Nat.le_trans (Nat.sub_le_sub_right h b) (Nat.le_of_eq (Nat.sub_self b)))

private theorem z_sub_sub_self {a b : Nat} (h : b ≤ a) : a - (a - b) = b := by
  have e : b + (a - b) = a := by rw [Nat.add_comm]; exact z_sub_add_cancel h
  have key := z_add_sub_cancel b (a - b)
  rw [e] at key
  exact key

private theorem z_min_add_sub (x y : Nat) : min x y + (x - min x y) = x := by
  rw [Nat.add_comm]
  exact z_sub_add_cancel (z_min_le_left x y)

private theorem z_min_mono {a b : Nat} (c : Nat) (h : a ≤ b) : min a c ≤ min b c := by
  rw [Nat.min_def (n := b)]
  by_cases hb : b ≤ c
  · rw [if_pos hb]; exact Nat.le_trans (z_min_le_left a c) h
  · rw [if_neg hb]; exact z_min_le_right a c

/-- In a payment waterfall, a later tier receives something only if the earlier tier `x` was
paid in full out of the fund `r`. -/
private theorem z_tier {r x y : Nat} (h : 0 < min (r - min r x) y) : min r x = x := by
  by_cases hx : r ≤ x
  · have hmin : min r x = r := by rw [Nat.min_def, if_pos hx]
    rw [hmin, Nat.sub_self] at h
    exact absurd (Nat.lt_of_lt_of_le h (z_min_le_left 0 y)) (Nat.lt_irrefl 0)
  · rw [Nat.min_def, if_neg hx]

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

private theorem z_go_congr (k : Nat) (hk : 0 < k) (f1 f2 a b : Nat) (ha : a < f1) (hb : b < f2)
    (e : a = b) : Nat.div.go k hk f1 a ha = Nat.div.go k hk f2 b hb := by
  subst e
  exact z_go_irrel k hk f1 f2 a ha hb

private theorem z_zero_div (k : Nat) : 0 / k = 0 := by
  change Nat.div 0 k = 0
  rw [Nat.div.eq_def]
  by_cases hk : 0 < k
  · rw [dif_pos hk]
    change (if h : k ≤ 0 then Nat.div.go k hk 0 (0 - k) _ + 1 else 0) = 0
    rw [dif_neg (Nat.not_le_of_gt hk)]
  · rw [dif_neg hk]

private theorem z_add_div_right (x : Nat) {k : Nat} (hk : 0 < k) : (x + k) / k = x / k + 1 := by
  change (x + k).div k = x.div k + 1
  rw [Nat.div.eq_def (x + k) k, Nat.div.eq_def x k, dif_pos hk, dif_pos hk]
  change (if h : k ≤ x + k then Nat.div.go k hk (x + k) (x + k - k) _ + 1 else 0) = _
  rw [dif_pos (Nat.le_add_left k x)]
  exact congrArg (· + 1)
    (z_go_congr k hk (x + k) (x + 1) (x + k - k) x _ (Nat.lt_succ_self x) (z_add_sub_cancel x k))

private theorem z_mul_div_cancel (s : Nat) {k : Nat} (hk : 0 < k) : s * k / k = s := by
  induction s with
  | zero => rw [Nat.zero_mul]; exact z_zero_div k
  | succ s ih => rw [Nat.succ_mul, z_add_div_right _ hk, ih]

/-! ## A uniform representation of a statutory period -/

inductive PeriodUnit where
  | days
  | months
  | years
  deriving DecidableEq, Repr

/-- A statutory period in the unit the provision itself uses (no unit conversion is made). -/
structure Period where
  amount : Nat
  unit : PeriodUnit
  deriving DecidableEq, Repr

/-- `elapsed` (counted in the period's own unit) is within the period. -/
def Period.covers (p : Period) (elapsed : Nat) : Bool :=
  decide (elapsed ≤ p.amount)

/-! ## Part I. Partnership Act, 1932 -/

/-! ### Section 13(b) — equal sharing of profits and losses -/

def pa13bText : StatutoryText :=
  { act := "Partnership Act, 1932 (IX of 1932)"
    citation := "Section 13(b)"
    pdfFile := partnershipPdf
    pdfPage := 7
    verbatim := "the partners are entitled to share equally in the profits earned, and shall contribute equally to the losses sustained by the firm ;" }

/-- s. 13(b) default ("subject to contract between the partners"): each of `partners` partners
takes the same share of a profit, and bears the same share of a loss (rounded down to the
money unit). -/
def s13bEqualShare (amount partners : Nat) : Nat :=
  amount / partners

/-- **s. 13(b):** when the amount divides evenly, the equal shares exhaust it exactly. -/
theorem s13b_equal_shares_exhaust (q n : Nat) (hn : 0 < n) :
    n * s13bEqualShare (q * n) n = q * n := by
  unfold s13bEqualShare
  rw [z_mul_div_cancel q hn, Nat.mul_comm]

/-- **s. 13(b):** a larger profit (or loss) never lowers a partner's equal share of it. -/
theorem s13b_share_mono {a b : Nat} (n : Nat) (h : a ≤ b) :
    s13bEqualShare a n ≤ s13bEqualShare b n :=
  z_div_le_div_right n h

theorem s13b_examples :
    s13bEqualShare 900000 3 = 300000 ∧ s13bEqualShare 900000 2 = 450000 := by
  decide

/-! ### Section 13(c) — interest on capital only out of profits -/

def pa13cText : StatutoryText :=
  { act := "Partnership Act, 1932 (IX of 1932)"
    citation := "Section 13(c)"
    pdfFile := partnershipPdf
    pdfPage := 7
    verbatim := "where a partner is entitled to interest on the capital subscribed by him such interest shall be payable only out of profits ;" }

/-- s. 13(c): interest on capital to which a partner is entitled (by contract) is payable only
out of profits, so the amount payable is capped by the profits available. -/
def s13cInterestOnCapital (interestDue profits : Nat) : Nat :=
  min interestDue profits

theorem s13c_only_out_of_profits (interestDue profits : Nat) :
    s13cInterestOnCapital interestDue profits ≤ profits :=
  z_min_le_right _ _

theorem s13c_never_more_than_due (interestDue profits : Nat) :
    s13cInterestOnCapital interestDue profits ≤ interestDue :=
  z_min_le_left _ _

/-- **s. 13(c):** in a year without profits no interest on capital is payable at all. -/
theorem s13c_no_profits_no_interest (interestDue : Nat) :
    s13cInterestOnCapital interestDue 0 = 0 :=
  Nat.eq_zero_of_le_zero (z_min_le_right interestDue 0)

/-! ### Section 13(d) — six per cent per annum on advances beyond agreed capital -/

def pa13dText : StatutoryText :=
  { act := "Partnership Act, 1932 (IX of 1932)"
    citation := "Section 13(d)"
    pdfFile := partnershipPdf
    pdfPage := 8
    verbatim := "a partner making, for the purposes of the business, any payment or advance beyond the amount of capital he has agreed to subscribe, is entitled to interest thereon at the rate of six per cent, per annum ;" }

/-- The default statutory rate of ss. 13(d) and 37: six per cent per annum. -/
def partnershipInterestPercent : Nat := 6

/-- s. 13(d): the part of a partner's payments that lies beyond his agreed capital. -/
def s13dAdvance (paid agreedCapital : Nat) : Nat :=
  paid - agreedCapital

/-- s. 13(d): 100 × one year's interest on the advance beyond agreed capital. -/
def s13dAnnualInterestTimes100 (paid agreedCapital : Nat) : Nat :=
  partnershipInterestPercent * s13dAdvance paid agreedCapital

/-- **s. 13(d):** a partner who has paid in no more than his agreed capital earns no statutory
interest. -/
theorem s13d_no_interest_within_agreed_capital {paid agreedCapital : Nat}
    (h : paid ≤ agreedCapital) : s13dAnnualInterestTimes100 paid agreedCapital = 0 := by
  unfold s13dAnnualInterestTimes100 s13dAdvance
  rw [z_sub_eq_zero h]
  rfl

theorem s13d_interest_mono {paid paid' : Nat} (agreedCapital : Nat) (h : paid ≤ paid') :
    s13dAnnualInterestTimes100 paid agreedCapital ≤ s13dAnnualInterestTimes100 paid' agreedCapital :=
  Nat.mul_le_mul_left partnershipInterestPercent (Nat.sub_le_sub_right h agreedCapital)

/-- Agreed capital 100,000; paid in 150,000: the 50,000 advance carries 3,000 a year. -/
theorem s13d_example : s13dAnnualInterestTimes100 150000 100000 = 100 * 3000 := by
  decide

/-- **s. 13(c) vs s. 13(d):** in a loss-making year interest on capital is nil, while the six per
cent on an advance beyond capital still accrues (clause (d) has no "out of profits" limit). -/
theorem s13_capital_interest_vs_advance_interest :
    s13cInterestOnCapital 6000 0 = 0 ∧ s13dAnnualInterestTimes100 200000 100000 = 100 * 6000 := by
  decide

/-! ### Section 30(5) — the minor's six-month election -/

def pa30ElectionText : StatutoryText :=
  { act := "Partnership Act, 1932 (IX of 1932)"
    citation := "Section 30(5)"
    pdfFile := partnershipPdf
    pdfPage := 11
    verbatim := "At any time within six months of his attaining majority, or of his obtaining knowledge that he had been admitted to the benefits of partnership, whichever date is later, such person may give public notice that he has elected to become or that he has elected not to become a partner in the firm, and such notice shall determine his position as regards the firm :" }

def pa30ElectionProvisoText : StatutoryText :=
  { act := "Partnership Act, 1932 (IX of 1932)"
    citation := "Section 30(5), proviso"
    pdfFile := partnershipPdf
    pdfPage := 11
    verbatim := "Provided that, if he fails to give such notice, he shall become a partner in the firm, on the expiry of the said six months." }

def s30ElectionMonths : Nat := 6

/-- s. 30(5): the last month-point of the election window. Time points are month indices on a
common timeline; the window runs from the *later* of majority and knowledge. -/
def s30ElectionDeadline (majorityAt knowledgeAt : Nat) : Nat :=
  max majorityAt knowledgeAt + s30ElectionMonths

inductive S30Election where
  | becomePartner
  | notBecomePartner
  deriving DecidableEq, Repr

inductive S30Status where
  /-- still only admitted to the benefits of partnership; the window is open -/
  | benefitsOnly
  | partner
  | notPartner
  deriving DecidableEq, Repr

def s30ElectedStatus : S30Election → S30Status
  | .becomePartner => .partner
  | .notBecomePartner => .notPartner

/-- s. 30(5) proviso: with no (effective) public notice he becomes a partner on the expiry of the
six months. -/
def s30DefaultStatus (majorityAt knowledgeAt now : Nat) : S30Status :=
  if s30ElectionDeadline majorityAt knowledgeAt ≤ now then .partner else .benefitsOnly

/-- s. 30(5): position at time `now`, given an optional public notice `(t, e)` given at time `t`
(assumed `t ≤ now`). The six-month election window runs from `max majorityAt knowledgeAt` to
`s30ElectionDeadline majorityAt knowledgeAt`: a notice given prematurely (before attaining
majority or before obtaining knowledge of admission, whichever date is later) or after the
six-month deadline does not "determine his position". -/
def s30Status (majorityAt knowledgeAt now : Nat) : Option (Nat × S30Election) → S30Status
  | none => s30DefaultStatus majorityAt knowledgeAt now
  | some (t, e) =>
    if max majorityAt knowledgeAt ≤ t ∧ t ≤ s30ElectionDeadline majorityAt knowledgeAt then
      s30ElectedStatus e
    else
      s30DefaultStatus majorityAt knowledgeAt now

/-- **s. 30(5):** the six months run from whichever date is later. -/
theorem s30_window_runs_from_later_date (majorityAt knowledgeAt : Nat) :
    majorityAt + 6 ≤ s30ElectionDeadline majorityAt knowledgeAt ∧
    knowledgeAt + 6 ≤ s30ElectionDeadline majorityAt knowledgeAt :=
  ⟨Nat.add_le_add_right (z_le_max_left majorityAt knowledgeAt) 6,
   Nat.add_le_add_right (z_le_max_right majorityAt knowledgeAt) 6⟩

/-- **s. 30(5) proviso:** silence makes him a partner once the six months have expired. -/
theorem s30_silence_makes_partner (majorityAt knowledgeAt now : Nat)
    (h : s30ElectionDeadline majorityAt knowledgeAt ≤ now) :
    s30Status majorityAt knowledgeAt now none = .partner := by
  change s30DefaultStatus majorityAt knowledgeAt now = .partner
  unfold s30DefaultStatus
  rw [if_pos h]

/-- While the window is open and no notice has been given, he is not yet a partner. -/
theorem s30_silence_within_window (majorityAt knowledgeAt now : Nat)
    (h : now < s30ElectionDeadline majorityAt knowledgeAt) :
    s30Status majorityAt knowledgeAt now none = .benefitsOnly := by
  change s30DefaultStatus majorityAt knowledgeAt now = .benefitsOnly
  unfold s30DefaultStatus
  rw [if_neg (Nat.not_le_of_gt h)]

/-- **s. 30(5):** a public notice given within the statutory window (`max majorityAt knowledgeAt ≤ t`
and `t ≤ s30ElectionDeadline majorityAt knowledgeAt`) determines his position either way. -/
theorem s30_timely_notice_determines (majorityAt knowledgeAt now t : Nat) (e : S30Election)
    (h : max majorityAt knowledgeAt ≤ t ∧ t ≤ s30ElectionDeadline majorityAt knowledgeAt) :
    s30Status majorityAt knowledgeAt now (some (t, e)) = s30ElectedStatus e := by
  change (if max majorityAt knowledgeAt ≤ t ∧ t ≤ s30ElectionDeadline majorityAt knowledgeAt
    then s30ElectedStatus e else s30DefaultStatus majorityAt knowledgeAt now) = s30ElectedStatus e
  rw [if_pos h]

/-- **s. 30(5):** a premature notice given before the later of attaining majority and obtaining
knowledge does not determine his position; status remains governed by the default rule. -/
theorem s30_premature_notice_ineffective (majorityAt knowledgeAt now t : Nat) (e : S30Election)
    (hearly : t < max majorityAt knowledgeAt) :
    s30Status majorityAt knowledgeAt now (some (t, e)) =
      s30DefaultStatus majorityAt knowledgeAt now := by
  change (if max majorityAt knowledgeAt ≤ t ∧ t ≤ s30ElectionDeadline majorityAt knowledgeAt
    then s30ElectedStatus e else s30DefaultStatus majorityAt knowledgeAt now)
    = s30DefaultStatus majorityAt knowledgeAt now
  rw [if_neg (fun h => Nat.not_le_of_gt hearly h.1)]

/-- **s. 30(5) proviso:** a refusal given only after the six months is too late — he has already
become a partner. -/
theorem s30_late_refusal_ineffective (majorityAt knowledgeAt now t : Nat)
    (hlate : s30ElectionDeadline majorityAt knowledgeAt < t) (hnow : t ≤ now) :
    s30Status majorityAt knowledgeAt now (some (t, .notBecomePartner)) = .partner := by
  change (if max majorityAt knowledgeAt ≤ t ∧ t ≤ s30ElectionDeadline majorityAt knowledgeAt
    then s30ElectedStatus .notBecomePartner else s30DefaultStatus majorityAt knowledgeAt now)
    = .partner
  rw [if_neg (fun h => Nat.not_le_of_gt hlate h.2)]
  unfold s30DefaultStatus
  rw [if_pos (Nat.le_trans (Nat.le_of_lt hlate) hnow)]

/-- Majority at month 0 but knowledge of the admission only at month 10: the window stays open
from month 10 until month 16. A refusal at month 15 is effective; a premature refusal at month 5
(before obtaining knowledge) does not determine his position. -/
theorem s30_late_knowledge_example :
    s30ElectionDeadline 0 10 = 16 ∧
    s30Status 0 10 15 (some (15, .notBecomePartner)) = .notPartner ∧
    s30Status 0 10 15 (some (5, .notBecomePartner)) = .benefitsOnly ∧
    s30Status 0 10 20 (some (5, .notBecomePartner)) = .partner ∧
    s30Status 0 10 20 none = .partner := by
  decide

/-! ### Section 37 — outgoing partner: profit share or six per cent -/

def pa37Text : StatutoryText :=
  { act := "Partnership Act, 1932 (IX of 1932)"
    citation := "Section 37"
    pdfFile := partnershipPdf
    pdfPage := 13
    verbatim := "the outgoing partner or his estate is entitled at the option of himself or his representatives to such share of the profits made since he ceased to be a partner as may be attributable to the use of his share of the property of the firm or to interest at the rate of six per cent. per annum on the amount of his share in the property of the firm :" }

def pa37ProvisoText : StatutoryText :=
  { act := "Partnership Act, 1932 (IX of 1932)"
    citation := "Section 37, proviso"
    pdfFile := partnershipPdf
    pdfPage := 13
    verbatim := "Provided that where by contract between the partners an option is given to surviving or continuing partners to purchase the interest of a deceased or outgoing partner, and that option is duly exercised, the estate of the deceased partner, or the outgoing partner or his estate, as the case may be, is not entitled to any further or other share of profits;" }

inductive S37Option where
  | profitShare
  | sixPercent
  deriving DecidableEq, Repr

/-- s. 37: 100 × the outgoing partner's entitlement for one year under the chosen option,
assuming the section's eligibility conditions hold: a member has died or ceased to be a partner,
the surviving or continuing partners carry on the business with the property of the firm without
any final settlement of accounts, there is no contract to the contrary, and the entitlement is not
cut off by a duly exercised purchase option under the proviso. `attributableProfit` is the year's
profit attributable to the use of his share; `shareInProperty` is the amount of his share in the
property of the firm. -/
def s37EntitlementTimes100 (opt : S37Option) (attributableProfit shareInProperty : Nat) : Nat :=
  match opt with
  | .profitShare => 100 * attributableProfit
  | .sixPercent => partnershipInterestPercent * shareInProperty

/-- The option is his: the financially better choice. -/
def s37BestOption (attributableProfit shareInProperty : Nat) : S37Option :=
  if partnershipInterestPercent * shareInProperty ≤ 100 * attributableProfit then .profitShare
  else .sixPercent

/-- **s. 37:** where s. 37 applies (surviving or continuing partners carry on the business with
firm property without a final settlement of accounts, in the absence of a contract to the
contrary, and subject to the purchase-option proviso), the option belongs to the outgoing partner
or his representatives, so six per cent per annum on his share is a guaranteed floor however
poorly the continuing business performs. -/
theorem s37_six_percent_floor (attributableProfit shareInProperty : Nat) :
    6 * shareInProperty ≤
      s37EntitlementTimes100 (s37BestOption attributableProfit shareInProperty)
        attributableProfit shareInProperty := by
  unfold s37BestOption
  by_cases h : partnershipInterestPercent * shareInProperty ≤ 100 * attributableProfit
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact Nat.le_refl _

/-- **s. 37:** subject to the section's eligibility conditions (surviving or continuing partners
continuing with firm property without a final settlement of accounts, absent a contract to the
contrary, and subject to the purchase-option proviso), the best option dominates either choice. -/
theorem s37_best_option_dominates (opt : S37Option) (attributableProfit shareInProperty : Nat) :
    s37EntitlementTimes100 opt attributableProfit shareInProperty ≤
      s37EntitlementTimes100 (s37BestOption attributableProfit shareInProperty)
        attributableProfit shareInProperty := by
  unfold s37BestOption
  by_cases h : partnershipInterestPercent * shareInProperty ≤ 100 * attributableProfit
  · rw [if_pos h]
    cases opt with
    | profitShare => exact Nat.le_refl _
    | sixPercent => exact h
  · rw [if_neg h]
    cases opt with
    | profitShare => exact Nat.le_of_lt (Nat.lt_of_not_ge h)
    | sixPercent => exact Nat.le_refl _

/-- Share 500,000: interest option = 30,000 a year. Attributable profit 20,000 → take interest;
attributable profit 45,000 → take the profit share. -/
theorem s37_examples :
    s37EntitlementTimes100 .sixPercent 20000 500000 = 100 * 30000 ∧
    s37BestOption 20000 500000 = .sixPercent ∧
    s37BestOption 45000 500000 = .profitShare := by
  decide

/-- s. 37 proviso: once a contractual purchase option has been duly exercised, there is no
further or other share of profits. -/
def s37FurtherProfitShare (purchaseOptionDulyExercised : Bool) (entitlement : Nat) : Nat :=
  match purchaseOptionDulyExercised with
  | true => 0
  | false => entitlement

theorem s37_proviso_cuts_off (entitlement : Nat) : s37FurtherProfitShare true entitlement = 0 :=
  rfl

/-! ### Section 48(b) — order of application of assets on dissolution -/

def pa48Text : StatutoryText :=
  { act := "Partnership Act, 1932 (IX of 1932)"
    citation := "Section 48(b)"
    pdfFile := partnershipPdf
    pdfPage := 16
    verbatim := "The assets of the firm, including any sums contributed by the partners to make up deficiencies of capital, shall be applied in the following manner and order :— (i) in paying the debts of the firm to third parties ; (ii) in paying to each partner rateably what is due to him from the firm for advances as distinguished from capital ; (iii) in paying to each partner rateably what is due to him on account of capital ; and (iv) the residue, if any, shall be divided among the partners in the proportions in which they were entitled to share profits." }

/-- How the assets of a dissolved firm are applied, tier by tier (aggregate amounts). -/
structure S48Distribution where
  toThirdPartyDebts : Nat
  toPartnerAdvances : Nat
  toPartnerCapital : Nat
  residue : Nat
  deriving DecidableEq, Repr

/-- s. 48(b)(i)–(iv) default order ("subject to agreement by the partners", per the opening words
of s. 48): each tier is paid in full before anything reaches the next. -/
def s48Apply (assets debts advances capital : Nat) : S48Distribution :=
  { toThirdPartyDebts := min assets debts
    toPartnerAdvances := min (assets - min assets debts) advances
    toPartnerCapital :=
      min (assets - min assets debts - min (assets - min assets debts) advances) capital
    residue :=
      assets - min assets debts - min (assets - min assets debts) advances
        - min (assets - min assets debts - min (assets - min assets debts) advances) capital }

/-- **s. 48(b) (subject to agreement by the partners):** the four tiers account for the whole of
the assets — nothing is lost or created. -/
theorem s48_conserves_assets (assets debts advances capital : Nat) :
    (s48Apply assets debts advances capital).toThirdPartyDebts
      + (s48Apply assets debts advances capital).toPartnerAdvances
      + (s48Apply assets debts advances capital).toPartnerCapital
      + (s48Apply assets debts advances capital).residue = assets := by
  change min assets debts + min (assets - min assets debts) advances
      + min (assets - min assets debts - min (assets - min assets debts) advances) capital
      + (assets - min assets debts - min (assets - min assets debts) advances
          - min (assets - min assets debts - min (assets - min assets debts) advances) capital)
      = assets
  rw [Nat.add_assoc, z_min_add_sub, Nat.add_assoc, z_min_add_sub, z_min_add_sub]

/-- **s. 48(b)(i) before (ii) (subject to agreement by the partners):** partners recover advances
only if third-party debts are paid in full. -/
theorem s48_debts_before_advances (assets debts advances capital : Nat)
    (h : 0 < (s48Apply assets debts advances capital).toPartnerAdvances) :
    (s48Apply assets debts advances capital).toThirdPartyDebts = debts :=
  z_tier h

/-- **s. 48(b)(ii) before (iii) (subject to agreement by the partners):** capital is repaid only
if partners' advances are repaid in full. -/
theorem s48_advances_before_capital (assets debts advances capital : Nat)
    (h : 0 < (s48Apply assets debts advances capital).toPartnerCapital) :
    (s48Apply assets debts advances capital).toPartnerAdvances = advances :=
  z_tier h

/-- No tier is ever over-paid. -/
theorem s48_no_tier_overpaid (assets debts advances capital : Nat) :
    (s48Apply assets debts advances capital).toThirdPartyDebts ≤ debts ∧
    (s48Apply assets debts advances capital).toPartnerAdvances ≤ advances ∧
    (s48Apply assets debts advances capital).toPartnerCapital ≤ capital :=
  ⟨z_min_le_right _ _, z_min_le_right _ _, z_min_le_right _ _⟩

/-- Assets 1,000,000 against debts 400,000, advances 100,000, capital 300,000 leave a residue of
200,000; assets of 450,000 pay the debts, half the advances, and no capital. -/
theorem s48_examples :
    s48Apply 1000000 400000 100000 300000 =
      { toThirdPartyDebts := 400000, toPartnerAdvances := 100000,
        toPartnerCapital := 300000, residue := 200000 } ∧
    s48Apply 450000 400000 100000 300000 =
      { toThirdPartyDebts := 400000, toPartnerAdvances := 50000,
        toPartnerCapital := 0, residue := 0 } := by
  decide

/-! ### Section 69(4)(b) — the one-hundred-rupee exemption from the registration bar -/

def pa69SmallClaimText : StatutoryText :=
  { act := "Partnership Act, 1932 (IX of 1932)"
    citation := "Section 69(4)(b)"
    pdfFile := partnershipPdf
    pdfPage := 21
    verbatim := "not exceeding one hundred rupees in value which," }

/-- s. 69(4)(b): the bar on suits by unregistered firms does not apply to a suit or claim of
set-off not exceeding one hundred rupees that is not of a kind specified in the Second Schedule
to the Provincial Small Cause Courts Act, 1887. -/
def s69SmallClaimExempt (valueRupees : Nat) (ofSecondScheduleKind : Bool) : Bool :=
  decide (valueRupees ≤ 100) && !ofSecondScheduleKind

theorem s69_small_claim_boundary :
    s69SmallClaimExempt 100 false = true ∧ s69SmallClaimExempt 101 false = false ∧
    s69SmallClaimExempt 50 true = false := by
  decide

/-! ## Part II. Limited Liability Partnership Act, 2017 -/

/-! ### Sections 5(1)(a) and 9 — two partners, and the six-month rule -/

def llp5SubscribersText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 5(1)(a)"
    pdfFile := llpPdf
    pdfPage := 9
    verbatim := "two or more persons associated for carrying on a lawful business with a view to profit shall have subscribed their names to an incorporation document" }

def llp9MinimumText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 9(1)"
    pdfFile := llpPdf
    pdfPage := 13
    verbatim := "Every limited liability partnership shall have at least two partners." }

def llpMinPartners : Nat := 2

/-- s. 5(1)(a): registration needs two or more subscribers. -/
def s5CanRegister (subscribers : Nat) : Bool :=
  decide (llpMinPartners ≤ subscribers)

/-- s. 9(1): at least two partners at all times. -/
def s9Compliant (partners : Nat) : Bool :=
  decide (llpMinPartners ≤ partners)

theorem s9_minimum_boundary :
    s9Compliant 1 = false ∧ s9Compliant 2 = true ∧ s5CanRegister 1 = false ∧
    s5CanRegister 2 = true := by
  decide

def llp9PersonalLiabilityText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 9(2)"
    pdfFile := llpPdf
    pdfPage := 13
    verbatim := "If at any time the number of partners of a limited liability partnership is reduced below two and the limited liability partnership carries on business for more than six months or such other period as may be prescribed while the number is so reduced, the person who is the only partner of the limited liability partnership during the time that it so carries on business after those six months or such other period as may be prescribed and has the knowledge of the fact that it is carrying on business with him alone, he shall be liable personally for the obligations of the limited liability partnership incurred during that period." }

/-- The statutory grace period of s. 9(2) (unless another period is prescribed). -/
def s9GraceMonths : Nat := 6

/-- s. 9(2) with a prescribable grace period: is the only partner personally liable for an
obligation incurred `incurredAfterMonths` months after the number fell below two (business
having been carried on throughout)? Only obligations incurred *after* the grace period count,
and only if he knows he is carrying on business alone. -/
def s9SolePartnerLiableWith (graceMonths partners incurredAfterMonths : Nat) (knows : Bool) :
    Bool :=
  decide (partners = 1) && knows && decide (graceMonths < incurredAfterMonths)

/-- s. 9(2) with the statutory six months. -/
def s9SolePartnerLiable (partners incurredAfterMonths : Nat) (knows : Bool) : Bool :=
  s9SolePartnerLiableWith s9GraceMonths partners incurredAfterMonths knows

/-- **s. 9(2):** obligations incurred during the first six months are never personal — "more
than six months" is strict. -/
theorem s9_no_personal_liability_within_six_months (partners t : Nat) (knows : Bool)
    (h : t ≤ 6) : s9SolePartnerLiable partners t knows = false := by
  change (decide (partners = 1) && knows && decide (6 < t)) = false
  rw [decide_eq_false (Nat.not_lt_of_le h)]
  cases decide (partners = 1) <;> cases knows <;> rfl

/-- **s. 9(2):** a sole partner who does not know he is carrying on business alone is not
personally liable. -/
theorem s9_no_personal_liability_without_knowledge (partners t : Nat) :
    s9SolePartnerLiable partners t false = false := by
  change (decide (partners = 1) && false && decide (6 < t)) = false
  cases decide (partners = 1) <;> rfl

/-- **s. 9(2):** an LLP that keeps two or more partners never triggers the rule. -/
theorem s9_compliant_llp_never_triggers (partners t : Nat) (knows : Bool)
    (h : 2 ≤ partners) : s9SolePartnerLiable partners t knows = false := by
  change (decide (partners = 1) && knows && decide (6 < t)) = false
  have hne : ¬ partners = 1 := fun e => by
    rw [e] at h
    exact absurd h (by decide)
  rw [decide_eq_false hne]
  rfl

theorem s9_liability_boundary :
    s9SolePartnerLiable 1 6 true = false ∧ s9SolePartnerLiable 1 7 true = true := by
  decide

/-! ### Section 8(2) Explanation — ultimate beneficial owner by profit share -/

def llp8UboText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 8(2), proviso, Explanation"
    pdfFile := llpPdf
    pdfPage := 12
    verbatim := "means a natural person who ultimately and effectively owns or controls a limited liability partnership through direct or indirect rights or who shares at least one fourth of the net profits and losses of the partnership." }

/-- s. 8 Explanation, second limb: a natural person sharing at least one fourth of the net
profits and losses (share = `shareNum / shareDen`, requiring a positive denominator
`0 < shareDen` so a degenerate `0 / 0` share is rejected). -/
def s8UboByProfitShare (shareNum shareDen : Nat) : Bool :=
  decide (0 < shareDen ∧ shareDen ≤ 4 * shareNum)

theorem s8_ubo_boundary :
    s8UboByProfitShare 25 100 = true ∧ s8UboByProfitShare 24 100 = false ∧
    s8UboByProfitShare 0 0 = false := by
  decide

/-! ### Section 10 — designated partners -/

def llp10DesignatedText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 10(1)"
    pdfFile := llpPdf
    pdfPage := 13
    verbatim := "Every limited liability partnership shall have at least one designated partner who,— (a) is an individual; and (b) a resident in Pakistan:" }

def llp10BodyCorporateProvisoText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 10(1), proviso"
    pdfFile := llpPdf
    pdfPage := 13
    verbatim := "Provided that in case of a limited liability partnership in which all the partners are bodies corporate, or in which one or more partners are individuals and bodies corporate, at least two individuals who are partners of such limited liability partnership or nominees of such bodies corporate shall act as designated partners and one of the nominees or partners, as the case may be, shall be a resident in Pakistan." }

def llp10ResidentText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 10(1), Explanation"
    pdfFile := llpPdf
    pdfPage := 13
    verbatim := "means a person who has stayed in Pakistan for a period of not less than six months during the immediately preceding one year." }

/-- s. 10(1) and proviso: one individual designated partner, or two where any partner is a body
corporate. -/
def s10RequiredDesignated (hasBodyCorporatePartner : Bool) : Nat :=
  match hasBodyCorporatePartner with
  | true => 2
  | false => 1

/-- s. 10(1) Explanation: "resident in Pakistan" — not less than six months' stay during the
immediately preceding one year. -/
def s10ResidentInPakistan (monthsStayedInPrecedingYear : Nat) : Bool :=
  decide (6 ≤ monthsStayedInPrecedingYear)

/-- s. 10(1): enough individual designated partners, at least one of them resident. -/
def s10Satisfied (hasBodyCorporatePartner : Bool) (individualDesignated residentDesignated : Nat) :
    Bool :=
  decide (s10RequiredDesignated hasBodyCorporatePartner ≤ individualDesignated)
    && decide (1 ≤ residentDesignated)

theorem s10_examples :
    s10Satisfied false 1 1 = true ∧ s10Satisfied true 1 1 = false ∧
    s10Satisfied true 2 1 = true ∧ s10Satisfied true 2 0 = false := by
  decide

/-- **Two different "six months" in one Act:** exactly six months satisfies the residence test
of s. 10 ("not less than six months") but does *not* yet trigger s. 9(2) ("more than six
months"). -/
theorem llp_six_months_inclusive_vs_strict :
    s10ResidentInPakistan 6 = true ∧ s10ResidentInPakistan 5 = false ∧
    s9SolePartnerLiable 1 6 true = false ∧ s9SolePartnerLiable 1 7 true = true := by
  decide

def llp10VacancyText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 10(4) and proviso"
    pdfFile := llpPdf
    pdfPage := 14
    verbatim := "Subject to the provisions of this section, a limited liability partnership shall appoint a designated partner within thirty days of a vacancy arising for any reason: | Provided that if no designated partner is appointed, each partner shall be deemed to be a designated partner." }

def s10VacancyDays : Nat := 30

/-- s. 10(4): a vacancy is to be filled within thirty days. -/
def s10VacancyFilledInTime (daysSinceVacancy : Nat) : Bool :=
  decide (daysSinceVacancy ≤ s10VacancyDays)

/-- s. 10(4) proviso: with no designated partner appointed, every partner is deemed to be one. -/
def s10EffectiveDesignated (appointed partners : Nat) : Nat :=
  match appointed with
  | 0 => partners
  | n + 1 => n + 1

/-- **s. 10(4) proviso:** an LLP that has partners is never without a designated partner. -/
theorem s10_never_without_designated_partner (appointed partners : Nat) (h : 0 < partners) :
    0 < s10EffectiveDesignated appointed partners := by
  cases appointed with
  | zero => exact h
  | succ n => exact Nat.succ_pos n

theorem s10_vacancy_boundary :
    s10VacancyFilledInTime 30 = true ∧ s10VacancyFilledInTime 31 = false ∧
    s10EffectiveDesignated 0 3 = 3 := by
  decide

/-! ### Filing clocks: ss. 5(1)(b), 10(6), 14(1), 24(1) — and the s. 36 default fee -/

def llp5RegisteredOfficeText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 5(1)(b), proviso"
    pdfFile := llpPdf
    pdfPage := 9
    verbatim := "Provided that a limited liability partnership may change the place of its registered office and where there is any change in the registered office of the limited liability partnership, notice must be delivered to the Registrar within fifteen days of such change in such a manner as may be prescribed by the Commission through regulations and any such change shall only take effect upon serving such notice;" }

def llp10ParticularsText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 10(6)"
    pdfFile := llpPdf
    pdfPage := 14
    verbatim := "Every limited liability partnership shall ensure that the particulars of every individual who agrees to act as a designated partner of the limited liability partnership and his consent to act as such are within thirty days of the appointment of the designated partner filed with the Registrar in such form and manner as may be prescribed by the Commission through regulations." }

def llp14ChangesText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 14(1)(a)–(b) and proviso"
    pdfFile := llpPdf
    pdfPage := 16
    verbatim := "where a person becomes or ceases to be a partner or designated, notice is filed with the Registrar within fifteen days from the date he becomes or ceases to be a partner; and | where there is any change in the name or address of a partner, notice is filed with the Registrar within fifteen days of such change in respect of designated partner: | Provided that where all the partners of a limited liability partnership are, from time to time, designated partners notice under clause (a) will not be required." }

def llp24TransferText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 24(1)"
    pdfFile := llpPdf
    pdfPage := 20
    verbatim := "such change shall be communicated to the Registrar within seven days." }

inductive LlpNotice where
  /-- s. 5(1)(b) proviso -/
  | registeredOfficeChange
  /-- s. 10(6) -/
  | designatedPartnerParticulars
  /-- s. 14(1)(a) (exempt under the s. 14(1) proviso when all partners are from time to time
  designated partners) -/
  | partnerJoinsOrCeases
  /-- s. 14(1)(b) (change in name or address specifically "in respect of designated partner") -/
  | partnerNameOrAddressChange
  /-- s. 24(1) -/
  | transferOfPartnerInterest
  deriving DecidableEq, Repr

/-- The number of days allowed for each of these five Registrar notices. -/
def llpNoticeDays : LlpNotice → Nat
  | .registeredOfficeChange => 15
  | .designatedPartnerParticulars => 30
  | .partnerJoinsOrCeases => 15
  | .partnerNameOrAddressChange => 15
  | .transferOfPartnerInterest => 7

/-- s. 14(1) applicability: clause (a) notice is not required where all partners of the LLP are,
from time to time, designated partners (s. 14(1) proviso), and clause (b) notice applies to a
change of name or address in respect of a *designated* partner. For the other three Registrar
notices, filing is required whenever the statutory trigger occurs. -/
def llpNoticeRequired (n : LlpNotice) (allPartnersDesignated subjectIsDesignated : Bool) : Bool :=
  match n with
  | .partnerJoinsOrCeases => !allPartnersDesignated
  | .partnerNameOrAddressChange => subjectIsDesignated
  | _ => true

def llpNoticeTimely (n : LlpNotice) (daysElapsed : Nat) : Bool :=
  decide (daysElapsed ≤ llpNoticeDays n)

/-- **Each of these five Registrar notice clocks lies between seven and thirty days.** -/
theorem llp_notice_days_bounds (n : LlpNotice) : 7 ≤ llpNoticeDays n ∧ llpNoticeDays n ≤ 30 := by
  cases n <;> decide

/-- A change of registered office and a change of partners share one fifteen-day clock; the
designated-partner particulars get twice as long; a transfer of interest less than half. -/
theorem llp_notice_days_compared :
    llpNoticeDays .registeredOfficeChange = llpNoticeDays .partnerJoinsOrCeases ∧
    llpNoticeDays .designatedPartnerParticulars = 2 * llpNoticeDays .partnerJoinsOrCeases ∧
    2 * llpNoticeDays .transferOfPartnerInterest < llpNoticeDays .partnerJoinsOrCeases := by
  decide

def llp36DefaultFeeText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 36"
    pdfFile := llpPdf
    pdfPage := 22
    verbatim := "if any document or return required to be filed or registered under this Act with the Registrar, is not filed or registered in time and is allowed to be filed or registered after that time, then, without prejudice to any other action or liability under this Act, such document or return may be filed or registered with the Registrar on payment of a default fee of five thousand rupees for every day of such delay in addition to any fee as is payable for filing of such document or return, as the case may be." }

def s36DefaultFeePerDay : Nat := 5000

/-- s. 36: default fee (rupees) for a document or return that is *required* to be filed or
registered with the Registrar under the Act, is not filed in time, and is *allowed* to be filed
`daysOfDelay` days late (`requiredAndAllowedLate = true`), payable in addition to any ordinary
filing fee and without prejudice to any other action or liability. Where filing is not required
(e.g. an exempt notice under the s. 14(1) proviso or s. 14(1)(b) for a non-designated partner) or
late filing under s. 36 is not engaged (`requiredAndAllowedLate = false`), no s. 36 default fee
arises. -/
def s36DefaultFee (requiredAndAllowedLate : Bool) (daysOfDelay : Nat) : Nat :=
  match requiredAndAllowedLate with
  | true => s36DefaultFeePerDay * daysOfDelay
  | false => 0

/-- s. 36 applied to a Registrar notice that is required to be filed and allowed to be filed late
under s. 36 (`requiredAndAllowedLate = true`), filed `daysElapsed` days after its trigger. -/
def llpLateNoticeFee (n : LlpNotice) (requiredAndAllowedLate : Bool) (daysElapsed : Nat) : Nat :=
  s36DefaultFee requiredAndAllowedLate (daysElapsed - llpNoticeDays n)

/-- **s. 36:** a notice filed within its clock attracts no default fee. -/
theorem llp_timely_notice_no_default_fee (n : LlpNotice) (requiredAndAllowedLate : Bool)
    (daysElapsed : Nat) (h : llpNoticeTimely n daysElapsed = true) :
    llpLateNoticeFee n requiredAndAllowedLate daysElapsed = 0 := by
  cases requiredAndAllowedLate with
  | false => rfl
  | true =>
    unfold llpLateNoticeFee s36DefaultFee
    rw [z_sub_eq_zero (of_decide_eq_true h)]
    rfl

/-- **s. 36 with s. 14(1):** when a notice is not required to be filed (or s. 36 late filing is
not applicable), no s. 36 default fee is payable regardless of elapsed days. -/
theorem llp_not_required_no_default_fee (n : LlpNotice) (daysElapsed : Nat) :
    llpLateNoticeFee n false daysElapsed = 0 :=
  rfl

/-- **s. 36:** any required notice filed late (and allowed to be filed under s. 36) costs at least
five thousand rupees in default fee. -/
theorem llp_late_notice_fee_at_least_5000 (n : LlpNotice) (daysElapsed : Nat)
    (h : llpNoticeDays n < daysElapsed) : 5000 ≤ llpLateNoticeFee n true daysElapsed := by
  have h1 : llpNoticeDays n + 1 - llpNoticeDays n ≤ daysElapsed - llpNoticeDays n :=
    Nat.sub_le_sub_right h (llpNoticeDays n)
  rw [Nat.add_comm, z_add_sub_cancel] at h1
  exact Nat.mul_le_mul_left 5000 h1

/-- A required change-of-partner notice notified on day 20 (five days late, allowed under s. 36)
costs Rs. 25,000 in default fees; where all partners are from time to time designated partners
(s. 14(1) proviso), clause (a) notice is not required (fee = 0); and clause (b) applies only to
designated partners. -/
theorem llp_late_notice_example :
    llpNoticeTimely .partnerJoinsOrCeases 15 = true ∧
    llpNoticeTimely .partnerJoinsOrCeases 16 = false ∧
    llpLateNoticeFee .partnerJoinsOrCeases (llpNoticeRequired .partnerJoinsOrCeases false false) 20 = 25000 ∧
    llpLateNoticeFee .partnerJoinsOrCeases (llpNoticeRequired .partnerJoinsOrCeases true true) 20 = 0 ∧
    llpNoticeRequired .partnerNameOrAddressChange false false = false ∧
    llpNoticeRequired .partnerNameOrAddressChange false true = true := by
  decide

/-! ### Section 13(1) — thirty days' notice to cease to be a partner -/

def llp13NoticeText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 13(1)"
    pdfFile := llpPdf
    pdfPage := 15
    verbatim := "by giving a notice of not less than thirty days to the other partners of his intention to cease as partner:" }

/-- s. 13(1): absent agreement, a partner's notice of cessation must be at least thirty days. -/
def s13CessationNoticeSufficient (noticeDays : Nat) : Bool :=
  decide (30 ≤ noticeDays)

/-- **Thirty days as a floor and as a ceiling:** s. 13(1) requires *at least* thirty days' notice,
while s. 10(4) allows *at most* thirty days to fill a vacancy; exactly thirty satisfies both. -/
theorem llp_thirty_days_floor_and_ceiling :
    s13CessationNoticeSufficient 29 = false ∧ s13CessationNoticeSufficient 30 = true ∧
    s10VacancyFilledInTime 30 = true ∧ s10VacancyFilledInTime 31 = false := by
  decide

/-! ### Section 20(2) — statement of accounts within four months -/

def llp20AccountsText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 20(2)"
    pdfFile := llpPdf
    pdfPage := 18
    verbatim := "Every limited liability partnership shall, within a period of four months from the end of each financial year, prepare a statement of accounts for the said financial year as at the last day of the said financial year and the designated partners of the limited liability partnership shall put their signature on such statement evidencing their acceptance thereof." }

def s20AccountsPeriod : Period := { amount := 4, unit := .months }

/-- s. 20(2): the statement of accounts is prepared within four months of the financial year
end. -/
def s20AccountsTimely (monthsAfterYearEnd : Nat) : Bool :=
  s20AccountsPeriod.covers monthsAfterYearEnd

theorem s20_accounts_boundary :
    s20AccountsTimely 4 = true ∧ s20AccountsTimely 5 = false := by
  decide

/-! ### Section 30(b), (e) — winding-up grounds; Section 41 — appeal -/

def llp30WindingUpText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 30(b) and (e)"
    pdfFile := llpPdf
    pdfPage := 21
    verbatim := "if the number of partners of the limited liability partnership is reduced below two; | if the limited liability partnership has made a default in filing with the Registrar the statement of accounts for any five consecutive financial years;" }

/-- s. 30(b): the number of partners is reduced below two. -/
def s30bGround (partners : Nat) : Bool :=
  decide (partners < 2)

/-- s. 30(e): default in filing the statement of accounts for five consecutive financial years. -/
def s30eGround (consecutiveDefaultYears : Nat) : Bool :=
  decide (5 ≤ consecutiveDefaultYears)

/-- **s. 30(b) mirrors s. 9(1):** the winding-up ground exists exactly when the two-partner
minimum is breached. -/
theorem s30b_iff_minimum_breached (partners : Nat) :
    s30bGround partners = !s9Compliant partners := by
  change decide (partners < 2) = !decide (2 ≤ partners)
  by_cases h : 2 ≤ partners
  · rw [decide_eq_true h, decide_eq_false (Nat.not_lt_of_le h)]
    rfl
  · rw [decide_eq_false h, decide_eq_true (Nat.lt_of_not_ge h)]
    rfl

/-- **No grace period for winding up:** on the very day the number falls to one the s. 30(b)
ground exists, although personal liability under s. 9(2) is still more than six months away. -/
theorem s30b_has_no_grace_period :
    s30bGround 1 = true ∧ s9SolePartnerLiable 1 0 true = false := by
  decide

theorem s30e_boundary : s30eGround 4 = false ∧ s30eGround 5 = true := by
  decide

def llp41AppealText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "Section 41, proviso"
    pdfFile := llpPdf
    pdfPage := 23
    verbatim := "Provided that such appeal shall be filed within sixty days of the date of the decision" }

def s41AppealPeriod : Period := { amount := 60, unit := .days }

theorem s41_appeal_boundary :
    s41AppealPeriod.covers 60 = true ∧ s41AppealPeriod.covers 61 = false := by
  decide

/-! ### First Schedule — default provisions (s. 12(4)) -/

def llpSch1EqualShareText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "First Schedule, paragraph 2"
    pdfFile := llpPdf
    pdfPage := 29
    verbatim := "All the partners of a Limited Liability Partnership are entitled to share equally in the capital, profits and losses of the Limited Liability Partnership." }

/-- First Schedule para 2 (default): equal shares in capital, profits and losses. -/
def llpDefaultShare (amount partners : Nat) : Nat :=
  amount / partners

/-- The LLP default is the same rule as Partnership Act s. 13(b). -/
theorem llp_default_share_eq_partnership_default (amount partners : Nat) :
    llpDefaultShare amount partners = s13bEqualShare amount partners :=
  rfl

/-- **Default equal sharing meets the beneficial-ownership test:** under First Schedule para 2
each of `n` partners (with `0 < n`) shares `1/n` of the profits, so each natural-person partner
is an "ultimate beneficial owner" by profit share (s. 8 Explanation) exactly when the LLP has
between one and four partners (`0 < n ∧ n ≤ 4`). -/
theorem llp_equal_sharing_ubo (n : Nat) : s8UboByProfitShare 1 n = decide (0 < n ∧ n ≤ 4) :=
  rfl

def llpSch1MajorityText : StatutoryText :=
  { act := "Limited Liability Partnership Act, 2017 (XV of 2017)"
    citation := "First Schedule, paragraph 7"
    pdfFile := llpPdf
    pdfPage := 29
    verbatim := "Any matter or issue relating to the Limited Liability Partnership shall be decided by resolution passed by a majority in number of the partners, and for this purpose, each partner shall have one vote." }

/-- First Schedule para 7, first sentence (default): a resolution passes by a majority in number
of the partners, one vote each. (The second sentence, on a change in the nature of business,
reads "majority of less than three-fourth" in the PDF and is not formalized.) -/
def sch1ResolutionPasses (votesFor partners : Nat) : Bool :=
  decide (partners < 2 * votesFor)

/-- **Para 7:** an even split is not a majority. -/
theorem sch1_tie_fails (k : Nat) : sch1ResolutionPasses k (2 * k) = false :=
  decide_eq_false (Nat.lt_irrefl (2 * k))

/-- **Para 7:** a unanimous vote of a non-empty partnership passes. -/
theorem sch1_unanimous_passes (n : Nat) (h : 0 < n) : sch1ResolutionPasses n n = true := by
  refine decide_eq_true ?_
  rw [Nat.two_mul]
  exact Nat.lt_add_of_pos_right h

/-- In the minimum two-partner LLP the default rule therefore demands unanimity. -/
theorem sch1_two_partner_llp_needs_both :
    sch1ResolutionPasses 1 2 = false ∧ sch1ResolutionPasses 2 2 = true ∧
    sch1ResolutionPasses 2 3 = true := by
  decide

/-! ## Part III. Marine Insurance Act, 2018 -/

/-! ### Sections 28–29 and 69 — valued and unvalued policies; total loss -/

def marine28ValuedText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 28(2)–(4)"
    pdfFile := marinePdf
    pdfPage := 14
    verbatim := "A valued policy is a policy which specifies the agreed value of the subject-matter insured. | Subject to the provisions of this Act and in the absence of fraud, the value fixed by the policy is, as between the insurer and the insured, conclusive of the insurable value of the subject intended to be insured, whether the loss be total or partial. | Unless the policy otherwise provides, the value fixed by the policy is not conclusive for the purpose of determining whether there has been a constructive total loss." }

def marine29UnvaluedText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 29"
    pdfFile := marinePdf
    pdfPage := 14
    verbatim := "An unvalued policy is a policy which does not specify the value of the subject-matter insured, but, subject to the limit of the sum insured, leaves the insurable value to be subsequently ascertained, in the manner herein before specified." }

def marine69TotalLossText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 69(1)"
    pdfFile := marinePdf
    pdfPage := 23
    verbatim := "(a) if the policy be a valued policy, the measure of indemnity is the sum fixed by the policy; or (b) if the policy be an unvalued policy, the measure of indemnity is the insurable value of the subject-matter insured" }

inductive MarinePolicy where
  /-- s. 28(2): a policy specifying the agreed value -/
  | valued (agreedValue : Nat)
  /-- s. 29 -/
  | unvalued
  deriving DecidableEq, Repr

/-- ss. 28(3), 68(1): the value against which indemnity is measured — subject to the provisions of
the Act and **in the absence of fraud**, the agreed value if the policy is valued, otherwise the
insurable value ascertained under s. 17. -/
def measureBase (p : MarinePolicy) (insurableValue : Nat) : Nat :=
  match p with
  | .valued v => v
  | .unvalued => insurableValue

/-- s. 69(1): the statutory **measure of indemnity** on a total loss (subject to the provisions of
the Act and any express provision in the policy). An individual insurer's actual payout is
proportionate to his subscription under **s. 68(2)** (and, for an unvalued policy, subject to the
limit of the sum insured under s. 29). -/
def s69TotalLoss (p : MarinePolicy) (insurableValue : Nat) : Nat :=
  measureBase p insurableValue

/-- **s. 28(3) with s. 69(1):** subject to the provisions of the Act and **in the absence of
fraud**, the value fixed by a valued policy is conclusive of the insurable value for the measure
of indemnity on a total loss (an individual insurer's liability remaining subject to s. 68(2) and
any express policy terms). -/
theorem s69_valued_ignores_actual_value (agreed iv iv' : Nat) :
    s69TotalLoss (.valued agreed) iv = s69TotalLoss (.valued agreed) iv' :=
  rfl

/-- **s. 69(1)(b):** for an unvalued policy, the measure of indemnity on a total loss is the
insurable value (subject to s. 68(2) subscription proportion and the s. 29 sum-insured limit). -/
theorem s69_unvalued_pays_insurable_value (iv : Nat) : s69TotalLoss .unvalued iv = iv :=
  rfl

/-! ### Section 61(2)–(3) — constructive total loss -/

def marine61ConstructiveText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 61(2)(b)–(c) and (3)"
    pdfFile := marinePdf
    pdfPage := 21
    verbatim := "in the case of damage to a ship, where she is so damaged by a peril insured against that the cost of repairing the damage would exceed the value of the ship when repaired; or | in the case of damage to goods, where the cost of repairing the damage and forwarding the goods to the destination would exceed their value on arrival. | In estimating the cost of repairs, no deduction shall be made in respect of general average contributions to those repairs payable by other interests, but account shall be taken of the expense of future salvage operations and of any future general average contributions to which the ship would be liable if repaired." }

/-- s. 61(2)(b) with ss. 28(4) and 61(3): a ship damaged **by a peril insured against** is a
constructive total loss under the repair-cost limb when the estimated cost of repairing the damage
would exceed her value when repaired. Under s. 28(4), *unless the policy otherwise provides*, the
policy valuation is not conclusive so `repairedValue` is her actual repaired value. Under s. 61(3),
in computing `repairCost`, no deduction is made for general-average contributions to those repairs
payable by other interests, while future salvage expenses and future general-average contributions
to which the ship would be liable if repaired are included. -/
def s61ShipConstructiveTotalLoss (repairCost repairedValue : Nat) : Bool :=
  decide (repairedValue < repairCost)

/-- s. 61(2)(c): goods damaged by a peril insured against — the cost of repairing the damage and
forwarding the goods to destination would exceed their value on arrival. -/
def s61GoodsConstructiveTotalLoss (repairCost forwardingCost arrivalValue : Nat) : Bool :=
  decide (arrivalValue < repairCost + forwardingCost)

/-- **s. 61(2)(b) (repair-cost limb):** "would exceed" is strict — a repair costing exactly the
repaired value does not establish a constructive total loss under the repair-cost limb of
s. 61(2)(b) (independently of other CTL grounds such as s. 61(1) or s. 61(2)(a)). -/
theorem s61_cost_equal_to_value_not_ctl (v : Nat) : s61ShipConstructiveTotalLoss v v = false :=
  decide_eq_false (Nat.lt_irrefl v)

theorem s61_examples :
    s61ShipConstructiveTotalLoss 1200000 1000000 = true ∧
    s61GoodsConstructiveTotalLoss 600 500 1000 = true ∧
    s61GoodsConstructiveTotalLoss 500 500 1000 = false := by
  decide

/-! ### Sections 68(2), 71, 72 — the proportion rules -/

/-- "Such proportion of `sum` as `num` bears to `den`" (rounded down to the money unit). -/
def proportionOf (sum num den : Nat) : Nat :=
  sum * num / den

/-- The whole proportion is the whole sum. -/
theorem proportionOf_whole (sum den : Nat) (h : 0 < den) : proportionOf sum den den = sum :=
  z_mul_div_cancel sum h

/-- A proportion of a sum that is an exact multiple of the denominator has no rounding. -/
theorem proportionOf_exact (k num den : Nat) (h : 0 < den) :
    proportionOf (k * den) num den = k * num := by
  unfold proportionOf
  rw [z_mul_assoc, Nat.mul_comm den num, ← z_mul_assoc]
  exact z_mul_div_cancel (k * num) h

theorem proportionOf_mono_num (sum : Nat) {num num' : Nat} (den : Nat) (h : num ≤ num') :
    proportionOf sum num den ≤ proportionOf sum num' den :=
  z_div_le_div_right den (Nat.mul_le_mul_left sum h)

theorem proportionOf_mono_sum {sum sum' : Nat} (num den : Nat) (h : sum ≤ sum') :
    proportionOf sum num den ≤ proportionOf sum' num den :=
  z_div_le_div_right den (Nat.mul_le_mul_right num h)

/-- A proportion that is at most the whole never exceeds the sum. -/
theorem proportionOf_le_sum (sum : Nat) {num den : Nat} (h : num ≤ den) (hden : 0 < den) :
    proportionOf sum num den ≤ sum :=
  Nat.le_trans (proportionOf_mono_num sum den h) (Nat.le_of_eq (proportionOf_whole sum den hden))

theorem proportionOf_nothing (sum den : Nat) : proportionOf sum 0 den = 0 := by
  unfold proportionOf
  rw [Nat.mul_zero]
  exact z_zero_div den

def marine68LiabilityText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 68(2)"
    pdfFile := marinePdf
    pdfPage := 23
    verbatim := "Where there is a loss recoverable under the policy, the insurer or each insurer if there be more than one is liable for such proportion of measure of indemnity as the amount of his subscription bears to the value fixed by the policy in the case of a valued policy or to the insurable value in the case of an unvalued policy." }

/-- s. 68(2): an insurer's liability for a loss whose measure of indemnity is `measure`. -/
def s68InsurerLiability (p : MarinePolicy) (insurableValue measure subscription : Nat) : Nat :=
  proportionOf measure subscription (measureBase p insurableValue)

/-- **s. 68(2):** an insurer who subscribed the whole value bears the whole measure. -/
theorem s68_full_subscription_bears_all (p : MarinePolicy) (insurableValue measure : Nat)
    (h : 0 < measureBase p insurableValue) :
    s68InsurerLiability p insurableValue measure (measureBase p insurableValue) = measure :=
  proportionOf_whole measure _ h

/-- **s. 68(2):** no insurer who subscribed at most the value pays more than the measure. -/
theorem s68_liability_le_measure (p : MarinePolicy) (insurableValue measure subscription : Nat)
    (hsub : subscription ≤ measureBase p insurableValue) (h : 0 < measureBase p insurableValue) :
    s68InsurerLiability p insurableValue measure subscription ≤ measure :=
  proportionOf_le_sum measure hsub h

/-- Three insurers subscribe 50,000 / 30,000 / 20,000 of a policy valued at 100,000; on a loss
measured at 40,000 they bear 20,000 / 12,000 / 8,000, which is the whole measure. -/
theorem s68_three_insurers_example :
    s68InsurerLiability (.valued 100000) 0 40000 50000 = 20000 ∧
    s68InsurerLiability (.valued 100000) 0 40000 30000 = 12000 ∧
    s68InsurerLiability (.valued 100000) 0 40000 20000 = 8000 ∧
    20000 + 12000 + 8000 = 40000 := by
  decide

def marine71FreightText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 71"
    pdfFile := marinePdf
    pdfPage := 24
    verbatim := "where there is a partial loss of freight the measure of indemnity is such proportion of the sum fixed by the policy in the case of a valued policy or of the insurable value in the case of an unvalued policy, as the proportion of freight lost by the insured bears to the whole freight at the risk of the insured under the policy." }

/-- s. 71: partial loss of freight. -/
def s71FreightPartialLoss (p : MarinePolicy) (insurableValue freightLost wholeFreight : Nat) :
    Nat :=
  proportionOf (measureBase p insurableValue) freightLost wholeFreight

/-- **s. 71 meets s. 69:** losing the whole freight gives the total-loss measure. -/
theorem s71_whole_freight_is_total_loss (p : MarinePolicy) (insurableValue wholeFreight : Nat)
    (h : 0 < wholeFreight) :
    s71FreightPartialLoss p insurableValue wholeFreight wholeFreight =
      s69TotalLoss p insurableValue :=
  proportionOf_whole _ _ h

theorem s71_example : s71FreightPartialLoss (.valued 80000) 0 15000 60000 = 20000 := by
  decide

def marine72GoodsText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 72(1)(a)–(c)"
    pdfFile := marinePdf
    pdfPage := 24
    verbatim := "where part of the goods, merchandise or other movables insured by a valued policy is totally lost, the measure of indemnity is such proportion of the sum fixed by the policy as the insurable value of the part lost bears to the insurable value of the whole ascertained as in the case of an unvalued policy; | where part of the goods, merchandise or other movables insured by an unvalued policy is totally lost the measure of indemnity is the insurable value of the part lost ascertained as in the case of total loss; and | where the whole or any part of the goods or merchandise insured has been delivered as damaged at its destination, the measure of indemnity is such proportion of the sum fixed by the policy in the case of a valued policy or of the insurable value in the case of an unvalued policy, as the difference between the gross sound and damaged values at the place of arrival bears to the gross sound value." }

/-- s. 72(1)(a)–(b): part of the goods totally lost. -/
def s72PartTotallyLost (p : MarinePolicy) (insurableValuePart insurableValueWhole : Nat) : Nat :=
  match p with
  | .valued agreed => proportionOf agreed insurableValuePart insurableValueWhole
  | .unvalued => insurableValuePart

/-- s. 72(1)(c): goods delivered damaged — the proportion that the depreciation (gross sound
value less gross damaged value) bears to the gross sound value. -/
def s72DamagedGoods (p : MarinePolicy) (insurableValue grossSound grossDamaged : Nat) : Nat :=
  proportionOf (measureBase p insurableValue) (grossSound - grossDamaged) grossSound

/-- **s. 72(1)(a) and (b) agree** when the goods are valued at exactly their insurable value:
the valued-policy proportion collapses to the insurable value of the part lost. -/
theorem s72_valued_at_insurable_value_matches_unvalued (part whole : Nat) (h : 0 < whole) :
    s72PartTotallyLost (.valued whole) part whole = s72PartTotallyLost .unvalued part whole := by
  change whole * part / whole = part
  rw [Nat.mul_comm]
  exact z_mul_div_cancel part h

/-- **A valuation above (or below) the insurable value scales every partial loss:** goods with an
insurable value of 10,000, a quarter of which is lost, pay 3,000 if valued at 12,000, 2,000 if
valued at 8,000, and 2,500 if unvalued. -/
theorem s72_overvaluation_example :
    s72PartTotallyLost (.valued 12000) 2500 10000 = 3000 ∧
    s72PartTotallyLost (.valued 8000) 2500 10000 = 2000 ∧
    s72PartTotallyLost .unvalued 2500 10000 = 2500 := by
  decide

/-- **s. 72(1)(c):** goods arriving at their full sound value give rise to no claim. -/
theorem s72_undamaged_goods_no_claim (p : MarinePolicy) (insurableValue grossSound : Nat) :
    s72DamagedGoods p insurableValue grossSound grossSound = 0 := by
  unfold s72DamagedGoods
  rw [Nat.sub_self]
  exact proportionOf_nothing _ _

/-- **s. 72(1)(c):** goods arriving worthless give the total-loss measure. -/
theorem s72_worthless_goods_is_total_loss (p : MarinePolicy) (insurableValue grossSound : Nat)
    (h : 0 < grossSound) :
    s72DamagedGoods p insurableValue grossSound 0 = s69TotalLoss p insurableValue :=
  proportionOf_whole _ _ h

/-- Gross sound value 1,000, gross damaged value 600 (40% depreciation): a policy valued at 5,000
pays 2,000; an unvalued policy on goods of insurable value 4,000 pays 1,600. -/
theorem s72_damaged_goods_example :
    s72DamagedGoods (.valued 5000) 4000 1000 600 = 2000 ∧
    s72DamagedGoods .unvalued 4000 1000 600 = 1600 := by
  decide

/-! ### Sections 70(a) and 78 — ship repairs and successive losses -/

def marine70RepairsText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 70(a)"
    pdfFile := marinePdf
    pdfPage := 23
    verbatim := "Where the ship has been repaired, the insured is entitled to the reasonable cost of the repairs, less the customary deductions, but not exceeding the sum insured in respect of any one casualty;" }

/-- s. 70(a): a repaired ship — reasonable cost of repairs less customary deductions, capped at
the sum insured for any one casualty. -/
def s70RepairedShip (reasonableCost customaryDeductions sumInsured : Nat) : Nat :=
  min (reasonableCost - customaryDeductions) sumInsured

theorem s70_capped_per_casualty (reasonableCost customaryDeductions sumInsured : Nat) :
    s70RepairedShip reasonableCost customaryDeductions sumInsured ≤ sumInsured :=
  z_min_le_right _ _

def marine78SuccessiveText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 78(1)–(2) and proviso"
    pdfFile := marinePdf
    pdfPage := 25
    verbatim := "Unless the policy otherwise provides and subject to the provisions of this Act, the insurer is liable for successive losses even though the total amount of such losses may exceed the sum insured. | Where under the same policy, a partial loss, which has not been repaired or otherwise made good, is followed by a total loss, the insured can only recover in respect of the total loss: | Provided that nothing in this section shall affect the liability of the insurer under the suing and laboring clause." }

/-- s. 78(2) (statutory default, unless the policy otherwise provides): where **under the same
policy** a partial loss is followed by a total loss, if the partial loss was never repaired or
otherwise made good, only the total loss is recoverable as loss indemnity. By the **s. 78(2)
proviso**, this does not affect the insurer's supplementary liability for suing and laboring
expenses under s. 79. -/
def s78PartialThenTotal (partialMadeGood : Bool) (partialLoss totalLossMeasure : Nat) : Nat :=
  match partialMadeGood with
  | true => partialLoss + totalLossMeasure
  | false => totalLossMeasure

/-- **s. 70(a) with s. 78(1) (statutory default unless the policy otherwise provides):** the sum
insured caps each casualty, not the policy — two repaired casualties of 800 each under a sum
insured of 1,000 are both payable, 1,600 in all. -/
theorem s78_successive_losses_may_exceed_sum_insured :
    s70RepairedShip 800 0 1000 + s70RepairedShip 800 0 1000 = 1600 ∧ 1000 < 1600 := by
  decide

/-- **s. 78(2):** under the same policy (unless the policy otherwise provides), an unrepaired
partial loss merges in the following total loss, without affecting the insurer's liability under
the s. 79 suing-and-laboring clause (s. 78(2) proviso). -/
theorem s78_unrepaired_partial_merges (partialLoss totalLossMeasure : Nat) :
    s78PartialThenTotal false partialLoss totalLossMeasure = totalLossMeasure :=
  rfl

/-! ### Sections 81 and 82 — contribution and under-insurance -/

def marine81ContributionText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 81(1)–(2)"
    pdfFile := marinePdf
    pdfPage := 26
    verbatim := "Where the insured is over-insured by double insurance, each insurer is bound, as between himself and the other insurers, to contribute ratably to the loss in proportion to the amount for which he is liable under his contract. | If any insurer pays more than his proportion of the loss, he is entitled to maintain an action for contribution against the other insurers" }

/-- s. 81(1): where the insured is **over-insured by double insurance** (as defined in s. 33:
two or more policies on the same adventure and interest whose sums insured exceed the indemnity
allowed by the Act), an insurer's rateable share of a loss is in proportion to his **actual
contractual exposure** (`ownLiability`, i.e. the amount for which he is liable under his contract)
relative to the aggregate contractual exposures (`totalLiability`). -/
def s81RateableShare (loss ownLiability totalLiability : Nat) : Nat :=
  proportionOf loss ownLiability totalLiability

/-- s. 81(2): what an insurer who has paid more than his rateable proportion (under s. 81(1)
over-insurance by double insurance) can claim by way of contribution from the other insurers. -/
def s81ContributionClaim (paid loss ownLiability totalLiability : Nat) : Nat :=
  paid - s81RateableShare loss ownLiability totalLiability

/-- **s. 81(1):** under over-insurance by double insurance (s. 33), the rateable shares of two
insurers based on their contractual exposures `a` and `b` exhaust the loss (stated for a loss
that divides without rounding). -/
theorem s81_rateable_shares_exhaust_loss (k a b : Nat) (h : 0 < a + b) :
    s81RateableShare (k * (a + b)) a (a + b) + s81RateableShare (k * (a + b)) b (a + b)
      = k * (a + b) := by
  unfold s81RateableShare
  rw [proportionOf_exact k a (a + b) h, proportionOf_exact k b (a + b) h, Nat.mul_add]

/-- **s. 81(2):** an insurer who has paid no more than his rateable proportion has no
contribution claim. -/
theorem s81_no_claim_within_own_share (paid loss ownLiability totalLiability : Nat)
    (h : paid ≤ s81RateableShare loss ownLiability totalLiability) :
    s81ContributionClaim paid loss ownLiability totalLiability = 0 :=
  z_sub_eq_zero h

/-- Under over-insurance by double insurance (s. 33), two policies with contractual liabilities
of 10,000 and 5,000 share a loss of 6,000 as 4,000 / 2,000. If the first insurer paid the whole
6,000 he can recover 2,000 by way of contribution. -/
theorem s81_example :
    s81RateableShare 6000 10000 15000 = 4000 ∧ s81RateableShare 6000 5000 15000 = 2000 ∧
    s81ContributionClaim 6000 6000 10000 15000 = 2000 := by
  decide

def marine82UnderInsuranceText : StatutoryText :=
  { act := "Marine Insurance Act, 2018"
    citation := "Section 82"
    pdfFile := marinePdf
    pdfPage := 26
    verbatim := "Where the insured is insured for an amount less than the insurable value or, in the case of a valued policy, for an amount less than the policy valuation, he is deemed to be his own insurer in respect of the un-insured balance." }

/-- s. 82: the uninsured balance, for which the insured is his own insurer. -/
def s82UninsuredBalance (p : MarinePolicy) (insurableValue sumInsured : Nat) : Nat :=
  measureBase p insurableValue - sumInsured

/-- s. 82 with s. 68(2): the part of a loss the insured bears himself as "his own insurer". -/
def s82OwnInsurerShare (p : MarinePolicy) (insurableValue measure sumInsured : Nat) : Nat :=
  proportionOf measure (s82UninsuredBalance p insurableValue sumInsured)
    (measureBase p insurableValue)

/-- **s. 82 with s. 68(2):** the insurer's proportion and the insured's own-insurer proportion
together make up the whole loss (stated for a loss that divides without rounding). -/
theorem s82_insurer_and_insured_share_whole_loss (p : MarinePolicy)
    (insurableValue k sumInsured : Nat) (hle : sumInsured ≤ measureBase p insurableValue)
    (h : 0 < measureBase p insurableValue) :
    s68InsurerLiability p insurableValue (k * measureBase p insurableValue) sumInsured
      + s82OwnInsurerShare p insurableValue (k * measureBase p insurableValue) sumInsured
      = k * measureBase p insurableValue := by
  unfold s68InsurerLiability s82OwnInsurerShare s82UninsuredBalance
  rw [proportionOf_exact k sumInsured _ h, proportionOf_exact k _ _ h, ← Nat.mul_add,
    Nat.add_comm, z_sub_add_cancel hle]

/-- A ship valued at 100,000 but insured for 60,000 suffers a loss measured at 30,000: the
insurer bears 18,000 and the owner, as his own insurer of the 40,000 balance, 12,000. -/
theorem s82_example :
    s82UninsuredBalance (.valued 100000) 0 60000 = 40000 ∧
    s68InsurerLiability (.valued 100000) 0 30000 60000 = 18000 ∧
    s82OwnInsurerShare (.valued 100000) 0 30000 60000 = 12000 := by
  decide

/-! ## Part IV. Stamp Act, 1899 -/

/-! ### Section 24 — debts and incumbrances as consideration -/

def stamp24IllustrationsText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 24, Illustrations (1)–(3)"
    pdfFile := stampPdf
    pdfPage := 15
    verbatim := "(1) A owes B Rs.1,000. A sells a property to B, the consideration being Rs.500 and the release of the previous debt of Rs.1,000. Stamp-duty is payable on Rs.1,500. | (2) A sells a property to B for Rs.500 which is subject to a mortgage to C for Rs.1,000 and unpaid interest Rs.200. Stamp-duty is payable on Rs.1,700. | Stamp-duty is payable on Rs.10,000 less the amount of Stamp-duty already paid for the mortgage." }

/-- s. 24 and Explanation: the consideration chargeable with ad valorem duty includes a debt
released and any unpaid mortgage-money with interest due on it. -/
def s24Consideration (price debtReleased unpaidMortgage interestDue : Nat) : Nat :=
  price + debtReleased + unpaidMortgage + interestDue

/-- **s. 24, Illustration (1).** -/
theorem s24_illustration_1 : s24Consideration 500 1000 0 0 = 1500 := by
  decide

/-- **s. 24, Illustration (2).** -/
theorem s24_illustration_2 : s24Consideration 500 0 1000 200 = 1700 := by
  decide

/-- s. 24 second proviso / Illustration (3): on a transfer to the mortgagee the duty already
paid on the mortgage is deducted. -/
def s24MortgageeTransferDuty (dutyOnTransfer dutyPaidOnMortgage : Nat) : Nat :=
  dutyOnTransfer - dutyPaidOnMortgage

theorem s24_mortgagee_duty_le (dutyOnTransfer dutyPaidOnMortgage : Nat) :
    s24MortgageeTransferDuty dutyOnTransfer dutyPaidOnMortgage ≤ dutyOnTransfer :=
  Nat.sub_le _ _

/-! ### Section 25 — valuation of annuities -/

def stamp25DefiniteText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 25(a)"
    pdfFile := stampPdf
    pdfPage := 15
    verbatim := "where the sum is payable for a definite period so that the total amount to be paid can be previously ascertained-such total amount;" }

def stamp25IndefiniteText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 25(b)–(c)"
    pdfFile := stampPdf
    pdfPage := 16
    verbatim := "where the sum is payable in perpetuity or for an indefinite time not terminable with any life in being at the date of such instrument or conveyance the total amount which, according to the terms of such instrument or conveyance, will or may be payable during the period of twenty years calculated from the date on which the first payment becomes due; and | where the sum is payable for an indefinite time terminable with any life in being at the date of such instrument or conveyance the maximum amount which will or may be payable as aforesaid during the period of twelve years calculated from the date on which the first payment becomes due." }

inductive AnnuityTerm where
  /-- s. 25(a): payable for a definite period of `years` years -/
  | definite (years : Nat)
  /-- s. 25(b): in perpetuity, or indefinite and not terminable with a life in being -/
  | perpetualOrIndefinite
  /-- s. 25(c): indefinite and terminable with a life in being -/
  | lifeTerminable
  deriving DecidableEq, Repr

/-- s. 25: the amount deemed secured by (or the consideration for) an instrument providing for a
level sum of `annual` a year. -/
def s25DeemedAmount (annual : Nat) : AnnuityTerm → Nat
  | .definite years => annual * years
  | .perpetualOrIndefinite => annual * 20
  | .lifeTerminable => annual * 12

/-- **s. 25(b) vs (c):** a perpetuity is valued at five-thirds of a life annuity (20 : 12). -/
theorem s25_perpetual_to_life_ratio (annual : Nat) :
    3 * s25DeemedAmount annual .perpetualOrIndefinite =
      5 * s25DeemedAmount annual .lifeTerminable := by
  change 3 * (annual * 20) = 5 * (annual * 12)
  rw [Nat.mul_comm 3, Nat.mul_comm 5, z_mul_assoc, z_mul_assoc]

/-- **s. 25(a) vs (b):** a definite term of twenty years or more is deemed worth at least as much
as a perpetuity — the twenty-year cap applies only to indefinite terms. -/
theorem s25_long_definite_term_exceeds_perpetuity (annual years : Nat) (h : 20 ≤ years) :
    s25DeemedAmount annual .perpetualOrIndefinite ≤ s25DeemedAmount annual (.definite years) :=
  Nat.mul_le_mul_left annual h

theorem s25_examples :
    s25DeemedAmount 1000 (.definite 5) = 5000 ∧
    s25DeemedAmount 1000 .perpetualOrIndefinite = 20000 ∧
    s25DeemedAmount 1000 .lifeTerminable = 12000 ∧
    s25DeemedAmount 1000 (.definite 30) = 30000 := by
  decide

/-! ### Sections 35(a), 39(1), 40(1)(b) — the ten-times penalty -/

def stamp35PenaltyText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 35, proviso (a)"
    pdfFile := stampPdf
    pdfPage := 21
    verbatim := "any such instrument not being an instrument chargeable with a duty of one anna or half an anna only, or a bill of exchange or promissory note, shall, subject to all just exceptions, be admitted in evidence on payment of the duty with which the same is chargeable, or, in the case of an instrument insufficiently stamped, of the amount required to make up such duty, together with a penalty of five rupees, or, when ten times the amount of the proper duty or deficient portion thereof exceeds five rupees, of a sum equal to ten times such duty or portion;" }

/-- s. 35 proviso (a): the penalty for admitting an unstamped or insufficiently stamped
instrument in evidence (subject to all just exceptions). Expressly excluded from proviso (a) are
instruments chargeable with a duty of one anna or half an anna only, bills of exchange, and
promissory notes. `deficiency` is the proper duty or deficient portion, in a money unit of which
there are `unitsPerRupee` to the rupee. -/
def s35aPenalty (unitsPerRupee deficiency : Nat) : Nat :=
  if 5 * unitsPerRupee < 10 * deficiency then 10 * deficiency else 5 * unitsPerRupee

/-- s. 35 proviso (a): duty (or the amount to make it up) together with the penalty, for an
instrument admissible under proviso (a) (excluding one-anna/half-anna-only instruments, bills of
exchange, and promissory notes). -/
def s35aAdmissionCost (unitsPerRupee deficiency : Nat) : Nat :=
  deficiency + s35aPenalty unitsPerRupee deficiency

/-- **s. 35(a):** the penalty is never less than five rupees. -/
theorem s35a_penalty_ge_five_rupees (unitsPerRupee deficiency : Nat) :
    5 * unitsPerRupee ≤ s35aPenalty unitsPerRupee deficiency := by
  unfold s35aPenalty
  by_cases h : 5 * unitsPerRupee < 10 * deficiency
  · rw [if_pos h]; exact Nat.le_of_lt h
  · rw [if_neg h]; exact Nat.le_refl _

/-- **s. 35(a):** the penalty is never less than ten times the deficiency. -/
theorem s35a_penalty_ge_tenfold (unitsPerRupee deficiency : Nat) :
    10 * deficiency ≤ s35aPenalty unitsPerRupee deficiency := by
  unfold s35aPenalty
  by_cases h : 5 * unitsPerRupee < 10 * deficiency
  · rw [if_pos h]; exact Nat.le_refl _
  · rw [if_neg h]; exact Nat.le_of_not_lt h

/-- **s. 35(a):** the penalty is exactly the greater of five rupees and ten times the
deficiency. -/
theorem s35a_penalty_eq_max (unitsPerRupee deficiency : Nat) :
    s35aPenalty unitsPerRupee deficiency = max (5 * unitsPerRupee) (10 * deficiency) := by
  unfold s35aPenalty
  rw [Nat.max_def]
  by_cases h : 5 * unitsPerRupee < 10 * deficiency
  · rw [if_pos h, if_pos (Nat.le_of_lt h)]
  · rw [if_neg h]
    by_cases h2 : 5 * unitsPerRupee ≤ 10 * deficiency
    · rw [if_pos h2]; exact Nat.le_antisymm h2 (Nat.le_of_not_lt h)
    · rw [if_neg h2]

/-- **s. 35(a) break-point:** the flat five rupees applies exactly up to a deficiency of half a
rupee (`halfRupee` units, with `2 * halfRupee` units to the rupee). -/
theorem s35a_half_rupee_breakpoint (halfRupee deficiency : Nat) (h : deficiency ≤ halfRupee) :
    s35aPenalty (2 * halfRupee) deficiency = 5 * (2 * halfRupee) := by
  have e : 5 * (2 * halfRupee) = 10 * halfRupee := (z_mul_assoc 5 2 halfRupee).symm
  unfold s35aPenalty
  rw [if_neg (Nat.not_lt_of_le (by rw [e]; exact Nat.mul_le_mul_left 10 h))]

/-- **s. 35(a):** above the break-point, admitting the instrument costs eleven times the
deficiency (the duty itself plus ten times). -/
theorem s35a_elevenfold_above_breakpoint (unitsPerRupee deficiency : Nat)
    (h : 5 * unitsPerRupee < 10 * deficiency) :
    s35aAdmissionCost unitsPerRupee deficiency = 11 * deficiency := by
  unfold s35aAdmissionCost s35aPenalty
  rw [if_pos h, Nat.add_comm]
  exact (Nat.succ_mul 10 deficiency).symm

/-- Working in whole rupees: a deficiency of Rs. 250 carries a penalty of Rs. 2,500 and costs
Rs. 2,750 to cure. Working in annas (16 to the rupee): a deficiency of 8 annas carries the flat
five rupees (80 annas), one of 9 annas carries 90 annas. -/
theorem s35a_examples :
    s35aPenalty 1 250 = 2500 ∧ s35aAdmissionCost 1 250 = 2750 ∧
    s35aPenalty 16 8 = 80 ∧ s35aPenalty 16 9 = 90 := by
  decide

def stamp39RefundText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 39(1)–(2)"
    pdfFile := stampPdf
    pdfPage := 22
    verbatim := "refund any portion of the penalty in excess of five rupees which has been paid in respect of such instrument. | When such instrument has been impounded only because it has been written in contravention of section 13 or section 14, the Collector may refund the whole penalty so paid." }

/-- s. 39(1): the most the Collector may refund *under s. 39(1)* of a s. 35 penalty — the excess
over five rupees. (Separately, under s. 39(2) the Collector may refund the *whole* penalty where
the instrument was impounded only for contravening s. 13 or s. 14, and under s. 45(1) the Chief
Revenue Authority has a separate power, on application within one year of payment, to refund a
s. 35 or s. 40 penalty wholly or in part.) -/
def s39MaxRefund (unitsPerRupee penaltyPaid : Nat) : Nat :=
  penaltyPaid - 5 * unitsPerRupee

/-- **s. 39(1) alone with s. 35(a):** under s. 39(1), even after the fullest Collector refund,
exactly five rupees of the s. 35(a) penalty is retained. This applies only to s. 39(1) — it does
not apply to s. 39(2) (whole refund by the Collector for s. 13/14 form-only impounding) or s. 45(1)
(the Chief Revenue Authority's separate power to refund a penalty wholly or in part). -/
theorem s39_five_rupees_always_retained (unitsPerRupee deficiency : Nat) :
    s35aPenalty unitsPerRupee deficiency
      - s39MaxRefund unitsPerRupee (s35aPenalty unitsPerRupee deficiency) = 5 * unitsPerRupee :=
  z_sub_sub_self (s35a_penalty_ge_five_rupees unitsPerRupee deficiency)

def stamp40CollectorText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 40(1)(b) and proviso"
    pdfFile := stampPdf
    pdfPage := 23
    verbatim := "together with a penalty of five rupees; or, if he thinks fit, an amount not exceeding ten times the amount of the proper duty or of the deficient portion thereof, whether such amount exceeds or falls short of five rupees: | Provided that, when such instrument has been impounded only because it has been written in contravention of section 13 or section 14, the Collector may, if he thinks fit, remit the whole penalty prescribed by this section." }

/-- s. 40(1)(b) and proviso (for instruments within s. 40(1), i.e. excluding instruments chargeable
with a duty of one anna or half an anna only, bills of exchange, and promissory notes): the
penalties open to the Collector are five rupees, or if he thinks fit a *positive* discretionary
amount (`1 ≤ penalty ≤ 10 * deficiency`, whether above or below five rupees); whole remission
(`penalty = 0`) is expressly authorized by the s. 40(1)(b) proviso only when the instrument was
impounded solely because it was written in contravention of s. 13 or s. 14
(`onlyFormViolation = true`). -/
def s40PenaltyPermitted (unitsPerRupee deficiency : Nat) (onlyFormViolation : Bool)
    (penalty : Nat) : Prop :=
  penalty = 5 * unitsPerRupee
    ∨ (1 ≤ penalty ∧ penalty ≤ 10 * deficiency)
    ∨ (onlyFormViolation = true ∧ penalty = 0)

/-- **s. 35(a) vs s. 40(1)(b):** the fixed penalty exacted in court is always one the Collector
could have chosen — the Collector's range is never narrower. -/
theorem s35a_penalty_within_collector_range (unitsPerRupee deficiency : Nat)
    (onlyFormViolation : Bool) :
    s40PenaltyPermitted unitsPerRupee deficiency onlyFormViolation
      (s35aPenalty unitsPerRupee deficiency) := by
  unfold s40PenaltyPermitted s35aPenalty
  by_cases h : 5 * unitsPerRupee < 10 * deficiency
  · rw [if_pos h]
    exact Or.inr (Or.inl ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h, Nat.le_refl _⟩)
  · rw [if_neg h]
    exact Or.inl rfl

/-- **s. 40(1)(b):** unlike the court, the Collector may impose a positive penalty smaller than
five rupees (e.g. one unit, whenever there is a positive deficiency). -/
theorem s40_collector_may_go_below_five_rupees (unitsPerRupee deficiency : Nat)
    (onlyFormViolation : Bool) (hdef : 0 < deficiency) :
    s40PenaltyPermitted unitsPerRupee deficiency onlyFormViolation 1 := by
  refine Or.inr (Or.inl ⟨Nat.le_refl 1, ?_⟩)
  exact Nat.le_trans (by decide : 1 ≤ 10 * 1) (Nat.mul_le_mul_left 10 hdef)

/-- **s. 40(1)(b) proviso:** where the instrument was impounded solely for contravening s. 13 or
s. 14, the Collector may remit the whole penalty (`0`). -/
theorem s40_proviso_allows_whole_remission (unitsPerRupee deficiency : Nat) :
    s40PenaltyPermitted unitsPerRupee deficiency true 0 :=
  Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- **s. 40(1)(b) without the proviso:** outside a s. 13/14 form-only impounding (and for any
positive currency scale `0 < unitsPerRupee`), the Collector cannot remit the penalty to zero under
s. 40(1)(b). -/
theorem s40_no_zero_penalty_without_proviso (unitsPerRupee deficiency : Nat)
    (hu : 0 < unitsPerRupee) :
    ¬ s40PenaltyPermitted unitsPerRupee deficiency false 0 := by
  intro h
  cases h with
  | inl h5 =>
    have hpos : 0 < 5 * unitsPerRupee :=
      Nat.lt_of_lt_of_le (by decide : 0 < 5 * 1) (Nat.mul_le_mul_left 5 hu)
    rw [← h5] at hpos
    exact Nat.lt_irrefl 0 hpos
  | inr hrest =>
    cases hrest with
    | inl hpos => exact Nat.not_succ_le_zero 0 hpos.1
    | inr hprov => exact Bool.noConfusion hprov.1

/-- **s. 40(1)(b):** the Collector can never exceed the greater of five rupees and ten times the
deficiency, i.e. the s. 35(a) penalty. -/
theorem s40_collector_never_above_court_penalty (unitsPerRupee deficiency : Nat)
    (onlyFormViolation : Bool) (penalty : Nat)
    (h : s40PenaltyPermitted unitsPerRupee deficiency onlyFormViolation penalty) :
    penalty ≤ s35aPenalty unitsPerRupee deficiency := by
  cases h with
  | inl e => rw [e]; exact s35a_penalty_ge_five_rupees unitsPerRupee deficiency
  | inr hrest =>
    cases hrest with
    | inl hpos => exact Nat.le_trans hpos.2 (s35a_penalty_ge_tenfold unitsPerRupee deficiency)
    | inr hrem => rw [hrem.2]; exact Nat.zero_le _

/-! ### Time windows: ss. 41, 45, 50, 52, 54, 55 -/

def stamp41VoluntaryText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 41"
    pdfFile := stampPdf
    pdfPage := 23
    verbatim := "is produced by any person of his own motion before the Collector within one year from the date of its execution or first execution," }

def stamp45RefundText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 45(1)–(2)"
    pdfFile := stampPdf
    pdfPage := 24
    verbatim := "upon application in writing made within one year from the date of the payment, refund such penalty wholly or in part. | may, upon application in writing made within three months of the order charging the same, refund the excess." }

def stamp50WindowsText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 50(1)–(3)"
    pdfFile := stampPdf
    pdfPage := 27
    verbatim := "(1) in the cases mentioned in clause (d) (5), within two months of the date of the instrument: | (2) in the case of a stamped paper on which no instrument has been executed by any of the parties thereto, within six months after the stamp has been spoiled: | (3) in the case of a stamped paper in which an instrument has been executed by any of the parties thereto, within six months after the date of the instrument, or, if it is not dated, within six months after the execution thereof by the person by whom it was first or alone executed:" }

def stamp52MisusedText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 52"
    pdfFile := stampPdf
    pdfPage := 28
    verbatim := "the Collector may, on application made within six months after the date of the instrument, or, if it is not dated, within six months after the execution thereof by the person by whom it was first or alone executed," }

def stamp54NotRequiredText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 54 and proviso"
    pdfFile := stampPdf
    pdfPage := 28
    verbatim := "the Collector shall repay to such person the value of such stamp or stamps in money, deducting one anna for each rupee or portion of a rupee, | that they were so purchased within the period of six months next preceding the date on which they were so delivered: | Provided that, where the person is a licensed vendor of stamps, the Collector may, if he thinks fit, make the repayment of the sum actually paid by the vendor without any such deduction as aforesaid." }

def stamp55DebentureText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 55"
    pdfFile := stampPdf
    pdfPage := 28
    verbatim := "the Collector shall, upon application made within one month, repay to the person issuing such debenture, the value of the stamp on the original or new debenture, whichever shall be less:" }

inductive StampWindow where
  /-- s. 41: voluntary production of an instrument unduly stamped by accident -/
  | voluntaryProduction
  /-- s. 45(1): application to refund a penalty -/
  | penaltyRefund
  /-- s. 45(2): application to refund excess duty -/
  | excessDutyRefund
  /-- s. 50(1): spoiled stamp under s. 49(d)(5) specifically — an executed instrument that totally
  fails of its intended purpose *by reason of the refusal of any person to act under it, refusal to
  advance money intended to be secured thereby, or refusal or non-acceptance of an office granted
  thereby* — within two months of the date of the instrument (subject to the s. 50 provisos). -/
  | spoiledFailedPurpose
  /-- s. 50(2): spoiled stamped paper on which no instrument has been executed by any party —
  within six months after the stamp has been spoiled (subject to the s. 50 provisos). -/
  | spoiledUnexecuted
  /-- s. 50(3): spoiled stamped paper on which an instrument has been executed by any party (other
  than s. 49(d)(5)) — within six months after the date of the instrument, or, if undated, after
  first/sole execution (subject to the s. 50 provisos). -/
  | spoiledExecuted
  /-- s. 52: misused stamp -/
  | misused
  /-- s. 54(c): stamps not required for use, counted back from delivery to purchase -/
  | notRequired
  /-- s. 55: renewal of a debenture -/
  | debentureRenewal
  deriving DecidableEq, Repr

/-- The baseline period the Act allows in each case, in the Act's own unit. For s. 50(1)–(3), each
baseline window runs from its statutory trigger (date of instrument; date stamp spoiled; date of
instrument or, if undated, first/sole execution) and is subject to the two statutory exceptions in
the s. 50 provisos: (a) where the spoiled instrument was for sufficient reasons sent out of
Pakistan (six months after receipt back in Pakistan), and (b) where from unavoidable circumstances
an instrument for which another instrument was substituted cannot be surrendered within the
aforesaid period (six months after execution of the substituted instrument). -/
def stampWindow : StampWindow → Period
  | .voluntaryProduction => { amount := 1, unit := .years }
  | .penaltyRefund => { amount := 1, unit := .years }
  | .excessDutyRefund => { amount := 3, unit := .months }
  | .spoiledFailedPurpose => { amount := 2, unit := .months }
  | .spoiledUnexecuted => { amount := 6, unit := .months }
  | .spoiledExecuted => { amount := 6, unit := .months }
  | .misused => { amount := 6, unit := .months }
  | .notRequired => { amount := 6, unit := .months }
  | .debentureRenewal => { amount := 1, unit := .months }

/-- **s. 50(1)–(3) baseline windows:** each spoiled-stamp window is six months (from spoiling if
unexecuted, or from date/execution if executed) except the s. 49(d)(5) refusal-caused total
failure case, which is two months from the date of the instrument (all subject to the s. 50
provisos (a) and (b) for instruments sent out of Pakistan or unavoidably delayed substitutions). -/
theorem s50_windows :
    stampWindow .spoiledFailedPurpose = { amount := 2, unit := .months } ∧
    stampWindow .spoiledUnexecuted = { amount := 6, unit := .months } ∧
    stampWindow .spoiledExecuted = { amount := 6, unit := .months } := by
  decide

/-- Under the s. 50 baseline windows (absent the s. 50(a)–(b) proviso exceptions), an application in
the third month is in time for an ordinary executed spoiled stamp (s. 50(3)) but out of time in the
s. 49(d)(5) refusal-based failure-of-purpose case (s. 50(1)). -/
theorem s50_third_month_example :
    (stampWindow .spoiledExecuted).covers 3 = true ∧
    (stampWindow .spoiledFailedPurpose).covers 3 = false ∧
    (stampWindow .spoiledFailedPurpose).covers 2 = true := by
  decide

/-- **s. 45:** a penalty refund may be sought for a year, an excess-duty refund only for three
months. -/
theorem s45_windows :
    stampWindow .penaltyRefund = { amount := 1, unit := .years } ∧
    stampWindow .excessDutyRefund = { amount := 3, unit := .months } := by
  decide

/-- Every month-denominated window in ss. 45–55 is at most six months. -/
theorem stamp_month_windows_le_six (w : StampWindow)
    (h : (stampWindow w).unit = .months) : (stampWindow w).amount ≤ 6 := by
  cases w <;> first | decide | exact absurd h (by decide)

/-! ### Sections 53(c), 54, 55 — repayment in money -/

def stamp53DeductionText : StatutoryText :=
  { act := "Stamp Act, 1899 (II of 1899)"
    citation := "Section 53(c)"
    pdfFile := stampPdf
    pdfPage := 28
    verbatim := "at his discretion, the same value in money, deducting one anna for each rupee or fraction of a rupee." }

/-- ss. 53(c), 54: the standard deduction, in annas, on a money repayment — one anna for each
rupee *or fraction (portion) of a rupee* of the stamp value. Under the **s. 54 proviso**, where
the applicant is a licensed vendor of stamps, the Collector has discretion to repay the sum
actually paid by the vendor in full without any such deduction. -/
def stampRepaymentDeductionAnnas (wholeRupees : Nat) (hasFractionOfRupee : Bool) : Nat :=
  match hasFractionOfRupee with
  | true => wholeRupees + 1
  | false => wholeRupees

/-- **ss. 53(c), 54:** where the standard one-anna deduction applies (i.e. outside the s. 54
proviso's licensed-vendor full-repayment discretion), a fraction of a rupee is charged as a whole
rupee. -/
theorem stamp_deduction_fraction_counts_as_rupee (wholeRupees : Nat) :
    stampRepaymentDeductionAnnas wholeRupees true =
      stampRepaymentDeductionAnnas (wholeRupees + 1) false :=
  rfl

theorem stamp_deduction_examples :
    stampRepaymentDeductionAnnas 10 false = 10 ∧ stampRepaymentDeductionAnnas 10 true = 11 := by
  decide

/-- s. 55: on renewal of a debenture, the value of the stamp on the original or the new
debenture, whichever is less, is repaid. -/
def s55Repayment (originalStamp newStamp : Nat) : Nat :=
  min originalStamp newStamp

theorem s55_repayment_le_both (originalStamp newStamp : Nat) :
    s55Repayment originalStamp newStamp ≤ originalStamp ∧
    s55Repayment originalStamp newStamp ≤ newStamp :=
  ⟨z_min_le_left _ _, z_min_le_right _ _⟩

/-! ## Part V. Court-Fees Act, 1870 -/

/-! ### Section 7 — statutory valuation multipliers -/

def courtFees7AnnuityText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Section 7, paragraph ii"
    pdfFile := courtFeesPdf
    pdfPage := 5
    verbatim := "according to the value of the subject-matter of the suit, and such value shall be deemed to be ten times the amount claimed to be payable for one year :" }

def courtFees7PermanentText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Section 7, paragraph v(a)"
    pdfFile := courtFeesPdf
    pdfPage := 6
    verbatim := "ten times the revenue so payable :" }

def courtFees7TemporaryText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Section 7, paragraphs v(b), v(c) and vii"
    pdfFile := courtFeesPdf
    pdfPage := 7
    verbatim := "five times the revenue so payable : | fifteen times, such net profits : | In suits for the interest of an assignee of land-revenue fifteen times his nett profits as such for the year next before the date of presenting the plaint :" }

inductive S7Basis where
  /-- para ii: maintenance, annuities, other periodical sums (annual amount claimed) -/
  | maintenanceOrAnnuity
  /-- para v(a): land paying permanently settled revenue (annual revenue) -/
  | landPermanentlySettled
  /-- para v(b): land paying revenue settled but not permanently (annual revenue) -/
  | landTemporarilySettled
  /-- para v(c): land paying no such revenue, with net profits in the preceding year -/
  | landRevenueFree
  /-- para vii: interest of an assignee of land-revenue (net profits of the preceding year) -/
  | assigneeOfLandRevenue
  deriving DecidableEq, Repr

def s7Multiplier : S7Basis → Nat
  | .maintenanceOrAnnuity => 10
  | .landPermanentlySettled => 10
  | .landTemporarilySettled => 5
  | .landRevenueFree => 15
  | .assigneeOfLandRevenue => 15

/-- s. 7: the deemed value of the subject-matter, from the relevant annual figure. -/
def s7DeemedValue (b : S7Basis) (annualAmount : Nat) : Nat :=
  s7Multiplier b * annualAmount

/-- **s. 7:** every statutory multiplier lies between five and fifteen. -/
theorem s7_multiplier_bounds (b : S7Basis) : 5 ≤ s7Multiplier b ∧ s7Multiplier b ≤ 15 := by
  cases b <;> decide

/-- **s. 7 v(a) vs v(b):** the same revenue is worth twice as much for fee purposes when
permanently settled. -/
theorem s7_permanent_twice_temporary (revenue : Nat) :
    s7DeemedValue .landPermanentlySettled revenue =
      2 * s7DeemedValue .landTemporarilySettled revenue :=
  z_mul_assoc 2 5 revenue

/-- **A suit for an annuity under the Court-Fees Act vs a perpetuity under the Stamp Act:**
ten years' purchase for the court-fee (s. 7 ii), twenty for stamp duty (Stamp Act s. 25(b)). -/
theorem annuity_court_fee_value_half_of_stamp_value (annual : Nat) :
    2 * s7DeemedValue .maintenanceOrAnnuity annual =
      s25DeemedAmount annual .perpetualOrIndefinite := by
  change 2 * (10 * annual) = annual * 20
  rw [← z_mul_assoc, Nat.mul_comm]

theorem s7_examples :
    s7DeemedValue .maintenanceOrAnnuity 1200 = 12000 ∧
    s7DeemedValue .landTemporarilySettled 300 = 1500 ∧
    s7DeemedValue .landRevenueFree 400 = 6000 := by
  decide

/-! ### Schedule I, Article 1 — the ad valorem scale

The scale is cumulative: each row adds its fee for every unit (or part of a unit) of value lying
in that row's band, on top of the fee for the bands below. -/

def courtFeesScaleLowerText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Schedule I, Article 1 (rows up to thirty thousand rupees)"
    pdfFile := courtFeesPdf
    pdfPage := 20
    verbatim := "When the amount or value of the subject-matter in dispute does not exceed five rupees. | Six annas. | When such amount or value exceeds five rupees, for every five rupees, or part thereof, in excess of five rupees, up to one hundred rupees. | When such amount or value exceeds one hundred rupees, for every ten rupees, or part thereof, in excess of one hundred rupees, up to one thousand rupees. | Twelve annas. | When such amount or value exceeds one thousand rupees, for every one hundred rupees, or part thereof in excess of one thousand rupees, up to five thousand rupees. | Five rupees. | When such amount or value exceeds five thousand rupees, for every two hundred and fifty rupees, or part thereof, in excess of five thousand rupees, up to ten thousand rupees. | Ten rupees. | When such amount or value exceeds ten thousand rupees, for every five hundred rupees, or part thereof, in excess of ten thousand rupees, up to twenty thousand rupees | Fifteen rupees. | When such amount or value exceeds twenty thousand rupees, for every one thousand rupees, or part thereof, in excess of twenty thousand rupees, up to thirty thousand rupees. | Twenty rupees." }

def courtFeesScaleUpperText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Schedule I, Article 1 (rows above thirty thousand rupees, and proviso)"
    pdfFile := courtFeesPdf
    pdfPage := 21
    verbatim := "When such amount or value exceeds thirty thousand rupees, for every two thousand rupees, or part thereof, in excess of thirty thousand rupees, up to fifty thousand rupees. | Twenty rupees. | When such amount or value exceeds fifty thousand rupees, for every five thousand rupees, or part thereof, in excess of fifty thousand rupees: | Twenty five rupees. | Provided that the maximum fee leviable on a plaint or memorandum of appeal shall be three thousand rupees." }

/-- Pre-decimal coinage: sixteen annas to the rupee. **Not printed in the PDF** — it is the unit
conversion needed to add the scale's anna rows to its rupee rows. -/
def annasPerRupee : Nat := 16

/-- Number of units of `d`, counting a part of a unit as a whole one. -/
def ceilDiv (n d : Nat) : Nat :=
  (n + (d - 1)) / d

/-- Chargeable units in one row of the scale: "for every `step` rupees, or part thereof, in
excess of `lo` rupees, up to `hi` rupees". -/
def slabUnits (value lo hi step : Nat) : Nat :=
  ceilDiv (min value hi - lo) step

/-- Schedule I, Article 1, before the proviso: the fee in annas on a plaint or memorandum of
appeal whose subject-matter is worth `value` rupees. -/
def scheduleIUncappedAnnas (value : Nat) : Nat :=
  6 + 6 * slabUnits value 5 100 5 + 12 * slabUnits value 100 1000 10
    + annasPerRupee *
      (5 * slabUnits value 1000 5000 100 + 10 * slabUnits value 5000 10000 250
        + 15 * slabUnits value 10000 20000 500 + 20 * slabUnits value 20000 30000 1000
        + 20 * slabUnits value 30000 50000 2000 + 25 * ceilDiv (value - 50000) 5000)

/-- Schedule I, Article 1, proviso: the maximum fee, three thousand rupees, in annas. -/
def scheduleIMaxFeeAnnas : Nat :=
  annasPerRupee * 3000

/-- Schedule I, Article 1 with its proviso: the fee in annas. -/
def scheduleIFeeAnnas (value : Nat) : Nat :=
  min (scheduleIUncappedAnnas value) scheduleIMaxFeeAnnas

private theorem ceilDiv_mono {a b : Nat} (d : Nat) (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d :=
  z_div_le_div_right d (Nat.add_le_add_right h (d - 1))

private theorem slabUnits_mono {v w : Nat} (lo hi step : Nat) (h : v ≤ w) :
    slabUnits v lo hi step ≤ slabUnits w lo hi step :=
  ceilDiv_mono step (Nat.sub_le_sub_right (z_min_mono hi h) lo)

/-- The scale before the proviso never falls as the value rises. -/
theorem scheduleIUncapped_mono {v w : Nat} (h : v ≤ w) :
    scheduleIUncappedAnnas v ≤ scheduleIUncappedAnnas w :=
  Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (slabUnits_mono 5 100 5 h)) 6)
      (Nat.mul_le_mul_left 12 (slabUnits_mono 100 1000 10 h)))
    (Nat.mul_le_mul_left annasPerRupee
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add
                (Nat.mul_le_mul_left 5 (slabUnits_mono 1000 5000 100 h))
                (Nat.mul_le_mul_left 10 (slabUnits_mono 5000 10000 250 h)))
              (Nat.mul_le_mul_left 15 (slabUnits_mono 10000 20000 500 h)))
            (Nat.mul_le_mul_left 20 (slabUnits_mono 20000 30000 1000 h)))
          (Nat.mul_le_mul_left 20 (slabUnits_mono 30000 50000 2000 h)))
        (Nat.mul_le_mul_left 25 (ceilDiv_mono 5000 (Nat.sub_le_sub_right h 50000)))))

/-- **Schedule I, Article 1:** a more valuable suit never pays a lower fee. -/
theorem scheduleIFee_mono {v w : Nat} (h : v ≤ w) : scheduleIFeeAnnas v ≤ scheduleIFeeAnnas w :=
  z_min_mono scheduleIMaxFeeAnnas (scheduleIUncapped_mono h)

/-- **Schedule I, Article 1, proviso (base fee):** the Schedule I Article 1 base fee on a plaint
or memorandum of appeal never exceeds three thousand rupees (before any s. 35A variation of rates,
whose interaction with this proviso the Act does not explicitly state). -/
theorem scheduleIFee_le_three_thousand_rupees (value : Nat) :
    scheduleIFeeAnnas value ≤ annasPerRupee * 3000 :=
  z_min_le_right _ _

/-- **The scale at each of its own break-points** (fee in annas; `annasPerRupee * r` is `r`
rupees): 6 annas up to Rs. 5; Rs. 7-8-0 at Rs. 100; Rs. 75 at Rs. 1,000; Rs. 275 at Rs. 5,000;
Rs. 475 at Rs. 10,000; Rs. 775 at Rs. 20,000; Rs. 975 at Rs. 30,000; Rs. 1,175 at Rs. 50,000. -/
theorem scheduleI_breakpoint_table :
    scheduleIFeeAnnas 0 = 6 ∧ scheduleIFeeAnnas 5 = 6 ∧ scheduleIFeeAnnas 6 = 12 ∧
    scheduleIFeeAnnas 100 = 120 ∧
    scheduleIFeeAnnas 1000 = annasPerRupee * 75 ∧
    scheduleIFeeAnnas 5000 = annasPerRupee * 275 ∧
    scheduleIFeeAnnas 10000 = annasPerRupee * 475 ∧
    scheduleIFeeAnnas 20000 = annasPerRupee * 775 ∧
    scheduleIFeeAnnas 30000 = annasPerRupee * 975 ∧
    scheduleIFeeAnnas 50000 = annasPerRupee * 1175 := by
  decide +kernel

/-- **"Or part thereof":** one rupee over a break-point costs a whole further unit. -/
theorem scheduleI_part_of_a_unit_counts :
    scheduleIFeeAnnas 1001 = annasPerRupee * 80 ∧ scheduleIFeeAnnas 1100 = annasPerRupee * 80 ∧
    scheduleIFeeAnnas 1101 = annasPerRupee * 85 ∧
    scheduleIFeeAnnas 50001 = annasPerRupee * 1200 ∧
    scheduleIFeeAnnas 55000 = annasPerRupee * 1200 := by
  decide +kernel

/-- **The two lowest rows are a flat 7.5 per cent.** Six annas per five rupees and twelve annas
per ten rupees are each 7.5% of the unit (at sixteen annas to the rupee), so at every complete
unit up to Rs. 1,000 the fee is exactly 7.5% of the value: `200 × fee = 15 × value` in annas. -/
theorem scheduleI_seven_and_a_half_percent_up_to_1000 :
    (∀ k : Fin 20, 200 * scheduleIFeeAnnas (5 * (k.val + 1))
        = 15 * (annasPerRupee * (5 * (k.val + 1)))) ∧
    (∀ j : Fin 91, 200 * scheduleIFeeAnnas (100 + 10 * j.val)
        = 15 * (annasPerRupee * (100 + 10 * j.val))) := by
  decide +kernel

/-- **The scale is regressive.** Marginal rates per complete band, as rupees of fee per hundred
rupees of value: 5 (Rs. 1,000–5,000), 4 (–10,000), 3 (–20,000), 2 (–30,000), 1 (–50,000), and
one half above Rs. 50,000 (Rs. 25 per Rs. 5,000). -/
theorem scheduleI_marginal_rates :
    100 * (scheduleIFeeAnnas 5000 - scheduleIFeeAnnas 1000) = annasPerRupee * (5 * 4000) ∧
    100 * (scheduleIFeeAnnas 10000 - scheduleIFeeAnnas 5000) = annasPerRupee * (4 * 5000) ∧
    100 * (scheduleIFeeAnnas 20000 - scheduleIFeeAnnas 10000) = annasPerRupee * (3 * 10000) ∧
    100 * (scheduleIFeeAnnas 30000 - scheduleIFeeAnnas 20000) = annasPerRupee * (2 * 10000) ∧
    100 * (scheduleIFeeAnnas 50000 - scheduleIFeeAnnas 30000) = annasPerRupee * (1 * 20000) ∧
    200 * (scheduleIFeeAnnas 100000 - scheduleIFeeAnnas 50000) = annasPerRupee * (1 * 50000) := by
  decide +kernel

/-- **Where the proviso starts to bind.** At Rs. 410,000 the scale gives Rs. 2,975; one rupee more
reaches exactly Rs. 3,000; and Rs. 415,001 would be Rs. 3,025 but for the proviso. -/
theorem scheduleI_cap_threshold :
    scheduleIFeeAnnas 410000 = annasPerRupee * 2975 ∧
    scheduleIUncappedAnnas 410001 = annasPerRupee * 3000 ∧
    scheduleIUncappedAnnas 415001 = annasPerRupee * 3025 ∧
    scheduleIFeeAnnas 415001 = annasPerRupee * 3000 := by
  decide +kernel

/-- **Schedule I, Article 1, proviso (base fee), universally:** for every suit valued above
Rs. 410,000, the Schedule I Article 1 base fee is exactly the maximum of three thousand rupees,
whatever its value (before any s. 35A adjustment). -/
theorem scheduleI_flat_fee_above_410000 (value : Nat) (h : 410000 < value) :
    scheduleIFeeAnnas value = annasPerRupee * 3000 := by
  have h0 : scheduleIMaxFeeAnnas ≤ scheduleIUncappedAnnas 410001 := by decide +kernel
  have h1 : scheduleIMaxFeeAnnas ≤ scheduleIUncappedAnnas value :=
    Nat.le_trans h0 (scheduleIUncapped_mono h)
  change min (scheduleIUncappedAnnas value) scheduleIMaxFeeAnnas = scheduleIMaxFeeAnnas
  rw [Nat.min_def]
  by_cases hle : scheduleIUncappedAnnas value ≤ scheduleIMaxFeeAnnas
  · rw [if_pos hle]; exact Nat.le_antisymm hle h1
  · rw [if_neg hle]

/-! ### Section 35A — fifteen per cent down, fifteen per cent up -/

def courtFees35AText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Section 35A(1)–(2)"
    pdfFile := courtFeesPdf
    pdfPage := 19
    verbatim := "shall be reduced by fifteen per–centum where the value of the subject-matter exceeds two thousand rupees but does not exceed fifteen thousand rupees ; and shall be increased by fifteen per centum where the value of the subject-matter exceeds fifteen thousand rupees. | The amount of fee leviable after reduction of increase provided for in sub-section (1) shall be calculated to the nearest rupee or half rupee, whichever it may be." }

/-- s. 35A(1): 100 × the ad valorem fee on the institution of a suit after the variation of
rates, from the Schedule I `fee`. Up to Rs. 2,000 the fee is unchanged; above Rs. 2,000 and up to
Rs. 15,000 it is reduced by 15%; above Rs. 15,000 it is increased by 15%. The rounding of
s. 35A(2) ("nearest rupee or half rupee") is not applied, and the Act does not say how the
increase interacts with the three-thousand-rupee proviso. -/
def s35AFeeTimes100 (value fee : Nat) : Nat :=
  if value ≤ 2000 then 100 * fee
  else if value ≤ 15000 then 85 * fee
  else 115 * fee

theorem s35A_unchanged_up_to_2000 (value fee : Nat) (h : value ≤ 2000) :
    s35AFeeTimes100 value fee = 100 * fee := by
  unfold s35AFeeTimes100
  rw [if_pos h]

theorem s35A_reduced_band (value fee : Nat) (h1 : 2000 < value) (h2 : value ≤ 15000) :
    s35AFeeTimes100 value fee = 85 * fee := by
  unfold s35AFeeTimes100
  rw [if_neg (Nat.not_le_of_gt h1), if_pos h2]

theorem s35A_increased_band (value fee : Nat) (h : 15000 < value) :
    s35AFeeTimes100 value fee = 115 * fee := by
  unfold s35AFeeTimes100
  rw [if_neg (Nat.not_le_of_gt (Nat.lt_trans (by decide : 2000 < 15000) h)),
    if_neg (Nat.not_le_of_gt h)]

/-- **The Rs. 15,000 cliff (raw s. 35A(1) figures before s. 35A(2) rounding).** At Rs. 15,000 the
Schedule I base fee is Rs. 625 and s. 35A(1) gives a raw reduced value of Rs. 531.25 (before
s. 35A(2) rounding to the nearest rupee or half rupee); at Rs. 15,001 the Schedule I base fee is
Rs. 640 and s. 35A(1) gives a raw increased value of Rs. 736 (exact). One rupee of extra claim
costs more than Rs. 200 in extra fee. -/
theorem s35A_cliff_at_15000 :
    scheduleIFeeAnnas 15000 = annasPerRupee * 625 ∧
    s35AFeeTimes100 15000 625 = 53125 ∧
    scheduleIFeeAnnas 15001 = annasPerRupee * 640 ∧
    s35AFeeTimes100 15001 640 = 73600 ∧
    53125 + 100 * 200 < 73600 := by
  decide +kernel

/-- **The Rs. 2,000 notch runs the other way (raw s. 35A(1) figures before s. 35A(2) rounding):**
at Rs. 2,000 the fee is the full Rs. 125; at Rs. 2,001 the Schedule I base fee of Rs. 130 is
reduced under s. 35A(1) to the raw value of Rs. 110.50 (already an exact half-rupee before
s. 35A(2) rounding) — a larger claim, a smaller fee. -/
theorem s35A_notch_at_2000 :
    scheduleIFeeAnnas 2000 = annasPerRupee * 125 ∧
    s35AFeeTimes100 2000 125 = 12500 ∧
    scheduleIFeeAnnas 2001 = annasPerRupee * 130 ∧
    s35AFeeTimes100 2001 130 = 11050 := by
  decide +kernel

/-! ### Schedule I, Articles 2, 4, 5 and section 14 — half fees and the review refund -/

def courtFeesHalfFeeText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Schedule I, Articles 2, 4 and 5"
    pdfFile := courtFeesPdf
    pdfPage := 21
    verbatim := "A fee of one-half the amount prescribed in the foregoing scale. | Application for review of judgment, if presented on or after the ninetieth day from the date of the decree. | The fee leviable on the plaint or memorandum of appeal. | Application for review of judgment, if presented before the ninetieth day from the date of the decree. | One-half of the fee leviable on the plaint or memorandum of appeal." }

def courtFees14RefundText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Section 14"
    pdfFile := courtFeesPdf
    pdfPage := 10
    verbatim := "Where an application for a review of judgment is presented on or after the ninetieth day from the date of the decree, the Court, unless the delay was caused by the applicant’s laches, may, in its discretion, grant him a certificate authorizing him to receive back from the Collector so much of the fee paid on the application as exceeds the fee which would have been payable had it been presented before such day." }

/-- Schedule I, Articles 4 and 5: **twice** the fee on an application for review presented on day
`day` from the date of the decree — one-half of the plaint fee before the ninetieth day, the full
plaint fee on or after it. (Doubled to avoid halving an odd number of annas.) -/
def reviewFeeTwice (plaintFee day : Nat) : Nat :=
  if day < 90 then plaintFee else 2 * plaintFee

/-- s. 14: **twice** the largest refund the Court may certify on a review application presented
on day `day` — the excess over the fee payable had it been presented before the ninetieth day. -/
def s14RefundTwice (plaintFee day : Nat) : Nat :=
  reviewFeeTwice plaintFee day - plaintFee

/-- **s. 14:** a late review application (not delayed by the applicant's laches) can recover
exactly half the plaint fee — the whole surcharge for lateness. -/
theorem s14_refund_is_half_plaint_fee (plaintFee day : Nat) (h : 90 ≤ day) :
    s14RefundTwice plaintFee day = plaintFee := by
  unfold s14RefundTwice reviewFeeTwice
  rw [if_neg (Nat.not_lt_of_le h), Nat.two_mul]
  exact z_add_sub_cancel plaintFee plaintFee

/-- **s. 14:** nothing is refundable on an application presented before the ninetieth day. -/
theorem s14_no_refund_before_ninetieth_day (plaintFee day : Nat) (h : day < 90) :
    s14RefundTwice plaintFee day = 0 := by
  unfold s14RefundTwice reviewFeeTwice
  rw [if_pos h]
  exact Nat.sub_self plaintFee

theorem review_fee_boundary :
    reviewFeeTwice 1000 89 = 1000 ∧ reviewFeeTwice 1000 90 = 2000 := by
  decide

/-! ### Section 13 — refund on remand -/

def courtFees13RefundText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Section 13 and proviso"
    pdfFile := courtFeesPdf
    pdfPage := 10
    verbatim := "the Appellate Court shall grant to the appellant a certificate, authorizing him to receive back from the Collector the full amount of fee paid on the memorandum of appeal : | Provided that if, in the case of a remand in appeal, the order of remand shall not cover the whole of the subject-matter of the suit, the certificate so granted shall not authorize the appellant to receive back more than so much fee as would have been originally payable on the part or parts of such subject-matter in respect whereof the suit has been remanded." }

/-- s. 13: the refund of the fee paid on the memorandum of appeal — conditional on statutory
s. 13 eligibility (an appeal or plaint rejected by the lower Court on any CPC, 1908 ground is
ordered to be received, or a suit is remanded in appeal on any ground in Order XLI, rule 23 of the
First Schedule to the CPC for a second decision by the lower Court) — is the full amount, or,
where a remand does not cover the whole subject-matter, no more than the fee originally payable on
the remanded part. -/
def s13Refund (feePaid : Nat) (remandCoversWhole : Bool) (feeOnRemandedPart : Nat) : Nat :=
  match remandCoversWhole with
  | true => feePaid
  | false => min feePaid feeOnRemandedPart

/-- **s. 13:** conditional on statutory s. 13 eligibility (a rejected plaint/appeal under the CPC
ordered to be received, or a remand on Order XLI, rule 23 grounds) covering the whole
subject-matter, the certificate authorizes refund of the full fee paid on the memorandum of
appeal. -/
theorem s13_full_refund_on_whole_remand (feePaid feeOnRemandedPart : Nat) :
    s13Refund feePaid true feeOnRemandedPart = feePaid :=
  rfl

/-- **s. 13 proviso:** conditional on statutory s. 13 eligibility, where the remand covers only
part of the subject-matter, the refundable amount is capped by both the fee paid and the fee
originally payable on the remanded part. -/
theorem s13_partial_remand_capped (feePaid feeOnRemandedPart : Nat) :
    s13Refund feePaid false feeOnRemandedPart ≤ feeOnRemandedPart ∧
    s13Refund feePaid false feeOnRemandedPart ≤ feePaid :=
  ⟨z_min_le_right _ _, z_min_le_left _ _⟩

/-! ### Section 19(viii) and Schedule I, Article 11 — probate and letters of administration -/

def courtFees19ExemptionText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Section 19, clause viii"
    pdfFile := courtFeesPdf
    pdfPage := 11
    verbatim := "where the amount or value of the property in respect of which the probate or letters or certificate shall be granted does not exceed one thousand rupees." }

def courtFeesProbateText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Schedule I, Article 11 and proviso"
    pdfFile := courtFeesPdf
    pdfPage := 23
    verbatim := "When the amount or value of the property in respect of which the grant of probate or letters is made exceeds one thousand rupees, but does not exceed ten thousand rupees. | Two per centum on such amount or value. | When such amount or value exceeds ten thousand rupees, but does not exceed fifty thousand rupees. | Two and one-half per centum on such amount or value. | When such amount or value exceeds fifty thousand rupees | Three per centum on such amount or value. | Provided that when, after the grant of a certificate under the Succession Act, 1925(XXXIX of 1925), or under the Regulation of the Sind Code, No. VIII of 1827, in respect of any property included in an estate, a grant of probate or letters of administration is made in respect of the same estate, the fee payable in respect of the latter grant shall be reduced by the amount of the fee paid in respect of the former grant." }

/-- s. 19(viii) and Schedule I, Article 11: 1000 × the **gross Schedule I, Article 11 fee** on
probate or letters of administration for property worth `value` rupees — nil up to Rs. 1,000;
2% up to Rs. 10,000; 2½% up to Rs. 50,000; 3% above. Each rate applies to the *whole* amount or
value. Net duty payable is further subject to: (i) mandatory credit under the **Article 11
proviso** for any fee already paid on an earlier certificate under the Succession Act, 1925
(XXXIX of 1925) or the Sind Code Regulation No. VIII of 1827 for property in the same estate; and
(ii) **s. 19C**, which bars any repeat fee when full duty has been paid on a prior grant for the
whole estate (and deducts duty paid on a prior partial grant). -/
def probateFeeTimes1000 (value : Nat) : Nat :=
  if value ≤ 1000 then 0
  else if value ≤ 10000 then 20 * value
  else if value ≤ 50000 then 25 * value
  else 30 * value

/-- **s. 19(viii):** an estate of up to one thousand rupees has a gross Article 11 fee of nil. -/
theorem probate_exempt_up_to_1000 (value : Nat) (h : value ≤ 1000) :
    probateFeeTimes1000 value = 0 := by
  unfold probateFeeTimes1000
  rw [if_pos h]

/-- **Schedule I, Article 11 (gross rate):** above fifty thousand rupees the gross Article 11 fee
is three per cent of the whole (before any Article 11 proviso credit or s. 19C relief). -/
theorem probate_three_percent_above_50000 (value : Nat) (h : 50000 < value) :
    probateFeeTimes1000 value = 30 * value := by
  unfold probateFeeTimes1000
  rw [if_neg (Nat.not_le_of_gt (Nat.lt_trans (by decide : 1000 < 50000) h)),
    if_neg (Nat.not_le_of_gt (Nat.lt_trans (by decide : 10000 < 50000) h)),
    if_neg (Nat.not_le_of_gt h)]

/-- The gross Article 11 fee at and just over each threshold (× 1000): Rs. 0 / Rs. 20.02;
Rs. 200 / Rs. 250.025; Rs. 1,250 / Rs. 1,500.03. -/
theorem probate_fee_thresholds :
    probateFeeTimes1000 1000 = 0 ∧ probateFeeTimes1000 1001 = 20020 ∧
    probateFeeTimes1000 10000 = 200000 ∧ probateFeeTimes1000 10001 = 250025 ∧
    probateFeeTimes1000 50000 = 1250000 ∧ probateFeeTimes1000 50001 = 1500030 := by
  decide

/-- **Whole-amount gross Article 11 rates create notches:** because each rate applies to the whole
value (absent prior-grant credits under the Article 11 proviso or s. 19C), an estate of Rs. 50,001
is left with less after the gross fee than an estate of Rs. 50,000 (and likewise at Rs. 10,001 and
Rs. 1,001). -/
theorem probate_notches :
    1000 * 50001 - probateFeeTimes1000 50001 < 1000 * 50000 - probateFeeTimes1000 50000 ∧
    1000 * 10001 - probateFeeTimes1000 10001 < 1000 * 10000 - probateFeeTimes1000 10000 ∧
    1000 * 1001 - probateFeeTimes1000 1001 < 1000 * 1000 - probateFeeTimes1000 1000 := by
  decide

/-! ### Sections 19E and 19G — under-paid probate fees -/

def courtFees19EText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Section 19E and proviso"
    pdfFile := courtFeesPdf
    pdfPage := 14
    verbatim := "on payment of the full court-fee which ought to have been originally paid thereon in respect of such value and of the further penalty, if the probate or letters is or are produced within one year from the date of grant, of five times, or, if it or they is or are produced after one year from such date, of twenty times, such proper court-fee, without any deduction of the court-fee originally paid on such probate or letters : | Provided that, if the application be made within six months after the ascertainment of the true value of the estate and the discovery that too low a court-fee was at first paid on the probate or letters, | the said Authority may remit the said penalty and cause the probate or letters to be duly stamped on payment only of the sum wanting to make up the fee which should have been at first paid thereon." }

/-- s. 19E: the further penalty — five times the proper court-fee if the probate is produced
within one year from the grant, twenty times if after. -/
def s19EPenalty (properFee : Nat) (producedWithinOneYear : Bool) : Nat :=
  match producedWithinOneYear with
  | true => 5 * properFee
  | false => 20 * properFee

/-- s. 19E: total payable — the full proper fee *without deduction of the fee originally paid*,
plus the penalty. -/
def s19ETotal (properFee : Nat) (producedWithinOneYear : Bool) : Nat :=
  properFee + s19EPenalty properFee producedWithinOneYear

/-- s. 19E proviso: where the penalty is remitted, only the sum wanting is payable. -/
def s19ERemittedPayment (properFee originallyPaid : Nat) : Nat :=
  properFee - originallyPaid

/-- **s. 19E:** producing the probate after a year quadruples the penalty. -/
theorem s19E_late_penalty_is_four_times_early (properFee : Nat) :
    s19EPenalty properFee false = 4 * s19EPenalty properFee true :=
  z_mul_assoc 4 5 properFee

/-- **s. 19E:** in all, six times the proper fee within the year, twenty-one times after. -/
theorem s19E_totals (properFee : Nat) :
    s19ETotal properFee true = 6 * properFee ∧ s19ETotal properFee false = 21 * properFee :=
  ⟨by
    change properFee + 5 * properFee = 6 * properFee
    rw [Nat.add_comm]
    exact (Nat.succ_mul 5 properFee).symm,
   by
    change properFee + 20 * properFee = 21 * properFee
    rw [Nat.add_comm]
    exact (Nat.succ_mul 20 properFee).symm⟩

/-- **s. 19E proviso:** remission never costs more than the un-remitted total. -/
theorem s19E_remission_le_total (properFee originallyPaid : Nat) (b : Bool) :
    s19ERemittedPayment properFee originallyPaid ≤ s19ETotal properFee b :=
  Nat.le_trans (Nat.sub_le properFee originallyPaid) (Nat.le_add_right properFee _)

def courtFees19GText : StatutoryText :=
  { act := "Court-Fees Act, 1870 (VII of 1870)"
    citation := "Section 19G"
    pdfFile := courtFeesPdf
    pdfPage := 14
    verbatim := "Where too low a court-fee has been paid on any probate or letters of administration in consequence of any mistake, or of its not being known at the time that some particular part of the estate belonged to the deceased, if any executor or administrator acting under such probate or letters does not, within six months | he shall forfeit the sum of one thousand rupees and also a further sum at the rate of ten rupees per cent. on the amount of the sum wanting to make up the proper court-fee." }

/-- s. 19G: 10 × the forfeiture (rupees) where too low a court-fee was paid on probate or letters
of administration *in consequence of a mistake or of its not being known at the time that some
particular part of the estate belonged to the deceased*, and an executor or administrator acting
under the grant fails within six months after discovery of the mistake or newly discovered effects
to apply to the Chief Controlling Revenue-authority and pay the sum wanting — one thousand rupees
plus ten per cent of the sum wanting. -/
def s19GForfeitureTimes10 (sumWanting : Nat) : Nat :=
  10 * 1000 + sumWanting

/-- **s. 19G:** whenever the s. 19G default occurs (failure within six months of discovering a
mistake or newly discovered effects to make up the underpayment), the forfeiture is never less
than one thousand rupees. -/
theorem s19G_forfeiture_at_least_1000 (sumWanting : Nat) :
    10 * 1000 ≤ s19GForfeitureTimes10 sumWanting :=
  Nat.le_add_right _ _

/-- Under s. 19G (mistake or newly discovered effects not made up within six months of discovery),
a sum wanting of Rs. 500 forfeits Rs. 1,050. -/
theorem s19G_example : s19GForfeitureTimes10 500 = 10 * 1050 := by
  decide

end Statutes.PartnershipsAndFees
