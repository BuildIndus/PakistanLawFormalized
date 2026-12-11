import Statutes.Source

/-! # Corporate, trade, investment and asset-declaration statutes
Eight federal statutes, every number checked against the official Pakistan Code PDF:

1. **Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)** — s. 1(2)
   (Balochistan: Reko Diq only), s. 3(3) (US$ 500 million floor, equity or debt, which the
   second proviso lets the Federal Government go below for recorded reasons), s. 3(7)–(8)
   (Schedules may be added to, never cut down), s. 3(13) proviso (Cabinet approval), ss. 12–13
   (ombudsman: three-year term, fifteen years' experience, 120 days, no suo moto), Second
   Schedule (commercial production date after a 10,000 dry-tonne invoice; fifteen-year zero
   rate then 1% of net smelter returns; dividend rate capped at 20% and frozen as at 20 March
   2022), Third Schedule (terms of 30, 10, 15, 3 and 30 years).
2. **Trade Dispute Resolution Act, 2022 (Act No. LVI of 2023)** — ss. 8–9 (five members; at
   least two private-sector and three public-sector; twenty years' experience; age 45–62),
   s. 13 (three years, one extension, out at 65), ss. 14(4), 16(2), 17 (30 / 60 / 90 days),
   s. 15(2)(a) (Rs. 500 million seed money), s. 19 (quorum of fifty per cent rounded up;
   casting vote), s. 26 proviso, ss. 33–34 (30 + 30 days; threshold routing), s. 35(4) (four
   months, never more than six), s. 41 (fifteen days), s. 50(2) (four months), s. 57 (three
   years / Rs. 5 million).
3. **Benami Transactions (Prohibition) Act, 2017 (V of 2017)** — ss. 6, 9, 29, 32 (three
   members; three years; age 62 / 65; no re-appointment), s. 20 (three months; approval within
   FIFTEEN days of impounding; thirty days after conclusion), s. 22(3)–(4) (NINETY days from
   the notice), s. 22(5) (reference within SIXTY days from the attachment), s. 24 (30 + 30
   days; order within one year), s. 27 (seven days), s. 44 (45 days, sufficient cause), s. 47
   (60 days, sufficient cause, two judges), s. 48(4) (six months), s. 49(2) (7 / 10 years),
   s. 51 (one to seven years and up to 25% of fair market value), s. 52 (six months to five
   years and up to 10%).
4. **Corporate Rehabilitation Act, 2018 (IX of 2018)** — s. 2(1)(q) (qualifying creditors:
   two-thirds of asset value), s. 5 (fifteen years), s. 6 (Rs. 100 million debt floor; five- and
   seven-year look-backs; 25% decree bar), s. 8 (21 / 3 / 15 / 30 days), s. 11 (3 / 14 days),
   s. 13 (two-thirds IN VALUE of each class), s. 14 (every class must accept or be unimpaired),
   ss. 16–18 (twelve-month clocks), s. 20 (60% losses; 75% fall; 9:1), s. 31 (fourteen days,
   condonable), s. 34 (six months / one year for insiders), s. 38(2) (at least one year
   excluded).
5. **Asaan Karobar Act, 2025 (XXXVIII of 2025)** — s. 4 (exclusions and carve-backs), s. 5
   (thirty days; grade-20 Head), s. 9(4) (unregistered RLCOs cease to be effective), s. 10
   (thirty days of public comment), s. 14 (Parliament for laws, Gazette for RLCOs), s. 16(1)
   and s. 25 (two years), s. 20(2) (Rs. 300,000).
6. **Assets Declaration Act, 2019** — s. 3 (declare by 30 June 2019; assets up to 30 June
   2018), s. 5 (150% of FBR or DC value; market price not below cost), Schedule (1.5% / 6% /
   4% / 2% / 4%; default surcharge 10% / 20% / 30% / 40% by quarter to 30 June 2020), s. 8(a)
   proviso (two points more), s. 11 (exclusions), s. 18 (revision).
7. **Voluntary Declaration of Domestic Assets Act, 2018** — ss. 5–6 (acquired before 10 April
   2018; declared 10 April to 30 June 2018), s. 7 (2% / 5%), s. 10 (Rs. 400 per square foot;
   Rs. 4,000 per gram of gold; vehicles less 10% a year for at most five years), s. 11(2).
8. **Foreign Assets (Declaration and Repatriation) Act, 2018** — s. 2(1)(d), s. 4 (citizens
   only), ss. 5–6, s. 7 (5% / 3% / 2% / 2%), s. 13(2).

Points where the PDFs differ from what a summary might lead one to expect:

* **Benami Act:** the reference to the Adjudicating Authority under s. 22(5) is due within sixty
  days from the attachment. The Act's only fifteen-day period is in s. 20(2) (approval of
  impounding). The ninety days of s. 22(3) run from the notice, not from the attachment.
* **Asaan Karobar Act:** there is no deemed-approval rule for applications, no appeal period
  and no council; the Schedule of exemptions is printed without entries.
* **Assets Declaration Act, 2019:** bearer prize bonds are not a rate class — s. 11(e) excludes
  them; the date printed at the head of the Act (1 July 2019) is the day after the last day for
  declaring under s. 3; s. 13(2) is printed as an unfinished sentence and is not modelled.
* **Foreign Investment Act:** s. 13(5) opens "Without limiting sub-section (5)"; in the Third
  Schedule, item 3, and in sub-clause (1A) the figure fifteen is printed as a capital I and a 5.
* **Trade Dispute Resolution Act:** s. 19(3) reckons the quorum on "the members present";
  several cross-references are one or two sections out (s. 33(1)(b) sends a dispute to the
  commercial bench "pursuant to section 52", where references to a commercial bench are in
  s. 50); the Act has no clause on late appeals.
* **Corporate Rehabilitation Act:** s. 13 has no test by number of creditors; s. 14 has no
  power to confirm over a dissenting impaired class; the three grounds of s. 17(1) are joined
  by "and"; s. 20(1)(g)(iii) is printed as a current ratio "deteriorated beyond 5:l" and is not
  modelled; the stay under s. 12 has no fixed term.

Periods of days are counted on a line of day numbers; periods of months and years are reckoned
on calendar dates by the corresponding-day convention stated at `withinMonthsAfter`. Both are
modelling choices, not statutory text.

Every formalized rule sits beside its verbatim `StatutoryText`. All hand-written theorems are
kernel-checked with zero axioms. -/

namespace Statutes.CorporateAndInvestment

private def fippaPdf : String :=
  "pdfs/administrator07bf5c69a91f18474d286f256c2b7ff3-c1cd37e62f09.pdf"

private def tdraPdf : String :=
  "pdfs/administrator2e90f25e30cb8022a630971b31f885de-2fb8807039fe.pdf"

private def benamiPdf : String :=
  "pdfs/administratorc3159176d17a29e713613851233c2845-006987a9161b.pdf"

private def craPdf : String :=
  "pdfs/administratorbefe5f3901653d6a3e03a4cda1ba713c-25d2cca094e5.pdf"

private def asaanPdf : String :=
  "pdfs/administratora25a4ffdfb999bb331f12dd2d8ce37ae-02cf8bb615ad.pdf"

private def adaPdf : String :=
  "pdfs/administrator9c923f9e9736c8699d10f468cdae6a79-35496200b417.pdf"

private def vddaPdf : String :=
  "pdfs/administrator9d407344f007e842a53c70974c1f7952-90e4cc56a98c.pdf"

private def fadraPdf : String :=
  "pdfs/administrator816a08a6debbb94bac3056459a17dfc1-7def974d290f.pdf"

/-! ## Shared axiom-free helpers -/

theorem z_mul_lt_mul_left {a b k : Nat} (hk : 0 < k) (h : a < b) : k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) h1

theorem z_le_of_mul_le_mul_left {a b k : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exact absurd h (Nat.not_le_of_gt (z_mul_lt_mul_left hk (Nat.lt_of_not_ge hab)))

theorem z_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact z_le_of_add_le_add_right h

theorem z_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  rw [Nat.max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact hb
  · rw [if_neg h]; exact ha

/-- `Int.zero_mul` in `Init` depends on `propext`; this elementary proof does not. -/
theorem z_int_zero_mul (x : Int) : (0 : Int) * x = 0 := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_mul n)
  | negSucc n =>
    change Int.negOfNat (0 * Nat.succ n) = 0
    rw [Nat.zero_mul]
    rfl

/-- Sum of a list of amounts. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

/-- Every entry of the list satisfies `p`. -/
def Each {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ Each p xs

instance decEach {α : Type} (p : α → Prop) [DecidablePred p] :
    (l : List α) → Decidable (Each p l)
  | [] => isTrue True.intro
  | x :: xs =>
    match (inferInstance : Decidable (p x)), decEach p xs with
    | isTrue h1, isTrue h2 => isTrue ⟨h1, h2⟩
    | isFalse h1, _ => isFalse (fun h => h1 h.1)
    | _, isFalse h2 => isFalse (fun h => h2 h.2)

/-! ### Periods of days

Events are placed on a line of consecutive day numbers supplied by the caller. "Within `n` days
of" an event is modelled as: not before the event, and not later than the `n`-th day after it.
None of the eight statutes states its own rule for computing days (exclusion of the first day,
holidays, closed-court days); those overlays are outside this file. -/

/-- `action` is not earlier than `trigger` and not later than `n` days after it. -/
abbrev withinDays (n trigger action : Nat) : Prop :=
  trigger ≤ action ∧ action ≤ trigger + n

/-- A longer period of days contains every shorter one measured from the same event. -/
theorem withinDays_mono {n m t a : Nat} (h : n ≤ m) (w : withinDays n t a) : withinDays m t a :=
  ⟨w.1, Nat.le_trans w.2 (Nat.add_le_add_left h t)⟩

/-- Two consecutive periods of days add up. -/
theorem withinDays_chain {n m t a b : Nat} (h1 : withinDays n t a) (h2 : withinDays m a b) :
    withinDays (n + m) t b := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_⟩
  have h3 : a + m ≤ t + n + m := Nat.add_le_add_right h1.2 m
  rw [Nat.add_assoc] at h3
  exact Nat.le_trans h2.2 h3

/-! ### Calendar periods of months and years

The General Clauses Act, 1897, s. 3(33) and s. 3(59), defines "month" and "year" as reckoned
according to the British calendar (not quoted as a `StatutoryText` here). The model reckons a
period FORWARD from the earlier event by the corresponding-day convention: the last day in time
is the day of the `n`-th following month bearing the same number as the day of the earlier
event, and when that month has no such day the whole of that month is in time. That convention
is a modelling choice; none of the eight statutes states a computation rule. -/

/-- A calendar date supplied by the caller. The type does not enforce validity: the CALLER must
supply `month` in `1..12` and `day` a real day of that month (no `⟨2024, 13, 1⟩`, no
`⟨2023, 2, 29⟩`). Every predicate and theorem below that takes a `CalDate` is stated, and is only
meaningful, for such valid dates; an invalid date is outside the model and its result is
unspecified. -/
structure CalDate where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr

/-- Months elapsed on a single month-line. -/
abbrev CalDate.monthIndex (d : CalDate) : Nat := 12 * d.year + d.month

/-- `a` is the same day as `b` or an earlier day. -/
abbrev onOrBefore (a b : CalDate) : Prop :=
  a.monthIndex < b.monthIndex ∨ (a.monthIndex = b.monthIndex ∧ a.day ≤ b.day)

/-- `a` is an earlier day than `b`. -/
abbrev strictlyBefore (a b : CalDate) : Prop := ¬ onOrBefore b a

/-- `b` is not earlier than `a` and falls within `n` calendar months after `a`. -/
abbrev withinMonthsAfter (n : Nat) (a b : CalDate) : Prop :=
  onOrBefore a b ∧
    (b.monthIndex < a.monthIndex + n ∨ (b.monthIndex = a.monthIndex + n ∧ b.day ≤ a.day))

/-- `b` is not earlier than `a` and falls within `n` calendar years after `a` (the `n`-th
anniversary is the last day in time). -/
abbrev withinYearsAfter (n : Nat) (a b : CalDate) : Prop := withinMonthsAfter (12 * n) a b

theorem onOrBefore_refl (a : CalDate) : onOrBefore a a := Or.inr ⟨rfl, Nat.le_refl _⟩

/-- Any two dates are comparable. -/
theorem onOrBefore_total (a b : CalDate) : onOrBefore a b ∨ onOrBefore b a := by
  cases Nat.lt_or_ge a.monthIndex b.monthIndex with
  | inl h => exact Or.inl (Or.inl h)
  | inr h =>
    cases Nat.eq_or_lt_of_le h with
    | inl e =>
      cases Nat.le_total a.day b.day with
      | inl hd => exact Or.inl (Or.inr ⟨e.symm, hd⟩)
      | inr hd => exact Or.inr (Or.inr ⟨e, hd⟩)
    | inr hlt => exact Or.inr (Or.inl hlt)

theorem onOrBefore_trans {a b c : CalDate} (h1 : onOrBefore a b) (h2 : onOrBefore b c) :
    onOrBefore a c := by
  cases h1 with
  | inl h1 =>
    cases h2 with
    | inl h2 => exact Or.inl (Nat.lt_trans h1 h2)
    | inr h2 => exact Or.inl (Nat.lt_of_lt_of_le h1 (Nat.le_of_eq h2.1))
  | inr h1 =>
    cases h2 with
    | inl h2 => exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq h1.1) h2)
    | inr h2 => exact Or.inr ⟨h1.1.trans h2.1, Nat.le_trans h1.2 h2.2⟩

/-- A longer period contains every shorter one measured from the same event. -/
theorem withinMonthsAfter_mono {n m : Nat} (hnm : n ≤ m) {a b : CalDate}
    (h : withinMonthsAfter n a b) : withinMonthsAfter m a b := by
  refine ⟨h.1, ?_⟩
  cases h.2 with
  | inl hlt => exact Or.inl (Nat.lt_of_lt_of_le hlt (Nat.add_le_add_left hnm _))
  | inr heq =>
    cases Nat.eq_or_lt_of_le hnm with
    | inl e => rw [← e]; exact Or.inr heq
    | inr hlt =>
      exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq heq.1) (Nat.add_lt_add_left hlt _))

/-- The day of the event itself is always within the period. -/
theorem withinMonthsAfter_same_day (n : Nat) (a : CalDate) : withinMonthsAfter n a a := by
  refine ⟨onOrBefore_refl a, ?_⟩
  cases n with
  | zero => exact Or.inr ⟨rfl, Nat.le_refl _⟩
  | succ k => exact Or.inl (Nat.lt_add_of_pos_right (Nat.succ_pos k))

/-- The corresponding day is the last day in time; a shorter final month is wholly in time; the
period never runs backward; it crosses a year end; and a year is twelve such months. -/
theorem calendar_window_boundaries :
    withinMonthsAfter 4 ⟨2024, 1, 15⟩ ⟨2024, 5, 15⟩ ∧
    ¬ withinMonthsAfter 4 ⟨2024, 1, 15⟩ ⟨2024, 5, 16⟩ ∧
    withinMonthsAfter 3 ⟨2023, 11, 30⟩ ⟨2024, 2, 29⟩ ∧
    ¬ withinMonthsAfter 3 ⟨2023, 11, 30⟩ ⟨2024, 3, 1⟩ ∧
    ¬ withinMonthsAfter 3 ⟨2024, 4, 15⟩ ⟨2024, 1, 15⟩ ∧
    withinYearsAfter 1 ⟨2023, 12, 10⟩ ⟨2024, 12, 10⟩ ∧
    ¬ withinYearsAfter 1 ⟨2023, 12, 10⟩ ⟨2024, 12, 11⟩ := by
  decide +kernel

/-! ## Part I. Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022) -/

/-! ### Section 1(2) — territorial extent, as amended by Act XXXVI of 2022 -/

def fippS1Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 1(2)"
    pdfFile := fippaPdf
    pdfPage := 2
    verbatim := "It extends to the whole of Pakistan but for the purpose of Balochistan Province, it shall only apply to the qualified investment of Reko Diq project as mentioned in schedules and annexures of this Act." }

/-- Where the investment in question is situated. -/
inductive FippTerritory where
  | balochistan
  | restOfPakistan
  deriving DecidableEq, Repr

/-- s. 1(2): the Act extends to the whole of Pakistan, but in Balochistan it applies only to the
Reko Diq qualified investment. -/
abbrev fippActApplies (t : FippTerritory) (isRekoDiqQualifiedInvestment : Bool) : Prop :=
  t = FippTerritory.balochistan → isRekoDiqQualifiedInvestment = true

/-- **s. 1(2):** in Balochistan the Act applies to the Reko Diq investment and to nothing else. -/
theorem fipp_s1_balochistan_only_reko_diq (b : Bool) :
    fippActApplies FippTerritory.balochistan b ↔ b = true :=
  ⟨fun h => h rfl, fun h _ => h⟩

/-- **s. 1(2):** outside Balochistan the Reko Diq limitation does not operate. -/
theorem fipp_s1_rest_of_pakistan_unrestricted (b : Bool) :
    fippActApplies FippTerritory.restOfPakistan b :=
  fun h => FippTerritory.noConfusion h

/-! ### Sections 2(r), 3(1)–(3) — qualified investments and the US$ 500 million floor -/

def fippS2rText : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 2(1)(r)"
    pdfFile := fippaPdf
    pdfPage := 6
    verbatim := "“qualified investment” means the investments, sectors, industries or projects as may be chosen, approved and duly notified by the Federal Government as a qualified investment in the First Schedule to this Act" }

def fippS3_1Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 3(1)–(2)"
    pdfFile := fippaPdf
    pdfPage := 6
    verbatim := "All investments, sectors, industries or projects listed in the First Schedule to this Act shall be deemed to be qualified investments. (2) The Federal Government may notify additional investments, sectors, industries or projects as qualified investments through a notification in the official Gazette amending the First Schedule to this Act." }

def fippS3_3Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 3(3), provisos"
    pdfFile := fippaPdf
    pdfPage := 6
    verbatim := "Provided that no investment shall be notified as a qualified investment unless the amount to be invested (whether in the form of equity or debt) is not less than US$ 500 million (or its equivalent in Pak Rupees): Provided further that the Federal Government may, for reasons to be recorded, notify an investment as a qualified investment even if the amount to be invested therein is less than US$ 500 million (or its equivalent in Pak Rupees)." }

/-- s. 3(3), first proviso: US$ 500 million, in whole dollars. -/
def fippFloorUsd : Nat := 500000000

/-- An investment put forward for notification under s. 3(2)–(3). The amount to be invested
counts "whether in the form of equity or debt". -/
structure FippProposal where
  equityUsd : Nat
  debtUsd : Nat
  reasonsRecorded : Bool
  deriving Repr

/-- The amount to be invested: equity and debt together. -/
abbrev FippProposal.amountUsd (p : FippProposal) : Nat := p.equityUsd + p.debtUsd

/-- s. 3(3), first proviso: the amount to be invested is not less than US$ 500 million. -/
abbrev fippMeetsFloor (p : FippProposal) : Prop := fippFloorUsd ≤ p.amountUsd

/-- s. 3(3), both provisos: an investment may be notified if it meets the floor, or — below the
floor — if the Federal Government records reasons. -/
abbrev fippMayBeNotified (p : FippProposal) : Prop :=
  fippMeetsFloor p ∨ p.reasonsRecorded = true

/-- The floor stated in rupees: an amount of `amountPkr` rupees at `rateNum / rateDen` rupees to
the dollar. The Act says "or its equivalent in Pak Rupees" without naming a rate or a date, so
the rate is supplied by the caller; a zero numerator or denominator is never an equivalent. -/
abbrev fippMeetsFloorInRupees (amountPkr rateNum rateDen : Nat) : Prop :=
  0 < rateNum ∧ 0 < rateDen ∧ fippFloorUsd * rateNum ≤ amountPkr * rateDen

/-- How an investment comes to stand in the First Schedule. -/
inductive FippEntrySource where
  | enactedInFirstSchedule
  | notifiedByFederalGovernment
  deriving DecidableEq, Repr

/-- s. 3(1)–(3): an investment listed in the First Schedule as enacted is deemed qualified; an
investment added by notification must satisfy the provisos to s. 3(3). -/
abbrev fippValidlyQualified (src : FippEntrySource) (p : FippProposal) : Prop :=
  src = FippEntrySource.enactedInFirstSchedule ∨ fippMayBeNotified p

/-- **s. 3(3), first proviso:** an investment at or above the floor needs no recorded reasons. -/
theorem fipp_s3_floor_met_needs_no_reasons {p : FippProposal} (h : fippMeetsFloor p) :
    fippMayBeNotified p :=
  Or.inl h

/-- **s. 3(3), second proviso:** below the floor, notification is possible exactly when reasons
are recorded. -/
theorem fipp_s3_below_floor_iff_reasons {p : FippProposal} (h : p.amountUsd < fippFloorUsd) :
    fippMayBeNotified p ↔ p.reasonsRecorded = true :=
  ⟨fun hn => hn.elim (fun hf => absurd hf (Nat.not_le_of_gt h)) id, Or.inr⟩

/-- **s. 3(1):** an investment enacted in the First Schedule is qualified whatever its amount —
the floor conditions the power to notify, not the deemed status of listed investments. -/
theorem fipp_s3_scheduled_investment_qualified (p : FippProposal) :
    fippValidlyQualified FippEntrySource.enactedInFirstSchedule p :=
  Or.inl rfl

/-- **"Or its equivalent in Pak Rupees":** when a rupee amount converts exactly to `usd` dollars
at the supplied rate, it meets the rupee floor exactly when `usd` meets the dollar floor. -/
theorem fipp_s3_rupee_floor_consistent {amountPkr rateNum rateDen usd : Nat}
    (hn : 0 < rateNum) (hd : 0 < rateDen) (hconv : amountPkr * rateDen = usd * rateNum) :
    fippMeetsFloorInRupees amountPkr rateNum rateDen ↔ fippFloorUsd ≤ usd := by
  constructor
  · intro h
    have h3 : fippFloorUsd * rateNum ≤ usd * rateNum := by rw [← hconv]; exact h.2.2
    rw [Nat.mul_comm fippFloorUsd rateNum, Nat.mul_comm usd rateNum] at h3
    exact z_le_of_mul_le_mul_left hn h3
  · intro h
    refine ⟨hn, hd, ?_⟩
    rw [hconv]
    exact Nat.mul_le_mul_right rateNum h

/-- Boundaries: exactly US$ 500 million qualifies, whether all equity, all debt or a mixture;
one dollar less does not without recorded reasons, and does with them; a zero-denominator or
zero rate is never a rupee equivalent; at Rs. 280 to the dollar the rupee floor is
Rs. 140 billion. -/
theorem fipp_s3_boundaries :
    fippMayBeNotified ⟨500000000, 0, false⟩ ∧
    fippMayBeNotified ⟨0, 500000000, false⟩ ∧
    fippMayBeNotified ⟨200000000, 300000000, false⟩ ∧
    ¬ fippMayBeNotified ⟨200000000, 299999999, false⟩ ∧
    fippMayBeNotified ⟨200000000, 299999999, true⟩ ∧
    fippMayBeNotified ⟨0, 0, true⟩ ∧
    fippMeetsFloorInRupees 140000000000 280 1 ∧
    ¬ fippMeetsFloorInRupees 139999999999 280 1 ∧
    ¬ fippMeetsFloorInRupees 140000000000 280 0 ∧
    ¬ fippMeetsFloorInRupees 140000000000 0 1 := by
  decide +kernel

/-! ### Sections 3(7)–(8) — the Schedules may be added to but not cut down -/

def fippS3_7Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 3(7)"
    pdfFile := fippaPdf
    pdfPage := 6
    verbatim := "The Federal Government may not amend the First Schedule so as to remove a qualified investment." }

def fippS3_8Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 3(8)"
    pdfFile := fippaPdf
    pdfPage := 7
    verbatim := "The Federal Government may not amend the Second Schedule nor the Third Schedule so as to remove a protected benefit." }

/-- `x` is one of the entries of the Schedule `l` (entries are identified by numbers). -/
def Listed (x : Nat) : List Nat → Prop
  | [] => False
  | y :: ys => x = y ∨ Listed x ys

instance decListed (x : Nat) : (l : List Nat) → Decidable (Listed x l)
  | [] => isFalse (fun h => h)
  | y :: ys =>
    match (inferInstance : Decidable (x = y)), decListed x ys with
    | isTrue h, _ => isTrue (Or.inl h)
    | isFalse _, isTrue h2 => isTrue (Or.inr h2)
    | isFalse h1, isFalse h2 => isFalse (fun h => h.elim h1 h2)

/-- s. 3(7)–(8): an amendment by the Federal Government of the First Schedule (qualified
investments) or of the Second or Third Schedule (protected benefits) is within power only if
every existing entry is still there afterwards. -/
abbrev fippAmendmentPermitted (before after : List Nat) : Prop :=
  Each (fun x => Listed x after) before

/-- An entry that was listed survives every permitted amendment. -/
theorem fipp_s3_entry_survives {x : Nat} {before after : List Nat}
    (hp : fippAmendmentPermitted before after) (hx : Listed x before) : Listed x after := by
  induction before with
  | nil => exact False.elim hx
  | cons y ys ih =>
    have hp' : Listed y after ∧ Each (fun x => Listed x after) ys := hp
    have hx' : x = y ∨ Listed x ys := hx
    cases hx' with
    | inl e => rw [e]; exact hp'.1
    | inr h => exact ih hp'.2 h

/-- **s. 3(7)–(8) ratchet:** permitted amendments compose, so no sequence of notifications can
remove a qualified investment or a protected benefit. -/
theorem fipp_s3_ratchet_composes {a b c : List Nat} (h1 : fippAmendmentPermitted a b)
    (h2 : fippAmendmentPermitted b c) : fippAmendmentPermitted a c := by
  induction a with
  | nil => exact True.intro
  | cons y ys ih =>
    have h1' : Listed y b ∧ Each (fun x => Listed x b) ys := h1
    exact ⟨fipp_s3_entry_survives h2 h1'.1, ih h1'.2⟩

/-- Adding an entry is permitted; removing one is not; an empty Schedule may always be added to;
a Schedule can never be emptied. -/
theorem fipp_s3_ratchet_boundaries :
    fippAmendmentPermitted [1] [1, 2] ∧
    fippAmendmentPermitted [1, 2] [2, 3, 1] ∧
    ¬ fippAmendmentPermitted [1, 2] [2] ∧
    fippAmendmentPermitted [] [7] ∧
    ¬ fippAmendmentPermitted [1] [] := by
  decide +kernel

/-! ### Section 3(13), proviso — stabilisation commitments need Cabinet approval -/

def fippS3_13Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 3(13), proviso"
    pdfFile := fippaPdf
    pdfPage := 7
    verbatim := "Provided that no concerned Government may make any such commitment unless the relevant agreement with the investor containing such commitment has been reviewed and approved by the Federal Cabinet or the Cabinet of the Provincial Government concerned, as the case may be." }

/-- The level of the concerned Government giving the commitment. -/
inductive FippGovernment where
  | federal
  | provincial
  deriving DecidableEq, Repr

/-- s. 3(13), proviso: a commitment that no other charges will apply may be made only where the
agreement has been reviewed and approved by the Federal Cabinet or the Cabinet of the Provincial
Government concerned "as the case may be" — read distributively: the Cabinet of the Government
that gives the commitment. -/
abbrev fippCommitmentAuthorised (g : FippGovernment)
    (federalCabinetApproved provincialCabinetApproved : Bool) : Prop :=
  (g = FippGovernment.federal → federalCabinetApproved = true) ∧
  (g = FippGovernment.provincial → provincialCabinetApproved = true)

/-- **s. 3(13), proviso:** without any Cabinet approval no Government can give the commitment. -/
theorem fipp_s3_13_no_commitment_without_cabinet (g : FippGovernment) :
    ¬ fippCommitmentAuthorised g false false := by
  intro h
  cases g with
  | federal => exact Bool.noConfusion (h.1 rfl)
  | provincial => exact Bool.noConfusion (h.2 rfl)

/-- Each Government needs its own Cabinet: the other Cabinet's approval does not serve. -/
theorem fipp_s3_13_boundaries :
    fippCommitmentAuthorised FippGovernment.federal true false ∧
    fippCommitmentAuthorised FippGovernment.provincial false true ∧
    ¬ fippCommitmentAuthorised FippGovernment.federal false true ∧
    ¬ fippCommitmentAuthorised FippGovernment.provincial true false := by
  decide +kernel

/-! ### Sections 12–13 — the investment ombudsman -/

def fippS12_1Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 12(1)"
    pdfFile := fippaPdf
    pdfPage := 10
    verbatim := "The Federal Government shall appoint an investment ombudsman for a term of three years, on such terms and conditions as may be prescribed by the rules made under this Act:" }

def fippS12_2Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 12(2)"
    pdfFile := fippaPdf
    pdfPage := 11
    verbatim := "The investment ombudsman shall have at least fifteen years of experience in the field of international trade and foreign investment and related matters." }

/-- s. 12(1): the ombudsman's term, in years. -/
def fippOmbudsmanTermYears : Nat := 3

/-- s. 12(2): at least fifteen years of experience in the field. (s. 12(3) separately lets the
Federal Government designate an officer as a deemed ombudsman until an appointment is made; the
Act does not say whether the experience requirement reaches that designate, and this predicate
speaks only of the appointee.) -/
abbrev fippOmbudsmanExperienced (experienceYears : Nat) : Prop := 15 ≤ experienceYears

def fippS13_1Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 13(1)"
    pdfFile := fippaPdf
    pdfPage := 11
    verbatim := "may issue orders or recommendations to ensure redressal of such grievance within one hundred and twenty days from the date of receipt of such application: Provided that the investment ombudsman will have no suo moto jurisdiction and no authority to entertain an application by a concerned Government or by any person other than an investor against a concerned Government." }

def fippS13_5Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 13(4)–(5)"
    pdfFile := fippaPdf
    pdfPage := 11
    verbatim := "An application made by an investor pursuant to sub-section (1) shall be without prejudice and in addition to the right of the affected investor to seek relief from any forum, including any court or tribunal of competent jurisdiction. (5) Without limiting sub-section (5), if a matter referred to the investment ombudsman pursuant to an application is not settled or resolved to the satisfaction of the affected investor within the one hundred and twenty days period referred to above, the affected investor shall be free to pursue any and all legal remedies available to it without further obligation under this Act." }

/-- Who brings the matter to the ombudsman. -/
inductive FippApplicant where
  | investor
  | concernedGovernment
  | otherPerson
  deriving DecidableEq, Repr

/-- s. 13(1) and proviso: only an investor's application against a concerned Government; never
suo moto. -/
abbrev fippOmbudsmanMayEntertain (a : FippApplicant) (againstConcernedGovernment suoMoto : Bool) :
    Prop :=
  a = FippApplicant.investor ∧ againstConcernedGovernment = true ∧ suoMoto = false

/-- s. 13(1): redressal within one hundred and twenty days from the date of receipt. -/
abbrev fippRedressTimely (received redressed : Nat) : Prop := withinDays 120 received redressed

/-- The matter was settled to the investor's satisfaction on or before the 120th day. -/
def fippSettledInTime (received : Nat) : Option Nat → Bool
  | none => false
  | some d => decide (d ≤ received + 120)

/-- s. 13(5): once the 120 days have run without a settlement to the investor's satisfaction,
the investor is free of any further obligation under the Act. (s. 13(4) already preserves the
investor's access to any court or tribunal while the application is pending, so this predicate
is not a bar on earlier proceedings.) -/
abbrev fippInvestorReleased (received today : Nat) (settledOn : Option Nat) : Prop :=
  received + 120 < today ∧ fippSettledInTime received settledOn = false

/-- **s. 13(1), proviso:** the ombudsman has no suo moto jurisdiction, whoever is involved. -/
theorem fipp_s13_no_suo_moto (a : FippApplicant) (g : Bool) :
    ¬ fippOmbudsmanMayEntertain a g true :=
  fun h => Bool.noConfusion h.2.2

/-- **s. 13(1), proviso:** a concerned Government can never be the applicant. -/
theorem fipp_s13_government_cannot_apply (g s : Bool) :
    ¬ fippOmbudsmanMayEntertain FippApplicant.concernedGovernment g s :=
  fun h => FippApplicant.noConfusion h.1

/-- **s. 13(5):** a settlement reached within the 120 days keeps the investor on the ombudsman
track; no settlement at all releases the investor on day 121. -/
theorem fipp_s13_release_boundaries :
    fippRedressTimely 10 130 ∧ ¬ fippRedressTimely 10 131 ∧ ¬ fippRedressTimely 10 9 ∧
    ¬ fippInvestorReleased 10 130 none ∧
    fippInvestorReleased 10 131 none ∧
    ¬ fippInvestorReleased 10 200 (some 130) ∧
    fippInvestorReleased 10 200 (some 131) ∧
    fippOmbudsmanMayEntertain FippApplicant.investor true false ∧
    ¬ fippOmbudsmanMayEntertain FippApplicant.investor false false ∧
    ¬ fippOmbudsmanMayEntertain FippApplicant.otherPerson true false ∧
    fippOmbudsmanExperienced 15 ∧ ¬ fippOmbudsmanExperienced 14 ∧
    fippOmbudsmanTermYears = 3 := by
  decide +kernel

/-! ### Second Schedule, Part A — the Reko Diq fiscal periods

The Second Schedule writes amendments into other statutes. Two anchors recur: the "commercial
production date" and the "mineral agreement effective date". A period "starting on" an anchor
and "expiring on the 15th anniversary of such date" is modelled with the anniversary as its
last day; the Schedule does not say whether the anniversary day itself is inside the period. -/

def fippCpdText : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Second Schedule, Part A(1), inserted clause (12A)"
    pdfFile := fippaPdf
    pdfPage := 13
    verbatim := "“commercial production date” in the case of Reko Diq Mining Company (Private) Limited, means the first day of the month following the date on which Reko Diq Mining Company (Private) Limited issues its first invoice for an aggregate of at least 10,000 dry tonnes of concentrate" }

/-- Inserted clause (12A): the first invoice counts only if it is for an aggregate of at least
10,000 dry tonnes of concentrate. -/
abbrev fippInvoiceTriggersCpd (dryTonnes : Nat) : Prop := 10000 ≤ dryTonnes

/-- Inserted clause (12A): the commercial production date is the first day of the month
following the date of that invoice. -/
def fippCommercialProductionDate (firstInvoice : CalDate) : CalDate :=
  if firstInvoice.month = 12 then ⟨firstInvoice.year + 1, 1, 1⟩
  else ⟨firstInvoice.year, firstInvoice.month + 1, 1⟩

/-- **Clause (12A):** the commercial production date is the first day of the very next calendar
month, so it always falls after the invoice date. -/
theorem fipp_cpd_is_first_of_next_month (d : CalDate) :
    (fippCommercialProductionDate d).monthIndex = d.monthIndex + 1 ∧
    (fippCommercialProductionDate d).day = 1 ∧
    strictlyBefore d (fippCommercialProductionDate d) := by
  have key : (fippCommercialProductionDate d).monthIndex = d.monthIndex + 1 ∧
      (fippCommercialProductionDate d).day = 1 := by
    unfold fippCommercialProductionDate
    by_cases h : d.month = 12
    · rw [if_pos h]
      refine ⟨?_, rfl⟩
      change 12 * (d.year + 1) + 1 = 12 * d.year + d.month + 1
      rw [h, Nat.mul_add, Nat.mul_one]
    · rw [if_neg h]
      exact ⟨rfl, rfl⟩
  refine ⟨key.1, key.2, ?_⟩
  intro hb
  have hlt : d.monthIndex < (fippCommercialProductionDate d).monthIndex := by
    rw [key.1]; exact Nat.lt_succ_self _
  cases hb with
  | inl h => exact Nat.lt_asymm h hlt
  | inr h => exact Nat.lt_irrefl _ (h.1 ▸ hlt)

def fippClause1AText : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Second Schedule, Part A(2), inserted sub-clause (1A)"
    pdfFile := fippaPdf
    pdfPage := 14
    verbatim := "In the case of Reko Diq Mining Company (Private) Limited, during the period starting on the Commercial Production Date and expiring on the 15th anniversary of such date, the rate of tax to be deducted under sub-section (3A) of section 154 shall be zero %. Prior to the Commercial Production Date and following the | shall be 1% of Net Smelter Returns and no other tax would be payable on the said receipts." }

def fippNsrText : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Second Schedule, Part A(2), Explanation to sub-clause (1A)"
    pdfFile := fippaPdf
    pdfPage := 15
    verbatim := "“net smelter returns” shall be calculated as “gross proceeds” less “allowable deductions”." }

/-- The period "starting on the Commercial Production Date and expiring on the 15th anniversary
of such date". `none` means commercial production has not yet been reached. -/
def fippInCpdHoliday : Option CalDate → CalDate → Prop
  | none, _ => False
  | some cpd, d => withinYearsAfter 15 cpd d

instance fippDecInCpdHoliday : (c : Option CalDate) → (d : CalDate) →
    Decidable (fippInCpdHoliday c d)
  | none, _ => isFalse (fun h => h)
  | some cpd, d => (inferInstance : Decidable (withinYearsAfter 15 cpd d))

/-- Sub-clause (1A): the rate of tax to be deducted under s. 154(3A) of the Income Tax
Ordinance, 2001, as a percentage of net smelter returns — zero during the fifteen years, one per
cent before the commercial production date and after the period. -/
def fippExportRatePercent (cpd : Option CalDate) (d : CalDate) : Nat :=
  if fippInCpdHoliday cpd d then 0 else 1

/-- Explanation: net smelter returns are gross proceeds less allowable deductions. -/
def fippNetSmelterReturns (grossProceeds allowableDeductions : Int) : Int :=
  grossProceeds - allowableDeductions

/-- One hundred times the tax to be deducted, so that the one per cent rate is exact. -/
def fippExportTaxTimes100 (cpd : Option CalDate) (d : CalDate)
    (grossProceeds allowableDeductions : Int) : Int :=
  (fippExportRatePercent cpd d : Int) * fippNetSmelterReturns grossProceeds allowableDeductions

/-- **Sub-clause (1A):** before commercial production is reached the rate is one per cent. -/
theorem fipp_1A_before_production (d : CalDate) : fippExportRatePercent none d = 1 :=
  if_neg (fun h => h)

/-- **Sub-clause (1A):** during the fifteen years nothing is deducted, whatever the returns. -/
theorem fipp_1A_holiday_zero {cpd : Option CalDate} {d : CalDate} (h : fippInCpdHoliday cpd d)
    (gross ded : Int) : fippExportTaxTimes100 cpd d gross ded = 0 := by
  unfold fippExportTaxTimes100 fippExportRatePercent
  rw [if_pos h]
  exact z_int_zero_mul _

/-- **Sub-clause (1A):** outside the fifteen years the deduction is exactly one hundredth of net
smelter returns. -/
theorem fipp_1A_outside_one_percent {cpd : Option CalDate} {d : CalDate}
    (h : ¬ fippInCpdHoliday cpd d) (gross ded : Int) :
    fippExportTaxTimes100 cpd d gross ded = fippNetSmelterReturns gross ded := by
  unfold fippExportTaxTimes100 fippExportRatePercent
  rw [if_neg h]
  exact Int.one_mul _

/-- Boundaries for an invoice dated 17 December 2028: production date 1 January 2029; zero rate
from that day to 1 January 2044 inclusive; one per cent the day before and the day after; on
net smelter returns of 1,000,000 less 250,000 the deduction outside the period is 7,500. -/
theorem fipp_1A_boundaries :
    (fippCommercialProductionDate ⟨2028, 12, 17⟩).year = 2029 ∧
    (fippCommercialProductionDate ⟨2028, 12, 17⟩).month = 1 ∧
    (fippCommercialProductionDate ⟨2028, 6, 30⟩).month = 7 ∧
    fippInvoiceTriggersCpd 10000 ∧ ¬ fippInvoiceTriggersCpd 9999 ∧
    fippExportRatePercent (some ⟨2029, 1, 1⟩) ⟨2028, 12, 31⟩ = 1 ∧
    fippExportRatePercent (some ⟨2029, 1, 1⟩) ⟨2029, 1, 1⟩ = 0 ∧
    fippExportRatePercent (some ⟨2029, 1, 1⟩) ⟨2044, 1, 1⟩ = 0 ∧
    fippExportRatePercent (some ⟨2029, 1, 1⟩) ⟨2044, 1, 2⟩ = 1 ∧
    fippExportTaxTimes100 (some ⟨2029, 1, 1⟩) ⟨2044, 1, 2⟩ 1000000 250000 = 100 * 7500 ∧
    fippExportTaxTimes100 (some ⟨2029, 1, 1⟩) ⟨2030, 5, 5⟩ 1000000 250000 = 0 := by
  decide +kernel

def fippClause145CText : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Second Schedule, Part A(3)(a), inserted sub-clause (145C)"
    pdfFile := fippaPdf
    pdfPage := 16
    verbatim := "Any dividend distributed by Reko Diq Mining Company (Private) Limited to a non-resident shareholder during the period starting on the commercial production date and expiring on the 15th anniversary of such date. | shall be taxed at the same applicable rates (not exceeding 20% depending on the non-resident shareholder's domicile and after taking into account the availability of relief from taxes available under the relevant clause of any applicable double tax convention) as specified in the First Schedule to the Income Tax Ordinance, 2001 (XLIX of 2001) as at 20 March 2022, unless any subsequent modified rates are reduced in which case such reduced rates shall apply" }

/-- Rate stabilisation with a downward ratchet: the rate as it stood on 20 March 2022, unless a
later rate is lower, in which case the lower rate applies. Rates are in basis points. -/
def fippStabilisedRate (rateAt20March2022 currentRate : Nat) : Nat :=
  min rateAt20March2022 currentRate

/-- Sub-clause (145C): tax on dividends to non-resident shareholders, in basis points — exempt
during the fifteen years; otherwise the stabilised rate, which the clause caps at 20%. -/
def fippDividendRateBps (cpd : Option CalDate) (d : CalDate)
    (rateAt20March2022 currentRate : Nat) : Nat :=
  if fippInCpdHoliday cpd d then 0 else min 2000 (fippStabilisedRate rateAt20March2022 currentRate)

/-- **Stabilisation:** a later increase never reaches the investor, a later reduction always
does. -/
theorem fipp_stabilised_rate_ratchet (frozen current : Nat) :
    fippStabilisedRate frozen current ≤ frozen ∧ fippStabilisedRate frozen current ≤ current :=
  ⟨z_min_le_left frozen current, z_min_le_right frozen current⟩

/-- **Sub-clause (145C):** the dividend rate never exceeds 20%, in or out of the fifteen years
and whatever later Finance Acts provide. -/
theorem fipp_145C_dividend_cap (cpd : Option CalDate) (d : CalDate) (frozen current : Nat) :
    fippDividendRateBps cpd d frozen current ≤ 2000 := by
  unfold fippDividendRateBps
  by_cases h : fippInCpdHoliday cpd d
  · rw [if_pos h]; exact Nat.zero_le _
  · rw [if_neg h]; exact z_min_le_left _ _

/-- A 15% frozen rate stays 15% when the general rate later rises to 25%, drops to 10% when the
general rate is cut to 10%, and is nil during the fifteen years; a frozen 30% is cut to 20%. -/
theorem fipp_145C_boundaries :
    fippDividendRateBps (some ⟨2029, 1, 1⟩) ⟨2028, 6, 1⟩ 1500 2500 = 1500 ∧
    fippDividendRateBps (some ⟨2029, 1, 1⟩) ⟨2045, 6, 1⟩ 1500 1000 = 1000 ∧
    fippDividendRateBps (some ⟨2029, 1, 1⟩) ⟨2035, 6, 1⟩ 1500 2500 = 0 ∧
    fippDividendRateBps none ⟨2035, 6, 1⟩ 3000 3000 = 2000 := by
  decide +kernel

/-! ### Section 3(11) and the Third Schedule — terms of the protected benefits -/

def fippS3_11Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Section 3(11)"
    pdfFile := fippaPdf
    pdfPage := 7
    verbatim := "a protected benefit that is listed in the Third Schedule shall continue in force for the term specified in the Third Schedule (including any underlying notification referenced therein), as applicable, and shall not be withdrawn or modified, altered in any manner (whether prematurely or retrospectively) or superseded or substituted in any manner that dis-advantages or operates to the detriment of any qualified investment or any investor that has made an investment in such qualified investment." }

def fippThirdSched1Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Third Schedule, item 1"
    pdfFile := fippaPdf
    pdfPage := 25
    verbatim := "1. For a period of 30 years from the Mineral Agreement Effective Date (as defined in the Income Tax Ordinance, 2001) in relation to the Reko Diq Project" }

/-- Items 2–5 of the Third Schedule. In item 3 the official PDF prints the figure fifteen as a
capital letter I followed by the digit 5; the quotation therefore stops before the figure and
resumes after it, and the model reads the figure as 15, matching the fifteen-year periods of the
Second Schedule. -/
def fippThirdSched2to5Text : StatutoryText :=
  { act := "Foreign Investment (Promotion and Protection) Act, 2022 (XXXV of 2022)"
    citation := "Third Schedule, items 2–5"
    pdfFile := fippaPdf
    pdfPage := 28
    verbatim := "2. For a period of 10 years from the Commercial Production Date (as defined in the Income Tax Ordinance, 2001) in relation to the Reko Diq Project: | 3. For a period of | years from the Commercial Production Date (as defined in the Income Tax Ordinance, 2001) in relation to the Reko Diq Project: (a) SRO 2197(I)/2022 dated 12th December, 2022 issued under section 8A of the Companies Profits (Workers Participation) Act, 1968 | 4. For a period of 3 years from the Mineral Agreement Effective Date (as defined in the Income Tax Ordinance, 2001) in relation to the Reko Diq Project: | 5. For a period of 30 years from the Mineral Agreement Effective Date (as defined in the Income Tax Ordinance, 2001), the following Investment Incentives are hereby declared as Protected Benefits" }

/-- The event from which a Third Schedule term runs. -/
inductive FippAnchor where
  | mineralAgreementEffectiveDate
  | commercialProductionDate
  deriving DecidableEq, Repr

/-- The five groups of protected benefits in the Third Schedule. -/
inductive FippBenefitGroup where
  | item1ExportZoneAndExemptionNotifications
  | item2ProvincialSalesTaxOnServices
  | item3WorkersProfitParticipation
  | item4StampDutyOnShareTransfers
  | item5ForeignCurrencyAccounts
  deriving DecidableEq, Repr

/-- Third Schedule: the term of each group in years. -/
def fippBenefitTermYears : FippBenefitGroup → Nat
  | .item1ExportZoneAndExemptionNotifications => 30
  | .item2ProvincialSalesTaxOnServices => 10
  | .item3WorkersProfitParticipation => 15
  | .item4StampDutyOnShareTransfers => 3
  | .item5ForeignCurrencyAccounts => 30

/-- Third Schedule: the event from which each term runs. -/
def fippBenefitAnchor : FippBenefitGroup → FippAnchor
  | .item1ExportZoneAndExemptionNotifications => .mineralAgreementEffectiveDate
  | .item2ProvincialSalesTaxOnServices => .commercialProductionDate
  | .item3WorkersProfitParticipation => .commercialProductionDate
  | .item4StampDutyOnShareTransfers => .mineralAgreementEffectiveDate
  | .item5ForeignCurrencyAccounts => .mineralAgreementEffectiveDate

/-- s. 3(11): on day `d` the benefit is within its term, the term running from the supplied date
of its anchor event. -/
abbrev fippBenefitInTerm (g : FippBenefitGroup) (anchorDate d : CalDate) : Prop :=
  withinYearsAfter (fippBenefitTermYears g) anchorDate d

/-- s. 3(11): a withdrawal or change is barred while the benefit is within its term and the
change would operate to the investor's detriment. -/
abbrev fippChangeBarred (g : FippBenefitGroup) (anchorDate d : CalDate) (detrimental : Bool) :
    Prop :=
  fippBenefitInTerm g anchorDate d ∧ detrimental = true

/-- **Third Schedule:** every term is between three and thirty years. -/
theorem fipp_third_schedule_term_range (g : FippBenefitGroup) :
    3 ≤ fippBenefitTermYears g ∧ fippBenefitTermYears g ≤ 30 := by
  cases g <;> decide +kernel

/-- **Third Schedule:** every benefit is in term throughout the first three years from its
anchor date — the shortest term is that of the stamp-duty remission on share transfers. -/
theorem fipp_third_schedule_first_three_years (g : FippBenefitGroup) {anchorDate d : CalDate}
    (h : withinYearsAfter 3 anchorDate d) : fippBenefitInTerm g anchorDate d :=
  withinMonthsAfter_mono (Nat.mul_le_mul_left 12 (fipp_third_schedule_term_range g).1) h

/-- **s. 3(11):** a change that does not disadvantage the investor is not barred. -/
theorem fipp_s3_11_beneficial_change_open (g : FippBenefitGroup) (anchorDate d : CalDate) :
    ¬ fippChangeBarred g anchorDate d false :=
  fun h => Bool.noConfusion h.2

/-- Terms from a mineral agreement effective date of 15 December 2022 and a commercial
production date of 1 January 2029: the stamp-duty remission ends on 15 December 2025, the
provincial services-tax benefit on 1 January 2039, the profit-participation benefit on
1 January 2044, and the thirty-year benefits on 15 December 2052. -/
theorem fipp_third_schedule_boundaries :
    fippBenefitInTerm .item4StampDutyOnShareTransfers ⟨2022, 12, 15⟩ ⟨2025, 12, 15⟩ ∧
    ¬ fippBenefitInTerm .item4StampDutyOnShareTransfers ⟨2022, 12, 15⟩ ⟨2025, 12, 16⟩ ∧
    fippBenefitInTerm .item2ProvincialSalesTaxOnServices ⟨2029, 1, 1⟩ ⟨2039, 1, 1⟩ ∧
    ¬ fippBenefitInTerm .item2ProvincialSalesTaxOnServices ⟨2029, 1, 1⟩ ⟨2039, 1, 2⟩ ∧
    fippBenefitInTerm .item3WorkersProfitParticipation ⟨2029, 1, 1⟩ ⟨2044, 1, 1⟩ ∧
    ¬ fippBenefitInTerm .item3WorkersProfitParticipation ⟨2029, 1, 1⟩ ⟨2044, 1, 2⟩ ∧
    fippBenefitInTerm .item1ExportZoneAndExemptionNotifications ⟨2022, 12, 15⟩ ⟨2052, 12, 15⟩ ∧
    ¬ fippBenefitInTerm .item5ForeignCurrencyAccounts ⟨2022, 12, 15⟩ ⟨2052, 12, 16⟩ ∧
    fippBenefitAnchor .item4StampDutyOnShareTransfers = .mineralAgreementEffectiveDate ∧
    fippBenefitAnchor .item3WorkersProfitParticipation = .commercialProductionDate ∧
    fippChangeBarred .item2ProvincialSalesTaxOnServices ⟨2029, 1, 1⟩ ⟨2035, 1, 1⟩ true := by
  decide +kernel

/-! ## Part II. Trade Dispute Resolution Act, 2022 (Act No. LVI of 2023)

The short title carries the year 2022; the official PDF numbers the Act LVI of 2023 and dates it
11th August, 2023. -/

/-! ### Sections 8–9 — composition and eligibility of the Commission -/

def tdrS8Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 8(1)–(2)"
    pdfFile := tdraPdf
    pdfPage := 9
    verbatim := "The Commission, constituted under sub-section (1) of section 5, shall consist of five members to be appointed by the Federal Government (2) Federal Government may, by notification in the official Gazette, increase or decrease the number of members, from time to time, as it may consider appropriate." }

def tdrS9Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 9(1)(c)–(d), (2)"
    pdfFile := tdraPdf
    pdfPage := 9
    verbatim := "(c) have at least twenty years of professional work experience in international trade, economics, accountancy, tariffs and trade, international commerce, business law and commercial law or any trade related field; and (d) is not less than forty-five years of age and not exceeding sixty-two years of age at the time of employment. (2) Members be chosen from both the public and private sectors, whereby a minimum of two members shall be selected from the private sector and a minimum of three members shall be selected from the public sector including retired Government servants or in-service officers." }

/-- s. 8(1)–(2): five members, unless the Federal Government has notified another number. -/
def tdrMemberCount : Option Nat → Nat
  | none => 5
  | some n => n

/-- How the members divide between the two sectors named in s. 9(2). -/
structure TdrComposition where
  privateSector : Nat
  publicSector : Nat
  deriving Repr

/-- s. 9(2): at least two members from the private sector and at least three from the public
sector, all members being drawn from one sector or the other. -/
abbrev tdrCompositionValid (members : Nat) (c : TdrComposition) : Prop :=
  c.privateSector + c.publicSector = members ∧ 2 ≤ c.privateSector ∧ 3 ≤ c.publicSector

/-- A candidate for membership, as s. 9(1) tests him. -/
structure TdrCandidate where
  citizen : Bool
  qualifiedInTradeField : Bool
  experienceYears : Nat
  ageAtEmployment : Nat
  deriving Repr

/-- s. 9(1): citizen; master's degree or sixteen years of education in a listed field; at least
twenty years of professional experience; aged forty-five to sixty-two at employment. -/
abbrev tdrEligible (c : TdrCandidate) : Prop :=
  c.citizen = true ∧ c.qualifiedInTradeField = true ∧ 20 ≤ c.experienceYears ∧
    45 ≤ c.ageAtEmployment ∧ c.ageAtEmployment ≤ 62

/-- **s. 9(2) against s. 8(2):** the two sector minimums cannot be met by a Commission of fewer
than five members, so a notification decreasing the number below five leaves s. 9(2)
unsatisfiable. -/
theorem tdr_s9_needs_five_members {members : Nat} {c : TdrComposition}
    (h : tdrCompositionValid members c) : 5 ≤ members := by
  rw [← h.1]
  exact Nat.add_le_add h.2.1 h.2.2

/-- **s. 8(1) with s. 9(2):** the default Commission of five is exactly two private-sector and
three public-sector members. -/
theorem tdr_s9_five_members_split {c : TdrComposition} (h : tdrCompositionValid 5 c) :
    c.privateSector = 2 ∧ c.publicSector = 3 := by
  have hp : c.privateSector ≤ 2 := by
    have h1 : c.privateSector + 3 ≤ c.privateSector + c.publicSector :=
      Nat.add_le_add_left h.2.2 _
    rw [h.1] at h1
    exact z_le_of_add_le_add_right (show c.privateSector + 3 ≤ 2 + 3 from h1)
  have hq : c.publicSector ≤ 3 := by
    have h1 : 2 + c.publicSector ≤ c.privateSector + c.publicSector :=
      Nat.add_le_add_right h.2.1 _
    rw [h.1] at h1
    exact z_le_of_add_le_add_left (show 2 + c.publicSector ≤ 2 + 3 from h1)
  exact ⟨Nat.le_antisymm hp h.2.1, Nat.le_antisymm hq h.2.2⟩

/-- Boundaries: the default is five; a Commission enlarged to seven may be 2 + 5 or 4 + 3 but not
5 + 2; a Commission cut to four admits no valid split; ages 45 and 62 and twenty years'
experience are the edges of eligibility. -/
theorem tdr_s8_s9_boundaries :
    tdrMemberCount none = 5 ∧ tdrMemberCount (some 7) = 7 ∧
    tdrCompositionValid 5 ⟨2, 3⟩ ∧ ¬ tdrCompositionValid 5 ⟨3, 2⟩ ∧
    tdrCompositionValid 7 ⟨2, 5⟩ ∧ tdrCompositionValid 7 ⟨4, 3⟩ ∧
    ¬ tdrCompositionValid 7 ⟨5, 2⟩ ∧
    ¬ tdrCompositionValid 4 ⟨2, 2⟩ ∧ ¬ tdrCompositionValid 4 ⟨1, 3⟩ ∧
    tdrEligible ⟨true, true, 20, 45⟩ ∧ tdrEligible ⟨true, true, 35, 62⟩ ∧
    ¬ tdrEligible ⟨true, true, 19, 50⟩ ∧ ¬ tdrEligible ⟨true, true, 25, 44⟩ ∧
    ¬ tdrEligible ⟨true, true, 40, 63⟩ ∧ ¬ tdrEligible ⟨false, true, 25, 50⟩ := by
  decide +kernel

/-! ### Section 13 — term of office -/

def tdrS13Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 13"
    pdfFile := tdraPdf
    pdfPage := 10
    verbatim := "The Chairman and members of the Commission shall be appointed for a term of three years on such salary, terms and conditions of service as may be prescribed by rules but not be less than the MP-I scale of the Government. The tenure of employment will be extendable for another three years on satisfactory performance or if necessary—subject to the approval of the division concerned. (2) The Chairman and members shall be eligible for re-appointment for such term or terms but shall cease to hold office on attaining the age of sixty-five years or the expiry of the term, whichever is earlier." }

/-- s. 13(1): the term, and the single extension, in years. -/
def tdrTermYears : Nat := 3

/-- s. 13(2): a member is in office in the year numbered `yearsServed` (counting from zero) of a
tenure of `tenureYears` only while the tenure has not expired and the age of sixty-five has not
been attained, whichever comes first. Ages are in completed years; reckoning by whole years is
a modelling choice, and it is coarser than the statute: "attaining the age of sixty-five years"
happens on a birthday, which generally falls part-way through a year of service. -/
abbrev tdrHoldsOffice (ageAtAppointment tenureYears yearsServed : Nat) : Prop :=
  yearsServed < tenureYears ∧ ageAtAppointment + yearsServed < 65

/-- **s. 9(1)(d) with s. 13:** AT WHOLE-YEAR GRANULARITY, the upper age of sixty-two at
employment lets every eligible appointee serve each of the three years of the first term before
reaching sixty-five. This holds only under the whole-year model of `tdrHoldsOffice` (or if
s. 9(1)(d) is read as an exact age of at most 62.0 at appointment). It is NOT a claim about
exact dates: a member appointed at sixty-two years and six months (still "62" in completed
years) attains sixty-five, and so ceases to hold office under s. 13(2), six months before
completing three full calendar years. -/
theorem tdr_s13_first_term_never_cut_by_age {c : TdrCandidate} (he : tdrEligible c)
    {yearsServed : Nat} (h : yearsServed < tdrTermYears) :
    tdrHoldsOffice c.ageAtEmployment tdrTermYears yearsServed :=
  ⟨h, Nat.add_lt_add_of_le_of_lt he.2.2.2.2 h⟩

/-- The age limb does bite on the extension: a member appointed at sixty-two and extended to six
years is out after three; one appointed at forty-five serves all six. -/
theorem tdr_s13_boundaries :
    tdrHoldsOffice 62 3 2 ∧ ¬ tdrHoldsOffice 62 3 3 ∧
    tdrHoldsOffice 62 6 2 ∧ ¬ tdrHoldsOffice 62 6 3 ∧
    tdrHoldsOffice 60 6 4 ∧ ¬ tdrHoldsOffice 60 6 5 ∧
    tdrHoldsOffice 45 6 5 ∧ ¬ tdrHoldsOffice 45 6 6 := by
  decide +kernel

/-! ### Sections 14(4), 15(2)(a), 16(2), 17 — vacancies, seed money, audit and report -/

def tdrS14Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 14(4)"
    pdfFile := tdraPdf
    pdfPage := 11
    verbatim := "A vacancy in the Commission caused by the death, resignation or removal of any, member or the Chairman shall be filled within thirty days of the occurrence of such vacancy." }

def tdrS15Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 15(2)(a)"
    pdfFile := tdraPdf
    pdfPage := 11
    verbatim := "five hundred million Rupees as initial seed money by division concerned;" }

def tdrS16Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 16(2)"
    pdfFile := tdraPdf
    pdfPage := 11
    verbatim := "Within sixty days after the end of each financial year, the Commission’s annual financial statements shall be audited by the Auditor-General of Pakistan or by a firm of chartered accountants nominated by the Auditor-General of Pakistan." }

def tdrS17Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 17 (opening words; the sentence continues on page 12)"
    pdfFile := tdraPdf
    pdfPage := 11
    verbatim := "Within ninety days from the end of each financial year, the" }

def tdrS17ContinuedText : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 17 (continued)"
    pdfFile := tdraPdf
    pdfPage := 12
    verbatim := "Commission shall submit to the division concerned an annual report of its work and activities" }

/-- s. 14(4): a vacancy is to be filled within thirty days of its occurrence. -/
abbrev tdrVacancyFilledInTime (occurred filled : Nat) : Prop := withinDays 30 occurred filled

/-- s. 15(2)(a): initial seed money of the Trade Dispute Resolution Fund, in rupees. -/
def tdrSeedMoneyRupees : Nat := 500000000

/-- s. 16(2): the audit within sixty days after the end of the financial year. -/
abbrev tdrAuditInTime (yearEnd audited : Nat) : Prop := withinDays 60 yearEnd audited

/-- s. 17: the annual report within ninety days from the end of the financial year. -/
abbrev tdrAnnualReportInTime (yearEnd submitted : Nat) : Prop := withinDays 90 yearEnd submitted

/-- **ss. 16(2), 17:** the audit window closes thirty days before the report window, so a day
in time for the audit is always in time for the report. -/
theorem tdr_audit_window_inside_report_window {yearEnd d : Nat} (h : tdrAuditInTime yearEnd d) :
    tdrAnnualReportInTime yearEnd d :=
  withinDays_mono (by decide +kernel) h

theorem tdr_admin_clock_boundaries :
    tdrVacancyFilledInTime 100 130 ∧ ¬ tdrVacancyFilledInTime 100 131 ∧
    tdrAuditInTime 0 60 ∧ ¬ tdrAuditInTime 0 61 ∧
    tdrAnnualReportInTime 0 90 ∧ ¬ tdrAnnualReportInTime 0 91 ∧
    tdrSeedMoneyRupees = 500 * 1000000 := by
  decide +kernel

/-! ### Sections 19 and 20(3)(b) — quorum, majority and casting vote -/

def tdrS19Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 19(3)–(5)"
    pdfFile := tdraPdf
    pdfPage := 12
    verbatim := "At any meeting of the Commission, the quorum shall be fifty percent of the members present and a fraction shall be rounded as one. (4) All questions arising at any meeting of the Commission shall be determined by a majority of votes of the members present and voting. (5) In the event of an equality of votes, the Chairman or member presiding shall have a casting vote." }

def tdrS20Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 20(3)(b)"
    pdfFile := tdraPdf
    pdfPage := 13
    verbatim := "shall be disregarded for the purpose of constitution of a quorum of the Commission." }

/-- Half of `n`, a fraction being rounded up to one. -/
def halfRoundedUp : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => halfRoundedUp n + 1

/-- `halfRoundedUp n` is the least whole number that is at least half of `n`. -/
theorem halfRoundedUp_spec : ∀ n : Nat, n ≤ 2 * halfRoundedUp n ∧ 2 * halfRoundedUp n ≤ n + 1
  | 0 => ⟨Nat.le_refl 0, Nat.zero_le 1⟩
  | 1 => ⟨Nat.le_succ 1, Nat.le_refl 2⟩
  | n + 2 => by
    have ih := halfRoundedUp_spec n
    change n + 2 ≤ 2 * (halfRoundedUp n + 1) ∧ 2 * (halfRoundedUp n + 1) ≤ n + 2 + 1
    rw [Nat.mul_add]
    exact ⟨Nat.add_le_add_right ih.1 2, Nat.add_le_add_right ih.2 2⟩

/-- s. 19(3): a quorum is fifty per cent, a fraction counting as one. The sub-section takes the
fifty per cent of "the members present"; a quorum reckoned on those present would be met by any
meeting at all, so the number on which the fifty per cent is reckoned is left to the caller.
`presentCounting` is the number present after leaving out, under s. 20(3)(b), any member who has
disclosed an interest. -/
abbrev tdrQuorumPresent (reckonedOn presentCounting : Nat) : Prop :=
  reckonedOn ≤ 2 * presentCounting

/-- s. 20(3)(b): members who have disclosed an interest are disregarded for the quorum. -/
def tdrPresentCounting (present interested : Nat) : Nat := present - interested

/-- **s. 19(3):** the cross-multiplied test is exactly "at least half, rounded up". -/
theorem tdr_s19_quorum_iff_half_rounded_up (reckonedOn present : Nat) :
    tdrQuorumPresent reckonedOn present ↔ halfRoundedUp reckonedOn ≤ present := by
  have spec := halfRoundedUp_spec reckonedOn
  constructor
  · intro hq
    by_cases hp : halfRoundedUp reckonedOn ≤ present
    · exact hp
    · have h1 : present + 1 ≤ halfRoundedUp reckonedOn := Nat.lt_of_not_ge hp
      have h2 : 2 * (present + 1) ≤ 2 * halfRoundedUp reckonedOn := Nat.mul_le_mul_left 2 h1
      have h3 : 2 * present + 2 ≤ reckonedOn + 1 := Nat.le_trans h2 spec.2
      have h4 : 2 * present + 1 ≤ reckonedOn := Nat.le_of_succ_le_succ h3
      exact absurd (Nat.le_trans h4 hq) (Nat.not_succ_le_self _)
  · intro hp
    exact Nat.le_trans spec.1 (Nat.mul_le_mul_left 2 hp)

/-- s. 19(4)–(5): a question is carried by a majority of the votes of those present and voting;
on an equality the presiding member's casting vote decides. -/
abbrev tdrQuestionCarried (ayes noes : Nat) (castingVoteFor : Bool) : Prop :=
  noes < ayes ∨ (ayes = noes ∧ castingVoteFor = true)

/-- The question is lost. -/
abbrev tdrQuestionLost (ayes noes : Nat) (castingVoteFor : Bool) : Prop :=
  ayes < noes ∨ (ayes = noes ∧ castingVoteFor = false)

/-- **s. 19(5):** the casting vote leaves no deadlock — every question is carried or lost. -/
theorem tdr_s19_no_deadlock (ayes noes : Nat) (castingVoteFor : Bool) :
    tdrQuestionCarried ayes noes castingVoteFor ∨ tdrQuestionLost ayes noes castingVoteFor := by
  cases Nat.lt_or_ge noes ayes with
  | inl h => exact Or.inl (Or.inl h)
  | inr h =>
    cases Nat.eq_or_lt_of_le h with
    | inl e =>
      cases castingVoteFor with
      | true => exact Or.inl (Or.inr ⟨e, rfl⟩)
      | false => exact Or.inr (Or.inr ⟨e, rfl⟩)
    | inr hlt => exact Or.inr (Or.inl hlt)

/-- **s. 19(4)–(5):** no question is both carried and lost. -/
theorem tdr_s19_not_both {ayes noes : Nat} {castingVoteFor : Bool}
    (hc : tdrQuestionCarried ayes noes castingVoteFor)
    (hl : tdrQuestionLost ayes noes castingVoteFor) : False := by
  cases hc with
  | inl h1 =>
    cases hl with
    | inl h2 => exact Nat.lt_asymm h1 h2
    | inr h2 => exact Nat.lt_irrefl _ (h2.1 ▸ h1)
  | inr h1 =>
    cases hl with
    | inl h2 => exact Nat.lt_irrefl _ (h1.1 ▸ h2)
    | inr h2 => exact Bool.noConfusion (h1.2.symm.trans h2.2)

/-- Boundaries: half of five rounded up is three; of four, two; three of five present is a
quorum, two is not; four present with two interested members count as two; a 2–2 tie goes with
the casting vote. -/
theorem tdr_s19_boundaries :
    halfRoundedUp 5 = 3 ∧ halfRoundedUp 4 = 2 ∧ halfRoundedUp 7 = 4 ∧ halfRoundedUp 1 = 1 ∧
    tdrQuorumPresent 5 3 ∧ ¬ tdrQuorumPresent 5 2 ∧
    tdrQuorumPresent 4 2 ∧ ¬ tdrQuorumPresent 4 1 ∧
    tdrPresentCounting 4 2 = 2 ∧ ¬ tdrQuorumPresent 5 (tdrPresentCounting 4 2) ∧
    tdrQuestionCarried 3 2 false ∧ tdrQuestionCarried 2 2 true ∧
    ¬ tdrQuestionCarried 2 2 false ∧ tdrQuestionLost 2 2 false ∧
    ¬ tdrQuestionCarried 2 3 true := by
  decide +kernel

/-! ### Section 26, proviso — powers that cannot be delegated -/

def tdrS26Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 26, proviso"
    pdfFile := tdraPdf
    pdfPage := 16
    verbatim := "Provided that powers conferred under sections 60, 61 and 62 shall not be delegated under this section." }

/-- s. 26, proviso: a power conferred by the section numbered `sectionNo` may be delegated
unless it is one of sections 60, 61 and 62. -/
abbrev tdrPowerDelegable (sectionNo : Nat) : Prop :=
  sectionNo ≠ 60 ∧ sectionNo ≠ 61 ∧ sectionNo ≠ 62

theorem tdr_s26_boundaries :
    tdrPowerDelegable 59 ∧ ¬ tdrPowerDelegable 60 ∧ ¬ tdrPowerDelegable 61 ∧
    ¬ tdrPowerDelegable 62 ∧ tdrPowerDelegable 35 := by
  decide +kernel

/-! ### Sections 33–34 — negotiation, allocation and self-allocation -/

def tdrS33Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 33(1)(a)–(c)"
    pdfFile := tdraPdf
    pdfPage := 18
    verbatim := "(a) shall seek to resolve the trade dispute by assisting the parties in conducting negotiations between themselves in order to arrive at an amicable settlement, within thirty days of the first appearance of the parties before the Commission; or (b) in the event where, according to clause (a), efforts to resolve the trade dispute through negotiations fail, shall assess the quantum of the claim and if it satisfies the minimum threshold, as may be prescribed by rules for the suit to be filed in the commercial bench of the High Court, the Commission shall refer the matter to a commercial bench of a High Court pursuant to section 52; or (c) in the event that the quantum of the claim does not meet the minimum threshold required for the suit to be filed in the commercial bench of the High Court, shall seek consent of the parties to do any one or more of the following, in any order, namely:__ (i) refer the dispute to conciliation in accordance with section 42; or (ii) refer the dispute to arbitration in accordance with section 48; or (iii) Initiate proceedings to reach a final determination." }

def tdrS34Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 34"
    pdfFile := tdraPdf
    pdfPage := 19
    verbatim := "If the parties to the trade dispute are unable to agree on any of the resolution methods stated wider sub-clauses (i) and (ii) of sub-section (1) of section 33, within thirty days of the suggested allocation by the Commission, or one more of the parties against whom complaint has been filed fails to appear at the date notified by the Commission in the notice to appear, the Commission may then initiate proceedings and reach a final determination in accordance with Part-V." }

/-- s. 33(1)(a): the Commission seeks a negotiated settlement within thirty days of the parties'
first appearance. -/
abbrev tdrNegotiationWindow (firstAppearance d : Nat) : Prop := withinDays 30 firstAppearance d

/-- Where a dispute goes once negotiations have failed. -/
inductive TdrTrack where
  | commercialBench
  | consensualMethods
  deriving DecidableEq, Repr

/-- s. 33(1)(b)–(c): after failed negotiations a claim that satisfies the minimum threshold
prescribed by rules is referred to a commercial bench of the High Court; a claim below it goes
to the consensual methods (conciliation, arbitration, or a final determination by the
Commission). The threshold itself is left to the rules and is a parameter here. -/
def tdrTrackAfterFailedNegotiation (claim threshold : Nat) : TdrTrack :=
  if threshold ≤ claim then TdrTrack.commercialBench else TdrTrack.consensualMethods

/-- s. 34: the Commission may itself proceed to a final determination when a respondent fails
to appear on the notified date, or when thirty days from the suggested allocation have gone by
without the parties agreeing on conciliation or arbitration. -/
abbrev tdrSelfAllocationOpen (suggestedOn today : Nat)
    (partiesAgreed respondentFailedToAppear : Bool) : Prop :=
  respondentFailedToAppear = true ∨ (partiesAgreed = false ∧ suggestedOn + 30 < today)

/-- **s. 33(1)(b):** a claim at or above the threshold goes to the commercial bench. -/
theorem tdr_s33_at_threshold_to_commercial_bench {claim threshold : Nat}
    (h : threshold ≤ claim) :
    tdrTrackAfterFailedNegotiation claim threshold = TdrTrack.commercialBench :=
  if_pos h

/-- **s. 33(1)(c):** a claim below the threshold stays with the consensual methods. -/
theorem tdr_s33_below_threshold_consensual {claim threshold : Nat} (h : claim < threshold) :
    tdrTrackAfterFailedNegotiation claim threshold = TdrTrack.consensualMethods :=
  if_neg (Nat.not_le_of_gt h)

/-- **s. 34:** a respondent's failure to appear opens self-allocation at once, without waiting
thirty days. -/
theorem tdr_s34_default_opens_self_allocation (suggestedOn today : Nat) (agreed : Bool) :
    tdrSelfAllocationOpen suggestedOn today agreed true :=
  Or.inl rfl

theorem tdr_s33_s34_boundaries :
    tdrNegotiationWindow 10 40 ∧ ¬ tdrNegotiationWindow 10 41 ∧
    tdrTrackAfterFailedNegotiation 5000000 5000000 = TdrTrack.commercialBench ∧
    tdrTrackAfterFailedNegotiation 4999999 5000000 = TdrTrack.consensualMethods ∧
    ¬ tdrSelfAllocationOpen 10 40 false false ∧
    tdrSelfAllocationOpen 10 41 false false ∧
    ¬ tdrSelfAllocationOpen 10 41 true false ∧
    tdrSelfAllocationOpen 10 11 true true := by
  decide +kernel

/-! ### Sections 35(4), 41 and 50(2) — determination, appeal and commercial-bench clocks -/

def tdrS35Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 35(4)"
    pdfFile := tdraPdf
    pdfPage := 19
    verbatim := "The Commission shall, except in special circumstances, reach its final determination within a period of four months and in no case more than six months after initiation of Proceedings." }

def tdrS41Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 41"
    pdfFile := tdraPdf
    pdfPage := 21
    verbatim := "Any party aggrieved by final determination of the Commission may, within fifteen days of the receipt thereof prefer an appeal to the commercial bench of the High Court concerned against such order." }

def tdrS50Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 50(2)"
    pdfFile := tdraPdf
    pdfPage := 23
    verbatim := "The commercial bench shall decide the dispute within a period of four months from the date of referral of the dispute by the Commission." }

/-- s. 35(4): the months allowed for the final determination — four, or six in special
circumstances. -/
def tdrDeterminationMonths (specialCircumstances : Bool) : Nat :=
  if specialCircumstances then 6 else 4

/-- s. 35(4): the final determination is reached in time. -/
abbrev tdrDeterminationTimely (specialCircumstances : Bool) (initiated determined : CalDate) :
    Prop :=
  withinMonthsAfter (tdrDeterminationMonths specialCircumstances) initiated determined

/-- s. 41: the appeal is preferred within fifteen days of receipt of the final determination.
The Act itself contains no provision for admitting a late appeal; whether the general law of
limitation supplies one is outside this file, so the predicate states only the period. -/
abbrev tdrAppealWithinPeriod (received filed : Nat) : Prop := withinDays 15 received filed

/-- s. 50(2): the commercial bench decides within four months from the date of referral. -/
abbrev tdrBenchDecisionTimely (referred decided : CalDate) : Prop :=
  withinMonthsAfter 4 referred decided

/-- **s. 35(4):** special circumstances or not, a timely determination is never more than six
months after initiation. -/
theorem tdr_s35_never_beyond_six_months {special : Bool} {initiated determined : CalDate}
    (h : tdrDeterminationTimely special initiated determined) :
    withinMonthsAfter 6 initiated determined := by
  cases special with
  | true => exact h
  | false => exact withinMonthsAfter_mono (by decide +kernel) h

/-- **s. 35(4):** a determination within four months is timely whether or not there are special
circumstances. -/
theorem tdr_s35_four_months_always_timely {initiated determined : CalDate} (special : Bool)
    (h : withinMonthsAfter 4 initiated determined) :
    tdrDeterminationTimely special initiated determined := by
  cases special with
  | true => exact withinMonthsAfter_mono (by decide +kernel) h
  | false => exact h

theorem tdr_clock_boundaries :
    tdrDeterminationTimely false ⟨2024, 3, 10⟩ ⟨2024, 7, 10⟩ ∧
    ¬ tdrDeterminationTimely false ⟨2024, 3, 10⟩ ⟨2024, 7, 11⟩ ∧
    tdrDeterminationTimely true ⟨2024, 3, 10⟩ ⟨2024, 9, 10⟩ ∧
    ¬ tdrDeterminationTimely true ⟨2024, 3, 10⟩ ⟨2024, 9, 11⟩ ∧
    tdrAppealWithinPeriod 100 115 ∧ ¬ tdrAppealWithinPeriod 100 116 ∧
    ¬ tdrAppealWithinPeriod 100 99 ∧
    tdrBenchDecisionTimely ⟨2024, 10, 31⟩ ⟨2025, 2, 28⟩ ∧
    ¬ tdrBenchDecisionTimely ⟨2024, 10, 31⟩ ⟨2025, 3, 1⟩ := by
  decide +kernel

/-! ### Section 57 — false information -/

def tdrS57Text : StatutoryText :=
  { act := "Trade Dispute Resolution Act, 2022 (LVI of 2023)"
    citation := "Section 57"
    pdfFile := tdraPdf
    pdfPage := 26
    verbatim := "shall be guilty of an offence and shall on conviction be liable to imprisonment for a term which may extend to three years, or a fine not exceeding five million rupees, or both." }

/-- A sentence under s. 57: imprisonment in months and a fine in rupees (zero for none). -/
structure TdrSentence where
  imprisonmentMonths : Nat
  fineRupees : Nat
  deriving Repr

/-- s. 57: imprisonment up to three years, or a fine up to five million rupees, or both. -/
abbrev tdrSentenceLawful (s : TdrSentence) : Prop :=
  s.imprisonmentMonths ≤ 36 ∧ s.fineRupees ≤ 5000000 ∧
    (0 < s.imprisonmentMonths ∨ 0 < s.fineRupees)

theorem tdr_s57_boundaries :
    tdrSentenceLawful ⟨36, 0⟩ ∧ tdrSentenceLawful ⟨0, 5000000⟩ ∧
    tdrSentenceLawful ⟨36, 5000000⟩ ∧ ¬ tdrSentenceLawful ⟨37, 0⟩ ∧
    ¬ tdrSentenceLawful ⟨0, 5000001⟩ ∧ ¬ tdrSentenceLawful ⟨0, 0⟩ := by
  decide +kernel

/-! ## Part III. Benami Transactions (Prohibition) Act, 2017 (V of 2017) -/

/-! ### Sections 6(2), 9, 10(2), 29(1), 32 — the Adjudicating Authority and the Tribunal -/

def benS6Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 6(2)"
    pdfFile := benamiPdf
    pdfPage := 8
    verbatim := "Adjudicating Authority shall consist of a Chairperson and at least two other members." }

def benS9Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Sections 9 and 10(2)"
    pdfFile := benamiPdf
    pdfPage := 9
    verbatim := "Chairperson and members of the Adjudicating Authority shall hold office for a term not exceeding three years from the date on which they enter upon their office or until they attain the age of sixty-two years, whichever is earlier, and. shall not be eligible for re-appointment. | (2) Any vacancy caused in the office of the Chairperson or any other member shall be filled in within a period of three months from the date on which such vacancy occurs." }

def benS29Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 29(1)"
    pdfFile := benamiPdf
    pdfPage := 15
    verbatim := "The Tribunal shall consist of a Chairperson and at least two other Members of which one shall be a Judicial Member and other shall be an Accountant Member." }

def benS32Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Sections 31(2) and 32"
    pdfFile := benamiPdf
    pdfPage := 16
    verbatim := "(2) Any vacancy caused in the office of the Chairperson or any other Member shall be filled in within a period of three months from the date on which such vacancy occurs. | Tribunal shall hold office for a term not exceeding three years from the date on which they enter upon their office, or until they attain the age of sixty-five years, whichever is earlier and shall not be eligible for re-appointment." }

/-- The two bodies the Act sets up above the Initiating Officer. -/
inductive BenBody where
  | adjudicatingAuthority
  | appellateTribunal
  deriving DecidableEq, Repr

/-- s. 6(2): a Chairperson and at least two other members. -/
abbrev benAuthorityConstituted (otherMembers : Nat) : Prop := 2 ≤ otherMembers

/-- s. 29(1): a Chairperson and at least two other Members, one a Judicial Member and the other
an Accountant Member. -/
abbrev benTribunalConstituted (judicialMembers accountantMembers : Nat) : Prop :=
  1 ≤ judicialMembers ∧ 1 ≤ accountantMembers

/-- ss. 9, 32: the age at which office ends — sixty-two for the Adjudicating Authority,
sixty-five for the Tribunal. -/
def benAgeLimit : BenBody → Nat
  | .adjudicatingAuthority => 62
  | .appellateTribunal => 65

/-- ss. 9, 32: an appointment is for a term not exceeding three years and may not be a
re-appointment. -/
abbrev benAppointmentValid (termYears : Nat) (heldTheOfficeBefore : Bool) : Prop :=
  termYears ≤ 3 ∧ heldTheOfficeBefore = false

/-- ss. 9, 32: in office in the year numbered `yearsServed` (from zero) only while the term has
not run out and the age limit has not been attained, whichever is earlier. Ages are in
completed years; reckoning by whole years is a modelling choice. For a member whose birthday
falls part-way through a year of service, the model can over-include part of a year: it keeps
the member in office for the whole of a service year in which, on exact dates, the age limit is
attained, whereas the statute ends the office on that birthday itself. -/
abbrev benHoldsOffice (b : BenBody) (termYears ageAtEntry yearsServed : Nat) : Prop :=
  yearsServed < termYears ∧ ageAtEntry + yearsServed < benAgeLimit b

/-- ss. 10(2), 31(2): a vacancy is to be filled within three months of its occurrence. -/
abbrev benVacancyFilledInTime (occurred filled : CalDate) : Prop :=
  withinMonthsAfter 3 occurred filled

/-- **s. 6(2):** a constituted Adjudicating Authority has at least three members in all. -/
theorem ben_s6_at_least_three {otherMembers : Nat} (h : benAuthorityConstituted otherMembers) :
    3 ≤ 1 + otherMembers :=
  Nat.add_le_add_left h 1

/-- **s. 29(1):** a constituted Tribunal has at least three Members in all. -/
theorem ben_s29_at_least_three {j a : Nat} (h : benTribunalConstituted j a) : 3 ≤ 1 + (j + a) :=
  Nat.add_le_add_left (Nat.add_le_add h.1 h.2) 1

/-- **ss. 9, 32:** with no re-appointment and a three-year ceiling, nobody serves a fourth year
on either body. -/
theorem ben_no_fourth_year {b : BenBody} {termYears ageAtEntry yearsServed : Nat} {before : Bool}
    (hv : benAppointmentValid termYears before)
    (h : benHoldsOffice b termYears ageAtEntry yearsServed) : yearsServed < 3 :=
  Nat.lt_of_lt_of_le h.1 hv.1

/-- **s. 9 against s. 32:** the Tribunal's age limit is the higher, so a tenure possible on the
Adjudicating Authority is possible on the Tribunal at the same age. -/
theorem ben_tribunal_age_limit_wider {termYears ageAtEntry yearsServed : Nat}
    (h : benHoldsOffice BenBody.adjudicatingAuthority termYears ageAtEntry yearsServed) :
    benHoldsOffice BenBody.appellateTribunal termYears ageAtEntry yearsServed :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 (by decide +kernel)⟩

theorem ben_bodies_boundaries :
    benAuthorityConstituted 2 ∧ ¬ benAuthorityConstituted 1 ∧
    benTribunalConstituted 1 1 ∧ ¬ benTribunalConstituted 2 0 ∧
    benAppointmentValid 3 false ∧ ¬ benAppointmentValid 4 false ∧ ¬ benAppointmentValid 2 true ∧
    benHoldsOffice .adjudicatingAuthority 3 60 1 ∧ ¬ benHoldsOffice .adjudicatingAuthority 3 60 2 ∧
    benHoldsOffice .appellateTribunal 3 62 2 ∧ ¬ benHoldsOffice .appellateTribunal 3 63 2 ∧
    benVacancyFilledInTime ⟨2024, 1, 31⟩ ⟨2024, 4, 30⟩ ∧
    ¬ benVacancyFilledInTime ⟨2024, 1, 31⟩ ⟨2024, 5, 1⟩ := by
  decide +kernel

/-! ### Section 20 — impounding of documents -/

def benS20Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 20(1)–(3)"
    pdfFile := benamiPdf
    pdfPage := 11
    verbatim := "it may impound and retain them for a period not exceeding three months: Provided that the period for retention may be extended beyond a period exceeding three months: Provided further that the Authority shall record the reasons in writing for extension of retention. (2) Where the Authority impounding and retaining the books of account or other documents or computer under sub-section (1) is the Initiating Officer, he shall obtain approval of the Approving Authority within a period of fifteen days from the date of initial impounding and seek further approval of the Approving Authority for extending the period of initial retention, before the expiry of the period of initial retention, if so required. (3) The period of retention of the books of account or other documents under sub-section (1) shall in no case exceed a period of thirty days from the date of conclusion of all the proceedings under this Act." }

/-- s. 20(1): the initial retention of impounded material runs for at most three months. This
is the DATE CLOCK only; whether an extension beyond it is lawful (recorded reasons, approvals)
is the separate gate `benRetentionLawful`. -/
abbrev benInitialRetention (impounded d : CalDate) : Prop := withinMonthsAfter 3 impounded d

/-- s. 20(2): an Initiating Officer who impounds must obtain the Approving Authority's approval
within fifteen days from the date of initial impounding. This is the fifteen-day clock of the
Act; the reference to the Adjudicating Authority under s. 22(5) runs on a different one. -/
abbrev benImpoundApprovalTimely (impoundedOn approvedOn : Nat) : Prop :=
  withinDays 15 impoundedOn approvedOn

/-- The facts of one retention of impounded books, documents or a computer. -/
structure BenRetention where
  byInitiatingOfficer : Bool
  approvedWithinFifteenDays : Bool
  extendedBeyondThreeMonths : Bool
  reasonsRecorded : Bool
  furtherApprovalBeforeExpiry : Bool
  deriving Repr

/-- s. 20(3): retention in no case exceeds thirty days from the conclusion of all proceedings.
`none` means the proceedings have not concluded. -/
def benWithinOuterLimit (today : Nat) : Option Nat → Prop
  | none => True
  | some concluded => today ≤ concluded + 30

instance benDecWithinOuterLimit (today : Nat) :
    (c : Option Nat) → Decidable (benWithinOuterLimit today c)
  | none => isTrue True.intro
  | some concluded => (inferInstance : Decidable (today ≤ concluded + 30))

/-- s. 20(1)–(3): an Initiating Officer needs approval within fifteen days; an extension beyond
three months needs recorded reasons and, for an Initiating Officer, further approval before the
initial period expires (the words "if so required" are read as referring to the case where an
extension is sought); and the thirty-day outer limit after conclusion holds in every case.
This predicate models the statutory APPROVAL/EXTENSION GATE: `extendedBeyondThreeMonths` is a
fact supplied by the caller, and the three-month date clock itself is modelled separately by
`benInitialRetention`; the two are not linked here. -/
abbrev benRetentionLawful (r : BenRetention) (today : Nat) (proceedingsConcluded : Option Nat) :
    Prop :=
  (r.byInitiatingOfficer = true → r.approvedWithinFifteenDays = true) ∧
  (r.extendedBeyondThreeMonths = true →
    r.reasonsRecorded = true ∧
    (r.byInitiatingOfficer = true → r.furtherApprovalBeforeExpiry = true)) ∧
  benWithinOuterLimit today proceedingsConcluded

/-- **s. 20(3):** once thirty days have passed since all proceedings concluded, no approval and
no recorded reasons keep the retention lawful. -/
theorem ben_s20_outer_limit_absolute (r : BenRetention) {today concluded : Nat}
    (h : concluded + 30 < today) : ¬ benRetentionLawful r today (some concluded) :=
  fun hl => Nat.not_le_of_gt h hl.2.2

theorem ben_s20_boundaries :
    benImpoundApprovalTimely 100 115 ∧ ¬ benImpoundApprovalTimely 100 116 ∧
    benInitialRetention ⟨2024, 1, 10⟩ ⟨2024, 4, 10⟩ ∧
    ¬ benInitialRetention ⟨2024, 1, 10⟩ ⟨2024, 4, 11⟩ ∧
    benRetentionLawful ⟨true, true, false, false, false⟩ 50 none ∧
    ¬ benRetentionLawful ⟨true, false, false, false, false⟩ 50 none ∧
    benRetentionLawful ⟨false, false, false, false, false⟩ 50 none := by
  decide +kernel

/-- Extensions: reasons must be recorded; an Initiating Officer also needs further approval;
and the thirtieth day after conclusion is the last. -/
theorem ben_s20_extension_boundaries :
    ¬ benRetentionLawful ⟨false, false, true, false, false⟩ 200 none ∧
    benRetentionLawful ⟨false, false, true, true, false⟩ 200 none ∧
    ¬ benRetentionLawful ⟨true, true, true, true, false⟩ 200 none := by
  decide +kernel

theorem ben_s20_outer_limit_boundaries :
    benRetentionLawful ⟨true, true, true, true, true⟩ 200 none ∧
    benRetentionLawful ⟨true, true, true, true, true⟩ 530 (some 500) ∧
    ¬ benRetentionLawful ⟨true, true, true, true, true⟩ 531 (some 500) := by
  decide +kernel

/-! ### Section 22 — notice, provisional attachment and reference -/

def benS22_3Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 22(3)"
    pdfFile := benamiPdf
    pdfPage := 12
    verbatim := "he may, with the prior approval of the Approving Authority and by order in writing, attach provisionally property in the manner as may be prescribed, for a period not exceeding ninety days from the date of issue of notice under sub-section (I)." }

def benS22_4Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 22(4)"
    pdfFile := benamiPdf
    pdfPage := 12
    verbatim := "shall, within a period of ninety days from the date of issue of notice under sub-section (1) (a) where the provisional attachment has been made under sub-section (3), (i) pass an order continuing the provisional attachment of the property with the prior approval of the Approving Authority, till the passing of the order made by the Adjudicating Authority under sub-section (3) of section 24; or (ii) revoke the provisional attachment of the property with the prior approval of the Approving Authority; | (i) pass an order provisionally attaching the property with the prior approval of the Approving Authority, till the date of passing of the order by the Adjudicating Authority under sub-section (3) of section 24; (ii) decide not to attach the property as specified in the notice, with the" }

def benS22_5Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 22(5) (closing words; the sub-section begins on page 12)"
    pdfFile := benamiPdf
    pdfPage := 13
    verbatim := "he shall, within sixty days from the date of the attachment, draw up a statement of the case and refer it to the Adjudicating Authority." }

/-- s. 22(3): a provisional attachment needs the Approving Authority's prior approval and lasts
no longer than the ninetieth day from the date of issue of the show-cause notice — the ninety
days run from the NOTICE, not from the attachment. (The Initiating Officer's opinion that the
property may be alienated during the notice period is a further precondition, not modelled.) -/
abbrev benProvisionalAttachmentValid (priorApproval : Bool)
    (noticeIssued attachedOn lastDay : Nat) : Prop :=
  priorApproval = true ∧ noticeIssued ≤ attachedOn ∧ attachedOn ≤ lastDay ∧
    lastDay ≤ noticeIssued + 90

/-- The four courses open to the Initiating Officer under s. 22(4). -/
inductive BenS22Decision where
  | continueAttachment
  | revokeAttachment
  | attachProvisionally
  | declineToAttach
  deriving DecidableEq, Repr

/-- s. 22(4): within ninety days from the date of issue of the notice, and always with the prior
approval of the Approving Authority, the Initiating Officer continues or revokes an existing
provisional attachment, or — where there is none — attaches or decides not to attach. -/
abbrev benS22DecisionValid (provisionallyAttached priorApproval : Bool) (dec : BenS22Decision)
    (noticeIssued decidedOn : Nat) : Prop :=
  priorApproval = true ∧ withinDays 90 noticeIssued decidedOn ∧
  (provisionallyAttached = true →
    dec = BenS22Decision.continueAttachment ∨ dec = BenS22Decision.revokeAttachment) ∧
  (provisionallyAttached = false →
    dec = BenS22Decision.attachProvisionally ∨ dec = BenS22Decision.declineToAttach)

/-- s. 22(5): a reference to the Adjudicating Authority follows only an order continuing the
attachment or an order provisionally attaching the property. -/
abbrev benReferenceRequired (dec : BenS22Decision) : Prop :=
  dec = BenS22Decision.continueAttachment ∨ dec = BenS22Decision.attachProvisionally

/-- s. 22(5): the number of days allowed for the reference. -/
def benReferenceDays : Nat := 60

/-- s. 22(5): the statement of the case is drawn up and referred within sixty days from the date
of the attachment. Where an earlier provisional attachment is continued, the sub-section does
not say whether "the attachment" is the original attachment or the continuing order; the date
is supplied by the caller. -/
abbrev benReferenceTimely (attachmentDate referredOn : Nat) : Prop :=
  withinDays benReferenceDays attachmentDate referredOn

/-- **s. 22(3):** an attachment made `delay` days after the notice can last at most `90 - delay`
days — delay and duration together never exceed ninety. -/
theorem ben_s22_attachment_clock_runs_from_notice {approval : Bool} {notice delay duration : Nat}
    (h : benProvisionalAttachmentValid approval notice (notice + delay)
      (notice + delay + duration)) : delay + duration ≤ 90 := by
  have h1 : notice + delay + duration ≤ notice + 90 := h.2.2.2
  rw [Nat.add_assoc] at h1
  exact z_le_of_add_le_add_left h1

/-- **s. 22(4):** nothing can be done under the sub-section without prior approval. -/
theorem ben_s22_every_course_needs_approval (attached : Bool) (dec : BenS22Decision)
    (notice decided : Nat) : ¬ benS22DecisionValid attached false dec notice decided :=
  fun h => Bool.noConfusion h.1

/-- **s. 22(4)–(5):** revoking, or deciding not to attach, ends the matter without a reference.
-/
theorem ben_s22_no_reference_without_attachment :
    ¬ benReferenceRequired BenS22Decision.revokeAttachment ∧
    ¬ benReferenceRequired BenS22Decision.declineToAttach := by
  decide +kernel

/-- **s. 22(4)–(5) end to end:** whichever attachment date is taken, it is not later than the
ninetieth day from the notice, so a timely reference reaches the Adjudicating Authority within
one hundred and fifty days of the notice. -/
theorem ben_s22_reference_within_150_days_of_notice {notice attachmentDate referredOn : Nat}
    (ha : withinDays 90 notice attachmentDate) (hr : benReferenceTimely attachmentDate referredOn) :
    withinDays 150 notice referredOn :=
  withinDays_chain ha hr

/-- Boundaries. The reference clock is sixty days: the sixtieth day is in time, the sixty-first
is not, and a reference on the sixteenth day is in time. An attachment made on the eightieth
day after the notice expires ten days later. -/
theorem ben_s22_boundaries :
    benReferenceDays = 60 ∧
    benReferenceTimely 200 216 ∧ benReferenceTimely 200 260 ∧ ¬ benReferenceTimely 200 261 ∧
    benProvisionalAttachmentValid true 0 0 90 ∧ ¬ benProvisionalAttachmentValid true 0 0 91 ∧
    benProvisionalAttachmentValid true 0 80 90 ∧ ¬ benProvisionalAttachmentValid true 0 80 91 ∧
    ¬ benProvisionalAttachmentValid false 0 0 30 := by
  decide +kernel

/-- The ninetieth day from the notice is the last for the s. 22(4) decision, and the courses
open depend on whether the property is already provisionally attached. -/
theorem ben_s22_decision_boundaries :
    benS22DecisionValid true true .continueAttachment 0 90 ∧
    ¬ benS22DecisionValid true true .continueAttachment 0 91 ∧
    ¬ benS22DecisionValid true true .attachProvisionally 0 50 := by
  decide +kernel

theorem ben_s22_unattached_decision_boundaries :
    benS22DecisionValid false true .attachProvisionally 0 50 ∧
    benS22DecisionValid false true .declineToAttach 0 50 ∧
    ¬ benS22DecisionValid false true .revokeAttachment 0 50 := by
  decide +kernel

/-! ### Section 24 — adjudication -/

def benS24_1Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 24(1), provisos"
    pdfFile := benamiPdf
    pdfPage := 13
    verbatim := "Provided that the Adjudicating Authority shall issue notice within a period of thirty days from the date on which a reference has been received: Provided further that the notice shall provide a period of not less than thirty days to the person to whom the notice is issued to furnish the information sought." }

def benS24_7Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 24(5) and (7)"
    pdfFile := benamiPdf
    pdfPage := 14
    verbatim := "he shall provisionally attach such property and such property shall be deemed to be a property referred to him on the date of receipt of tho reference under sub-section (5) of section 22. | (7) No order under sub-section (3) shall be passed after the expiry of one year from the receipt of the reference under sub-section (5) of section 22." }

/-- s. 24(1), first proviso: the Adjudicating Authority issues its notice within thirty days
from the date on which the reference was received. -/
abbrev benS24NoticeTimely (referenceReceived noticeIssued : Nat) : Prop :=
  withinDays 30 referenceReceived noticeIssued

/-- s. 24(1), second proviso: the notice must allow not less than thirty days to respond. -/
abbrev benS24ResponsePeriodValid (daysAllowed : Nat) : Prop := 30 ≤ daysAllowed

/-- s. 24(7): no order under s. 24(3) after the expiry of one year from receipt of the
reference. The Act gives no power to extend this year. -/
abbrev benS24OrderInTime (referenceReceived ordered : CalDate) : Prop :=
  withinYearsAfter 1 referenceReceived ordered

/-- s. 24(5): further property that the Adjudicating Authority attaches in the course of the
proceedings is deemed referred on the date the original reference was received. -/
def benS24DeemedReferenceDate (originalReferenceReceived _furtherPropertyAttached : CalDate) :
    CalDate :=
  originalReferenceReceived

/-- **s. 24(5) with s. 24(7):** further property found late in the proceedings gets no fresh
year — the order concerning it is in time exactly when an order on the original reference would
be. -/
theorem ben_s24_added_property_shares_the_year (received attached ordered : CalDate) :
    benS24OrderInTime (benS24DeemedReferenceDate received attached) ordered ↔
      benS24OrderInTime received ordered :=
  Iff.rfl

theorem ben_s24_boundaries :
    benS24NoticeTimely 10 40 ∧ ¬ benS24NoticeTimely 10 41 ∧
    benS24ResponsePeriodValid 30 ∧ ¬ benS24ResponsePeriodValid 29 ∧
    benS24OrderInTime ⟨2024, 3, 15⟩ ⟨2025, 3, 15⟩ ∧
    ¬ benS24OrderInTime ⟨2024, 3, 15⟩ ⟨2025, 3, 16⟩ ∧
    ¬ benS24OrderInTime (benS24DeemedReferenceDate ⟨2024, 3, 15⟩ ⟨2025, 1, 10⟩)
      ⟨2025, 3, 16⟩ := by
  decide +kernel

/-! ### Sections 25(2), 27(2)(a) and 54 — transferees and possession -/

def benS25Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 25(2)"
    pdfFile := benamiPdf
    pdfPage := 14
    verbatim := "shall apply to a property held or acquired by a person from the Benamidar for adequate consideration, prior to the issuance of notice under sub-section (I) of section 22, without having knowledge of the Benami transaction." }

def benS27Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 27(2)(a)"
    pdfFile := benamiPdf
    pdfPage := 15
    verbatim := "by notice in writing, order within seven days of the date of the service of notice, any person who may be in possession of the Benami property, to surrender or deliver possession thereof to the Administrator or any other person duly authorized in writing by him in this behalf; and" }

def benS54Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 54 (closing words; the section begins on page 22)"
    pdfFile := benamiPdf
    pdfPage := 23
    verbatim := "mode whatsoever, the transfer shall, for the purposes of the proceedings under this Act, be ignored and if the property is subsequently confiscated by the Federal Government under section 25, then, the transfer of the property shall be deemed to be null and void." }

/-- A person who took the property from the Benamidar. -/
structure BenTransferee where
  adequateConsideration : Bool
  acquiredOn : Nat
  knewOfBenamiTransaction : Bool
  deriving Repr

/-- s. 25(2): confiscation does not reach property acquired from the Benamidar for adequate
consideration, before the s. 22(1) notice issued, and without knowledge of the Benami
transaction. -/
abbrev benTransfereeProtected (t : BenTransferee) (noticeIssued : Nat) : Prop :=
  t.adequateConsideration = true ∧ t.acquiredOn < noticeIssued ∧
    t.knewOfBenamiTransaction = false

/-- s. 54: a transfer made after the issue of the s. 22 notice is ignored in the proceedings. -/
abbrev benTransferIgnored (transferredOn noticeIssued : Nat) : Prop := noticeIssued < transferredOn

/-- s. 27(2)(a): possession is to be surrendered within seven days of service of the notice. -/
abbrev benSurrenderInTime (served surrendered : Nat) : Prop := withinDays 7 served surrendered

/-- **s. 25(2) and s. 54 never overlap:** a transfer that s. 54 ignores can never be one that
s. 25(2) protects, whatever the price paid and whatever the buyer knew. -/
theorem ben_post_notice_transfer_never_protected {t : BenTransferee} {noticeIssued : Nat}
    (h : benTransferIgnored t.acquiredOn noticeIssued) : ¬ benTransfereeProtected t noticeIssued :=
  fun hp => Nat.lt_asymm h hp.2.1

theorem ben_s25_boundaries :
    benTransfereeProtected ⟨true, 99, false⟩ 100 ∧
    ¬ benTransfereeProtected ⟨true, 100, false⟩ 100 ∧
    ¬ benTransfereeProtected ⟨false, 99, false⟩ 100 ∧
    ¬ benTransfereeProtected ⟨true, 99, true⟩ 100 ∧
    benTransferIgnored 101 100 ∧ ¬ benTransferIgnored 100 100 ∧
    benSurrenderInTime 10 17 ∧ ¬ benSurrenderInTime 10 18 := by
  decide +kernel

/-! ### Sections 44, 45 and 47 — appeals and rectification -/

def benS44Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 44(1)–(2), (5)"
    pdfFile := benamiPdf
    pdfPage := 19
    verbatim := "within a period of forty-five days from the date of receipt of the order. (2) The Tribunal may entertain any appeal after the said period of forty five days, if it is satisfied that the appellant was prevented. by sufficient cause. from filing the appeal in time. | (5) The Tribunal may, as far as possible, hear and finally decide the appeal within a period of one year from the last date of the month in which the appeal is filed." }

def benS45Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 45(1)"
    pdfFile := benamiPdf
    pdfPage := 19
    verbatim := "The Adjudicating Authority or the Tribunal may by order in writing amend any order passed by it to rectify any mistake apparent from record on its own motion or any mistake brought to its notice, within a period of one year from the end of the financial year in which the order was passed." }

def benS47Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 47(1)–(2), (4)"
    pdfFile := benamiPdf
    pdfPage := 20
    verbatim := "may file an appeal to the concerned High Court within a period of sixty days from the date of service of the decision or order of the Tribunal to him on any question of law arising out of such order. (2) The High Court may entertain any appeal after the expiry of said period of sixty days. if it is satisfied that the appellant was prevented by sufficient cause from filing the appeal within the period specified in sub-section (1). | (4) The appeal to the High Court under this section shall be heard by a Bench of not less than two judges of the High Court." }

/-- An appeal period of `limitDays` with the Act's own late-appeal clause: an appeal after the
period may be entertained where the appellant was prevented by sufficient cause. -/
abbrev benAppealEntertainable (limitDays start filed : Nat) (sufficientCause : Bool) : Prop :=
  start ≤ filed ∧ (filed ≤ start + limitDays ∨ sufficientCause = true)

/-- s. 44(1)–(2): forty-five days from receipt of the Adjudicating Authority's order. -/
abbrev benTribunalAppealEntertainable (orderReceived filed : Nat) (sufficientCause : Bool) :
    Prop :=
  benAppealEntertainable 45 orderReceived filed sufficientCause

/-- s. 47(1)–(2): sixty days from service of the Tribunal's decision, and only on a question of
law. -/
abbrev benHighCourtAppealEntertainable (served filed : Nat)
    (sufficientCause questionOfLaw : Bool) : Prop :=
  benAppealEntertainable 60 served filed sufficientCause ∧ questionOfLaw = true

/-- s. 47(4): the High Court bench has not less than two judges. -/
abbrev benHighCourtBenchValid (judges : Nat) : Prop := 2 ≤ judges

/-- s. 44(5): the Tribunal's target — "may, as far as possible" — is one year from the last date
of the month in which the appeal is filed, that is, any day up to the end of the same month of
the following year. The sub-section attaches no consequence to missing it. -/
abbrev benTribunalTargetMet (filed decided : CalDate) : Prop :=
  onOrBefore filed decided ∧ decided.monthIndex ≤ filed.monthIndex + 12

/-- s. 45(1): rectification within one year from the end of the financial year in which the
order was passed. The Act does not define the financial year; its last day is supplied by the
caller. -/
abbrev benRectificationInTime (orderPassed financialYearEnd rectified : CalDate) : Prop :=
  onOrBefore orderPassed rectified ∧
    (onOrBefore rectified financialYearEnd ∨ withinYearsAfter 1 financialYearEnd rectified)

/-- **ss. 44(1), 47(1):** an appeal within the period is entertainable without showing cause. -/
theorem ben_appeal_in_time_needs_no_cause {limitDays start filed : Nat}
    (h : withinDays limitDays start filed) (cause : Bool) :
    benAppealEntertainable limitDays start filed cause :=
  ⟨h.1, Or.inl h.2⟩

/-- **ss. 44(2), 47(2):** after the period, the appeal is entertainable exactly when sufficient
cause is shown. -/
theorem ben_late_appeal_iff_sufficient_cause {limitDays start filed : Nat}
    (hlate : start + limitDays < filed) (cause : Bool) :
    benAppealEntertainable limitDays start filed cause ↔ cause = true := by
  constructor
  · intro h
    cases h.2 with
    | inl hle => exact absurd hle (Nat.not_le_of_gt hlate)
    | inr hc => exact hc
  · intro hc
    exact ⟨Nat.le_trans (Nat.le_add_right start limitDays) (Nat.le_of_lt hlate), Or.inr hc⟩

/-- **s. 44 against s. 47:** the High Court period is fifteen days longer — a filing day that
would be in time before the Tribunal is in time before the High Court. -/
theorem ben_high_court_period_longer {start filed : Nat} {cause : Bool}
    (h : benAppealEntertainable 45 start filed cause) :
    benAppealEntertainable 60 start filed cause :=
  ⟨h.1, h.2.elim (fun hle => Or.inl (Nat.le_trans hle (Nat.add_le_add_left (by decide +kernel) _)))
    Or.inr⟩

/-- **s. 44(5):** a decision within one year of the filing date always meets the Tribunal's
target, which runs to the end of the month. -/
theorem ben_s44_target_at_least_a_year {filed decided : CalDate}
    (h : withinYearsAfter 1 filed decided) : benTribunalTargetMet filed decided :=
  ⟨h.1, h.2.elim Nat.le_of_lt (fun he => Nat.le_of_eq he.1)⟩

theorem ben_appeal_boundaries :
    benTribunalAppealEntertainable 100 145 false ∧ ¬ benTribunalAppealEntertainable 100 146 false ∧
    benTribunalAppealEntertainable 100 146 true ∧ ¬ benTribunalAppealEntertainable 100 99 true ∧
    benHighCourtAppealEntertainable 100 160 false true ∧
    ¬ benHighCourtAppealEntertainable 100 161 false true ∧
    benHighCourtAppealEntertainable 100 161 true true ∧
    ¬ benHighCourtAppealEntertainable 100 120 false false ∧
    benHighCourtBenchValid 2 ∧ ¬ benHighCourtBenchValid 1 := by
  decide +kernel

/-- The Tribunal's target runs to the end of the month (31 March 2025 for an appeal filed on
1 March 2024, although that is more than a year after filing); rectification of an order passed
on 10 August 2023 in a financial year ending 30 June 2024 is open until 30 June 2025. -/
theorem ben_target_and_rectification_boundaries :
    benTribunalTargetMet ⟨2024, 3, 1⟩ ⟨2025, 3, 31⟩ ∧
    ¬ benTribunalTargetMet ⟨2024, 3, 1⟩ ⟨2025, 4, 1⟩ ∧
    ¬ withinYearsAfter 1 ⟨2024, 3, 1⟩ ⟨2025, 3, 31⟩ ∧
    benRectificationInTime ⟨2023, 8, 10⟩ ⟨2024, 6, 30⟩ ⟨2024, 2, 1⟩ ∧
    benRectificationInTime ⟨2023, 8, 10⟩ ⟨2024, 6, 30⟩ ⟨2025, 6, 30⟩ ∧
    ¬ benRectificationInTime ⟨2023, 8, 10⟩ ⟨2024, 6, 30⟩ ⟨2025, 7, 1⟩ ∧
    ¬ benRectificationInTime ⟨2023, 8, 10⟩ ⟨2024, 6, 30⟩ ⟨2023, 8, 9⟩ := by
  decide +kernel

/-! ### Sections 48(4) and 49(2) — Special Courts -/

def benS48Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 48(4)"
    pdfFile := benamiPdf
    pdfPage := 21
    verbatim := "every endeavour shall be made by the Special Court to conclude the trial within six months from the date of filing of the complaint." }

def benS49Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 49(2)"
    pdfFile := benamiPdf
    pdfPage := 22
    verbatim := "A person shall not be qualified to be appointed as a public prosecutor or a special public prosecutor under this section unless he has been in practice as an advocate in a court for not less than seven years or, as the case may be, for not less than ten years." }

/-- s. 48(4): the Special Court's target of six months from the filing of the complaint ("every
endeavour shall be made"; the sub-section attaches no consequence to missing it). -/
abbrev benTrialTargetMet (complaintFiled concluded : CalDate) : Prop :=
  withinMonthsAfter 6 complaintFiled concluded

/-- s. 49(2): years of practice required — seven for a public prosecutor and ten for a special
public prosecutor, reading "as the case may be" in the order in which the two offices are
named. -/
def benProsecutorPracticeYears (specialPublicProsecutor : Bool) : Nat :=
  if specialPublicProsecutor then 10 else 7

/-- s. 49(2): the advocate has the practice required for the office. -/
abbrev benProsecutorQualified (specialPublicProsecutor : Bool) (practiceYears : Nat) : Prop :=
  benProsecutorPracticeYears specialPublicProsecutor ≤ practiceYears

/-- **s. 49(2):** whoever qualifies as a special public prosecutor qualifies as a public
prosecutor. -/
theorem ben_s49_special_implies_ordinary {practiceYears : Nat}
    (h : benProsecutorQualified true practiceYears) : benProsecutorQualified false practiceYears :=
  Nat.le_trans (by decide +kernel) h

theorem ben_special_court_boundaries :
    benTrialTargetMet ⟨2024, 8, 31⟩ ⟨2025, 2, 28⟩ ∧ ¬ benTrialTargetMet ⟨2024, 8, 31⟩ ⟨2025, 3, 1⟩ ∧
    benProsecutorQualified false 7 ∧ ¬ benProsecutorQualified false 6 ∧
    benProsecutorQualified true 10 ∧ ¬ benProsecutorQualified true 9 := by
  decide +kernel

/-! ### Sections 2(15), 51–53 — offences and punishment -/

def benFmvText : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 2(1)(15)(a)"
    pdfFile := benamiPdf
    pdfPage := 6
    verbatim := "the price that the property would ordinarily fetch on sale in the open market on the date of the transaction; and" }

def benS51Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Section 51"
    pdfFile := benamiPdf
    pdfPage := 22
    verbatim := "Where any person enters into a Benami transaction or holds Benami property in order to defeat the provisions any law or to avoid payment of statutory dues or to avoid payment to creditors. the beneficial owner, Benamidar and any other person who abets or induces any person to enter into the Benami transaction, shall be guilty of an offence of Benami transaction. (2) Whoever is found guilty of the offence of Benami transaction or holding Benami property referred to in sub-section (1) shall be punishable with rigorous imprisonment for a term which shall not be less than one year, but which may extend to seven years and shall also be liable to fine which may extend to twenty-five percent of the fair market value of the property." }

def benS52Text : StatutoryText :=
  { act := "Benami Transactions (Prohibition) Act, 2017 (V of 2017)"
    citation := "Sections 52 and 53"
    pdfFile := benamiPdf
    pdfPage := 22
    verbatim := "shall be punishable with rigorous imprisonment for a term which shall not be less than six months but which may extend to five years and shall also be liable to fine which may extend to ten percent of the fair market value of the property. | No prosecution shall be instituted against any person in respect of any offence under section | without the previous sanction of the Board." }

/-- s. 51(1): the offence needs a Benami transaction or holding AND one of the three purposes —
to defeat the provisions of any law, to avoid statutory dues, or to avoid payment to creditors.
-/
abbrev benOffenceMadeOut (entersOrHolds toDefeatLaw toAvoidStatutoryDues toAvoidCreditors : Bool) :
    Prop :=
  entersOrHolds = true ∧
    (toDefeatLaw = true ∨ toAvoidStatutoryDues = true ∨ toAvoidCreditors = true)

/-- s. 53: no prosecution under s. 51 or s. 52 without the previous sanction of the Board. -/
abbrev benProsecutionCompetent (previousSanctionOfBoard : Bool) : Prop :=
  previousSanctionOfBoard = true

/-- A sentence under s. 51 or s. 52: rigorous imprisonment in months and a fine in the same
unit as the fair market value of the property. -/
structure BenSentence where
  rigorousMonths : Nat
  fine : Nat
  deriving Repr

/-- s. 51(2): rigorous imprisonment of not less than one year and up to seven years, and a fine
of up to twenty-five per cent of the fair market value. -/
abbrev benS51SentenceLawful (s : BenSentence) (fairMarketValue : Nat) : Prop :=
  12 ≤ s.rigorousMonths ∧ s.rigorousMonths ≤ 84 ∧ 100 * s.fine ≤ 25 * fairMarketValue

/-- s. 52: rigorous imprisonment of not less than six months and up to five years, and a fine of
up to ten per cent of the fair market value. -/
abbrev benS52SentenceLawful (s : BenSentence) (fairMarketValue : Nat) : Prop :=
  6 ≤ s.rigorousMonths ∧ s.rigorousMonths ≤ 60 ∧ 100 * s.fine ≤ 10 * fairMarketValue

/-- **s. 51(2):** the fine is never more than a quarter of the fair market value. -/
theorem ben_s51_fine_at_most_quarter {s : BenSentence} {fmv : Nat}
    (h : benS51SentenceLawful s fmv) : 4 * s.fine ≤ fmv := by
  have e : 25 * (4 * s.fine) = 100 * s.fine := (z_mul_assoc 25 4 s.fine).symm
  apply z_le_of_mul_le_mul_left (k := 25) (by decide +kernel)
  rw [e]
  exact h.2.2

/-- **s. 52:** the fine is never more than a tenth of the fair market value. -/
theorem ben_s52_fine_at_most_tenth {s : BenSentence} {fmv : Nat}
    (h : benS52SentenceLawful s fmv) : 10 * s.fine ≤ fmv := by
  have e : 10 * (10 * s.fine) = 100 * s.fine := (z_mul_assoc 10 10 s.fine).symm
  apply z_le_of_mul_le_mul_left (k := 10) (by decide +kernel)
  rw [e]
  exact h.2.2

/-- **ss. 51(2), 52:** imprisonment is mandatory under both sections — no lawful sentence is a
fine alone. -/
theorem ben_imprisonment_mandatory {s : BenSentence} {fmv : Nat}
    (h : benS51SentenceLawful s fmv ∨ benS52SentenceLawful s fmv) : 0 < s.rigorousMonths :=
  h.elim (fun h1 => Nat.lt_of_lt_of_le (by decide +kernel) h1.1)
    (fun h2 => Nat.lt_of_lt_of_le (by decide +kernel) h2.1)

/-- **s. 51(1):** a Benami holding without any of the three purposes is not the s. 51 offence.
-/
theorem ben_s51_purpose_is_an_element (entersOrHolds : Bool) :
    ¬ benOffenceMadeOut entersOrHolds false false false := by
  intro h
  cases h.2 with
  | inl h1 => exact Bool.noConfusion h1
  | inr h2 =>
    cases h2 with
    | inl h3 => exact Bool.noConfusion h3
    | inr h4 => exact Bool.noConfusion h4

/-- Boundaries on a property worth 10,000,000: under s. 51 one to seven years and a fine up to
2,500,000; under s. 52 six months to five years and a fine up to 1,000,000. -/
theorem ben_sentence_boundaries :
    benS51SentenceLawful ⟨12, 2500000⟩ 10000000 ∧ benS51SentenceLawful ⟨84, 0⟩ 10000000 ∧
    ¬ benS51SentenceLawful ⟨11, 0⟩ 10000000 ∧ ¬ benS51SentenceLawful ⟨85, 0⟩ 10000000 ∧
    ¬ benS51SentenceLawful ⟨12, 2500001⟩ 10000000 ∧
    benS52SentenceLawful ⟨6, 1000000⟩ 10000000 ∧ benS52SentenceLawful ⟨60, 0⟩ 10000000 ∧
    ¬ benS52SentenceLawful ⟨5, 0⟩ 10000000 ∧ ¬ benS52SentenceLawful ⟨61, 0⟩ 10000000 ∧
    ¬ benS52SentenceLawful ⟨6, 1000001⟩ 10000000 ∧
    benOffenceMadeOut true false false true ∧ ¬ benOffenceMadeOut false true true true ∧
    benProsecutionCompetent true ∧ ¬ benProsecutionCompetent false := by
  decide +kernel

/-! ## Part IV. Corporate Rehabilitation Act, 2018 (IX of 2018) -/

/-! ### Sections 2(1)(q) and 5(1) — qualifying creditors and insolvency experts -/

def craS2qText : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 2(1)(q)"
    pdfFile := craPdf
    pdfPage := 4
    verbatim := "“qualifying creditors” means one or more creditors holding unpaid and overdue claims for an aggregate amount of not less than two-third of the value of assets of the debtor as per its latest balance sheet;" }

def craS5Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 5(1)"
    pdfFile := craPdf
    pdfPage := 5
    verbatim := "maintain a panel of insolvency experts who shall be professionals having a minimum experience of fifteen years in the field of accountancy, banking, finance, law, management and sound knowledge of insolvency practices of the country." }

/-- s. 2(1)(q): one or more creditors whose unpaid and overdue claims together are not less than
two-thirds of the value of the debtor's assets as per its latest balance sheet. The list holds
one overdue claim amount per creditor. "Holding unpaid and overdue claims" is read to require a
positive aggregate overdue amount, so a group owed nothing never qualifies — not even against a
debtor whose balance sheet shows assets of 0, where the two-thirds test alone would be met
vacuously. A positive asset value is NOT required: the clause does not exclude a debtor with
nil balance-sheet assets, so a creditor genuinely owed money by such a debtor qualifies. -/
abbrev craQualifyingCreditors (overdueClaims : List Nat) (assetValue : Nat) : Prop :=
  0 < overdueClaims.length ∧ 0 < total overdueClaims ∧
    2 * assetValue ≤ 3 * total overdueClaims

/-- s. 5(1): an insolvency expert has at least fifteen years' experience in the field. -/
abbrev craInsolvencyExpertQualified (experienceYears : Nat) : Prop := 15 ≤ experienceYears

/-- **s. 2(1)(q):** creditors may combine — a group that qualifies still qualifies when another
creditor joins it. -/
theorem cra_s2_qualifying_group_can_grow {claims : List Nat} {assetValue : Nat} (x : Nat)
    (h : craQualifyingCreditors claims assetValue) :
    craQualifyingCreditors (x :: claims) assetValue :=
  ⟨Nat.succ_pos _,
    Nat.lt_of_lt_of_le h.2.1 (Nat.le_add_left (total claims) x),
    Nat.le_trans h.2.2 (Nat.mul_le_mul_left 3 (Nat.le_add_left (total claims) x))⟩

/-- Boundaries on assets of 300: one creditor owed 200 qualifies, 199 does not; two creditors
owed 120 and 80 qualify together; nobody qualifies without a creditor; against nil assets a
creditor owed nothing does not qualify, while one owed 1 does. -/
theorem cra_s2_boundaries :
    craQualifyingCreditors [200] 300 ∧ ¬ craQualifyingCreditors [199] 300 ∧
    craQualifyingCreditors [120, 80] 300 ∧ ¬ craQualifyingCreditors [120, 79] 300 ∧
    ¬ craQualifyingCreditors [] 0 ∧ ¬ craQualifyingCreditors [0] 0 ∧
    ¬ craQualifyingCreditors [0, 0] 0 ∧ craQualifyingCreditors [1] 0 ∧
    craInsolvencyExpertQualified 15 ∧ ¬ craInsolvencyExpertQualified 14 := by
  decide +kernel

/-! ### Section 6 — which companies can be debtors -/

def craS6aText : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 6(a)–(d)"
    pdfFile := craPdf
    pdfPage := 5
    verbatim := "A debtor shall be a company incorporated or registered under the Ordinance or previous companies legislation and shall not include— (a) a financial institution; (b) a company engaged in the business of insurance as defined in clause (xxvii) of section 2 of the Insurance Ordinance, 2000 (XXXIX of 2000); (c) a company which has debts of less than hundred million Rupees or such other sum as the Federal Government may, by notification in the official Gazette, specify from time to time; (d) a company against which an order of dismissal under section 17 has been passed within the past five years;" }

def craS6eText : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 6(e)–(i)"
    pdfFile := craPdf
    pdfPage := 6
    verbatim := "(e) a company with respect to which a plan of rehabilitation has been confirmed under this Act within the past seven years; (f) a company against which a winding up order has already been passed; (g) a company which has resolved by special resolution that such company be wound up voluntarily; (h) a company against which execution proceedings are pending for satisfaction of one or more decrees for an aggregate sum not less than twenty-five percent of the value of its assets; or (i) a company which has availed relief under the BPD Circular No. 29 of 2002 issued by the State Bank." }

/-- The facts about a company that s. 6 looks at. Amounts are in rupees. -/
structure CraCompany where
  incorporatedUnderCompaniesLaw : Bool
  financialInstitution : Bool
  insurer : Bool
  debts : Nat
  lastDismissalUnderS17 : Option CalDate
  lastPlanConfirmation : Option CalDate
  windingUpOrderPassed : Bool
  resolvedVoluntaryWindingUp : Bool
  pendingExecutionDecrees : List Nat
  assetValue : Nat
  availedBpdCircular29 : Bool
  deriving Repr

/-- s. 6(c): one hundred million rupees, or such other sum as the Federal Government notifies. -/
def craDebtFloor : Option Nat → Nat
  | none => 100000000
  | some notified => notified

/-- An event happened within the `n` years ending today. `none` means it never happened. -/
def withinPastYears (n : Nat) (today : CalDate) : Option CalDate → Prop
  | none => False
  | some event => withinYearsAfter n event today

instance decWithinPastYears (n : Nat) (today : CalDate) :
    (e : Option CalDate) → Decidable (withinPastYears n today e)
  | none => isFalse (fun h => h)
  | some event => (inferInstance : Decidable (withinYearsAfter n event today))

/-- s. 6(h): execution proceedings are pending for decrees aggregating not less than twenty-five
per cent of the value of the company's assets. With no execution pending the bar cannot arise,
whatever the asset value. -/
abbrev craDecreeBar (c : CraCompany) : Prop :=
  0 < c.pendingExecutionDecrees.length ∧
    25 * c.assetValue ≤ 100 * total c.pendingExecutionDecrees

/-- s. 6: a company under the companies legislation that falls in none of clauses (a)–(i). -/
abbrev craIsDebtor (c : CraCompany) (notifiedDebtFloor : Option Nat) (today : CalDate) : Prop :=
  c.incorporatedUnderCompaniesLaw = true ∧ c.financialInstitution = false ∧ c.insurer = false ∧
  craDebtFloor notifiedDebtFloor ≤ c.debts ∧
  ¬ withinPastYears 5 today c.lastDismissalUnderS17 ∧
  ¬ withinPastYears 7 today c.lastPlanConfirmation ∧
  c.windingUpOrderPassed = false ∧ c.resolvedVoluntaryWindingUp = false ∧
  ¬ craDecreeBar c ∧ c.availedBpdCircular29 = false

/-- **s. 6(a):** a financial institution is never a debtor under the Act. -/
theorem cra_s6_financial_institution_excluded {c : CraCompany} (h : c.financialInstitution = true)
    (floor : Option Nat) (today : CalDate) : ¬ craIsDebtor c floor today :=
  fun hd => Bool.noConfusion (h.symm.trans hd.2.1)

/-- **s. 6(c):** a company with debts below the floor is not a debtor. -/
theorem cra_s6_small_debts_excluded {c : CraCompany} {floor : Option Nat}
    (h : c.debts < craDebtFloor floor) (today : CalDate) : ¬ craIsDebtor c floor today :=
  fun hd => Nat.not_le_of_gt h hd.2.2.2.1

/-- **s. 6(f)–(g):** a company already ordered to be wound up, or resolved to wind up
voluntarily, cannot be rehabilitated under the Act. -/
theorem cra_s6_winding_up_excluded {c : CraCompany}
    (h : c.windingUpOrderPassed = true ∨ c.resolvedVoluntaryWindingUp = true)
    (floor : Option Nat) (today : CalDate) : ¬ craIsDebtor c floor today :=
  fun hd => h.elim (fun h1 => Bool.noConfusion (h1.symm.trans hd.2.2.2.2.2.2.1))
    (fun h2 => Bool.noConfusion (h2.symm.trans hd.2.2.2.2.2.2.2.1))

/-- An eligible company for the boundary checks: debts of exactly Rs. 100 million, assets of
Rs. 400 million, no history under the Act. -/
def craSampleCompany : CraCompany :=
  { incorporatedUnderCompaniesLaw := true, financialInstitution := false, insurer := false,
    debts := 100000000, lastDismissalUnderS17 := none, lastPlanConfirmation := none,
    windingUpOrderPassed := false, resolvedVoluntaryWindingUp := false,
    pendingExecutionDecrees := [], assetValue := 400000000, availedBpdCircular29 := false }

/-- Debts of exactly Rs. 100 million suffice; one rupee less does not; a notified floor
replaces the statutory one in both directions. -/
theorem cra_s6_debt_floor_boundaries :
    craIsDebtor craSampleCompany none ⟨2025, 1, 1⟩ ∧
    ¬ craIsDebtor { craSampleCompany with debts := 99999999 } none ⟨2025, 1, 1⟩ ∧
    craIsDebtor { craSampleCompany with debts := 50000000 } (some 50000000) ⟨2025, 1, 1⟩ := by
  decide +kernel

/-- A dismissal under s. 17 on 1 March 2020 bars the company until 1 March 2025 inclusive; a
confirmed plan of that date bars it until 1 March 2027 inclusive. -/
theorem cra_s6_look_back_boundaries :
    ¬ craIsDebtor { craSampleCompany with lastDismissalUnderS17 := some ⟨2020, 3, 1⟩ } none
      ⟨2025, 3, 1⟩ ∧
    craIsDebtor { craSampleCompany with lastDismissalUnderS17 := some ⟨2020, 3, 1⟩ } none
      ⟨2025, 3, 2⟩ ∧
    ¬ craIsDebtor { craSampleCompany with lastPlanConfirmation := some ⟨2020, 3, 1⟩ } none
      ⟨2027, 3, 1⟩ := by
  decide +kernel

/-- On assets of Rs. 400 million, pending decrees of Rs. 100 million bar the company, decrees of
one rupee less do not; a company that availed BPD Circular 29 relief is barred. -/
theorem cra_s6_decree_boundaries :
    ¬ craIsDebtor { craSampleCompany with pendingExecutionDecrees := [60000000, 40000000] } none
      ⟨2025, 1, 1⟩ ∧
    craIsDebtor { craSampleCompany with pendingExecutionDecrees := [60000000, 39999999] } none
      ⟨2025, 1, 1⟩ ∧
    ¬ craIsDebtor { craSampleCompany with availedBpdCircular29 := true } none ⟨2025, 1, 1⟩ := by
  decide +kernel

/-! ### Sections 8, 11 and 12(2) — commencement clocks and the stay -/

def craS8Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 8(4)–(6)"
    pdfFile := craPdf
    pdfPage := 7
    verbatim := "(4) The notice issued under sub-section (3) shall specify a date of hearing not later than twenty-one days after completion of the service. (5) Any person interested of filing a written reply to the petition shall do so at least three days prior to the hearing and supply a copy of such reply to the party that filed the petition. | (a) the debtor to submit, within fifteen days, the statement of affairs in the Court; and (b) the qualifying creditor to submit, within thirty (30) days after submission of the statement of affairs, a plan of rehabilitation of the debtor in the Court." }

def craS11Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Sections 11(1)–(2) and 12(2)"
    pdfFile := craPdf
    pdfPage := 9
    verbatim := "provide the notice of the order of mediation to all interested parties within three days of the order | filing of any claims against, and interests in, the debtor with the mediator within a period of fourteen days of publication of notice of the order of mediation. | (2) The stay granted under sub-section (1) shall, if not earlier vacated, ipso facto cease to have effect on,— (a) the confirmation of a plan under section 14; or (b) the dismissal of the case under section 17." }

/-- s. 8(4): the hearing date is not later than twenty-one days after completion of service. -/
abbrev craHearingDateValid (serviceCompleted hearing : Nat) : Prop :=
  withinDays 21 serviceCompleted hearing

/-- s. 8(5): a written reply is filed at least three days prior to the hearing. -/
abbrev craReplyTimely (replyFiled hearing : Nat) : Prop := replyFiled + 3 ≤ hearing

/-- s. 8(6)(a): the debtor's statement of affairs within fifteen days. The clause does not name
the starting event; the model counts from the Court's direction. -/
abbrev craStatementTimely (directed submitted : Nat) : Prop := withinDays 15 directed submitted

/-- s. 8(6)(b): the qualifying creditor's plan within thirty days after submission of the
statement of affairs. -/
abbrev craCreditorPlanTimely (statementSubmitted planFiled : Nat) : Prop :=
  withinDays 30 statementSubmitted planFiled

/-- s. 11(1): notice of the order of mediation within three days of the order. -/
abbrev craMediationNoticeTimely (ordered noticed : Nat) : Prop := withinDays 3 ordered noticed

/-- s. 11(2): claims and interests are filed with the mediator within fourteen days of
publication of the notice. -/
abbrev craMediationClaimTimely (published filed : Nat) : Prop := withinDays 14 published filed

/-- s. 12(2): a stay granted under s. 12(1) has no fixed term; it stays in effect until it is
vacated, the plan is confirmed, or the case is dismissed. -/
abbrev craStayInEffect (vacatedEarlier planConfirmed caseDismissed : Bool) : Prop :=
  vacatedEarlier = false ∧ planConfirmed = false ∧ caseDismissed = false

/-- **s. 8(6):** on a creditors' petition, both steps done in time put the plan before the
Court within forty-five days of the direction. -/
theorem cra_s8_creditor_plan_within_45_days {directed submitted planFiled : Nat}
    (h1 : craStatementTimely directed submitted) (h2 : craCreditorPlanTimely submitted planFiled) :
    withinDays 45 directed planFiled :=
  withinDays_chain h1 h2

/-- **s. 12(2):** confirmation of the plan ends the stay automatically. -/
theorem cra_s12_confirmation_ends_stay (vacated dismissed : Bool) :
    ¬ craStayInEffect vacated true dismissed :=
  fun h => Bool.noConfusion h.2.1

theorem cra_commencement_clock_boundaries :
    craHearingDateValid 10 31 ∧ ¬ craHearingDateValid 10 32 ∧
    craReplyTimely 28 31 ∧ ¬ craReplyTimely 29 31 ∧
    craStatementTimely 0 15 ∧ ¬ craStatementTimely 0 16 ∧
    craCreditorPlanTimely 15 45 ∧ ¬ craCreditorPlanTimely 15 46 ∧
    craMediationNoticeTimely 5 8 ∧ ¬ craMediationNoticeTimely 5 9 ∧
    craMediationClaimTimely 8 22 ∧ ¬ craMediationClaimTimely 8 23 ∧
    craStayInEffect false false false ∧ ¬ craStayInEffect false false true := by
  decide +kernel

/-! ### Sections 13–14 — acceptance by classes and confirmation -/

def craS13Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 13(2)–(4)"
    pdfFile := craPdf
    pdfPage := 10
    verbatim := "(2) A class of creditors shall be deemed to have accepted a plan of rehabilitation if such plan is accepted by the creditors holding at least two-thirds in value of such class. (3) A class of interests of the debtors, shall be deemed to have accepted a plan of rehabilitation if such plan is accepted by holders of at least two-thirds in value of interests of such class. (4) A class that is not impaired under a plan of rehabilitation and each holder of a claim or interest of such class are conclusively presumed to have accepted the plan" }

def craS14Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 14(1)"
    pdfFile := craPdf
    pdfPage := 10
    verbatim := "confirm a plan of rehabilitation if the plan is in accordance with the provisions of this Act and (a) with respect to each class of claims or interests,— (i) such class has accepted the plan; or (ii) such class is not impaired under the plan; and (b) except to the extent that the holder of a particular claim has agreed to a different treatment of such claim, the plan provides that the holder of such claim will receive cash equal to the allowed amount of such claim." }

/-- s. 13(2)–(3): a class accepts when holders of at least two-thirds IN VALUE of the class
accept. The test is by value alone — the number of holders voting either way is not part of it.
An empty class (value zero) has no holders to accept, and the accepting value cannot exceed the
class value. -/
abbrev craClassAccepts (acceptingValue classValue : Nat) : Prop :=
  0 < classValue ∧ acceptingValue ≤ classValue ∧ 2 * classValue ≤ 3 * acceptingValue

/-- One class of claims or interests under a plan. -/
structure CraClass where
  impaired : Bool
  acceptingValue : Nat
  classValue : Nat
  deriving Repr

/-- s. 13(4), s. 14(1)(a): a class is satisfied if it is not impaired (acceptance conclusively
presumed) or if it has accepted by the two-thirds test. -/
abbrev craClassSatisfied (c : CraClass) : Prop :=
  c.impaired = false ∨ craClassAccepts c.acceptingValue c.classValue

/-- s. 14(1): the conditions on which the Court "may" confirm — the plan accords with the Act,
EVERY class is satisfied, and holders receive cash equal to their allowed claims except so far
as they agreed otherwise. These are necessary conditions; the Court keeps a discretion (and
under s. 14(3) may refuse a plan whose principal purpose is avoidance of taxes). -/
abbrev craConfirmationOpen (planAccordsWithAct : Bool) (classes : List CraClass)
    (cashOrAgreedTreatment : Bool) : Prop :=
  planAccordsWithAct = true ∧ Each craClassSatisfied classes ∧ cashOrAgreedTreatment = true

/-- **s. 13(2)–(3):** when a class accepts, the dissenting holders hold at most one-third of it
in value. -/
theorem cra_s13_dissent_at_most_one_third {accepting dissenting : Nat}
    (h : craClassAccepts accepting (accepting + dissenting)) :
    3 * dissenting ≤ accepting + dissenting := by
  have h1 : 2 * (accepting + dissenting) + 3 * dissenting ≤ 3 * accepting + 3 * dissenting :=
    Nat.add_le_add_right h.2.2 _
  have e2 : 3 * accepting + 3 * dissenting = 3 * (accepting + dissenting) :=
    (Nat.mul_add 3 accepting dissenting).symm
  have e1 : 3 * (accepting + dissenting) =
      2 * (accepting + dissenting) + (accepting + dissenting) := by
    have e := z_add_mul 2 1 (accepting + dissenting)
    rw [Nat.one_mul] at e
    exact e
  rw [e2, e1] at h1
  exact z_le_of_add_le_add_left h1

/-- **s. 13(2)–(3):** holders of more than one-third in value can block their class. -/
theorem cra_s13_blocking_minority {accepting dissenting : Nat}
    (h : accepting + dissenting < 3 * dissenting) :
    ¬ craClassAccepts accepting (accepting + dissenting) :=
  fun ha => Nat.not_le_of_gt h (cra_s13_dissent_at_most_one_third ha)

/-- **s. 13(4):** an unimpaired class is satisfied however its holders vote. -/
theorem cra_s13_unimpaired_class_presumed (acceptingValue classValue : Nat) :
    craClassSatisfied ⟨false, acceptingValue, classValue⟩ :=
  Or.inl rfl

/-- **s. 14(1)(a) — no cram-down:** one impaired class that has not accepted keeps the plan from
confirmation, whatever the other classes have done. -/
theorem cra_s14_one_dissenting_class_blocks {c : CraClass} (hc : ¬ craClassSatisfied c)
    (accords : Bool) (rest : List CraClass) (cash : Bool) :
    ¬ craConfirmationOpen accords (c :: rest) cash := by
  intro h
  have h' : craClassSatisfied c ∧ Each craClassSatisfied rest := h.2.1
  exact hc h'.1

/-- Boundaries on a class worth 300: 200 accepting carries it, 199 does not; an empty class
never accepts; accepting value above the class value is rejected. -/
theorem cra_s13_boundaries :
    craClassAccepts 200 300 ∧ ¬ craClassAccepts 199 300 ∧
    craClassAccepts 2 3 ∧ ¬ craClassAccepts 0 0 ∧ ¬ craClassAccepts 301 300 ∧
    craClassSatisfied ⟨false, 0, 300⟩ ∧ ¬ craClassSatisfied ⟨true, 199, 300⟩ := by
  decide +kernel

/-- A plan with an accepting impaired class and an unimpaired class may be confirmed; the same
plan with a third, impaired, class at 199 of 300 may not; nor may a plan that does not accord
with the Act or does not pay cash. -/
theorem cra_s14_boundaries :
    craConfirmationOpen true [⟨true, 200, 300⟩, ⟨false, 0, 50⟩] true ∧
    ¬ craConfirmationOpen true [⟨true, 200, 300⟩, ⟨false, 0, 50⟩, ⟨true, 199, 300⟩] true ∧
    ¬ craConfirmationOpen false [⟨true, 200, 300⟩] true ∧
    ¬ craConfirmationOpen true [⟨true, 200, 300⟩] false := by
  decide +kernel

/-! ### Sections 16–18 — revocation, dismissal and conversion -/

def craS16Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 16(1)"
    pdfFile := craPdf
    pdfPage := 10
    verbatim := "at any time within twelve months of the date of confirmation of the plan and after notice and a hearing, make an order, upon such terms as the Court thinks fit declaring the confirmation to have been void." }

def craS17Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Sections 16(2), 17(1)(c) and 18(1)"
    pdfFile := craPdf
    pdfPage := 11
    verbatim := "(2) The Court may pass an order under sub-section (1) if the order of confirmation to be declared void was procured by fraud. | (c) the mediator has not been able to fully perform one or more of the functions specified in section 10 within a period of twelve months from his appointment. | (a) failure to achieve the acceptance of plan of rehabilitation in twelve months from appointment of an administrator except where the administrator has been removed under section 22; or (b) the Court finds that a petition under this Act was filed by the debtor for fraud lent purposes." }

def craS18Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 18(3)–(4)"
    pdfFile := craPdf
    pdfPage := 12
    verbatim := "(3) An administrator appointed in a case under this Act shall not be appointed as liquidator in that case. (4) An application for conversion under this section shall not be filed by any party except— (a) the debtor; (b) the qualifying creditors; or (c) the administrator appointed in the case." }

/-- s. 16: the confirmation may be declared void only on an application within twelve months of
the date of confirmation and only where the confirmation was procured by fraud. MODELLING
READING: s. 16(1) says the Court may "at any time within twelve months of the date of
confirmation" make the order; the model applies that window to the date of the APPLICATION
(`applied`), not to the date of the Court's order, which after notice and a hearing may be
later. A stricter reading would test the order date instead. -/
abbrev craRevocationOpen (confirmed applied : CalDate) (procuredByFraud : Bool) : Prop :=
  withinMonthsAfter 12 confirmed applied ∧ procuredByFraud = true

/-- Twelve months from an appointment have run out on the day `today`. `none` means nobody was
appointed. -/
def craTwelveMonthsRun (today : CalDate) : Option CalDate → Prop
  | none => False
  | some appointed => onOrBefore appointed today ∧ ¬ withinMonthsAfter 12 appointed today

instance craDecTwelveMonthsRun (today : CalDate) :
    (a : Option CalDate) → Decidable (craTwelveMonthsRun today a)
  | none => isFalse (fun h => h)
  | some appointed =>
    (inferInstance : Decidable (onOrBefore appointed today ∧ ¬ withinMonthsAfter 12 appointed today))

/-- s. 17(1)(c): the mediator has not fully performed his functions within twelve months from
his appointment. (In the official PDF clauses (a), (b) and (c) of s. 17(1) are joined by "and";
this predicate states clause (c) alone and does not decide how the three combine.) -/
abbrev craMediatorOutOfTime (mediatorAppointed : Option CalDate) (today : CalDate)
    (functionsFullyPerformed : Bool) : Prop :=
  functionsFullyPerformed = false ∧ craTwelveMonthsRun today mediatorAppointed

/-- s. 18(1): a ground for converting the case into winding up — no accepted plan twelve months
after an administrator's appointment (unless the administrator was removed under s. 22), or a
fraudulent petition by the debtor. -/
abbrev craConversionGround (administratorAppointed : Option CalDate) (today : CalDate)
    (planAccepted administratorRemovedUnderS22 debtorPetitionFraudulent : Bool) : Prop :=
  (planAccepted = false ∧ administratorRemovedUnderS22 = false ∧
    craTwelveMonthsRun today administratorAppointed) ∨
  debtorPetitionFraudulent = true

/-- Who applies for conversion. -/
inductive CraApplicant where
  | debtor
  | qualifyingCreditors
  | administrator
  | otherParty
  deriving DecidableEq, Repr

/-- s. 18(4): only the debtor, the qualifying creditors or the administrator may apply. -/
abbrev craConversionStanding (a : CraApplicant) : Prop :=
  a = CraApplicant.debtor ∨ a = CraApplicant.qualifyingCreditors ∨
    a = CraApplicant.administrator

/-- s. 18(3): the administrator in a case cannot be its liquidator. -/
abbrev craLiquidatorEligible (wasAdministratorInTheCase : Bool) : Prop :=
  wasAdministratorInTheCase = false

/-- **s. 16:** without fraud the confirmation cannot be revoked, however promptly the
application is made. -/
theorem cra_s16_fraud_is_required (confirmed applied : CalDate) :
    ¬ craRevocationOpen confirmed applied false :=
  fun h => Bool.noConfusion h.2

/-- **s. 18(1)(a):** where no administrator has been appointed and the petition was not
fraudulent, there is no ground for conversion. -/
theorem cra_s18_no_administrator_no_time_ground (today : CalDate) (accepted removed : Bool) :
    ¬ craConversionGround none today accepted removed false := by
  intro h
  cases h with
  | inl h1 => exact h1.2.2
  | inr h2 => exact Bool.noConfusion h2

/-- **s. 18(1)(a):** within twelve months of the administrator's appointment the time ground is
not available. -/
theorem cra_s18_not_within_twelve_months {appointed today : CalDate}
    (h : withinMonthsAfter 12 appointed today) (accepted removed : Bool) :
    ¬ craConversionGround (some appointed) today accepted removed false := by
  intro hg
  cases hg with
  | inl h1 => exact h1.2.2.2 h
  | inr h2 => exact Bool.noConfusion h2

theorem cra_s16_s18_boundaries :
    craRevocationOpen ⟨2024, 5, 20⟩ ⟨2025, 5, 20⟩ true ∧
    ¬ craRevocationOpen ⟨2024, 5, 20⟩ ⟨2025, 5, 21⟩ true ∧
    ¬ craMediatorOutOfTime (some ⟨2024, 5, 20⟩) ⟨2025, 5, 20⟩ false ∧
    craMediatorOutOfTime (some ⟨2024, 5, 20⟩) ⟨2025, 5, 21⟩ false ∧
    ¬ craMediatorOutOfTime (some ⟨2024, 5, 20⟩) ⟨2025, 5, 21⟩ true := by
  decide +kernel

theorem cra_s18_boundaries :
    ¬ craConversionGround (some ⟨2024, 5, 20⟩) ⟨2025, 5, 20⟩ false false false ∧
    craConversionGround (some ⟨2024, 5, 20⟩) ⟨2025, 5, 21⟩ false false false ∧
    ¬ craConversionGround (some ⟨2024, 5, 20⟩) ⟨2025, 5, 21⟩ false true false ∧
    craConversionGround none ⟨2025, 5, 21⟩ false false true ∧
    craConversionStanding CraApplicant.administrator ∧
    ¬ craConversionStanding CraApplicant.otherParty ∧
    craLiquidatorEligible false ∧ ¬ craLiquidatorEligible true := by
  decide +kernel

/-! ### Sections 20 and 31 — appointment of an administrator and proof of claims -/

def craS20Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 20(1)(f)–(g), proviso, and (3)"
    pdfFile := craPdf
    pdfPage := 13
    verbatim := "(f) the accumulated losses of the debtor exceed sixty percent of its paid up capital; or | (i) the market value of its shares as quoted on the stock exchange or the net worth of its shares has fallen by more than seventy-five per cent of its par value; (ii) debt equity ratio has deteriorated beyond 9:1; or | Provided that the party filing the petition under this section shall additionally demonstrate to the Court on balance of probabilities that the mediation has not been successful | within three working days of his appointment | within a period of fourteen days of publication of the notice." }

def craS31Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 31(1)–(2)"
    pdfFile := craPdf
    pdfPage := 17
    verbatim := "(1) Within fourteen days of the publication of the notice of appointment of administrator, proof of any claims or interests shall be filed with the administrator by the creditors, shareholders or interested parties, as the case may be. (2) Any person who does not timely file a claim or interest will be deemed to have no claim or interest against the debtor unless the delay in filing the claim or interest is condoned, after notice and a hearing, by the Court for just cause shown." }

/-- s. 20(1)(f): accumulated losses exceed sixty per cent of paid-up capital. -/
abbrev craLossTrigger (accumulatedLosses paidUpCapital : Nat) : Prop :=
  60 * paidUpCapital < 100 * accumulatedLosses

/-- s. 20(1)(g)(i): the share value has fallen by more than seventy-five per cent of par, that
is, it stands below one quarter of par. This is only the numerical limb: clause (g) opens with
a precondition — "any project set up by, or belonging to, the debtor has not commenced
operations or has not been operating smoothly or its production or performance has so
deteriorated that" — which is not modelled here and must be established separately. -/
abbrev craShareFallTrigger (currentValue parValue : Nat) : Prop :=
  100 * currentValue < 25 * parValue

/-- s. 20(1)(g)(ii): the debt-equity ratio has deteriorated beyond 9:1. As with (g)(i), this is
only the numerical limb; the opening project-deterioration precondition of clause (g) (a
project of the debtor not commenced, not operating smoothly, or so deteriorated that ...) is
not modelled and must be established separately. -/
abbrev craDebtEquityTrigger (debt equity : Nat) : Prop := 9 * equity < debt

/-- s. 20(1) and proviso: an administrator may be appointed only on a petition by the qualifying
creditors, before confirmation of a plan, on one of the listed grounds, AND on a showing that
mediation has not been or is not likely to be successful. -/
abbrev craAdministratorMayBeAppointed (petitionByQualifyingCreditors beforeConfirmation
    groundMadeOut mediationFailedOrUnlikely : Bool) : Prop :=
  petitionByQualifyingCreditors = true ∧ beforeConfirmation = true ∧ groundMadeOut = true ∧
    mediationFailedOrUnlikely = true

/-- s. 20(3): the administrator gives notice within three working days of appointment. Both
arguments are positions on a line of working days supplied by the caller. -/
abbrev craAdministratorNoticeTimely (appointedWorkingDay noticeWorkingDay : Nat) : Prop :=
  withinDays 3 appointedWorkingDay noticeWorkingDay

/-- s. 31(1)–(2): a proof of claim filed within fourteen days of publication of the notice of
appointment is in time; a later one counts only if the Court condones the delay. -/
abbrev craClaimCounts (noticePublished filed : Nat) (delayCondoned : Bool) : Prop :=
  noticePublished ≤ filed ∧ (filed ≤ noticePublished + 14 ∨ delayCondoned = true)

/-- **s. 20(1), proviso:** a numerical ground alone is not enough — without the showing about
mediation no administrator can be appointed. -/
theorem cra_s20_mediation_showing_required (byCreditors before ground : Bool) :
    ¬ craAdministratorMayBeAppointed byCreditors before ground false :=
  fun h => Bool.noConfusion h.2.2.2

/-- **s. 31(2):** a late claimant whose delay is not condoned is deemed to have no claim. -/
theorem cra_s31_late_uncondoned_claim_fails {published filed : Nat}
    (h : published + 14 < filed) : ¬ craClaimCounts published filed false := by
  intro hc
  cases hc.2 with
  | inl hle => exact Nat.not_le_of_gt h hle
  | inr hb => exact Bool.noConfusion hb

/-- Boundaries: losses of exactly 60% of capital, a share standing at exactly a quarter of par,
and a ratio of exactly 9:1 do not trigger; one unit beyond each does. -/
theorem cra_s20_boundaries :
    ¬ craLossTrigger 60 100 ∧ craLossTrigger 61 100 ∧
    ¬ craShareFallTrigger 25 100 ∧ craShareFallTrigger 24 100 ∧
    ¬ craDebtEquityTrigger 900 100 ∧ craDebtEquityTrigger 901 100 ∧
    craDebtEquityTrigger 1 0 ∧ ¬ craDebtEquityTrigger 0 0 ∧
    craAdministratorMayBeAppointed true true true true ∧
    ¬ craAdministratorMayBeAppointed false true true true ∧
    craAdministratorNoticeTimely 10 13 ∧ ¬ craAdministratorNoticeTimely 10 14 ∧
    craClaimCounts 20 34 false ∧ ¬ craClaimCounts 20 35 false ∧ craClaimCounts 20 35 true := by
  decide +kernel

/-! ### Sections 34 and 38(2) — avoidance of preferential transfers; limitation -/

def craS34Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 34(1)–(2)"
    pdfFile := craPdf
    pdfPage := 18
    verbatim := "an administrator may, with the approval of the Court, avoid a transfer of an interest of the debtor in property in favour of a creditor where such transfer— (a) is made on account of an antecedent debt owed by the debtor before such transfer; (b) is made— (i) within six months before the date of the appointment of the administrator; or (ii) if the creditor is an insider, within one year before the date of the appointment of the administrator; and (c) enables such creditor to receive more than what such creditor would have received otherwise. | (c) for the benefit of a creditor to the extent that such creditor gives new value to or for the benefit of the debtor subsequent to the transfer." }

def craS38Text : StatutoryText :=
  { act := "Corporate Rehabilitation Act, 2018 (IX of 2018)"
    citation := "Section 38(2)"
    pdfFile := craPdf
    pdfPage := 19
    verbatim := "the period which elapses between the filing of a petition under the is Act and the passing of order of mediation under this Act or period of one year, which ever be greater, shall be excluded." }

/-- A transfer of the debtor's property to a creditor. -/
structure CraTransfer where
  onAntecedentDebt : Bool
  madeOn : CalDate
  toInsider : Bool
  creditorReceivesMore : Bool
  contemporaneousExchangeForNewValue : Bool
  ordinaryCoursePayment : Bool
  value : Nat
  subsequentNewValue : Nat
  deriving Repr

/-- s. 34(1)(b): the look-back before the administrator's appointment — six months, or one year
(twelve months) where the creditor is an insider. -/
def craLookBackMonths (insider : Bool) : Nat := if insider then 12 else 6

/-- s. 34(1): the three cumulative conditions of an avoidable preference. -/
abbrev craPreference (t : CraTransfer) (administratorAppointed : CalDate) : Prop :=
  t.onAntecedentDebt = true ∧
  withinMonthsAfter (craLookBackMonths t.toInsider) t.madeOn administratorAppointed ∧
  t.creditorReceivesMore = true

/-- s. 34(1)–(2): the value the administrator may avoid — nothing without the Court's approval,
nothing for a contemporaneous exchange for new value or an ordinary-course payment, and
otherwise the transfer less any new value the creditor gave afterwards ("to the extent"). -/
def craAvoidableValue (t : CraTransfer) (administratorAppointed : CalDate) (courtApproval : Bool) :
    Nat :=
  if courtApproval = true ∧ craPreference t administratorAppointed ∧
      t.contemporaneousExchangeForNewValue = false ∧ t.ordinaryCoursePayment = false
  then t.value - t.subsequentNewValue else 0

/-- s. 38(2): the time excluded in computing limitation for the administrator's suit to recover a
debt due to the debtor — the period from petition to the order of mediation, or one year,
whichever is greater. Both are given in days by the caller. -/
def craExcludedPeriod (petitionToMediationOrder oneYear : Nat) : Nat :=
  max petitionToMediationOrder oneYear

/-- **s. 34(1):** nothing is avoided without the approval of the Court. -/
theorem cra_s34_court_approval_required (t : CraTransfer) (appointed : CalDate) :
    craAvoidableValue t appointed false = 0 :=
  if_neg (fun h => Bool.noConfusion h.1)

/-- **s. 34(1), (2)(c):** the administrator never recovers more than was transferred. -/
theorem cra_s34_avoidable_at_most_transfer (t : CraTransfer) (appointed : CalDate)
    (approval : Bool) : craAvoidableValue t appointed approval ≤ t.value := by
  unfold craAvoidableValue
  by_cases h : approval = true ∧ craPreference t appointed ∧
      t.contemporaneousExchangeForNewValue = false ∧ t.ordinaryCoursePayment = false
  · rw [if_pos h]; exact Nat.sub_le _ _
  · rw [if_neg h]; exact Nat.zero_le _

/-- **s. 38(2):** at least one year is always excluded, and never less than the actual interval
from petition to the order of mediation. -/
theorem cra_s38_at_least_a_year (gap oneYear : Nat) :
    oneYear ≤ craExcludedPeriod gap oneYear ∧ gap ≤ craExcludedPeriod gap oneYear :=
  ⟨z_le_max_right gap oneYear, z_le_max_left gap oneYear⟩

/-- A payment of 1,000 on an old debt seven months before the administrator's appointment is
beyond reach if the creditor is at arm's length and wholly avoidable if the creditor is an
insider; 400 of later new value reduces the avoidable amount to 600. -/
theorem cra_s34_boundaries :
    craAvoidableValue ⟨true, ⟨2024, 1, 10⟩, false, true, false, false, 1000, 0⟩ ⟨2024, 8, 10⟩ true
      = 0 ∧
    craAvoidableValue ⟨true, ⟨2024, 1, 10⟩, true, true, false, false, 1000, 0⟩ ⟨2024, 8, 10⟩ true
      = 1000 ∧
    craAvoidableValue ⟨true, ⟨2024, 2, 10⟩, false, true, false, false, 1000, 400⟩ ⟨2024, 8, 10⟩
      true = 600 ∧
    craAvoidableValue ⟨true, ⟨2024, 2, 10⟩, false, true, false, true, 1000, 0⟩ ⟨2024, 8, 10⟩ true
      = 0 := by
  decide +kernel

theorem cra_s34_s38_look_back_boundaries :
    craLookBackMonths false = 6 ∧ craLookBackMonths true = 12 ∧
    craAvoidableValue ⟨true, ⟨2024, 2, 10⟩, false, true, false, false, 1000, 0⟩ ⟨2024, 8, 11⟩ true
      = 0 ∧
    craAvoidableValue ⟨true, ⟨2023, 8, 10⟩, true, true, false, false, 1000, 0⟩ ⟨2024, 8, 11⟩ true
      = 0 ∧
    craExcludedPeriod 100 365 = 365 ∧ craExcludedPeriod 500 365 = 500 := by
  decide +kernel

/-! ## Part V. Asaan Karobar Act, 2025 (XXXVIII of 2025)

The Act as printed contains no deemed-approval or silence rule for applications, no appeal
period and no council: its machinery is the Asaan Karobar Technical Unit, the Pakistan
Regulatory Registry, the Cabinet Committee on Regulatory Reforms and the Pakistan Business
Portal. The one automatic consequence of inaction is in s. 9(4): an RLCO left off the Registry
ceases to be effective. -/

/-! ### Section 4 — what the regulatory-reform provisions do not reach -/

def akbS4Text : StatutoryText :=
  { act := "Asaan Karobar Act, 2025 (XXXVIII of 2025)"
    citation := "Section 4"
    pdfFile := asaanPdf
    pdfPage := 5
    verbatim := "(a) offices, bodies, or institutions, created or existing by or under the Constitution of the Islamic Republic of Pakistan 1973; (b) the Supreme Court of Pakistan, the High Courts, the Federal Shariat Court and all other courts created by the Constitution or the law; (c) criminal law, criminal procedure, the police and other law enforcement agencies, not including procedural and regulatory matters relating thereto; (d) imposition and collection of taxes not including procedural and regulatory matters relating thereto; (e) foreign relations and foreign policy, not including procedural matters or matters relating to the regulation of trade; (f) national security, strategic installations and matters pertaining to the armed forces, and the defence of Pakistan; and (g) any other entity or subject included in the Schedule." }

def akbScheduleText : StatutoryText :=
  { act := "Asaan Karobar Act, 2025 (XXXVIII of 2025)"
    citation := "Schedule (heading; no entries are printed beneath it)"
    pdfFile := asaanPdf
    pdfPage := 11
    verbatim := "see sections 4(g) and 21(1&2) | EXEMPTIONS" }

/-- The subject-matter of a law or RLCO, in the classes of s. 4. -/
inductive AkbSubject where
  | constitutionalBody
  | courts
  | criminalLawAndEnforcement
  | taxation
  | foreignRelations
  | nationalSecurityAndDefence
  | scheduledEntityOrSubject
  | otherRegulationOfBusiness
  deriving DecidableEq, Repr

/-- s. 4: whether the regulatory-reform provisions apply. Clauses (c) and (d) bring back
"procedural and regulatory matters"; clause (e) brings back only "procedural matters or matters
relating to the regulation of trade". -/
def akbReformApplies : AkbSubject → (procedural regulatory tradeRegulation : Bool) → Bool
  | .constitutionalBody, _, _, _ => false
  | .courts, _, _, _ => false
  | .criminalLawAndEnforcement, p, r, _ => p || r
  | .taxation, p, r, _ => p || r
  | .foreignRelations, p, _, t => p || t
  | .nationalSecurityAndDefence, _, _, _ => false
  | .scheduledEntityOrSubject, _, _, _ => false
  | .otherRegulationOfBusiness, _, _, _ => true

/-- **s. 4(d):** the imposition and collection of a tax is outside regulatory reform, but its
procedural and regulatory side is inside. -/
theorem akb_s4_tax_procedure_in_tax_charge_out :
    akbReformApplies .taxation false false false = false ∧
    akbReformApplies .taxation true false false = true ∧
    akbReformApplies .taxation false true false = true := by
  decide +kernel

/-- **s. 4(c)–(e):** clause (e) is narrower than (c) and (d) — a regulatory matter that is not
about trade stays excluded for foreign relations, though it would be included for criminal law
or taxation. -/
theorem akb_s4_foreign_relations_carve_back_narrower :
    akbReformApplies .foreignRelations false true false = false ∧
    akbReformApplies .foreignRelations false false true = true ∧
    akbReformApplies .criminalLawAndEnforcement false true false = true := by
  decide +kernel

/-- **s. 4(a), (b), (f), (g):** these exclusions have no carve-back at all. -/
theorem akb_s4_absolute_exclusions (p r t : Bool) :
    akbReformApplies .constitutionalBody p r t = false ∧
    akbReformApplies .courts p r t = false ∧
    akbReformApplies .nationalSecurityAndDefence p r t = false ∧
    akbReformApplies .scheduledEntityOrSubject p r t = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Sections 5, 9(4), 10 and 11 — the Unit, the Registry and public comments -/

def akbS5Text : StatutoryText :=
  { act := "Asaan Karobar Act, 2025 (XXXVIII of 2025)"
    citation := "Section 5(1)–(2)"
    pdfFile := asaanPdf
    pdfPage := 5
    verbatim := "Not later than thirty days from the coming into force of this Act, the Secretary shall establish the Asaan Karobar Technical Unit. (2) Head of the Unit to be appointed by the Government shall be a grade-20 officer of the Federal Government or a person from private sector having relevant qualifications as may be prescribed under the rules." }

def akbS9Text : StatutoryText :=
  { act := "Asaan Karobar Act, 2025 (XXXVIII of 2025)"
    citation := "Sections 9(4) and 10"
    pdfFile := asaanPdf
    pdfPage := 7
    verbatim := "Upon the transmission of the certificate referred to in sub-section (3), the RLCOs entered on the Registry by a Government Agency shall he deemed to be the only RLCOs in force and all other RLCOs pertaining to such Government Agency shall cease to be effective. | The laws and RLCOs entered on the Registry shall be made accessible to the public for a period of not less than thirty days, inviting comments in the manner specified on the Registry" }

def akbS11Text : StatutoryText :=
  { act := "Asaan Karobar Act, 2025 (XXXVIII of 2025)"
    citation := "Section 11"
    pdfFile := asaanPdf
    pdfPage := 8
    verbatim := "On expiry of the period referred to in section 10, and within such time as the Unit may determine, each Government Agency shall review the laws and RLCOs relating to it in terms of the parameters stated in section 8" }

/-- s. 5(1): the Unit is established not later than thirty days from the coming into force. -/
abbrev akbUnitEstablishedInTime (commenced established : Nat) : Prop :=
  withinDays 30 commenced established

/-- The two kinds of person who may head the Unit. -/
inductive AkbHead where
  | federalOfficer (grade : Nat)
  | privateSector (hasPrescribedQualifications : Bool)
  deriving Repr

/-- s. 5(2): a grade-20 officer of the Federal Government, or a private-sector person with the
prescribed qualifications. STRICT-LITERAL READING: "a grade-20 officer" is read as grade 20
exactly, so an officer of grade 21 or above is not eligible (`akbHeadEligible (.federalOfficer
21) = false`); a purposive reading treating grade 20 as a minimum would admit higher grades. -/
def akbHeadEligible : AkbHead → Bool
  | .federalOfficer grade => grade == 20
  | .privateSector q => q

/-- s. 9(4), read with s. 4: once the head of a Government Agency has transmitted the s. 9(3)
certificate, an RLCO of that Agency that was in force stays effective only if it was entered on
the Registry. The rule is part of regulatory reform, so it does not touch a subject that s. 4
excludes; and entry on the Registry is not treated here as reviving an RLCO that was not in
force. -/
def akbRlcoEffective (wasInForce reformApplies certificateTransmitted enteredOnRegistry : Bool) :
    Bool :=
  wasInForce && (!(reformApplies && certificateTransmitted) || enteredOnRegistry)

/-- s. 10: the public-comment period is not less than thirty days. -/
abbrev akbCommentPeriodValid (days : Nat) : Prop := 30 ≤ days

/-- s. 11: the Agency's review comes on expiry of the comment period. -/
abbrev akbAgencyReviewMayBegin (madeAccessible commentDays today : Nat) : Prop :=
  madeAccessible + commentDays ≤ today

/-- **s. 9(4) — the guillotine:** after the certificate, an RLCO left off the Registry is not
effective, whatever its earlier status. -/
theorem akb_s9_unregistered_rlco_ceases (wasInForce : Bool) :
    akbRlcoEffective wasInForce true true false = false := by
  cases wasInForce <;> rfl

/-- **s. 9(4):** before the certificate is transmitted nothing changes, and an RLCO entered on
the Registry keeps its status afterwards. -/
theorem akb_s9_no_change_without_certificate_or_when_registered (wasInForce a b : Bool) :
    akbRlcoEffective wasInForce a false b = wasInForce ∧
    akbRlcoEffective wasInForce a b true = wasInForce := by
  cases wasInForce <;> cases a <;> cases b <;> exact ⟨rfl, rfl⟩

/-- **s. 4 with s. 9(4):** an RLCO on an excluded subject is not cut down for being left off
the Registry. -/
theorem akb_s9_excluded_subject_untouched (wasInForce cert entered : Bool) :
    akbRlcoEffective wasInForce false cert entered = wasInForce := by
  cases wasInForce <;> cases cert <;> cases entered <;> rfl

/-- **ss. 10–11:** with a valid comment period the Agency's review never begins before the
thirtieth day after the material was made accessible. -/
theorem akb_s11_review_not_before_thirty_days {madeAccessible commentDays today : Nat}
    (hv : akbCommentPeriodValid commentDays)
    (hr : akbAgencyReviewMayBegin madeAccessible commentDays today) :
    madeAccessible + 30 ≤ today :=
  Nat.le_trans (Nat.add_le_add_left hv madeAccessible) hr

theorem akb_unit_and_registry_boundaries :
    akbUnitEstablishedInTime 0 30 ∧ ¬ akbUnitEstablishedInTime 0 31 ∧
    akbHeadEligible (.federalOfficer 20) = true ∧ akbHeadEligible (.federalOfficer 19) = false ∧
    akbHeadEligible (.federalOfficer 21) = false ∧
    akbHeadEligible (.privateSector true) = true ∧ akbHeadEligible (.privateSector false) = false ∧
    akbCommentPeriodValid 30 ∧ ¬ akbCommentPeriodValid 29 ∧
    akbAgencyReviewMayBegin 100 30 130 ∧ ¬ akbAgencyReviewMayBegin 100 30 129 := by
  decide +kernel

/-! ### Sections 12–14 — from the Unit to the Cabinet -/

def akbS14Text : StatutoryText :=
  { act := "Asaan Karobar Act, 2025 (XXXVIII of 2025)"
    citation := "Sections 12(2) and 14"
    pdfFile := asaanPdf
    pdfPage := 8
    verbatim := "The laws and RLCOs approved by the Unit to be retained shall continue to be in force. | (1) The proposals for amendment to or repeal of laws ratified by the Cabinet under sub-section (3) of section 13 shall be transmitted to the Majlis-e-Shoora (Parliament) for legislation. (2) Notwithstanding anything contained in any other law, amendments to or repeal of RLCOs as ratified by the Cabinet under sub-section (3) of section 13 shall he notified in the official Gazette and shall come into force upon such notification." }

/-- What a reform proposal is aimed at. -/
inductive AkbInstrument where
  | law
  | rlco
  deriving DecidableEq, Repr

/-- What the Act itself provides for once the Cabinet has ratified a proposal. -/
inductive AkbAfterRatification where
  | transmitToParliament
  | notifyInGazette
  deriving DecidableEq, Repr

/-- s. 14: a ratified proposal on a law goes to Parliament for legislation; a ratified proposal
on an RLCO is notified in the official Gazette. -/
def akbAfterRatification : AkbInstrument → AkbAfterRatification
  | .law => .transmitToParliament
  | .rlco => .notifyInGazette

/-- s. 14(2): an amendment or repeal of an RLCO comes into force upon Gazette notification of
what the Cabinet ratified. -/
def akbRlcoChangeInForce (cabinetRatified gazetteNotified : Bool) : Bool :=
  cabinetRatified && gazetteNotified

/-- **s. 14(2):** ratification alone does not change an RLCO; the Gazette notification does. -/
theorem akb_s14_rlco_change_needs_gazette :
    akbRlcoChangeInForce true false = false ∧ akbRlcoChangeInForce true true = true ∧
    akbRlcoChangeInForce false true = false := by
  decide +kernel

/-- **s. 14(1) against s. 14(2):** the Act never itself changes a law — a ratified proposal on a
law is only transmitted to Parliament. -/
theorem akb_s14_laws_go_to_parliament :
    akbAfterRatification .law = .transmitToParliament ∧
    akbAfterRatification .rlco = .notifyInGazette :=
  ⟨rfl, rfl⟩

/-! ### Sections 16, 20(2) and 25 — the Portal, the fine and the two-year windows -/

def akbDateText : StatutoryText :=
  { act := "Asaan Karobar Act, 2025 (XXXVIII of 2025)"
    citation := "Heading and section 1(3)"
    pdfFile := asaanPdf
    pdfPage := 3
    verbatim := "25th November, 2025 An Act to provide for reforms of the regulatory regime applicable to business, trade and investment | (3) It shall come into force at once," }

def akbS16Text : StatutoryText :=
  { act := "Asaan Karobar Act, 2025 (XXXVIII of 2025)"
    citation := "Section 16(1) and (4)"
    pdfFile := asaanPdf
    pdfPage := 9
    verbatim := "Not later than two years from the coming into force of this Act, the Federal Government shall, by notification in the Official Gazette, establish an online portal to be known as the Pakistan Business Portal to be operated and maintained by the BOI. | The Portal shall be the country’s only one window facility and all other such facilities, however established, shall be integrated with the Portal within a period to be notified by the Federal Government: Provided that a one window created by a Province may be integrated with the Portal subject to the concurrence of the concerned Provincial Government." }

def akbS20Text : StatutoryText :=
  { act := "Asaan Karobar Act, 2025 (XXXVIII of 2025)"
    citation := "Sections 20(2) and 25"
    pdfFile := asaanPdf
    pdfPage := 11
    verbatim := "Any person who contravenes the provisions of sub-section (1) shall be liable to pay fine, not exceeding three hundred thousand Rupees and such other penalties as may be prescribed, including termination of appointment. | the Federal Government may, within two years of the commencement of this Act, make such order as is not inconsistent with the provisions of this Act and as it considers necessary for removal of the difficulty." }

/-- The date printed under the Act's number in the official PDF. Section 1(3) brings the Act
into force "at once"; the clocks below take the commencement date as a parameter, and this
printed date is used only in the worked boundaries. -/
def akbPrintedDate : CalDate := ⟨2025, 11, 25⟩

/-- s. 16(1): the Portal is established not later than two years from the coming into force. -/
abbrev akbPortalEstablishedInTime (commenced established : CalDate) : Prop :=
  withinYearsAfter 2 commenced established

/-- s. 25: a removal-of-difficulties order may be made only within two years of commencement. -/
abbrev akbDifficultyOrderInTime (commenced ordered : CalDate) : Prop :=
  withinYearsAfter 2 commenced ordered

/-- s. 16(4): every other one-window facility is to be integrated with the Portal; one created
by a Province only with the concurrence of that Provincial Government. -/
abbrev akbIntegrationPermitted (createdByProvince provincialConcurrence : Bool) : Prop :=
  createdByProvince = true → provincialConcurrence = true

/-- s. 20(2): the fine for unauthorised disclosure does not exceed three hundred thousand
rupees. -/
abbrev akbFineLawful (fineRupees : Nat) : Prop := fineRupees ≤ 300000

/-- **ss. 16(1), 25:** the deadline for the Portal and the life of the removal-of-difficulties
power are the same two years — the power lapses on the very day the Portal falls due. -/
theorem akb_portal_deadline_is_difficulty_sunset (commenced d : CalDate) :
    akbPortalEstablishedInTime commenced d ↔ akbDifficultyOrderInTime commenced d :=
  Iff.rfl

/-- Taking the printed date of 25 November 2025 as the commencement: both two-year windows close
on 25 November 2027. -/
theorem akb_two_year_boundaries :
    akbPortalEstablishedInTime akbPrintedDate ⟨2027, 11, 25⟩ ∧
    ¬ akbPortalEstablishedInTime akbPrintedDate ⟨2027, 11, 26⟩ ∧
    akbDifficultyOrderInTime akbPrintedDate ⟨2027, 11, 25⟩ ∧
    ¬ akbDifficultyOrderInTime akbPrintedDate ⟨2027, 11, 26⟩ ∧
    akbIntegrationPermitted false false ∧ akbIntegrationPermitted true true ∧
    ¬ akbIntegrationPermitted true false ∧
    akbFineLawful 300000 ∧ ¬ akbFineLawful 300001 := by
  decide +kernel

/-! ## Part VI. Assets Declaration Act, 2019 (enacted by the Finance Act, 2019) -/

/-! ### Sections 2–3 — what may be declared, and by when -/

def adaHeadingText : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Heading (date and number as printed) and footnote"
    pdfFile := adaPdf
    pdfPage := 2
    verbatim := "1st July, 2019 Act No. V | This Act has been enacted by Finance Act, 2019 (Act. No V of 2019) s.17." }

def adaS3Text : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Section 3"
    pdfFile := adaPdf
    pdfPage := 3
    verbatim := "any person may make, on or before the 30th June, 2019, a declaration only in respect of any— (a) undisclosed assets, held in Pakistan and abroad, acquired up to the 30th June, 2018; (b) undisclosed sales made up to the 30th June, 2018; (c) undisclosed expenditure incurred up to the 30thJune, 2018; or (d) Benami assets acquired or held on or before the date of declaration." }

/-- The date printed at the head of the Act in the official PDF. -/
def adaPrintedDate : CalDate := ⟨2019, 7, 1⟩

/-- s. 3: the last day for making a declaration. -/
def adaFilingDeadline : CalDate := ⟨2019, 6, 30⟩

/-- s. 3(a)–(c): the cut-off for assets acquired, sales made and expenditure incurred. -/
def adaCutoff : CalDate := ⟨2018, 6, 30⟩

/-- s. 3: the declaration is made on or before 30 June 2019. -/
abbrev adaDeclarationInTime (filed : CalDate) : Prop := onOrBefore filed adaFilingDeadline

/-- The four things s. 3 allows to be declared. -/
inductive AdaSubject where
  | undisclosedAsset
  | undisclosedSale
  | undisclosedExpenditure
  | benamiAsset
  deriving DecidableEq, Repr

/-- s. 3(a)–(d): assets, sales and expenditure up to 30 June 2018; Benami assets acquired or
held on or before the date of the declaration itself. `arose` is the date of acquisition, sale
or expenditure. -/
abbrev adaSubjectCovered (s : AdaSubject) (arose declared : CalDate) : Prop :=
  (s = AdaSubject.benamiAsset → onOrBefore arose declared) ∧
  (s ≠ AdaSubject.benamiAsset → onOrBefore arose adaCutoff)

/-- **Heading against s. 3:** the date printed at the head of the Act is the day AFTER the last
day on which s. 3 allows a declaration to be made. (The Act was enacted through the Finance
Act, 2019, and s. 19 repeals the Assets Declaration Ordinance, 2019.) -/
theorem ada_printed_date_is_after_filing_deadline :
    strictlyBefore adaFilingDeadline adaPrintedDate ∧ ¬ adaDeclarationInTime adaPrintedDate := by
  decide +kernel

/-- **s. 3(d):** a Benami asset acquired after 30 June 2018 can still be declared, so long as it
is held by the date of declaration; any other asset acquired then cannot. -/
theorem ada_s3_boundaries :
    adaDeclarationInTime ⟨2019, 6, 30⟩ ∧ ¬ adaDeclarationInTime ⟨2019, 7, 1⟩ ∧
    adaSubjectCovered .undisclosedAsset ⟨2018, 6, 30⟩ ⟨2019, 6, 1⟩ ∧
    ¬ adaSubjectCovered .undisclosedAsset ⟨2018, 7, 1⟩ ⟨2019, 6, 1⟩ := by
  decide +kernel

theorem ada_s3_benami_boundaries :
    ¬ adaSubjectCovered .undisclosedSale ⟨2018, 7, 1⟩ ⟨2019, 6, 1⟩ ∧
    adaSubjectCovered .benamiAsset ⟨2019, 5, 20⟩ ⟨2019, 6, 1⟩ ∧
    ¬ adaSubjectCovered .benamiAsset ⟨2019, 6, 2⟩ ⟨2019, 6, 1⟩ := by
  decide +kernel

/-! ### Section 5 — value of assets -/

def adaS5aText : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Section 5(a)(i)–(ii)"
    pdfFile := adaPdf
    pdfPage := 3
    verbatim := "in case of domestic immovable properties shall be the cost of acquisition but shall not be less than— (i) 150% of the FBR value notified under sub-section (4) of section 68 of the Income Tax Ordinance, 2001 (XLIX of 2001); or (ii) 150% of the DC value, where FBR value has not been notified or the FBR value is less than the DC value; or" }

def adaS5bText : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Section 5(b)"
    pdfFile := adaPdf
    pdfPage := 4
    verbatim := "in case of all other assets, shall be the price which the assets would ordinarily fetch on sale in the open market on the date of declaration but in no case shall be less than the cost of acquisition of the asset:" }

/-- s. 5(a)(i)–(ii): the value to which the 150% applies — the notified FBR value, or the DC
value where no FBR value is notified or the FBR value is the lower. (Sub-clause (iii), land at
FBR value with construction at DC value, is not modelled.) -/
def adaImmovableBase : Option Nat → Nat → Nat
  | none, dcValue => dcValue
  | some fbrValue, dcValue => max fbrValue dcValue

/-- s. 5(a): TWICE the value of a domestic immovable property — cost of acquisition, but not
less than 150% of the base. Doubling keeps the 150% exact. -/
def adaImmovableValueTimes2 (cost : Nat) (fbrValue : Option Nat) (dcValue : Nat) : Nat :=
  max (2 * cost) (3 * adaImmovableBase fbrValue dcValue)

/-- s. 5(b): the value of any other asset — open-market price on the date of declaration, but
in no case less than cost. -/
def adaOtherAssetValue (marketPrice cost : Nat) : Nat := max marketPrice cost

/-- **s. 5(a):** the declared value is never below cost and never below 150% of the DC value.
-/
theorem ada_s5_immovable_floors (cost : Nat) (fbrValue : Option Nat) (dcValue : Nat) :
    2 * cost ≤ adaImmovableValueTimes2 cost fbrValue dcValue ∧
    3 * dcValue ≤ adaImmovableValueTimes2 cost fbrValue dcValue := by
  refine ⟨z_le_max_left _ _, Nat.le_trans (Nat.mul_le_mul_left 3 ?_) (z_le_max_right _ _)⟩
  cases fbrValue with
  | none => exact Nat.le_refl dcValue
  | some f => exact z_le_max_right f dcValue

/-- **s. 5(a)(i):** where an FBR value is notified, the declared value is never below 150% of
it. -/
theorem ada_s5_immovable_fbr_floor (cost fbrValue dcValue : Nat) :
    3 * fbrValue ≤ adaImmovableValueTimes2 cost (some fbrValue) dcValue :=
  Nat.le_trans (Nat.mul_le_mul_left 3 (z_le_max_left fbrValue dcValue)) (z_le_max_right _ _)

/-- **s. 5(b):** any other asset is declared at not less than its cost and not less than its
market price. -/
theorem ada_s5_other_asset_floors (marketPrice cost : Nat) :
    cost ≤ adaOtherAssetValue marketPrice cost ∧
    marketPrice ≤ adaOtherAssetValue marketPrice cost :=
  ⟨z_le_max_right marketPrice cost, z_le_max_left marketPrice cost⟩

/-- A plot bought for 1,000,000 with an FBR value of 1,000,000 is declared at 1,500,000; bought
for 2,000,000 it is declared at cost; with an FBR value of 800,000 below a DC value of
1,000,000, or with no FBR value, the DC value governs. -/
theorem ada_s5_boundaries :
    adaImmovableValueTimes2 1000000 (some 1000000) 600000 = 2 * 1500000 ∧
    adaImmovableValueTimes2 2000000 (some 1000000) 600000 = 2 * 2000000 ∧
    adaImmovableValueTimes2 1000000 (some 800000) 1000000 = 2 * 1500000 ∧
    adaImmovableValueTimes2 1000000 none 1000000 = 2 * 1500000 ∧
    adaOtherAssetValue 900 1000 = 1000 ∧ adaOtherAssetValue 1200 1000 = 1200 := by
  decide +kernel

/-! ### Sections 4, 6, 8(a) and the Schedule — rates of tax and default surcharge -/

def adaScheduleRatesText : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Schedule, clause (1), Table"
    pdfFile := adaPdf
    pdfPage := 7
    verbatim := "1. Domestic immovable properties 1.5% 2. Foreign liquid assets not repatriated 6% 3. Unexplained expenditure 4% 4. Undisclosed Sales 2% 5. All other assets 4%" }

def adaScheduleSurchargeText : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Schedule, clause (2), Table"
    pdfFile := adaPdf
    pdfPage := 7
    verbatim := "1. If the tax is paid after the 30th June, 2019 and on or before the 30th September, 2019 10% of the tax amount 2. If the tax is paid after the 30th September, 2019 and on or before the 31st December, 2019 20% of the tax amount 3. If the tax is paid after the 31st December, 2019 and on or before the 31st March, 2020 30% of the tax amount 4. If the tax is paid after the 31st March, 2020 and on or before the 30th June, 2020 40% of the tax amount" }

def adaS6Text : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Section 6(1) and (3)"
    pdfFile := adaPdf
    pdfPage := 4
    verbatim := "(1) The due date for payment of tax chargeable under this Act shall be on or before the 30th June, 2019: Provided that after the due date under this sub-section, the tax shall be paid on or before the 30th June, 2020 along with default surcharge at the rates given in clause (2) of the Schedule to this Act. | (3) If a person fails to pay tax and default surcharge according to this section, the declaration made shall be void and shall be deemed to have never been made under this Act." }

def adaS8Text : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Section 8(a), first proviso"
    pdfFile := adaPdf
    pdfPage := 5
    verbatim := "Provided that this clause shall not apply to an individual who cannot deposit cash in the bank account on the 30th June, 2019 on account of investment in immovable property or business, subject to payment of tax at a rate which is 2% more than the normal rate prescribed in the Schedule:" }

/-- The five rows of the rate Table. -/
inductive AdaClass where
  | domesticImmovable
  | foreignLiquidNotRepatriated
  | unexplainedExpenditure
  | undisclosedSales
  | allOtherAssets
  deriving DecidableEq, Repr

/-- Schedule, clause (1): the rate of tax in basis points (1.5% is 150). -/
def adaRateBps : AdaClass → Nat
  | .domesticImmovable => 150
  | .foreignLiquidNotRepatriated => 600
  | .unexplainedExpenditure => 400
  | .undisclosedSales => 200
  | .allOtherAssets => 400

/-- s. 8(a), first proviso: cash that an individual cannot deposit because it went into
immovable property or business bears "2% more than the normal rate" — read as two percentage
points over the 4% for all other assets. -/
def adaUndepositedCashRateBps : Nat := adaRateBps AdaClass.allOtherAssets + 200

/-- The five payment dates of s. 6(1) and clause (2) of the Schedule. -/
def adaDue0 : CalDate := ⟨2019, 6, 30⟩
def adaDue1 : CalDate := ⟨2019, 9, 30⟩
def adaDue2 : CalDate := ⟨2019, 12, 31⟩
def adaDue3 : CalDate := ⟨2020, 3, 31⟩
def adaDue4 : CalDate := ⟨2020, 6, 30⟩

/-- One if the payment date lies after the given date, zero otherwise. -/
def adaPassed (date paid : CalDate) : Nat := if onOrBefore paid date then 0 else 1

/-- How many of the five dates the payment has passed: 0 is on time, 1 to 4 are the four rows
of the surcharge Table, 5 is after 30 June 2020. -/
def adaSurchargeBand (paid : CalDate) : Nat :=
  adaPassed adaDue0 paid + adaPassed adaDue1 paid + adaPassed adaDue2 paid +
    adaPassed adaDue3 paid + adaPassed adaDue4 paid

/-- Schedule, clause (2): the default surcharge as a percentage of the tax; `none` once the
30th June, 2020 has passed, when s. 6(1) no longer allows payment. -/
def adaSurchargePercent (paid : CalDate) : Option Nat :=
  if adaSurchargeBand paid ≤ 4 then some (10 * adaSurchargeBand paid) else none

/-- Tax plus default surcharge, multiplied by one million so that basis points and percentages
are exact; `none` where payment is out of time and the declaration is void under s. 6(3). -/
def adaPayableTimesMillion (c : AdaClass) (value : Nat) (paid : CalDate) : Option Nat :=
  match adaSurchargePercent paid with
  | none => none
  | some p => some (adaRateBps c * value * (100 + p))

theorem adaPassed_mono (date : CalDate) {a b : CalDate} (h : onOrBefore a b) :
    adaPassed date a ≤ adaPassed date b := by
  unfold adaPassed
  by_cases hb : onOrBefore b date
  · rw [if_pos hb, if_pos (onOrBefore_trans h hb)]
    exact Nat.le_refl 0
  · rw [if_neg hb]
    by_cases ha : onOrBefore a date
    · rw [if_pos ha]; exact Nat.zero_le 1
    · rw [if_neg ha]; exact Nat.le_refl 1

theorem adaPassed_le_one (date paid : CalDate) : adaPassed date paid ≤ 1 := by
  unfold adaPassed
  by_cases h : onOrBefore paid date
  · rw [if_pos h]; exact Nat.zero_le 1
  · rw [if_neg h]; exact Nat.le_refl 1

/-- **Schedule, clause (2):** paying later never moves the payment to an earlier row. -/
theorem ada_surcharge_band_monotone {a b : CalDate} (h : onOrBefore a b) :
    adaSurchargeBand a ≤ adaSurchargeBand b :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (adaPassed_mono adaDue0 h)
    (adaPassed_mono adaDue1 h)) (adaPassed_mono adaDue2 h)) (adaPassed_mono adaDue3 h))
    (adaPassed_mono adaDue4 h)

/-- **s. 6(1):** tax paid on or before 30 June 2019 bears no surcharge. -/
theorem ada_on_time_no_surcharge {paid : CalDate} (h : onOrBefore paid adaDue0) :
    adaSurchargePercent paid = some 0 := by
  have b : adaSurchargeBand paid = 0 := by
    unfold adaSurchargeBand adaPassed
    rw [if_pos h, if_pos (onOrBefore_trans h (show onOrBefore adaDue0 adaDue1 by decide +kernel)),
      if_pos (onOrBefore_trans h (show onOrBefore adaDue0 adaDue2 by decide +kernel)),
      if_pos (onOrBefore_trans h (show onOrBefore adaDue0 adaDue3 by decide +kernel)),
      if_pos (onOrBefore_trans h (show onOrBefore adaDue0 adaDue4 by decide +kernel))]
  unfold adaSurchargePercent
  rw [b]
  rfl

/-- **s. 6(1) proviso, s. 6(3):** after 30 June 2020 there is no rate at which the tax can
still be paid. -/
theorem ada_after_final_date_no_payment {paid : CalDate} (h : ¬ onOrBefore paid adaDue4) :
    adaSurchargePercent paid = none := by
  have b : adaSurchargeBand paid = 5 := by
    unfold adaSurchargeBand adaPassed
    rw [if_neg (fun h0 => h (onOrBefore_trans h0
        (show onOrBefore adaDue0 adaDue4 by decide +kernel))),
      if_neg (fun h1 => h (onOrBefore_trans h1
        (show onOrBefore adaDue1 adaDue4 by decide +kernel))),
      if_neg (fun h2 => h (onOrBefore_trans h2
        (show onOrBefore adaDue2 adaDue4 by decide +kernel))),
      if_neg (fun h3 => h (onOrBefore_trans h3
        (show onOrBefore adaDue3 adaDue4 by decide +kernel))),
      if_neg h]
  unfold adaSurchargePercent
  rw [b]
  rfl

/-- **Schedule, clause (2):** of two payments both still in time, the later never bears the
lower surcharge. -/
theorem ada_surcharge_never_falls {a b : CalDate} {x y : Nat} (hab : onOrBefore a b)
    (ha : adaSurchargePercent a = some x) (hb : adaSurchargePercent b = some y) : x ≤ y := by
  unfold adaSurchargePercent at ha hb
  by_cases h1 : adaSurchargeBand a ≤ 4
  · rw [if_pos h1] at ha
    by_cases h2 : adaSurchargeBand b ≤ 4
    · rw [if_pos h2] at hb
      rw [← Option.some.inj ha, ← Option.some.inj hb]
      exact Nat.mul_le_mul_left 10 (ada_surcharge_band_monotone hab)
    · rw [if_neg h2] at hb
      exact Option.noConfusion hb
  · rw [if_neg h1] at ha
    exact Option.noConfusion ha

/-- **Schedule, clause (2):** the surcharge never exceeds forty per cent of the tax. -/
theorem ada_surcharge_at_most_forty {paid : CalDate} {p : Nat}
    (h : adaSurchargePercent paid = some p) : p ≤ 40 := by
  unfold adaSurchargePercent at h
  by_cases h1 : adaSurchargeBand paid ≤ 4
  · rw [if_pos h1] at h
    rw [← Option.some.inj h]
    exact Nat.mul_le_mul_left 10 h1
  · rw [if_neg h1] at h
    exact Option.noConfusion h

/-- **Schedule:** whatever the class and however late the payment, tax and surcharge together
never exceed 8.4% of the value (6% increased by 40%). -/
theorem ada_effective_rate_ceiling (c : AdaClass) {paid : CalDate} {p : Nat}
    (h : adaSurchargePercent paid = some p) : adaRateBps c * (100 + p) ≤ 600 * 140 := by
  have hr : adaRateBps c ≤ 600 := by cases c <;> decide +kernel
  exact Nat.mul_le_mul hr (Nat.add_le_add_left (ada_surcharge_at_most_forty h) 100)

/-- The surcharge Table, row by row, at the first and last day of each row. -/
theorem ada_surcharge_table :
    adaSurchargePercent ⟨2019, 6, 30⟩ = some 0 ∧
    adaSurchargePercent ⟨2019, 7, 1⟩ = some 10 ∧ adaSurchargePercent ⟨2019, 9, 30⟩ = some 10 ∧
    adaSurchargePercent ⟨2019, 10, 1⟩ = some 20 ∧ adaSurchargePercent ⟨2019, 12, 31⟩ = some 20 ∧
    adaSurchargePercent ⟨2020, 1, 1⟩ = some 30 ∧ adaSurchargePercent ⟨2020, 3, 31⟩ = some 30 ∧
    adaSurchargePercent ⟨2020, 4, 1⟩ = some 40 ∧ adaSurchargePercent ⟨2020, 6, 30⟩ = some 40 ∧
    adaSurchargePercent ⟨2020, 7, 1⟩ = none := by
  decide +kernel

/-- The rate Table, and worked amounts on a value of 10,000,000: an "other asset" costs 400,000
on time, 440,000 in the first late quarter and 560,000 in the last; unrepatriated foreign
liquid assets cost 600,000 on time and 840,000 in the last quarter; undeposited cash bears 6%.
-/
theorem ada_rate_table_and_amounts :
    adaRateBps .domesticImmovable = 150 ∧ adaRateBps .foreignLiquidNotRepatriated = 600 ∧
    adaRateBps .unexplainedExpenditure = 400 ∧ adaRateBps .undisclosedSales = 200 ∧
    adaRateBps .allOtherAssets = 400 ∧ adaUndepositedCashRateBps = 600 ∧
    adaPayableTimesMillion .allOtherAssets 10000000 ⟨2019, 6, 30⟩ = some (400000 * 1000000) ∧
    adaPayableTimesMillion .allOtherAssets 10000000 ⟨2019, 8, 15⟩ = some (440000 * 1000000) ∧
    adaPayableTimesMillion .allOtherAssets 10000000 ⟨2020, 6, 30⟩ = some (560000 * 1000000) ∧
    adaPayableTimesMillion .foreignLiquidNotRepatriated 10000000 ⟨2020, 6, 30⟩
      = some (840000 * 1000000) ∧
    adaPayableTimesMillion .domesticImmovable 10000000 ⟨2019, 6, 30⟩
      = some (150000 * 1000000) ∧
    adaPayableTimesMillion .allOtherAssets 10000000 ⟨2020, 7, 1⟩ = none := by
  decide +kernel

/-! ### Sections 11 and 18 — exclusions and revision -/

def adaS2Text : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Section 2(1)(b) and (d)"
    pdfFile := adaPdf
    pdfPage := 2
    verbatim := "“court of law” means a High Court or Supreme Court of Pakistan; | “holder of public office” means a person as defined in the Voluntary Declaration of Domestic Assets Act, 2018 or his Benamidar as defined in the Benami Transactions (Prohibition) Act, 2017 (V of 2017) or their spouses and dependents;" }

def adaS11Text : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Section 11"
    pdfFile := adaPdf
    pdfPage := 6
    verbatim := "(a) holders of public office; (b) a public company as defined under clause (47) of section 2 of the Income Tax Ordinance, 2001 (XLIX of 2001); (c) any proceeds or assets that are involved in or derived from the commission of a criminal offence; (d) gold, precious metals, precious stones or jewelry, except gold held as stock-in-trade by a jeweler; (e) bearer prize bonds; (f) bearer securities, bearer shares, bearer certificates, bearer bonds or any other bearer assets; or (g) proceedings pending in any court of law." }

def adaS18Text : StatutoryText :=
  { act := "Assets Declaration Act, 2019"
    citation := "Section 18 (closing words; the section begins on page 6)"
    pdfFile := adaPdf
    pdfPage := 7
    verbatim := "may file revised declaration within the due date specified in section 3, subject to the condition that the value of asset or tax thereon shall be not less than the value of asset and tax thereon, declared in the original declaration." }

/-- The kinds of asset that s. 11(d)–(f) singles out. -/
inductive AdaAssetKind where
  | gold (heldAsStockInTradeByJeweler : Bool)
  | otherPreciousMetalsStonesOrJewelry
  | bearerPrizeBonds
  | otherBearerAssets
  | otherAsset
  deriving Repr

/-- s. 11(d)–(f): the asset itself is outside the Act. Only gold held as stock-in-trade by a
jeweler escapes clause (d). -/
def adaAssetExcluded : AdaAssetKind → Bool
  | .gold stock => !stock
  | .otherPreciousMetalsStonesOrJewelry => true
  | .bearerPrizeBonds => true
  | .otherBearerAssets => true
  | .otherAsset => false

/-- s. 11: the Act applies only if none of clauses (a)–(g) is met. (s. 6(4) separately lets a
declarant with an outstanding demand pay it without default surcharge and penalty
"notwithstanding" clause (g); that payment facility is not modelled.) -/
abbrev adaActApplies (holderOfPublicOffice publicCompany proceedsOfCrime : Bool)
    (k : AdaAssetKind) (pendingInCourtOfLaw : Bool) : Prop :=
  holderOfPublicOffice = false ∧ publicCompany = false ∧ proceedsOfCrime = false ∧
    adaAssetExcluded k = false ∧ pendingInCourtOfLaw = false

/-- s. 18: a revised declaration is filed within the s. 3 date, and neither the value nor the
tax may fall below the original (the section says "value of asset or tax thereon shall be not
less than the value of asset and tax thereon"; the model requires both to hold). -/
abbrev adaRevisionValid (filed : CalDate) (originalValue originalTax revisedValue revisedTax : Nat) :
    Prop :=
  adaDeclarationInTime filed ∧ originalValue ≤ revisedValue ∧ originalTax ≤ revisedTax

/-- **s. 11(a):** a holder of public office cannot use the Act for any asset. -/
theorem ada_s11_public_office_holder_excluded (pc crime : Bool) (k : AdaAssetKind)
    (pending : Bool) : ¬ adaActApplies true pc crime k pending :=
  fun h => Bool.noConfusion h.1

/-- **s. 11(d)–(f):** bearer prize bonds, other bearer assets, jewelry and private gold are out;
a jeweler's stock of gold and ordinary assets are in. -/
theorem ada_s11_asset_boundaries :
    adaAssetExcluded .bearerPrizeBonds = true ∧ adaAssetExcluded .otherBearerAssets = true ∧
    adaAssetExcluded .otherPreciousMetalsStonesOrJewelry = true ∧
    adaAssetExcluded (.gold false) = true ∧ adaAssetExcluded (.gold true) = false ∧
    adaAssetExcluded .otherAsset = false ∧
    adaActApplies false false false .otherAsset false ∧
    ¬ adaActApplies false true false .otherAsset false ∧
    ¬ adaActApplies false false false .otherAsset true ∧
    ¬ adaActApplies false false false .bearerPrizeBonds false := by
  decide +kernel

theorem ada_s18_boundaries :
    adaRevisionValid ⟨2019, 6, 30⟩ 1000 40 1500 60 ∧
    ¬ adaRevisionValid ⟨2019, 7, 1⟩ 1000 40 1500 60 ∧
    ¬ adaRevisionValid ⟨2019, 6, 20⟩ 1000 40 900 40 ∧
    ¬ adaRevisionValid ⟨2019, 6, 20⟩ 1000 40 1000 39 := by
  decide +kernel

/-! ## Part VII. The two declaration Acts of 2018 (enacted by the Finance Act, 2018)

The Voluntary Declaration of Domestic Assets Act, 2018 and the Foreign Assets (Declaration and
Repatriation) Act, 2018 share their window, their acquisition cut-off, their definition of
"court of law" and of "holder of public office", and their confidentiality offence. -/

/-! ### Shared provisions — window, cut-off, validity, persons, courts, confidentiality -/

def vddaWindowText : StatutoryText :=
  { act := "Voluntary Declaration of Domestic Assets Act, 2018"
    citation := "Sections 5(1), 5(4) and 6"
    pdfFile := vddaPdf
    pdfPage := 4
    verbatim := "a declaration in respect of undisclosed income and domestic assets acquired before the tenth day of April, 2018. | shall be valid only if it is accompanied by the evidence of payment of tax. | The declaration under section 5 shall be made on or after the tenth day of April, 2018 but on or before the thirtieth day of June, 2018." }

def fadraS5Text : StatutoryText :=
  { act := "Foreign Assets (Declaration and Repatriation) Act, 2018"
    citation := "Section 5(1)"
    pdfFile := fadraPdf
    pdfPage := 4
    verbatim := "a declaration in respect of foreign assets acquired before the tenth day of April, 2018." }

def fadraWindowText : StatutoryText :=
  { act := "Foreign Assets (Declaration and Repatriation) Act, 2018"
    citation := "Sections 5(6), 6 and 8(1)"
    pdfFile := fadraPdf
    pdfPage := 5
    verbatim := "shall be valid only if it is accompanied by the evidence of payment of tax. | The declaration and repatriation under section 5 shall be made on or after the tenth day of April, 2018 but on or before the thirtieth day of June, 2018. | The due date for the payment of tax chargeable under section 7 shall be the date on which declaration is made under section 6." }

def vddaS8Text : StatutoryText :=
  { act := "Voluntary Declaration of Domestic Assets Act, 2018"
    citation := "Section 8(1)"
    pdfFile := vddaPdf
    pdfPage := 5
    verbatim := "The due date for payment of the tax chargeable under section 7 shall be the date on which declaration is made under section 6." }

/-- s. 6 of each 2018 Act: the first and last day of the window. -/
def amnesty2018Opens : CalDate := ⟨2018, 4, 10⟩
def amnesty2018Closes : CalDate := ⟨2018, 6, 30⟩

/-- s. 6 of each 2018 Act: on or after 10 April 2018 but on or before 30 June 2018. -/
abbrev amnesty2018WindowOpen (filed : CalDate) : Prop :=
  onOrBefore amnesty2018Opens filed ∧ onOrBefore filed amnesty2018Closes

/-- s. 5(1) of each 2018 Act: only assets acquired BEFORE the tenth day of April, 2018. -/
abbrev amnesty2018AssetCovered (acquired : CalDate) : Prop :=
  strictlyBefore acquired amnesty2018Opens

/-- s. 5(4) (domestic) / s. 5(6) (foreign), with s. 8(1) of each Act: a declaration is valid
only within the window and only if accompanied by evidence that the tax has been paid — the
tax falls due on the day of the declaration, and neither Act has a late-payment facility. -/
abbrev amnesty2018DeclarationValid (filed : CalDate) (evidenceOfPaymentAttached : Bool) : Prop :=
  amnesty2018WindowOpen filed ∧ evidenceOfPaymentAttached = true

/-- **s. 5(1) with s. 6:** the window opens on the very day the acquisition cut-off bites — an
asset acquired on any day of the window is outside both 2018 Acts. -/
theorem amnesty2018_window_assets_not_covered {d : CalDate} (h : amnesty2018WindowOpen d) :
    ¬ amnesty2018AssetCovered d :=
  fun hc => hc h.1

theorem amnesty2018_window_boundaries :
    ¬ amnesty2018WindowOpen ⟨2018, 4, 9⟩ ∧ amnesty2018WindowOpen ⟨2018, 4, 10⟩ ∧
    amnesty2018WindowOpen ⟨2018, 6, 30⟩ ∧ ¬ amnesty2018WindowOpen ⟨2018, 7, 1⟩ ∧
    amnesty2018AssetCovered ⟨2018, 4, 9⟩ ∧ ¬ amnesty2018AssetCovered ⟨2018, 4, 10⟩ ∧
    amnesty2018DeclarationValid ⟨2018, 5, 15⟩ true ∧
    ¬ amnesty2018DeclarationValid ⟨2018, 5, 15⟩ false := by
  decide +kernel

def vddaS2Text : StatutoryText :=
  { act := "Voluntary Declaration of Domestic Assets Act, 2018"
    citation := "Section 2(1)(b) and (d)"
    pdfFile := vddaPdf
    pdfPage := 2
    verbatim := "“court of law” means an Appellate Tribunal, a High Court or Supreme Court of Pakistan; | “holder of public office” means a person who is or has been, during the preceding ten years,—" }

def vddaS4Text : StatutoryText :=
  { act := "Voluntary Declaration of Domestic Assets Act, 2018"
    citation := "Section 4"
    pdfFile := vddaPdf
    pdfPage := 4
    verbatim := "(a) every company, association of persons and all citizens of Pakistan wherever they may be, except holders of public office, their spouses and dependent children; and | except where proceedings are pending in any court of law in respect of the undisclosed income or domestic assets. (2) The provisions of this Act shall not apply to any proceeds or assets that are involved in or derived from the commission of a criminal offence." }

def fadraS2Text : StatutoryText :=
  { act := "Foreign Assets (Declaration and Repatriation) Act, 2018"
    citation := "Section 2(1)(b) and (d)"
    pdfFile := fadraPdf
    pdfPage := 2
    verbatim := "“court of law” means an Appellate Tribunal, a High Court or Supreme Court of Pakistan; | “fair market value” means price of foreign asset determined and declared by a declarant himself, but in no case is less than the cost of acquisition of the foreign assets;" }

def fadraS2hText : StatutoryText :=
  { act := "Foreign Assets (Declaration and Repatriation) Act, 2018"
    citation := "Section 2(1)(h)"
    pdfFile := fadraPdf
    pdfPage := 3
    verbatim := "“holder of public office” means a person who is or has been, during the preceding ten years,—" }

def fadraS4Text : StatutoryText :=
  { act := "Foreign Assets (Declaration and Repatriation) Act, 2018"
    citation := "Section 4"
    pdfFile := fadraPdf
    pdfPage := 4
    verbatim := "(a) all citizens of Pakistan wherever they may be, except holders of public office, their spouses and dependent children; and (b) all foreign assets held by the persons mentioned in clause (a) and tax paid on the value of such assets under section 8, except where proceedings are pending in any court of law in respect of the foreign assets. (2) The provisions of this Act shall not apply to any proceeds or assets that are involved in or derived from the commission of a criminal offence." }

/-- The kinds of person the 2018 Acts distinguish. -/
inductive PersonKind where
  | company
  | associationOfPersons
  | citizenOfPakistan
  | nonCitizenIndividual
  deriving DecidableEq, Repr

/-- A forum before which proceedings about the asset are pending. -/
inductive Forum where
  | appellateTribunal
  | highCourt
  | supremeCourt
  | otherForum
  deriving DecidableEq, Repr

/-- s. 2(1)(b) of each 2018 Act: "court of law" includes an Appellate Tribunal. -/
abbrev courtOfLaw2018 (f : Forum) : Prop :=
  f = Forum.appellateTribunal ∨ f = Forum.highCourt ∨ f = Forum.supremeCourt

/-- s. 2(1)(b) of the 2019 Act: "court of law" is a High Court or the Supreme Court only. -/
abbrev courtOfLaw2019 (f : Forum) : Prop :=
  f = Forum.highCourt ∨ f = Forum.supremeCourt

/-- s. 2(1)(d) (domestic) / s. 2(1)(h) (foreign): a person who holds, or within the preceding
ten years has held, one of the listed offices. Neither Act says from what day the ten years are
counted back; the reference day is supplied by the caller. -/
abbrev holderOfPublicOffice2018 (holdsOfficeNow : Bool) (ceasedToHold : Option CalDate)
    (reference : CalDate) : Prop :=
  holdsOfficeNow = true ∨ withinPastYears 10 reference ceasedToHold

/-- s. 4 of the domestic Act: companies, associations of persons and citizens, other than
holders of public office, their spouses and dependent children; not where proceedings are
pending in a court of law; not proceeds of crime. -/
abbrev vddaApplies (k : PersonKind) (officeHolderSpouseOrDependentChild pendingInCourtOfLaw
    proceedsOfCrime : Bool) : Prop :=
  (k = PersonKind.company ∨ k = PersonKind.associationOfPersons ∨
    k = PersonKind.citizenOfPakistan) ∧
  officeHolderSpouseOrDependentChild = false ∧ pendingInCourtOfLaw = false ∧
    proceedsOfCrime = false

/-- s. 4 of the foreign Act: citizens only, with the same three exclusions. -/
abbrev fadraApplies (k : PersonKind) (officeHolderSpouseOrDependentChild pendingInCourtOfLaw
    proceedsOfCrime : Bool) : Prop :=
  k = PersonKind.citizenOfPakistan ∧
  officeHolderSpouseOrDependentChild = false ∧ pendingInCourtOfLaw = false ∧
    proceedsOfCrime = false

/-- **s. 4 of the two 2018 Acts:** whoever may declare foreign assets may declare domestic
assets, but not the other way round — companies and associations of persons are within the
domestic Act only. -/
theorem amnesty2018_foreign_act_narrower {k : PersonKind} {o p c : Bool}
    (h : fadraApplies k o p c) : vddaApplies k o p c :=
  ⟨Or.inr (Or.inr h.1), h.2⟩

theorem amnesty2018_person_boundaries :
    vddaApplies .company false false false ∧ ¬ fadraApplies .company false false false ∧
    vddaApplies .associationOfPersons false false false ∧
    ¬ fadraApplies .associationOfPersons false false false ∧
    fadraApplies .citizenOfPakistan false false false ∧
    ¬ vddaApplies .nonCitizenIndividual false false false ∧
    ¬ vddaApplies .citizenOfPakistan true false false ∧
    ¬ fadraApplies .citizenOfPakistan false true false ∧
    ¬ fadraApplies .citizenOfPakistan false false true := by
  decide +kernel

/-- A person who left office on 15 May 2008 is still a holder of public office on 15 May 2018
and no longer one the next day; a sitting holder always is. -/
theorem amnesty2018_public_office_boundaries :
    holderOfPublicOffice2018 true none ⟨2018, 5, 15⟩ ∧
    ¬ holderOfPublicOffice2018 false none ⟨2018, 5, 15⟩ ∧
    holderOfPublicOffice2018 false (some ⟨2008, 5, 15⟩) ⟨2018, 5, 15⟩ ∧
    ¬ holderOfPublicOffice2018 false (some ⟨2008, 5, 15⟩) ⟨2018, 5, 16⟩ := by
  decide +kernel

def vddaS11Text : StatutoryText :=
  { act := "Voluntary Declaration of Domestic Assets Act, 2018"
    citation := "Section 11(2)"
    pdfFile := vddaPdf
    pdfPage := 7
    verbatim := "shall commit an offence punishable on conviction with a fine of not less than five hundred thousand Rupees but not exceeding one million Rupees or imprisonment for a term not exceeding one year or with both." }

def fadraS13Text : StatutoryText :=
  { act := "Foreign Assets (Declaration and Repatriation) Act, 2018"
    citation := "Section 13(2)"
    pdfFile := fadraPdf
    pdfPage := 6
    verbatim := "shall commit an offence punishable on conviction with a fine of not less than five hundred thousand Rupees but not exceeding one million Rupees or imprisonment for a term not exceeding one year or with both." }

/-- A sentence for disclosing a declarant's particulars under either 2018 Act. -/
structure DisclosureSentence where
  fineImposed : Bool
  fineRupees : Nat
  imprisonmentImposed : Bool
  imprisonmentMonths : Nat
  deriving Repr

/-- s. 11(2) (domestic) / s. 13(2) (foreign): a fine of Rs. 500,000 to Rs. 1,000,000, or
imprisonment up to one year, or both. -/
abbrev disclosureSentenceLawful (s : DisclosureSentence) : Prop :=
  (s.fineImposed = true ∨ s.imprisonmentImposed = true) ∧
  (s.fineImposed = true → 500000 ≤ s.fineRupees ∧ s.fineRupees ≤ 1000000) ∧
  (s.imprisonmentImposed = true → s.imprisonmentMonths ≤ 12)

/-- **s. 11(2) / s. 13(2):** when a fine is imposed it has a floor as well as a ceiling. -/
theorem amnesty2018_disclosure_fine_band {s : DisclosureSentence} (h : disclosureSentenceLawful s)
    (hf : s.fineImposed = true) : 500000 ≤ s.fineRupees ∧ s.fineRupees ≤ 1000000 :=
  h.2.1 hf

theorem amnesty2018_disclosure_boundaries :
    disclosureSentenceLawful ⟨true, 500000, false, 0⟩ ∧
    ¬ disclosureSentenceLawful ⟨true, 499999, false, 0⟩ ∧
    ¬ disclosureSentenceLawful ⟨true, 1000001, false, 0⟩ ∧
    disclosureSentenceLawful ⟨false, 0, true, 12⟩ ∧
    ¬ disclosureSentenceLawful ⟨false, 0, true, 13⟩ := by
  decide +kernel

theorem amnesty2018_disclosure_combination_boundaries :
    disclosureSentenceLawful ⟨true, 1000000, true, 12⟩ ∧
    ¬ disclosureSentenceLawful ⟨false, 0, false, 0⟩ := by
  decide +kernel

/-! ### Voluntary Declaration of Domestic Assets Act, 2018 — sections 7 and 10 -/

def vddaS7aText : StatutoryText :=
  { act := "Voluntary Declaration of Domestic Assets Act, 2018"
    citation := "Section 7, Table, S.No. 1 (first limb)"
    pdfFile := vddaPdf
    pdfPage := 4
    verbatim := "1. Foreign currency held in a foreign currency account in Pakistan as on the 31st March, 2018 and encashed in equivalent Rupees." }

def vddaS7bText : StatutoryText :=
  { act := "Voluntary Declaration of Domestic Assets Act, 2018"
    citation := "Section 7, Table, S.No. 1 (second limb) and S.No. 2"
    pdfFile := vddaPdf
    pdfPage := 5
    verbatim := "Foreign currency held in a foreign currency account in Pakistan as on the 31st March, 2018 which is invested in Government securities upto 5 years in US dollars denominated bonds with six-monthly profit payment in equivalent Rupees (rate of return 3%) and payable on maturity in equivalent Rupees. 2% 2. Other assets. 5%" }

def vddaFormText : StatutoryText :=
  { act := "Voluntary Declaration of Domestic Assets Act, 2018"
    citation := "Schedule, Form A"
    pdfFile := vddaPdf
    pdfPage := 8
    verbatim := "Tax @ 5% (A) | Tax @ 2% (B) | Total Tax (A+B)" }

/-- The rows of the s. 7 Table of the domestic Act. -/
inductive VddaClass where
  | foreignCurrencyAccountEncashed
  | foreignCurrencyAccountInvestedInGovernmentBonds
  | otherAssets
  deriving DecidableEq, Repr

/-- s. 7: the rate in basis points — 2% for foreign currency held in a foreign currency account
in Pakistan as on 31 March 2018 and encashed or invested in the five-year dollar bonds, 5% for
all other assets. -/
def vddaRateBps : VddaClass → Nat
  | .foreignCurrencyAccountEncashed => 200
  | .foreignCurrencyAccountInvestedInGovernmentBonds => 200
  | .otherAssets => 500

/-- Form A: total tax (A + B), multiplied by 10,000 — 5% of the value of everything at S.No. 2
plus 2% of the foreign-currency-account amounts at S.No. 1. -/
def vddaTotalTaxTimes10000 (otherAssetsValue foreignCurrencyAccountValue : Nat) : Nat :=
  500 * otherAssetsValue + 200 * foreignCurrencyAccountValue

/-- **s. 7:** the domestic Act has only two rates, 2% and 5%. -/
theorem vdda_s7_two_rates (c : VddaClass) : vddaRateBps c = 200 ∨ vddaRateBps c = 500 := by
  cases c
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

def vddaS10aText : StatutoryText :=
  { act := "Voluntary Declaration of Domestic Assets Act, 2018"
    citation := "Section 10, Table, S.No. 2, 3 and 5"
    pdfFile := vddaPdf
    pdfPage := 5
    verbatim := "2. Open plots and land. Cost of acquisition or FBR rates, whichever is higher. 3. Super structure. Rs 400 per square feet. | B= a sum equal to 10% of the said value for each successive year upto a maximum of five years." }

def vddaS10bText : StatutoryText :=
  { act := "Voluntary Declaration of Domestic Assets Act, 2018"
    citation := "Section 10, Table, S.No. 11 and 17"
    pdfFile := vddaPdf
    pdfPage := 6
    verbatim := "11. Gold. Rupees 4000 per gram. | 17. Prize bonds, cash and bank accounts including foreigncurrency accounts. For bank accounts balance as on 9th April, 2018 and face value for other assets." }

/-- s. 10, S.No. 2: open plots and land — cost of acquisition or FBR rates, whichever is higher.
-/
def vddaPlotValue (cost fbrRateValue : Nat) : Nat := max cost fbrRateValue

/-- s. 10, S.No. 3: super structure at Rs. 400 per square foot. -/
def vddaSuperStructureValue (squareFeet : Nat) : Nat := 400 * squareFeet

/-- s. 10, S.No. 11: gold at Rs. 4,000 per gram. -/
def vddaGoldValue (grams : Nat) : Nat := 4000 * grams

/-- s. 10, S.No. 17: prize bonds at face value. -/
def vddaPrizeBondValue (faceValue : Nat) : Nat := faceValue

/-- s. 10, S.No. 5–6: the tenths of the value A left after deducting B, 10% for each successive
year up to a maximum of five years — that is, ten less the years, never fewer than five. Written
as five plus the unexpired part of the five years. -/
def vddaVehicleTenthsLeft (years : Nat) : Nat := 5 + (5 - min years 5)

/-- s. 10, S.No. 5–6: ten times the value A − B of a motor vehicle. -/
def vddaVehicleValueTimes10 (a years : Nat) : Nat := a * vddaVehicleTenthsLeft years

/-- **s. 10, S.No. 5–6:** however old the vehicle, it is declared at not less than half of A and
not more than A. -/
theorem vdda_s10_vehicle_between_half_and_full (a years : Nat) :
    a * 5 ≤ vddaVehicleValueTimes10 a years ∧ vddaVehicleValueTimes10 a years ≤ a * 10 :=
  ⟨Nat.mul_le_mul_left a (Nat.le_add_right 5 _),
    Nat.mul_le_mul_left a (Nat.add_le_add_left (Nat.sub_le 5 _) 5)⟩

/-- **s. 10, S.No. 5–6:** from the fifth year on the deduction stops at one half. -/
theorem vdda_s10_vehicle_floor_reached {years : Nat} (h : 5 ≤ years) :
    vddaVehicleTenthsLeft years = 5 := by
  have hm : min years 5 = 5 := by
    rw [Nat.min_def]
    by_cases hy : years ≤ 5
    · rw [if_pos hy]; exact Nat.le_antisymm hy h
    · rw [if_neg hy]
  unfold vddaVehicleTenthsLeft
  rw [hm]

theorem vdda_s10_boundaries :
    vddaPlotValue 900 1000 = 1000 ∧ vddaPlotValue 1200 1000 = 1200 ∧
    vddaSuperStructureValue 2500 = 1000000 ∧ vddaGoldValue 100 = 400000 ∧
    vddaPrizeBondValue 40000 = 40000 ∧
    vddaVehicleTenthsLeft 0 = 10 ∧ vddaVehicleTenthsLeft 1 = 9 ∧ vddaVehicleTenthsLeft 4 = 6 ∧
    vddaVehicleTenthsLeft 5 = 5 ∧ vddaVehicleTenthsLeft 12 = 5 ∧
    vddaVehicleValueTimes10 3000000 2 = 10 * 2400000 ∧
    vddaTotalTaxTimes10000 10000000 5000000 = 10000 * 600000 := by
  decide +kernel

/-! ### Foreign Assets (Declaration and Repatriation) Act, 2018 — sections 2(d), 7 and 9 -/

def fadraS7Text : StatutoryText :=
  { act := "Foreign Assets (Declaration and Repatriation) Act, 2018"
    citation := "Section 7, Table, and section 9(2)"
    pdfFile := fadraPdf
    pdfPage := 5
    verbatim := "(2) The tax payable under section 8 shall be paid in United States dollars as specified in Form A of the Schedule to this Act. | 1. Liquid assets not repatriated 5% 2. Immovable assets outside Pakistan 3% 3. Liquid assets repatriated and invested in Government securities upto 5 years in US dollars denominated bonds with six-monthly profit payment in equivalent Rupees (rate of return 3%) and payable on maturity in equivalent Rupees 2% | 4. Liquid assets repatriated" }

def fadraFormText : StatutoryText :=
  { act := "Foreign Assets (Declaration and Repatriation) Act, 2018"
    citation := "Schedule, Form A"
    pdfFile := fadraPdf
    pdfPage := 7
    verbatim := "1. Liquid assets not repatriated 5% | 3. Liquid assets repatriated and invested in Government securities 2% 4. Liquid assets repatriated 2% Total tax in Rupees(1+2+3+4)" }

/-- The four rows of the s. 7 Table of the foreign Act. -/
inductive FadraClass where
  | liquidNotRepatriated
  | immovableOutsidePakistan
  | liquidRepatriatedAndInvestedInGovernmentSecurities
  | liquidRepatriated
  deriving DecidableEq, Repr

/-- s. 7: the rate in basis points. -/
def fadraRateBps : FadraClass → Nat
  | .liquidNotRepatriated => 500
  | .immovableOutsidePakistan => 300
  | .liquidRepatriatedAndInvestedInGovernmentSecurities => 200
  | .liquidRepatriated => 200

/-- s. 2(1)(d): the declarant fixes the fair market value himself, but never below cost. -/
abbrev fadraDeclaredValueValid (declaredValue costOfAcquisition : Nat) : Prop :=
  costOfAcquisition ≤ declaredValue

/-- Form A: total tax in rupees (1+2+3+4), multiplied by 10,000. (Under s. 9 the tax is then
paid in United States dollars at the State Bank's rate on the day of declaration; the
conversion is not modelled.) -/
def fadraTotalTaxTimes10000 (liquidAbroad immovableAbroad repatriatedInvested repatriated : Nat) :
    Nat :=
  500 * liquidAbroad + 300 * immovableAbroad + 200 * repatriatedInvested + 200 * repatriated

/-- **s. 7:** every rate of the foreign Act lies between 2% and 5%. -/
theorem fadra_s7_rate_range (c : FadraClass) : 200 ≤ fadraRateBps c ∧ fadraRateBps c ≤ 500 := by
  cases c <;> decide +kernel

/-- **s. 7 — the price of leaving money abroad:** on the same liquid assets, repatriating saves
exactly three percentage points, whether or not the money then goes into Government securities.
-/
theorem fadra_s7_repatriation_saves_three_points (value : Nat) :
    fadraRateBps .liquidNotRepatriated * value =
      fadraRateBps .liquidRepatriated * value + 300 * value ∧
    fadraRateBps .liquidRepatriatedAndInvestedInGovernmentSecurities =
      fadraRateBps .liquidRepatriated :=
  ⟨z_add_mul 200 300 value, rfl⟩

theorem fadra_boundaries :
    fadraRateBps .liquidNotRepatriated = 500 ∧ fadraRateBps .immovableOutsidePakistan = 300 ∧
    fadraRateBps .liquidRepatriatedAndInvestedInGovernmentSecurities = 200 ∧
    fadraRateBps .liquidRepatriated = 200 ∧
    fadraDeclaredValueValid 1000 1000 ∧ ¬ fadraDeclaredValueValid 999 1000 ∧
    fadraTotalTaxTimes10000 1000000 2000000 3000000 4000000 = 10000 * 250000 := by
  decide +kernel

/-! ## Part VIII. The 2018 and 2019 schemes compared

Every statement here is derived from the rate tables, valuation rules and definitions already
quoted above; no further statutory text is relied on. -/

/-- Kinds of holding that both the 2018 Acts and the 2019 Act price. -/
inductive Holding where
  | foreignLiquidNotRepatriated
  | foreignLiquidRepatriated
  | foreignImmovable
  | domesticImmovable
  | otherDomesticAsset
  | foreignCurrencyAccountInPakistanEncashed
  deriving DecidableEq, Repr

/-- The 2018 rate for each holding, taken from s. 7 of the foreign or the domestic Act. -/
def rate2018Bps : Holding → Nat
  | .foreignLiquidNotRepatriated => fadraRateBps .liquidNotRepatriated
  | .foreignLiquidRepatriated => fadraRateBps .liquidRepatriated
  | .foreignImmovable => fadraRateBps .immovableOutsidePakistan
  | .domesticImmovable => vddaRateBps .otherAssets
  | .otherDomesticAsset => vddaRateBps .otherAssets
  | .foreignCurrencyAccountInPakistanEncashed => vddaRateBps .foreignCurrencyAccountEncashed

/-- The 2019 rate for each holding: the Schedule names domestic immovable property and
unrepatriated foreign liquid assets, and everything else falls under "All other assets". -/
def rate2019Bps : Holding → Nat
  | .foreignLiquidNotRepatriated => adaRateBps .foreignLiquidNotRepatriated
  | .domesticImmovable => adaRateBps .domesticImmovable
  | _ => adaRateBps .allOtherAssets

/-- **The rate shift, holding by holding** (2018 → 2019, in basis points): unrepatriated foreign
liquid assets 500 → 600; repatriated foreign liquid assets 200 → 400; foreign immovable property
300 → 400; domestic immovable property 500 → 150; other domestic assets 500 → 400; encashed
foreign currency accounts in Pakistan 200 → 400. -/
theorem amnesty_rate_shift_table :
    rate2018Bps .foreignLiquidNotRepatriated = 500 ∧
    rate2019Bps .foreignLiquidNotRepatriated = 600 ∧
    rate2018Bps .foreignLiquidRepatriated = 200 ∧ rate2019Bps .foreignLiquidRepatriated = 400 ∧
    rate2018Bps .foreignImmovable = 300 ∧ rate2019Bps .foreignImmovable = 400 ∧
    rate2018Bps .domesticImmovable = 500 ∧ rate2019Bps .domesticImmovable = 150 ∧
    rate2018Bps .otherDomesticAsset = 500 ∧ rate2019Bps .otherDomesticAsset = 400 ∧
    rate2018Bps .foreignCurrencyAccountInPakistanEncashed = 200 ∧
    rate2019Bps .foreignCurrencyAccountInPakistanEncashed = 400 := by
  decide +kernel

/-- **Direction of the shift:** the 2019 rate is higher for every foreign holding and for
encashed foreign currency accounts, and lower for both kinds of domestic holding. -/
theorem amnesty_2019_dearer_abroad_cheaper_at_home (h : Holding) :
    (h = .domesticImmovable ∨ h = .otherDomesticAsset → rate2019Bps h < rate2018Bps h) ∧
    (h ≠ .domesticImmovable ∧ h ≠ .otherDomesticAsset → rate2018Bps h < rate2019Bps h) := by
  cases h <;> decide +kernel

/-- **Range of rates:** the 2018 rates run from 2% to 5%; the 2019 rates from 1.5% to 6%. -/
theorem amnesty_rate_ranges (h : Holding) :
    200 ≤ rate2018Bps h ∧ rate2018Bps h ≤ 500 ∧ 150 ≤ rate2019Bps h ∧ rate2019Bps h ≤ 600 := by
  cases h <;> decide +kernel

/-- **Repatriation incentive halved:** in 2018 bringing liquid assets home cut the rate by three
points (5% to 2%); in 2019 it cut it by two (6% to 4%). -/
theorem amnesty_repatriation_incentive :
    rate2018Bps .foreignLiquidNotRepatriated = rate2018Bps .foreignLiquidRepatriated + 300 ∧
    rate2019Bps .foreignLiquidNotRepatriated = rate2019Bps .foreignLiquidRepatriated + 200 := by
  decide +kernel

/-- **Land, 2018 against 2019:** where the FBR value is notified and is not below the DC value,
the 2019 tax on a plot (1.5% of the higher of cost and 150% of FBR value) is at most 2.25% of
the 2018 value of the same plot (the higher of cost and FBR rates) — the left side is the 2019
tax times 20,000, the right side 2.25% of the 2018 value times 20,000. -/
theorem amnesty_plot_2019_tax_bound (cost fbr dc : Nat) (hdc : dc ≤ fbr) :
    adaRateBps .domesticImmovable * adaImmovableValueTimes2 cost (some fbr) dc ≤
      450 * vddaPlotValue cost fbr := by
  have hbase : adaImmovableBase (some fbr) dc ≤ fbr := z_max_le (Nat.le_refl fbr) hdc
  have h1 : 2 * cost ≤ 3 * max cost fbr :=
    Nat.le_trans (Nat.mul_le_mul_right cost (by decide +kernel))
      (Nat.mul_le_mul_left 3 (z_le_max_left cost fbr))
  have h2 : 3 * adaImmovableBase (some fbr) dc ≤ 3 * max cost fbr :=
    Nat.mul_le_mul_left 3 (Nat.le_trans hbase (z_le_max_right cost fbr))
  have h3 : adaImmovableValueTimes2 cost (some fbr) dc ≤ 3 * max cost fbr := z_max_le h1 h2
  have h4 : 150 * adaImmovableValueTimes2 cost (some fbr) dc ≤ 150 * (3 * max cost fbr) :=
    Nat.mul_le_mul_left 150 h3
  rw [← z_mul_assoc 150 3 (max cost fbr)] at h4
  exact h4

/-- **Land, 2018 against 2019:** so the 2019 tax on such a plot never exceeds the 2018 tax of 5%
on it (both sides times 20,000); it is strictly less whenever the higher of cost and FBR value
is positive (`amnesty_plot_2019_tax_strictly_below_2018`). The comparison equates the ADA 2019
"FBR value notified under sub-section (4) of section 68" with the VDDA 2018 "FBR rates" for the
same plot — a modelling identification, not something either Act states. -/
theorem amnesty_plot_2019_tax_below_2018 (cost fbr dc : Nat) (hdc : dc ≤ fbr) :
    adaRateBps .domesticImmovable * adaImmovableValueTimes2 cost (some fbr) dc ≤
      2 * (vddaRateBps .otherAssets * vddaPlotValue cost fbr) := by
  have h := amnesty_plot_2019_tax_bound cost fbr dc hdc
  have e : 2 * (vddaRateBps .otherAssets * vddaPlotValue cost fbr) =
      1000 * vddaPlotValue cost fbr := (z_mul_assoc 2 500 (vddaPlotValue cost fbr)).symm
  rw [e]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide +kernel))

/-- **Land, 2018 against 2019:** where the higher of cost and FBR value is positive, the 2019
tax on such a plot is strictly less than the 2018 tax of 5% on it (both sides times 20,000),
under the same identification of FBR value with FBR rates. -/
theorem amnesty_plot_2019_tax_strictly_below_2018 (cost fbr dc : Nat) (hdc : dc ≤ fbr)
    (hpos : 0 < vddaPlotValue cost fbr) :
    adaRateBps .domesticImmovable * adaImmovableValueTimes2 cost (some fbr) dc <
      2 * (vddaRateBps .otherAssets * vddaPlotValue cost fbr) := by
  have h := amnesty_plot_2019_tax_bound cost fbr dc hdc
  have e : 2 * (vddaRateBps .otherAssets * vddaPlotValue cost fbr) =
      1000 * vddaPlotValue cost fbr := (z_mul_assoc 2 500 (vddaPlotValue cost fbr)).symm
  rw [e]
  exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right (by decide +kernel) hpos)

/-- **What dropped out in 2019:** under the 2018 domestic Act gold was declarable at Rs. 4,000 a
gram and prize bonds at face value; the 2019 Act excludes private gold and bearer prize bonds
altogether, keeping only a jeweler's stock of gold. -/
theorem amnesty_gold_and_prize_bonds :
    vddaGoldValue 10 = 40000 ∧ vddaPrizeBondValue 15000 = 15000 ∧
    adaAssetExcluded (.gold false) = true ∧ adaAssetExcluded .bearerPrizeBonds = true ∧
    adaAssetExcluded (.gold true) = false := by
  decide +kernel

/-- **Pending proceedings:** every 2019 "court of law" is a 2018 "court of law", but an
Appellate Tribunal is one in 2018 only — a matter pending before a Tribunal barred a 2018
declaration and does not bar a 2019 one. -/
theorem amnesty_court_of_law_narrowed :
    (∀ f : Forum, courtOfLaw2019 f → courtOfLaw2018 f) ∧
    courtOfLaw2018 Forum.appellateTribunal ∧ ¬ courtOfLaw2019 Forum.appellateTribunal :=
  ⟨fun _ h => Or.inr h, by decide +kernel, by decide +kernel⟩

/-- **Acquisition cut-offs:** everything the 2018 Acts covered by date (acquired before
10 April 2018) is covered by date in 2019 (acquired up to 30 June 2018). -/
theorem amnesty_2019_cutoff_later {acquired : CalDate} (declared : CalDate)
    (h : amnesty2018AssetCovered acquired) :
    adaSubjectCovered AdaSubject.undisclosedAsset acquired declared := by
  refine ⟨fun hb => AdaSubject.noConfusion hb, fun _ => ?_⟩
  cases onOrBefore_total amnesty2018Opens acquired with
  | inl hle => exact absurd hle h
  | inr hle => exact onOrBefore_trans hle (by decide +kernel)

/-- **The gap the 2019 Act closed:** an asset acquired during the 2018 window itself — from
10 April to 30 June 2018 — was outside both 2018 Acts by date and is inside the 2019 Act by
date. This proves DATE-WINDOW COVERAGE only: whether the 2019 Act actually applies remains
subject to the s. 11 exclusions (`adaActApplies`) — e.g. a holder of public office, bearer
assets, private gold, or a matter pending in a court of law. -/
theorem amnesty_window_assets_reached_in_2019 {acquired : CalDate} (declared : CalDate)
    (h : amnesty2018WindowOpen acquired) :
    ¬ amnesty2018AssetCovered acquired ∧
    adaSubjectCovered AdaSubject.undisclosedAsset acquired declared :=
  ⟨amnesty2018_window_assets_not_covered h,
    fun hb => AdaSubject.noConfusion hb, fun _ => h.2⟩

/-- **Time to pay:** in 2018 the tax fell due with the declaration and a declaration without
evidence of payment was invalid; in 2019 the tax could follow up to a year after the filing
deadline, at a price of 10% to 40% of the tax. -/
theorem amnesty_time_to_pay :
    ¬ amnesty2018DeclarationValid ⟨2018, 6, 30⟩ false ∧
    adaSurchargePercent ⟨2019, 7, 1⟩ = some 10 ∧
    adaSurchargePercent ⟨2020, 6, 30⟩ = some 40 ∧
    adaSurchargePercent ⟨2020, 7, 1⟩ = none := by
  decide +kernel

end Statutes.CorporateAndInvestment
