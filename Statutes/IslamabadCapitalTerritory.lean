import Statutes.Source

/-! # Islamabad Capital Territory statutes: governance, clocks, quotas, thresholds and penalty bands

Formalization of exact statutory numbers and rules across ten modern federal Acts whose
**territorial extent is the Islamabad Capital Territory (ICT) only** (each Act's s. 1(2), quoted
in § 0 below), verified directly against the official primary-source PDFs in `src-data/pdfs/`:

1. **Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)** — natural-person-only
   beneficiaries and trustees (no numerical trustee age: competence under the Contract Act is
   needed only for discretionary trusts), the s. 1(4) savings (waqf under Muslim law, undivided
   family relations, religious or charitable endowments, prize trusts), a purpose that must be
   indicated and lawful with no severance of an unlawful purpose, 60-day disclaimer,
   14-day agency verification, registration after ss. 13–15, Rs. 1,000,000 financial penalty only
   after conviction, 1–6 and 3–6 month imprisonment ranges, 60-day record transfer and rule-making
   windows, yearly third-party audit and 5-year retention, 6% simple / half-yearly compound
   interest on breach, 21-year lease limit, s. 72(2) improper persons, 6-month absence, 6-month
   re-registration.
2. **Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)** — Board of 9 (7 + 2), 13-seat
   selection committee, 3-year term with one second term, 18-month counting rule, 4-month vacancy
   rule, two-thirds quorum (= 6) with the Chairperson's casting vote, 15-year CEO experience and
   180-day default bar, 6-member Registration Board with a 5-year chair, inspection teams of more
   than two, 90-day / 14-day / 3-month registration clocks, 30-day licence application (or such
   other time as the Authority determines) and issue clocks, 5-year licence, Rs. 50,000 /
   Rs. 200,000 / "ten hundred thousand" (Rs. 1,000,000) administrative ceilings with a hearing
   precondition (as-enacted default quanta, revisable under s. 29(4) with Federal Government
   approval), offence bands (5 years / Rs. 1,000,000; 6 months / Rs. 50,000; quackery "seven
   years" / Rs. 2,000,000), 30-day appeal, 60-day written complaint on affidavit, and
   90 / 30 / 90 / 120 / 15-day budget, reporting and publication clocks.
3. **Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)** — Board of
   9 (5 ex-officio + 4; alterable by the Federal Government under s. 3(5)), quorum 4 including
   the person presiding, with conflicted non ex-officio members disregarded, 3 + 3 year terms,
   120-day
   vacancy filling, 2 km hunting-ban radius, half-kilometre pressure-horn zone, 100 m buffer zone
   on state or acquired land, three 3-month transition windows, 48-hour transit limit, the whole
   of Schedule-II (29 fixed penalties from Rs. 5,000 to Rs. 1,000,000, with no row for s. 13(3)),
   fine only for ss. 12–14 (s. 25(1)) against one-year and six-month imprisonment ceilings for
   ss. 16–21 (s. 25(2)–(6)), Rs. 100,000 residual fine, 30-day appeal.
4. **Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)** — Board of 11 named members,
   quorum of one-third rounded up (= 4), at least three meetings a year, 7-day seizure claim,
   thirteen offence bands (ss. 11–21), the unsafe-food ladder ending in life imprisonment or a
   Rs. 3–5 million fine, doubling on a second conviction, compensation floor of Rs. 1,000,000 for
   death and ceiling of Rs. 500,000 for injury, Rs. 1,000,000 Authority fine, 15-day and 30-day
   appeals, 7-day suspension orders (only after a hearing) ending on day 30, one-year limitation,
   six-month summary-trial
   ceiling, ten-percent officers' share, 3-month and 2-month reporting clocks, 2-year
   removal-of-difficulties sunset.
5. **Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021
   (XXV of 2021)** (as amended by Act XXXIII of 2026) — no Commission (a registration authority
   and the Chief Commissioner as appellate authority), 90-day decision with deemed registration,
   30-day cure, 2-year certificate with 30-day renewal lead, two-thirds charter amendments,
   5-person caretaker body (2 + 3), three-fifths dissolution applications with a 180 (+90)-day
   clock, one-third / more-than-5% audit triggers, 60 (+30)-day audit, Rs. 25,000 / Rs. 100,000 /
   Rs. 1,000,000 / Rs. 2,000,000 sanctions, 15 + 10 day notices, 30- and 60-day appeals (none
   fixed for a s. 10(4) appeal), 30 / 60 / 90-day appellate decisions, lifetime disqualification.
6. **ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)** — Council of 16 named
   members (3 seats reserved for persons with disability), 3-year tenure, meetings at least
   quarterly, one-fourth quorum (= 4), **one percent** establishment quota (counted in registered
   persons endorsed fit to work under s. 23) with 0.5 rounding, monthly payment into the Fund for
   each unfilled post, prescribed (not fixed) public-sector quota, arbitration council, deemed
   grievous injury, 3-yearly score cards.
7. **Islamabad Capital Territory Waqf Properties Act, 2020 (XXIX of 2020)** — BPS-19 Muslim
   chief administrator, deemed s. 8 notification of unregistered property, lifetime
   consent-and-agreed-terms proviso, 30-day removal notice, 30–60 day rectification, 60- and
   30-day appeals, 30-day High Court petition and finality, 6-month injunction cap, Rs. 100,000
   scheme threshold, 30-day rent grace for taken-over property, 5-year record,
   5 years / Rs. 25,000,000 offence, 1–5 years with a benefits-to-thrice-
   income fine, Rs. 25,000,000 administrative sanction.
8. **Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)** (updated till
   22.8.2022) — child under 18, Board within 3 months, 15 seats, at least 2 women among 4
   appointees, 3-year term extendable once, quorum of 5 including 2 ex-officio, majority of
   members present and voting (no casting vote), 2 meetings a year, 30-day comprehensive
   assessment, 24-hour court application, 3-day removal limit (longer only on an interim court
   order in exceptional circumstances recorded in writing), girl-child care rule, 30-day appeal
   and 15-day review, Rs. 50,000 publication fine.
9. **Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of
   2023)** — private "money lender" definition (governments and financial institutions excluded;
   office in-charges, pawn brokers and ICT-resident agents of outside lenders included),
   3–10 years and fine up to Rs. 1,000,000 for lending and for abetment, up to 5 years and
   Rs. 500,000 for molestation, 3-day registration order, cognizable / non-compoundable /
   non-bailable, interest-as-principal adjustment with refund of the excess on proof of an
   offence, 30-day appeals (one expressly excluding copying time), 120-day rule-making.
10. **Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021 (XLIX of 2021)** —
    child under 18, the five enumerated settings, four minor and four major service penalties
    (only dismissal disqualifies for future employment), the three settings to which the service
    penalties attach (an incident in none of them is outside s. 4(2)), complaint by the child,
    parent or next of kin, cancellation of a private
    institution's registration, 6-month rule-making.

**Faithfulness notes.** Where a PDF is silent, ambiguous or misprinted, the section header for
that Act records the anomaly and the formalization follows the literal text (never a "corrected"
reading): notably the fixed "seven years" for quackery, the fixed "one year ... or fine of two
million" for unlawful charity collection, the fixed Schedule-II wildlife penalties, the empty
waqf fine band when benefits exceed three times income, and the disability quota of one percent.
Clocks are modelled with an explicit chronological lower bound (an act cannot precede its
trigger); fraction thresholds are cross-multiplied with positive-denominator guards.

**Scope of every appeal and filing clock.** Each clock below is the period stated on the face of
the Act that creates it, **read alone**. The general law of limitation is not modelled: under
s. 29(2)(a) of the Limitation Act, 1908, ss. 4 (court closed on the last day), 9 to 18 (including
s. 12(2), the time requisite for obtaining a copy of the decree, sentence or order appealed from)
and 22 of that Act apply to a period prescribed by a special or local law for a suit, appeal or
application in so far as they are not expressly excluded by it. A filing that is late on a `…Timely`
check here may therefore still be in time in law, and no theorem below asserts otherwise.

Every formalized rule sits below its verbatim `StatutoryText` (act, citation, PDF file, PDF
page, verbatim quote). Every public theorem is kernel-checked with zero axioms. -/

namespace Statutes.IslamabadCapitalTerritory

private def trustPdf : String :=
  "pdfs/administratord12a69cea642a4d03d7204b4280b0ff2-60a3a2994a1f.pdf"

private def healthPdf : String :=
  "pdfs/administrator56b8135e2bb8835b42d9118a080fd4ec-1006efb4ead5.pdf"

private def wildPdf : String :=
  "pdfs/administratorc77877693578339dcfce8d8f88b63b9b-cdc55213a978.pdf"

private def foodPdf : String :=
  "pdfs/administrator49c0b0e614783d4f394920b6baf22f6f-834c64a9b379.pdf"

private def charityPdf : String :=
  "pdfs/administrator9ee1fef7eea67cd85a1c1f97fb16125f-13c5a46d180b.pdf"

private def disabilityPdf : String :=
  "pdfs/administrator7878f83d7d67541754c55d07d5be4cc3-72e18702101e.pdf"

private def waqfPdf : String :=
  "pdfs/administratorf9cecc147b6d35459aee8789651f5582-22f6c20b3310.pdf"

private def childPdf : String :=
  "pdfs/administrator905902679a60f553926cc21966b00f41-3d17124fcd3f.pdf"

private def interestPdf : String :=
  "pdfs/administratoref4a924e29a6e17e71c18569618ddf82-de800d876564.pdf"

private def corporalPdf : String :=
  "pdfs/administratorf63f3db7619a6f6f55daf8546c190f52-43ece28547bb.pdf"

/-! ### Private zero-axiom Boolean / `Nat` helpers -/

private theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem z_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  subst ha
  subst hb
  rfl

private theorem z_and_false_left {a : Bool} (b : Bool) (h : a = false) : (a && b) = false := by
  subst h
  rfl

private theorem z_and_false_right (a : Bool) {b : Bool} (h : b = false) : (a && b) = false := by
  subst h
  cases a <;> rfl

private theorem z_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

private theorem z_or_inl {a : Bool} (b : Bool) (h : a = true) : (a || b) = true := by
  subst h
  rfl

private theorem z_or_inr (a : Bool) {b : Bool} (h : b = true) : (a || b) = true := by
  subst h
  cases a <;> rfl

private theorem z_or_false {a b : Bool} (ha : a = false) (hb : b = false) : (a || b) = false := by
  subst ha
  subst hb
  rfl

private theorem z_not_true {a : Bool} (h : (!a) = true) : a = false := by
  cases a
  · rfl
  · exact Bool.noConfusion h

private theorem z_sub_eq_zero {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => rfl
    | succ a => exact absurd h (Nat.not_succ_le_zero a)
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_sub (b + 1)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

/-! ### Shared clock, fraction, voting and penalty-band machinery

These are modelling devices, not statutory text; each statutory rule below instantiates them
immediately under its verbatim `StatutoryText`. -/

/-- An act done `elapsed` units (days, hours, months) after its trigger is within an inclusive
statutory clock of `limit` units. -/
def withinClock (elapsed limit : Nat) : Bool :=
  decide (elapsed ≤ limit)

/-- **Inclusive clock boundary:** the last permitted unit is `limit` itself; `limit + 1` is late. -/
theorem withinClock_boundary (limit : Nat) :
    withinClock limit limit = true ∧ withinClock (limit + 1) limit = false :=
  ⟨decide_eq_true (Nat.le_refl limit), decide_eq_false (Nat.not_succ_le_self limit)⟩

/-- **Clock monotonicity:** acting earlier never makes a timely act late. -/
theorem withinClock_earlier {e₁ e₂ limit : Nat} (hle : e₁ ≤ e₂)
    (h : withinClock e₂ limit = true) : withinClock e₁ limit = true :=
  decide_eq_true (Nat.le_trans hle (of_decide_eq_true h))

/-- An act done on calendar day `actDay` is timely against a trigger on `triggerDay` and a clock
of `limit` days: it must not precede its trigger (**chronological lower bound**
`triggerDay ≤ actDay`) and must fall within `limit` days of it. This is the bare arithmetic of
a period stated on the face of one Act; exclusions and extensions supplied by the general law
(Limitation Act, 1908, ss. 4, 12(2), 29(2)(a)) are not applied by it. -/
def timelyAfter (triggerDay actDay limit : Nat) : Bool :=
  decide (triggerDay ≤ actDay) && decide (actDay ≤ triggerDay + limit)

/-- **Soundness:** a timely act is on or after its trigger and within the clock. -/
theorem timelyAfter_sound {t a l : Nat} (h : timelyAfter t a l = true) : t ≤ a ∧ a ≤ t + l :=
  ⟨of_decide_eq_true (z_and_left h), of_decide_eq_true (z_and_right h)⟩

/-- **Boundary:** the trigger day and the `limit`-th day after it are timely; the next day is late. -/
theorem timelyAfter_boundary (t l : Nat) :
    timelyAfter t t l = true ∧ timelyAfter t (t + l) l = true ∧
      timelyAfter t (t + l + 1) l = false :=
  ⟨z_and_intro (decide_eq_true (Nat.le_refl t)) (decide_eq_true (Nat.le_add_right t l)),
   z_and_intro (decide_eq_true (Nat.le_add_right t l)) (decide_eq_true (Nat.le_refl (t + l))),
   z_and_false_right _ (decide_eq_false (Nat.not_succ_le_self (t + l)))⟩

/-- **No act before its trigger:** an appeal, application or report dated before the event that
starts its clock is never timely, whatever the length of the clock. -/
theorem timelyAfter_premature {t a : Nat} (l : Nat) (h : a < t) : timelyAfter t a l = false :=
  z_and_false_left _ (decide_eq_false (Nat.not_le_of_gt h))

/-- `count` is at least `num/den` of `total`, cross-multiplied so that no rounding rule is
invented (`num * total ≤ den * count`), with a `den > 0` guard. -/
def atLeastFraction (num den count total : Nat) : Bool :=
  decide (0 < den) && decide (num * total ≤ den * count)

theorem atLeastFraction_sound {num den count total : Nat}
    (h : atLeastFraction num den count total = true) : 0 < den ∧ num * total ≤ den * count :=
  ⟨of_decide_eq_true (z_and_left h), of_decide_eq_true (z_and_right h)⟩

/-- **Denominator guard:** a zero denominator never satisfies a fraction threshold. -/
theorem atLeastFraction_zero_den (num count total : Nat) :
    atLeastFraction num 0 count total = false :=
  z_and_false_left _ (decide_eq_false (Nat.lt_irrefl 0))

/-- **Monotone in the count:** more members / votes never lose a fraction threshold. -/
theorem atLeastFraction_mono {num den c₁ c₂ total : Nat} (hle : c₁ ≤ c₂)
    (h : atLeastFraction num den c₁ total = true) : atLeastFraction num den c₂ total = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right h))
      (Nat.mul_le_mul_left den hle)))

/-- `part` is strictly more than `num/den` of `whole` (cross-multiplied), with `den > 0` and
`whole > 0` guards (a share of nothing is not "more than" any percentage). -/
def moreThanFraction (num den part whole : Nat) : Bool :=
  decide (0 < den) && (decide (0 < whole) && decide (num * whole < den * part))

/-- **Denominator guard:** no share of a zero total is "more than" a fraction of it. -/
theorem moreThanFraction_zero_whole (num den part : Nat) :
    moreThanFraction num den part 0 = false :=
  z_and_false_right _ (z_and_false_left _ (decide_eq_false (Nat.lt_irrefl 0)))

/-- Decision "by majority of votes" with a casting vote for the presiding member on an equality
of votes. -/
def majorityWithCastingVote (votesFor votesAgainst : Nat) (castingVoteFor : Bool) : Bool :=
  decide (votesAgainst < votesFor) || (decide (votesFor = votesAgainst) && castingVoteFor)

/-- **Equality of votes:** on a `k`–`k` split the casting vote alone decides. -/
theorem majorityWithCastingVote_tie (k : Nat) (casting : Bool) :
    majorityWithCastingVote k k casting = casting := by
  have h1 : decide (k < k) = false := decide_eq_false (Nat.lt_irrefl k)
  have h2 : decide (k = k) = true := decide_eq_true rfl
  show (decide (k < k) || (decide (k = k) && casting)) = casting
  rw [h1, h2] <;> cases casting <;> rfl

/-- Disjunctive band: "imprisonment for a term which may extend to `maxMonths` **or** fine which
may extend to `maxFineRs` **or with both**". Terms are in months. -/
structure OrBothBand where
  maxMonths : Nat
  maxFineRs : Nat
  deriving DecidableEq, Repr

/-- A sentence of `months` imprisonment and `fineRs` fine is within a disjunctive band:
some punishment is imposed (imprisonment, fine, or both) and neither ceiling is exceeded. -/
def OrBothBand.admits (b : OrBothBand) (months fineRs : Nat) : Bool :=
  (decide (0 < months) || decide (0 < fineRs)) &&
    (decide (months ≤ b.maxMonths) && decide (fineRs ≤ b.maxFineRs))

theorem OrBothBand.admits_ceilings {b : OrBothBand} {months fineRs : Nat}
    (h : b.admits months fineRs = true) : months ≤ b.maxMonths ∧ fineRs ≤ b.maxFineRs :=
  ⟨of_decide_eq_true (z_and_left (z_and_right h)),
   of_decide_eq_true (z_and_right (z_and_right h))⟩

/-- **A conviction must carry some punishment:** `(0, 0)` is not a sentence within the band. -/
theorem OrBothBand.nil_rejected (b : OrBothBand) : b.admits 0 0 = false :=
  z_and_false_left _ (z_or_false (decide_eq_false (Nat.lt_irrefl 0))
    (decide_eq_false (Nat.lt_irrefl 0)))

/-- **"Or" is a real alternative:** a positive fine within the ceiling, with no imprisonment, is
within a disjunctive band. -/
theorem OrBothBand.fine_only (b : OrBothBand) {fineRs : Nat} (hpos : 0 < fineRs)
    (hle : fineRs ≤ b.maxFineRs) : b.admits 0 fineRs = true :=
  z_and_intro (z_or_inr _ (decide_eq_true hpos))
    (z_and_intro (decide_eq_true (Nat.zero_le b.maxMonths)) (decide_eq_true hle))

/-- Cumulative band: "imprisonment ... which may extend to `maxMonths` [but shall not be less than
`minMonths`] **and shall also be liable to fine** [up to / not exceeding] `maxFineRs`".
Imprisonment is mandatory; the statute fixes only a ceiling for the fine. -/
structure TermAndFineBand where
  minMonths : Nat
  maxMonths : Nat
  maxFineRs : Nat
  deriving DecidableEq, Repr

/-- A sentence is within a cumulative band: a positive term between the floor and the ceiling,
and a fine not above the ceiling. (Whether a court must impose *some* fine under "shall also be
liable to fine" is a question of construction this numeric check does not decide: it tests the
fine only against the statutory ceiling.) -/
def TermAndFineBand.admits (b : TermAndFineBand) (months fineRs : Nat) : Bool :=
  decide (0 < months) && (decide (b.minMonths ≤ months) &&
    (decide (months ≤ b.maxMonths) && decide (fineRs ≤ b.maxFineRs)))

theorem TermAndFineBand.admits_sound {b : TermAndFineBand} {months fineRs : Nat}
    (h : b.admits months fineRs = true) :
    0 < months ∧ b.minMonths ≤ months ∧ months ≤ b.maxMonths ∧ fineRs ≤ b.maxFineRs :=
  ⟨of_decide_eq_true (z_and_left h),
   of_decide_eq_true (z_and_left (z_and_right h)),
   of_decide_eq_true (z_and_left (z_and_right (z_and_right h))),
   of_decide_eq_true (z_and_right (z_and_right (z_and_right h)))⟩

/-- **Imprisonment is not optional:** a fine alone is never within a cumulative band. -/
theorem TermAndFineBand.fine_only_rejected (b : TermAndFineBand) (fineRs : Nat) :
    b.admits 0 fineRs = false :=
  z_and_false_left _ (decide_eq_false (Nat.lt_irrefl 0))

/-- An inclusive range check `lo ≤ x ≤ hi`. -/
def inRange (lo hi x : Nat) : Bool :=
  decide (lo ≤ x) && decide (x ≤ hi)

theorem inRange_sound {lo hi x : Nat} (h : inRange lo hi x = true) : lo ≤ x ∧ x ≤ hi :=
  ⟨of_decide_eq_true (z_and_left h), of_decide_eq_true (z_and_right h)⟩

/-- **Narrowing:** a value inside a narrower range lies inside any wider enclosing range. -/
theorem inRange_widen {lo₁ hi₁ lo₂ hi₂ x : Nat} (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂)
    (h : inRange lo₁ hi₁ x = true) : inRange lo₂ hi₂ x = true :=
  z_and_intro (decide_eq_true (Nat.le_trans hlo (of_decide_eq_true (z_and_left h))))
    (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right h)) hhi))

/-! ## 0. Territorial extent and commencement of the ten Acts

Every Act formalized in this file is a federal statute whose extent clause confines it to the
Islamabad Capital Territory. Nine came into force at once; the Food Safety Act alone commences
on a date to be notified in the official Gazette. -/

def trustExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 1(2)-(3)"
    pdfFile := trustPdf
    pdfPage := 7
    verbatim := "(2) It shall extend to the whole of the Islamabad Capital Territory. (3) It shall come into force at once." }

def healthExtentText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 1(2)-(4)"
    pdfFile := healthPdf
    pdfPage := 4
    verbatim := "(2) It extends to the whole of the Islamabad Capital Territory. (3) It shall come into force at once. (4) It shall apply to all healthcare establishments in the Islamabad Capital Territory." }

def wildExtentText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 1(2)-(3)"
    pdfFile := wildPdf
    pdfPage := 4
    verbatim := "(2) It shall extend to the whole of Islamabad Capital Territory. (3) It shall come into force at once." }

def foodExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 1(2)-(3)"
    pdfFile := foodPdf
    pdfPage := 4
    verbatim := "(2) It extends to the whole of the Islamabad Capital Territory. (3) It shall come into force on such date as the Government may, by notification in the official Gazette, appoint." }

def charityExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 1(2)-(3)"
    pdfFile := charityPdf
    pdfPage := 3
    verbatim := "(2) It shall extend to territories of the Islamabad Capital. (3) It shall come into force at once." }

def disabilityExtentText : StatutoryText :=
  { act := "ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)"
    citation := "Section 1(2)-(3)"
    pdfFile := disabilityPdf
    pdfPage := 3
    verbatim := "(2) It shall extend to the whole of the Islamabad Capital Territory (ICT). (3) It shall come into force at once." }

def waqfExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory Waqf Properties Act, 2020 (XXIX of 2020)"
    citation := "Section 1(2)-(3)"
    pdfFile := waqfPdf
    pdfPage := 3
    verbatim := "(2) It extends to the Islamabad Capital Territory. (3) It shall come into force at once." }

def childExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)"
    citation := "Section 1(2)-(3)"
    pdfFile := childPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of the Islamabad Capital Territory. (3) It shall come into force at once." }

def interestExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "Section 1(2)-(3)"
    pdfFile := interestPdf
    pdfPage := 2
    verbatim := "(2) It extends to the Islamabad Capital Territory. (3) It shall come into force at once." }

def corporalExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021 (XLIX of 2021)"
    citation := "Section 1(2)-(3)"
    pdfFile := corporalPdf
    pdfPage := 2
    verbatim := "(2) It extends to the Islamabad Capital Territory. (3) It shall come into force at once." }

/-- The ten ICT Acts formalized in this file. -/
inductive IctAct where
  | trust2020
  | healthcareRegulation2018
  | natureConservationAndWildlife2024
  | foodSafety2021
  | charities2021
  | rightsOfPersonsWithDisability2020
  | waqfProperties2020
  | childProtection2018
  | interestOnPrivateLoans2023
  | corporalPunishment2021
  deriving DecidableEq, Repr

/-- All ten Acts. -/
def ictActs : List IctAct :=
  [.trust2020, .healthcareRegulation2018, .natureConservationAndWildlife2024, .foodSafety2021,
   .charities2021, .rightsOfPersonsWithDisability2020, .waqfProperties2020, .childProtection2018,
   .interestOnPrivateLoans2023, .corporalPunishment2021]

/-- How an Act's s. 1(3) brings it into force. -/
inductive Commencement where
  | atOnce
  | onDateNotifiedInGazette
  deriving DecidableEq, Repr

/-- Section 1(2) of each Act: every one of the ten extends to the Islamabad Capital Territory
(and to nowhere else). -/
def extendsOnlyToIslamabadCapitalTerritory (_act : IctAct) : Bool :=
  true

/-- Section 1(3) of each Act: nine Acts "come into force at once"; the Food Safety Act comes
into force "on such date as the Government may, by notification in the official Gazette,
appoint". -/
def ictActCommencement : IctAct → Commencement
  | .foodSafety2021 => .onDateNotifiedInGazette
  | _ => .atOnce

/-- **Ten Acts, one territory, one deferred commencement:** all ten extend to the ICT; exactly
one (Food Safety) is not in force at once. -/
theorem ict_extent_and_commencement :
    ictActs.length = 10 ∧
    (ictActs.all extendsOnlyToIslamabadCapitalTerritory) = true ∧
    (ictActs.filter (fun a => decide (ictActCommencement a = .atOnce))).length = 9 ∧
    ictActCommencement .foodSafety2021 = .onDateNotifiedInGazette := by
  decide +kernel

/-- **Only the Food Safety Act waits for a notification.** -/
theorem ict_only_food_safety_deferred (act : IctAct)
    (h : ictActCommencement act = .onDateNotifiedInGazette) : act = .foodSafety2021 := by
  cases act <;> first | rfl | exact Commencement.noConfusion h

/-! ## 1. Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)

Verified against the official PDF (32 pages). The Act re-enacts the Trusts Act, 1882 for the ICT
with a registration / AML-CFT overlay (ss. 12–23). It fixes **no numerical trustee age**: capacity
is "natural person capable of holding property" (ss. 7, 9), with competence to contract under the
Contract Act, 1872 required only to execute a discretionary trust.

**Scope.** "A trust to which this Act applies" below never includes the matters saved by
s. 1(4): the
rules of Muslim law as to waqf, the mutual relations of the members of an undivided family,
public or private religious or charitable endowments, and trusts to distribute prizes taken in
war. The validity check `trustPurposesValid` covers the **purpose limb only** (ss. 4(1)(b),
4(2)); the formalities of s. 3, the other certainties of s. 4(1) and registration (s. 12) are
separate conditions.

Drafting anomalies in the PDF, recorded but not "corrected" here: s. 11(1) gives a 60-day
disclaimer period without stating its starting point; s. 83(f)(iii) refers to "sections 17 (c) and
(e)", which do not exist (s. 17 has sub-sections (1)–(8)); s. 89(b) refers to "section 16 (b)"
(the national-security ground is s. 16(2)(b)) and the s. 89 proviso to "sub-section (c)";
s. 110(1) confers "arbitrary powers" of interpretation on the Chief Commissioner. -/

def trustSavingsText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 1(4)"
    pdfFile := trustPdf
    pdfPage := 7
    verbatim := "(4) Nothing herein contained shall affect the rules of Muslim law as to waqf or the mutual relations of the members of an undivided family as determined by any customary or personal law or to public or private religious or charitable endowments or to trusts to distribute prizes taken in war among the captors." }

/-- The four matters s. 1(4) saves from the Act. -/
inductive TrustSavedMatter where
  | muslimLawWaqf
  | undividedFamilyRelations
  | religiousOrCharitableEndowment
  | prizeOfWarTrust
  deriving DecidableEq, Repr

/-- Section 1(4), in the sub-section's own verb: "nothing herein contained shall affect" a saved
matter, so the Act's rules (including the natural-person rules of ss. 7 and 9) affect an
arrangement only when it falls within none of the saved matters (`none` = an ordinary trust). -/
def trustAffectedByAct : Option TrustSavedMatter → Bool
  | none => true
  | some _ => false

/-- **Savings (s. 1(4)):** the rules of Muslim law as to waqf, like every other saved matter, are
not affected by the Act; only an arrangement within none of them is. -/
theorem trust_saved_matters_unaffected (m : TrustSavedMatter) :
    trustAffectedByAct (some m) = false ∧ trustAffectedByAct none = true :=
  ⟨rfl, rfl⟩

def trustCapacityText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Sections 7 and 9"
    pdfFile := trustPdf
    pdfPage := 10
    verbatim := "7. Who may be beneficiary.—Every natural person capable of holding property may be a beneficiary and no legal person shall be a beneficiary under this Act. | 9. Who may be trustee.—Every natural person capable of holding property and not a legal person may be a trustee but, where the trust involves the exercise of discretion, he shall not execute it unless he is competent to contract under the Contract Act, 1872 (IX of 1872)." }

/-- The capacity facts ss. 7 and 9 turn on. Competence to contract (including majority) is
determined by the Contract Act, 1872, not by this Act. -/
structure TrustPerson where
  naturalPerson : Bool
  capableOfHoldingProperty : Bool
  competentToContract : Bool
  deriving DecidableEq, Repr

/-- Section 7: only a natural person capable of holding property may be a beneficiary. -/
def mayBeBeneficiary (p : TrustPerson) : Bool :=
  p.naturalPerson && p.capableOfHoldingProperty

/-- Section 9: only a natural person capable of holding property may be a trustee. -/
def mayBeTrustee (p : TrustPerson) : Bool :=
  p.naturalPerson && p.capableOfHoldingProperty

/-- Section 9: a trustee may execute a trust involving the exercise of discretion only if
competent to contract. -/
def mayExecuteTrust (p : TrustPerson) (involvesDiscretion : Bool) : Bool :=
  mayBeTrustee p && (!involvesDiscretion || p.competentToContract)

/-- **Legal persons are excluded on both sides of a trust to which this Act applies** (a
departure from the 1882 Act): a company or other legal person can be neither beneficiary nor
trustee.
The rule is that of ss. 7 and 9 only; it does not reach the matters saved by s. 1(4) (waqf under
Muslim law, religious or charitable endowments and the other saved matters), which the Act does
not affect. -/
theorem trust_legal_person_excluded (p : TrustPerson) (h : p.naturalPerson = false) :
    mayBeBeneficiary p = false ∧ mayBeTrustee p = false :=
  ⟨z_and_false_left _ h, z_and_false_left _ h⟩

/-- **Discretionary trusts need contractual competence:** whoever may execute a discretionary
trust is competent to contract. -/
theorem trust_discretion_requires_competence {p : TrustPerson}
    (h : mayExecuteTrust p true = true) : p.competentToContract = true :=
  z_and_right h

/-- Section 9 alone does not require contractual competence for a trust involving no discretion:
such a person may be a trustee of, and execute, a non-discretionary trust but not a discretionary
one. (Section 72(2) separately entitles the beneficiary to "proper persons" as trustees.) -/
theorem trust_non_discretionary_without_competence :
    mayExecuteTrust ⟨true, true, false⟩ false = true ∧
    mayExecuteTrust ⟨true, true, false⟩ true = false := by
  decide +kernel

def trustCreationText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 4(1)(a)-(b)"
    pdfFile := trustPdf
    pdfPage := 9
    verbatim := "4. Creation of trust.—(1) Subject to the provisions of section 3, a trust is created when the author of the trust indicates with reasonable certainty by any words or acts,— (a) an intention on his part to create thereby a trust; (b) the purpose of the trust;" }

def trustUnlawfulPurposeText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 4(2)"
    pdfFile := trustPdf
    pdfPage := 10
    verbatim := "(2) Every trust for which the purpose of the trust is unlawful is void and where it is created for more than one purpose and one of the purposes is unlawful then whole of the trust is void." }

/-- Sections 4(1)(b) and 4(2), **purpose limb only**: the author must have indicated at least one
purpose (an empty list of purposes creates no trust under s. 4(1)(b)), and every purpose
indicated must be lawful (`true` = lawful). There is no severance: one unlawful purpose voids
the whole trust. The check says nothing about the formalities of s. 3, the other certainties of
s. 4(1), registration under s. 12, or the matters saved by s. 1(4). -/
def trustPurposesValid (purposesLawful : List Bool) : Bool :=
  !purposesLawful.isEmpty && purposesLawful.all (fun lawful => lawful)

/-- **No severance:** adding a single unlawful purpose to any trust voids the whole trust. -/
theorem trust_unlawful_purpose_voids_whole (others : List Bool) :
    trustPurposesValid (false :: others) = false :=
  rfl

/-- **A trust needs a purpose (s. 4(1)(b)):** no purpose at all never passes the purpose limb,
while a single lawful purpose does. -/
theorem trust_purpose_required :
    trustPurposesValid [] = false ∧ trustPurposesValid [true] = true :=
  ⟨rfl, rfl⟩

/-- A lawful additional purpose never changes the validity of a trust that already has one. -/
theorem trust_lawful_purpose_neutral (purpose : Bool) (others : List Bool) :
    trustPurposesValid (true :: purpose :: others) = trustPurposesValid (purpose :: others) :=
  rfl

def trustDisclaimerText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 11(1)"
    pdfFile := trustPdf
    pdfPage := 10
    verbatim := "11. Disclaimer of trust.—(1) Instead of accepting a trust, the intended trustee may, within a period of sixty days, disclaim it and such disclaimer shall prevent the trust-property from vesting in him." }

/-- Section 11(1): the intended trustee may disclaim within 60 days. The sub-section does not
state the event from which the 60 days run, so only the length of the period is formalized. -/
def trustDisclaimerDays : Nat := 60

def trustVerificationText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 14"
    pdfFile := trustPdf
    pdfPage := 11
    verbatim := "14. Verification of the application.—The director shall verify the contents and particulars of the application before the registration through the investigating or prosecuting agencies who shall submit the verified report to the Director within 14 days of receiving the request from him." }

/-- Section 14: the agencies' verified report is due within 14 days of receiving the director's
request. -/
def trustVerificationDays : Nat := 14

/-- Section 14: a verified report dated `reportDay` answers a request received on `requestDay`
in time. -/
def trustVerificationTimely (requestDay reportDay : Nat) : Bool :=
  timelyAfter requestDay reportDay trustVerificationDays

def trustRegistrationText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Sections 12 and 16(1)"
    pdfFile := trustPdf
    pdfPage := 11
    verbatim := "12. Trusts to be registered.—No Trust shall be functional unless it is registered under this Act with the Directorate of Labor and Industries, Islamabad Capital Territory, Islamabad. | 16. Certificate of registration.—(1) The director, after fulfillment of legal requirements, as mentioned in sections 13 to 15, shall register the trust under this Act and issue a certificate of registration to the trustee." }

/-- The three legal requirements of ss. 13–15 that precede registration. -/
structure TrustApplication where
  informationProvided : Bool
  verifiedByAgencies : Bool
  propertiesRegisteredInTrustName : Bool
  deriving DecidableEq, Repr

/-- Section 16(1): the director registers after fulfilment of the requirements of ss. 13 to 15
(subject to the refusal grounds of s. 16(2), not modelled here). -/
def trustRequirementsFulfilled (a : TrustApplication) : Bool :=
  a.informationProvided && (a.verifiedByAgencies && a.propertiesRegisteredInTrustName)

/-- Section 12: a trust is functional only if registered. -/
def trustFunctional (registered : Bool) : Bool :=
  registered

/-- **All three of ss. 13, 14 and 15 are conditions precedent** to registration under s. 16(1). -/
theorem trust_registration_requires_all_three {a : TrustApplication}
    (h : trustRequirementsFulfilled a = true) :
    a.informationProvided = true ∧ a.verifiedByAgencies = true ∧
      a.propertiesRegisteredInTrustName = true :=
  ⟨z_and_left h, z_and_left (z_and_right h), z_and_right (z_and_right h)⟩

def trustFinancialPenaltyText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 17(4)"
    pdfFile := trustPdf
    pdfPage := 12
    verbatim := "(4) The director may after conviction by the competent court of law impose financial penalty up to Rupees one million, if a trustee is found in violation to the purpose of the trust or fails to provide the information under sub-section (1)." }

/-- Section 17(4) (and s. 17(6), first sentence): financial penalty ceiling, Rs. 1,000,000. -/
def trustFinancialPenaltyMaxRs : Nat := 1000000

/-- Section 17(4): the director may impose the financial penalty only "after conviction by the
competent court of law", and only up to the ceiling. -/
def trustFinancialPenaltyLawful (convictedByCourt : Bool) (penaltyRs : Nat) : Bool :=
  convictedByCourt && decide (penaltyRs ≤ trustFinancialPenaltyMaxRs)

/-- **Conviction first:** without a court conviction the director cannot impose any s. 17(4)
penalty, however small. -/
theorem trust_penalty_requires_conviction (penaltyRs : Nat) :
    trustFinancialPenaltyLawful false penaltyRs = false :=
  rfl

theorem trust_penalty_ceiling_boundary :
    trustFinancialPenaltyMaxRs = 1000000 ∧
    trustFinancialPenaltyLawful true 1000000 = true ∧
    trustFinancialPenaltyLawful true 1000001 = false := by
  decide +kernel

def trustDefaultImprisonmentText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 17(5)"
    pdfFile := trustPdf
    pdfPage := 12
    verbatim := "and such legal action may result in imprisonment ranging from one month to six months. The imprisonment granted under this section shall be for the non-compliance of the provisions of this Act and shall be in addition to the financial penalty already imposed under sub-section (4)." }

/-- Section 17(5): imprisonment for failure to pay the s. 17(4) penalty, 1 to 6 months, in
addition to (not in substitution for) the financial penalty. -/
def trustDefaultImprisonmentMonths (months : Nat) : Bool :=
  inRange 1 6 months

def trustInformationImprisonmentText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 17(6)"
    pdfFile := trustPdf
    pdfPage := 12
    verbatim := "(6) The director may after conviction by the competent court of law impose financial penalty up to Rupees one million, if a trustee fails to provide the information required under sections 20 and 22, or fails to obtain and hold the information required under section 23. In addition, the trustee shall also be liable for imprisonment of minimum three months to a maximum of six months if he fails to make information available to the competent authorities as required under section 20" }

/-- Section 17(6): imprisonment for failing to make information available to the competent
authorities, minimum 3 months, maximum 6 months. -/
def trustInformationImprisonmentMonths (months : Nat) : Bool :=
  inRange 3 6 months

theorem trust_imprisonment_bands :
    trustDefaultImprisonmentMonths 0 = false ∧ trustDefaultImprisonmentMonths 1 = true ∧
    trustDefaultImprisonmentMonths 6 = true ∧ trustDefaultImprisonmentMonths 7 = false ∧
    trustInformationImprisonmentMonths 2 = false ∧ trustInformationImprisonmentMonths 3 = true ∧
    trustInformationImprisonmentMonths 6 = true ∧ trustInformationImprisonmentMonths 7 = false := by
  decide +kernel

/-- **Same ceiling, higher floor:** every term lawful for withholding information from the
competent authorities (s. 17(6): 3–6 months) is also within the s. 17(5) range (1–6 months);
the information offence simply carries a three-month floor. -/
theorem trust_information_band_within_default_band {months : Nat}
    (h : trustInformationImprisonmentMonths months = true) :
    trustDefaultImprisonmentMonths months = true :=
  inRange_widen (by decide) (Nat.le_refl 6) h

def trustRecordTransferText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 18"
    pdfFile := trustPdf
    pdfPage := 13
    verbatim := "which was held by it before the enactment of this Act within a period of sixty days from the date of enactment of this Act" }

/-- Section 18: the department obtains the pre-Act trust registration record from the district
collector within 60 days from the date of enactment. -/
def trustRecordTransferDays : Nat := 60

def trustAccountsText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 31(d)-(f)"
    pdfFile := trustPdf
    pdfPage := 16
    verbatim := "(d) get accounts audited by a third party at least once in a year; | (e) submit financial reports to the director in every financial year; and | (f) shall maintain the information collected under this section, and, section 23 for a period not less than the five years after their involvement with the trust ceases, or, the trust is extinguished." }

/-- Section 31(d): third-party audits per year, minimum. -/
def trustMinAuditsPerYear : Nat := 1

/-- Section 31(f): minimum retention, in years, after the trustee's involvement ceases or the
trust is extinguished. -/
def trustRetentionMinYears : Nat := 5

/-- Section 31(f): information retained for `yearsKept` years satisfies the retention duty. -/
def trustRetentionSatisfied (yearsKept : Nat) : Bool :=
  decide (trustRetentionMinYears ≤ yearsKept)

theorem trust_accounts_duties :
    trustMinAuditsPerYear = 1 ∧ trustRetentionMinYears = 5 ∧
    trustRetentionSatisfied 4 = false ∧ trustRetentionSatisfied 5 = true := by
  decide +kernel

def trustBreachInterestText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 35(2)(d)-(e)"
    pdfFile := trustPdf
    pdfPage := 17
    verbatim := "He is liable, in case (a), to account for the interest actually received, and, in cases (b), (c) and (d), to account for simple interest at the rate of six per cent per annum, unless the court otherwise directs; | (e) where the breach consists in failure to invest trust-money and to accumulate the interest or dividends thereon, he is liable to account for compound interest with half-yearly rests at the same rate; and" }

/-- Section 35(2): default rate of interest on a breach of trust, per cent per annum (subject to
the court directing otherwise). -/
def trustBreachInterestPercent : Nat := 6

/-- Section 35(2)(b)-(d): simple interest at 6% per annum on `principal` for `years` whole years
(rupees, rounded down). -/
def trustSimpleInterest (principal years : Nat) : Nat :=
  principal * trustBreachInterestPercent * years / 100

/-- Section 35(2)(e): compound interest "with half-yearly rests at the same rate", read as 3%
per half-year. To avoid inventing a rounding rule the accumulated amount is returned scaled by
`100 ^ halfYears`: the amount after `halfYears` rests is `principal * 103 ^ halfYears /
100 ^ halfYears`. -/
def trustCompoundAmountScaled (principal halfYears : Nat) : Nat :=
  principal * (100 + trustBreachInterestPercent / 2) ^ halfYears

theorem trust_breach_interest_examples :
    trustBreachInterestPercent = 6 ∧
    trustSimpleInterest 100000 1 = 6000 ∧
    trustSimpleInterest 100000 3 = 18000 ∧
    trustCompoundAmountScaled 100000 2 = 106090 * 100 ^ 2 ∧
    trustCompoundAmountScaled 100000 4 = 11255088100000 := by
  decide +kernel

/-- **Half-yearly rests cost more than simple interest:** after one year (two rests) the
compound amount `principal × 1.0609` strictly exceeds principal plus simple interest
`principal × 1.06`, for every positive principal (both sides scaled by `100²`). -/
theorem trust_compound_exceeds_simple {principal : Nat} (h : 0 < principal) :
    principal * 10600 < trustCompoundAmountScaled principal 2 :=
  Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl principal) (by decide) h

def trustLeaseText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 48(2)"
    pdfFile := trustPdf
    pdfPage := 20
    verbatim := "(2) Except with the permission of a principal civil court of original jurisdiction, no trustee shall lease trust-property for a term exceeding twenty-one years from the date of execution of the lease, nor without reserving the best yearly rent that can be reasonably obtained." }

/-- Section 48(2): longest lease of trust-property a trustee may grant without court permission,
in years from the date of execution. -/
def trustLeaseMaxYears : Nat := 21

/-- Section 48(2): without the court's permission a lease must not exceed 21 years and must
reserve the best yearly rent reasonably obtainable; the court's permission lifts both limits. -/
def trustLeasePermitted (courtPermission : Bool) (termYears : Nat) (bestRentReserved : Bool) :
    Bool :=
  courtPermission || (decide (termYears ≤ trustLeaseMaxYears) && bestRentReserved)

theorem trust_lease_boundary :
    trustLeasePermitted false 21 true = true ∧
    trustLeasePermitted false 22 true = false ∧
    trustLeasePermitted false 5 false = false ∧
    trustLeasePermitted true 99 false = true := by
  decide +kernel

/-- **Without court permission both limits bind:** a permitted lease is at most 21 years and
reserves the best rent. -/
theorem trust_lease_without_permission {termYears : Nat} {bestRent : Bool}
    (h : trustLeasePermitted false termYears bestRent = true) :
    termYears ≤ 21 ∧ bestRent = true :=
  ⟨of_decide_eq_true (z_and_left h), z_and_right h⟩

def trustProperPersonsText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 72(2)"
    pdfFile := trustPdf
    pdfPage := 24
    verbatim := "(2) A person domiciled abroad, alien enemy, a person having an interest inconsistent with that of the beneficiary, a person in insolvent circumstances; and unless the personal law of the beneficiary allows otherwise and a minor are not proper persons under this section." }

/-- The disqualifying circumstances listed in s. 72(2). -/
structure TrusteeCircumstances where
  domiciledAbroad : Bool
  alienEnemy : Bool
  interestInconsistentWithBeneficiary : Bool
  insolventCircumstances : Bool
  minor : Bool
  deriving DecidableEq, Repr

/-- Section 72(2): a "proper person" to hold and administer the trust property. The minor limb
is qualified by "unless the personal law of the beneficiary allows otherwise". -/
def properTrusteePerson (c : TrusteeCircumstances) (personalLawAllowsMinor : Bool) : Bool :=
  !c.domiciledAbroad && (!c.alienEnemy && (!c.interestInconsistentWithBeneficiary &&
    (!c.insolventCircumstances && (!c.minor || personalLawAllowsMinor))))

theorem trust_proper_person_examples :
    properTrusteePerson ⟨false, false, false, false, false⟩ false = true ∧
    properTrusteePerson ⟨true, false, false, false, false⟩ true = false ∧
    properTrusteePerson ⟨false, false, false, true, false⟩ true = false ∧
    properTrusteePerson ⟨false, false, false, false, true⟩ false = false ∧
    properTrusteePerson ⟨false, false, false, false, true⟩ true = true := by
  decide +kernel

/-- **Foreign domicile is an absolute bar** (not relieved by the beneficiary's personal law). -/
theorem trust_domiciled_abroad_never_proper (c : TrusteeCircumstances) (allows : Bool)
    (h : c.domiciledAbroad = true) : properTrusteePerson c allows = false := by
  cases c with
  | mk d a i s m =>
    have hd : d = true := h
    subst hd
    rfl

def trustAbsenceText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 85(1)"
    pdfFile := trustPdf
    pdfPage := 27
    verbatim := "dies or is for a continuous period of six months absent from Pakistan, or leaves Pakistan for the purpose of residing abroad" }

/-- Section 85(1): continuous absence from Pakistan, in months, after which a new trustee may be
appointed in the absent trustee's place. -/
def trustAbsenceMonths : Nat := 6

/-- Section 85(1): a continuous absence of `months` months opens the power to appoint a new
trustee. -/
def trustAbsenceOpensAppointment (continuousMonthsAbsent : Nat) : Bool :=
  decide (trustAbsenceMonths ≤ continuousMonthsAbsent)

def trustRulesText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 109"
    pdfFile := trustPdf
    pdfPage := 32
    verbatim := "shall make rules to carry out the purposes of this Act within a period not later than the sixty days from the date of enactment of this Act." }

/-- Section 109: rules to be made not later than 60 days from the date of enactment. -/
def trustRulesDays : Nat := 60

def trustReRegistrationText : StatutoryText :=
  { act := "Islamabad Capital Territory Trust Act, 2020 (XXV of 2020)"
    citation := "Section 112(2), proviso"
    pdfFile := trustPdf
    pdfPage := 32
    verbatim := "Provided that all the Trusts registered in Islamabad Capital Territory under the repealed Act shall be freshly registered under this Act within a period of six months." }

/-- Section 112(2) proviso: trusts registered under the repealed 1882 Act must be freshly
registered within 6 months. -/
def trustReRegistrationMonths : Nat := 6

theorem trust_clocks_exact :
    trustDisclaimerDays = 60 ∧ trustVerificationDays = 14 ∧ trustRecordTransferDays = 60 ∧
    trustAbsenceMonths = 6 ∧ trustRulesDays = 60 ∧ trustReRegistrationMonths = 6 ∧
    trustLeaseMaxYears = 21 := by
  decide +kernel

/-- **Section 14 verification clock:** a report on the 14th day after the request is in time,
one on the 15th day is late, and a "report" pre-dating the request is never a response to it. -/
theorem trust_verification_boundary (requestDay : Nat) :
    trustVerificationTimely requestDay (requestDay + 14) = true ∧
    trustVerificationTimely requestDay (requestDay + 14 + 1) = false :=
  ⟨(timelyAfter_boundary requestDay 14).2.1, (timelyAfter_boundary requestDay 14).2.2⟩

theorem trust_verification_not_before_request {requestDay reportDay : Nat}
    (h : reportDay < requestDay) : trustVerificationTimely requestDay reportDay = false :=
  timelyAfter_premature _ h

theorem trust_absence_boundary :
    trustAbsenceOpensAppointment 5 = false ∧ trustAbsenceOpensAppointment 6 = true := by
  decide +kernel

/-- **Transition arithmetic:** the 60-day record-transfer (s. 18) and rule-making (s. 109)
windows are identical, and both close well inside the six-month re-registration window of
s. 112(2) (taking a month as at least 28 days). -/
theorem trust_transition_windows :
    trustRecordTransferDays = trustRulesDays ∧
    trustRulesDays < trustReRegistrationMonths * 28 := by
  decide +kernel

/-! ## 2. Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)

Verified against the official PDF (24 pages). Extends to the whole of the ICT and applies to all
healthcare establishments in the ICT (s. 1(2), (4)).

Drafting anomalies in the PDF, recorded but not "corrected": the fine ceiling is written as "ten
hundred thousand Rupees" (ss. 22(2), 29(1), 48), i.e. Rs. 1,000,000, while s. 30(1) writes "one
million Rupees"; s. 30(3) punishes quackery "with seven years of imprisonment" (a fixed term on
the literal text, with no "may extend to"); s. 2(xx) says an inspection team is "constituted by
the Registration Board" while s. 20(1) has the Authority appoint it; s. 12 has two sub-sections
numbered (2); s. 32(1) ends with a question mark. -/

def healthAuthoritySetupText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 3(1)"
    pdfFile := healthPdf
    pdfPage := 7
    verbatim := "Government shall, within one month of the commencement of this Act and by notification in the official Gazette, establish the Islamabad Healthcare Regulatory Authority" }

/-- Section 3(1): the Authority is to be established within one month of commencement. -/
def healthAuthoritySetupMonths : Nat := 1

def healthBoardText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 5(2), (4)"
    pdfFile := healthPdf
    pdfPage := 10
    verbatim := "(2) The Federal Government shall notify the Board of the Authority which shall consist of nine members, seven of whom shall be nominated on the recommendation of the committee constituted under this Act and the remaining two members shall be nominated by the Federal Government. | (4) A decision of the Board shall not be valid if decided in a meeting without quorum." }

/-- Section 5(2): total members of the Board of the Authority. -/
def healthBoardMembers : Nat := 9

/-- Section 5(2): members nominated on the selection committee's recommendation. -/
def healthBoardCommitteeNominees : Nat := 7

/-- Section 5(2): members nominated directly by the Federal Government. -/
def healthBoardGovernmentNominees : Nat := 2

def healthSelectionCommitteeText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 6(1)"
    pdfFile := healthPdf
    pdfPage := 10
    verbatim := "6. Constitution of selection committee.—(1) The selection committee shall consist of the following, namely:— (a) two representatives of the Federal Government Member (b) Chief commissioner, Islamabad Member (c) one chief executive of tertiary hospital Member | (d) one representative of the private sector healthcare | (e) one representative of the public sector healthcare | (f) a representative of the general practitioners Member (g) a representative of the Council for Tibb Member (h) a representative of the Council for Homeopathy Member (i) a representative of the Medical and Dental Council Member (j) a representative of the Nursing Council Member (k) a representative from reputed national civil society Member (l) a representative from patients or consumers Member" }

/-- Section 6(1): seats on the selection committee, clause by clause ((a) carries two seats,
(b)–(l) one each). -/
def healthSelectionCommitteeSeats : List Nat := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- **Board and selection-committee arithmetic:** the Board of nine is exactly seven committee
nominees plus two Government nominees; the selection committee has twelve clauses and thirteen
seats — it is larger than the Board it helps to select. -/
theorem health_board_composition :
    healthBoardMembers = 9 ∧
    healthBoardCommitteeNominees + healthBoardGovernmentNominees = healthBoardMembers ∧
    healthSelectionCommitteeSeats.length = 12 ∧
    healthSelectionCommitteeSeats.foldl (· + ·) 0 = 13 ∧
    healthBoardMembers < healthSelectionCommitteeSeats.foldl (· + ·) 0 := by
  decide +kernel

def healthTermText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 7(1), (3), (4)"
    pdfFile := healthPdf
    pdfPage := 11
    verbatim := "7. Term of the Board and the committee members. —(1) A member of the Board shall hold office for a term of three years and shall be eligible for one second term. | The vacancy shall not be filled if remaining period thereof is less than four months. | (4) If a member remains on the Board or selection committee, as the case may be, for less than eighteen months then the period shall not be counted towards term." }

/-- Section 7(1): term of a Board member, in years. -/
def healthBoardTermYears : Nat := 3

/-- Section 7(1): maximum number of terms ("eligible for one second term"). -/
def healthBoardMaxTerms : Nat := 2

/-- Section 7(3): a selection-committee vacancy is filled only if at least four months of the
term remain ("shall not be filled if remaining period thereof is less than four months"). -/
def healthVacancyToBeFilled (remainingMonths : Nat) : Bool :=
  decide (4 ≤ remainingMonths)

/-- Section 7(4): a period of service counts towards a term only if it is not "less than eighteen
months". -/
def healthPeriodCountsAsTerm (monthsServed : Nat) : Bool :=
  decide (18 ≤ monthsServed)

theorem health_term_rules :
    healthBoardTermYears = 3 ∧ healthBoardMaxTerms = 2 ∧
    healthBoardTermYears * healthBoardMaxTerms = 6 ∧
    healthVacancyToBeFilled 3 = false ∧ healthVacancyToBeFilled 4 = true ∧
    healthPeriodCountsAsTerm 17 = false ∧ healthPeriodCountsAsTerm 18 = true := by
  decide +kernel

/-- **The "not counted" threshold is exactly half a term:** eighteen months is half of the
three-year (36-month) term, so service of exactly half a term already counts as a term. -/
theorem health_half_term_counts :
    18 * 2 = healthBoardTermYears * 12 ∧
    healthPeriodCountsAsTerm (healthBoardTermYears * 12 / 2) = true := by
  decide +kernel

def healthDisqualificationText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 8(a), (e)"
    pdfFile := healthPdf
    pdfPage := 11
    verbatim := "(a) has tendered resignation and not withdrawn it within a period of thirty days; | (e) absents himself from three consecutive meetings of the Board, without leave of absence." }

/-- Section 8(a): days within which a tendered resignation may be withdrawn. -/
def healthResignationWithdrawalDays : Nat := 30

/-- Section 8(e): consecutive Board meetings missed without leave that disqualify a member. -/
def healthDisqualifyingAbsences : Nat := 3

/-- Section 8(e): a member is disqualified by `consecutiveMissed` consecutive absences unless
leave of absence was granted. -/
def healthAbsenceDisqualifies (consecutiveMissed : Nat) (leaveGranted : Bool) : Bool :=
  decide (healthDisqualifyingAbsences ≤ consecutiveMissed) && !leaveGranted

theorem health_disqualification_boundaries :
    healthResignationWithdrawalDays = 30 ∧
    healthAbsenceDisqualifies 2 false = false ∧ healthAbsenceDisqualifies 3 false = true ∧
    healthAbsenceDisqualifies 3 true = false := by
  decide +kernel

def healthChairpersonText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 9(1)"
    pdfFile := healthPdf
    pdfPage := 11
    verbatim := "9. Chairperson.—(1) the Chairperson of the Board shall be selected from amongst its members for a term of three years." }

/-- Section 9(1): term of the Chairperson of the Board, in years. -/
def healthChairpersonTermYears : Nat := 3

def healthQuorumText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 10(5), (6)"
    pdfFile := healthPdf
    pdfPage := 12
    verbatim := "(5) Two-third of the total members shall constitute quorum for a meeting of the Board. | (6) All decisions in the meeting shall be taken by majority of votes: Provided that in the case of equality of votes the Chairperson shall have a casting vote." }

/-- Section 10(5): a meeting with `membersPresent` of the nine members is quorate when at least
two-thirds of the total members are present. -/
def healthBoardQuorate (membersPresent : Nat) : Bool :=
  atLeastFraction 2 3 membersPresent healthBoardMembers

/-- Sections 5(4) and 10(6): a Board decision is valid when the meeting is quorate, the votes cast
do not exceed the members present, and a majority of votes favours it — the Chairperson's casting
vote deciding an equality of votes. -/
def healthBoardDecisionCarries (membersPresent votesFor votesAgainst : Nat)
    (chairCastingVoteFor : Bool) : Bool :=
  healthBoardQuorate membersPresent && (decide (votesFor + votesAgainst ≤ membersPresent) &&
    majorityWithCastingVote votesFor votesAgainst chairCastingVoteFor)

/-- **Two-thirds of nine is exactly six:** for every possible attendance (0 to 9 members) the
meeting is quorate precisely when six or more members are present. -/
theorem health_quorum_is_six :
    ∀ present, present < 10 → healthBoardQuorate present = decide (6 ≤ present) := by
  decide +kernel

/-- **No valid decision without quorum (s. 5(4)).** -/
theorem health_decision_requires_quorum {present votesFor votesAgainst : Nat} {casting : Bool}
    (h : healthBoardDecisionCarries present votesFor votesAgainst casting = true) :
    healthBoardQuorate present = true :=
  z_and_left h

theorem health_decision_examples :
    healthBoardDecisionCarries 5 5 0 true = false ∧
    healthBoardDecisionCarries 6 4 2 false = true ∧
    healthBoardDecisionCarries 6 3 3 true = true ∧
    healthBoardDecisionCarries 6 3 3 false = false ∧
    healthBoardDecisionCarries 6 4 3 false = false := by
  decide +kernel

/-- **The Board Chairperson (3 years) and members (3 years) share one term length.** -/
theorem health_chairperson_term_matches_member_term :
    healthChairpersonTermYears = healthBoardTermYears := by
  decide +kernel

def healthCeoText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Sections 12(1) and 13(f)"
    pdfFile := healthPdf
    pdfPage := 13
    verbatim := "12. Chief executive officer.—(1) The Board shall appoint a person to be chief executive officer of the Authority having a minimum of fifteen years of experience in hospital or public administration, public health, medicine, accounting, finance, law, regulation or other related field. | (f) is in default of payments due from him, for more than one hundred and eighty days, to any bank, financial institution, cooperative society, governmental agency, department or corporation." }

/-- Section 12(1): minimum years of relevant experience for the chief executive officer. -/
def healthCeoMinExperienceYears : Nat := 15

/-- Section 13(f): a default "for more than" this many days disqualifies. -/
def healthCeoDefaultDays : Nat := 180

/-- Sections 12(1) and 13(f) (numeric limbs only): at least fifteen years' experience, and not in
default for more than 180 days. The other disqualifications of s. 13 are not numeric. -/
def healthCeoNumericEligible (experienceYears defaultDays : Nat) : Bool :=
  decide (healthCeoMinExperienceYears ≤ experienceYears) &&
    !decide (healthCeoDefaultDays < defaultDays)

theorem health_ceo_thresholds :
    healthCeoNumericEligible 15 0 = true ∧ healthCeoNumericEligible 14 0 = false ∧
    healthCeoNumericEligible 20 180 = true ∧ healthCeoNumericEligible 20 181 = false := by
  decide +kernel

def healthRegistrationBoardText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 15(2), (4)"
    pdfFile := healthPdf
    pdfPage := 14
    verbatim := "(2) The Registration Board shall comprise of the following namely:— (a) Director-General of Health Member (b) Chief Executive Officer of Islamabad Healthcare Regulatory Authority Member (c) chief executive of tertiary care hospital in Islamabad Member (d) principal of a medical college nominated by the Federal Government Member (e) a representative of private healthcare establishment sector nominated by the Federal Government Member (f) District Health Officer, Islamabad Member | (4) The chairperson of the Registration Board shall be selected from amongst its members for a period of five years." }

/-- Section 15(2): members of the Registration Board (clauses (a)–(f), one seat each). -/
def healthRegistrationBoardMembers : Nat := 6

/-- Section 15(4): period of the Registration Board chairperson, in years. -/
def healthRegistrationBoardChairYears : Nat := 5

/-- **Two chairs, two clocks:** the Registration Board's chairperson serves five years, two more
than the three-year term of the Chairperson of the Board of the Authority. -/
theorem health_registration_board_chair_longer :
    healthRegistrationBoardMembers = 6 ∧
    healthRegistrationBoardChairYears = healthChairpersonTermYears + 2 := by
  decide +kernel

def healthInspectionTeamText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 2(xx)"
    pdfFile := healthPdf
    pdfPage := 6
    verbatim := "(xx) “inspection team” means a team comprising more than two experts having relevant qualifications and experience constituted by the Registration Board;" }

/-- Section 2(xx), **numeric size limb only**: an inspection team comprises "more than two"
experts. `experts` counts only members who are experts "having relevant qualifications and
experience"; that qualification limb, and the team's constitution by the Registration Board, are
not tested by this check. -/
def healthInspectionTeamValid (experts : Nat) : Bool :=
  decide (2 < experts)

/-- **"More than two" means at least three (size limb of s. 2(xx)):** two experts are too few to
be an inspection team; three satisfy the size limb. -/
theorem health_inspection_team_minimum :
    healthInspectionTeamValid 2 = false ∧ healthInspectionTeamValid 3 = true := by
  decide +kernel

def healthInspectionFineText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 20(4)"
    pdfFile := healthPdf
    pdfPage := 16
    verbatim := "(4) The Authority may impose a fine which may extend to fifty thousand rupees upon a healthcare professional who- (a) refuses or fails, without reasonable cause, to furnish any information to the inspection team; or (b) gives any false or misleading information to the inspection team." }

/-- Section 20(4): fine ceiling for withholding information from, or misleading, an inspection
team. -/
def healthInspectionFineMaxRs : Nat := 50000

def healthExistingRegistrationText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 21(1)"
    pdfFile := healthPdf
    pdfPage := 16
    verbatim := "21. Registration.—(1) An owner of existing healthcare establishment shall, within a period of ninety days of the coming into force of this Act, apply therein in accordance with this Act for registration" }

/-- Section 21(1): existing establishments apply for registration within 90 days of commencement.
(Public sector establishments are instead deemed registered by s. 28(1); see
`healthRegistrationApplicationRequired`.) -/
def healthExistingRegistrationDays : Nat := 90

def healthPublicSectorText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 28(1), (4)"
    pdfFile := healthPdf
    pdfPage := 18
    verbatim := "28. Public sector registration.—(1) The public sector healthcare establishments shall be deem to have been registered under this Act. | (4) The pubic sector healthcare establishments shall apply for licensing of healthcare services being rendered by them." }

/-- Sections 21 and 28(1): a public sector healthcare establishment is deemed registered, so only
other establishments must apply for registration. -/
def healthRegistrationApplicationRequired (publicSector : Bool) : Bool :=
  !publicSector

/-- Sections 22(1), 23 and 28(4): every healthcare establishment, public sector or not, must apply
for a licence — deemed registration under s. 28(1) does not carry a deemed licence. -/
def healthLicenceApplicationRequired (_publicSector : Bool) : Bool :=
  true

/-- **Deemed registration is not a deemed licence (s. 28(1), (4)):** a public sector establishment
need not apply for registration but must still apply for licensing; a private one must do both. -/
theorem health_public_sector_registration_and_licensing :
    healthRegistrationApplicationRequired true = false ∧
    healthLicenceApplicationRequired true = true ∧
    healthRegistrationApplicationRequired false = true ∧
    healthLicenceApplicationRequired false = true :=
  ⟨rfl, rfl, rfl, rfl⟩

def healthCertificateText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 21(3)"
    pdfFile := healthPdf
    pdfPage := 17
    verbatim := "(3) The Authority shall within a period of not exceeding fourteen days of the receipt of application issue to the person a certificate of registration, if all requirement, under this Act are | otherwise the applicant shall be considered as having provisionally registered for a period of three months." }

/-- Section 21(3): days from receipt of the application within which the certificate issues. -/
def healthCertificateDays : Nat := 14

/-- Section 21(3): length of the deemed provisional registration, in months. -/
def healthProvisionalRegistrationMonths : Nat := 3

/-- Outcome of a registration application under s. 21(3). -/
inductive HealthRegistrationOutcome where
  | certificateWithinFourteenDays
  | provisionalForThreeMonths
  deriving DecidableEq, Repr

/-- Section 21(3): a certificate if all requirements are fulfilled; "otherwise" the applicant is
considered provisionally registered for three months. -/
def healthRegistrationOutcome (allRequirementsFulfilled : Bool) : HealthRegistrationOutcome :=
  if allRequirementsFulfilled then .certificateWithinFourteenDays else .provisionalForThreeMonths

/-- **No outright refusal in s. 21(3):** a deficient application is not rejected but yields a
three-month provisional registration. -/
theorem health_deficient_application_is_provisional :
    healthRegistrationOutcome false = .provisionalForThreeMonths ∧
    healthRegistrationOutcome true = .certificateWithinFourteenDays := by
  decide +kernel

def healthUnlicensedFineText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 22(2)"
    pdfFile := healthPdf
    pdfPage := 17
    verbatim := "(2) If a healthcare establishment is not licensed under this Act, the Authority may impose a fine, which may extend to ten hundred thousand Rupees, upon the in-charge of the healthcare establishment." }

/-- Section 22(2): fine ceiling for an unlicensed establishment, "ten hundred thousand Rupees". -/
def healthUnlicensedFineMaxRs : Nat := 10 * 100000

def healthLicenceApplicationText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 23"
    pdfFile := healthPdf
    pdfPage := 17
    verbatim := "23. Application for licence.—Within thirty days of the issuance of the certificate of registration or such other time as may be determined by the Authority, the healthcare establishment shall make an application, for a licence, to the Authority" }

/-- Section 23: default days from the certificate of registration to apply for a licence. -/
def healthLicenceApplicationDays : Nat := 30

/-- Section 23: the licence application is timely within 30 days of the certificate, "or such other
time as may be determined by the Authority" (`authorityDeterminedDays`, when the Authority has
fixed one). -/
def healthLicenceApplicationTimely (authorityDeterminedDays : Option Nat)
    (certificateDay applicationDay : Nat) : Bool :=
  timelyAfter certificateDay applicationDay
    (authorityDeterminedDays.getD healthLicenceApplicationDays)

def healthLicenceIssueText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 24(1), (3)(b)"
    pdfFile := healthPdf
    pdfPage := 17
    verbatim := "issue a provisional licence to the healthcare establishment and shall, within a period of not exceeding thirty days from the date of acceptance of the application, issue the regular licence to the healthcare establishment. | (b) shall be valid for a period of five years; and" }

/-- Section 24(1): days from acceptance of the application to issue of the regular licence. -/
def healthRegularLicenceDays : Nat := 30

/-- Section 24(3)(b): validity of a licence, in years. -/
def healthLicenceValidityYears : Nat := 5

theorem health_registration_and_licensing_clocks :
    healthAuthoritySetupMonths = 1 ∧ healthExistingRegistrationDays = 90 ∧
    healthCertificateDays = 14 ∧ healthProvisionalRegistrationMonths = 3 ∧
    healthLicenceApplicationDays = 30 ∧ healthRegularLicenceDays = 30 ∧
    healthLicenceValidityYears = 5 := by
  decide +kernel

/-- **Default 30-day licence-application clock**, with its boundary, when the Authority has
determined no other time. -/
theorem health_licence_application_default (certificateDay : Nat) :
    healthLicenceApplicationTimely none certificateDay (certificateDay + 30) = true ∧
    healthLicenceApplicationTimely none certificateDay (certificateDay + 30 + 1) = false :=
  ⟨(timelyAfter_boundary certificateDay 30).2.1, (timelyAfter_boundary certificateDay 30).2.2⟩

/-- **The Authority may lengthen or shorten the clock (s. 23):** with a 45-day determination an
application on day 40 is timely although outside the default 30 days; with a 10-day determination
an application on day 20 is late although inside the default. -/
theorem health_licence_application_authority_override :
    healthLicenceApplicationTimely (some 45) 100 140 = true ∧
    healthLicenceApplicationTimely none 100 140 = false ∧
    healthLicenceApplicationTimely (some 10) 100 120 = false ∧
    healthLicenceApplicationTimely none 100 120 = true := by
  decide +kernel

def healthPenaltyText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 29(1)-(3)"
    pdfFile := healthPdf
    pdfPage := 18
    verbatim := "impose penalties which may extend to ten hundred thousand Rupees keeping in view gravity of the contravention. | (2) The Authority shall afford adequate opportunity of hearing to a person before imposing penalty under sub-section (1). | (3) If the complaint, submitted either by an aggrieved person or a healthcare professional, is proved false, the Authority may impose penalty which may extend to two hundred thousand Rupees upon the complainant." }

def healthPenaltyRevisionText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 29(4)"
    pdfFile := healthPdf
    pdfPage := 19
    verbatim := "(4) The Authority may revise the quantum of penalties under this section with the approval of the Federal Government." }

/-- Section 29(1): general administrative penalty ceiling **as enacted**, "ten hundred thousand
Rupees". It is a default: s. 29(4) lets the Authority revise the quantum of penalties under s. 29
with the approval of the Federal Government. -/
def healthPenaltyMaxRs : Nat := 10 * 100000

/-- Section 29(3): penalty ceiling **as enacted** on a complainant whose complaint is proved
false (likewise revisable under s. 29(4)). -/
def healthFalseComplaintPenaltyMaxRs : Nat := 200000

/-- Section 29(4): a revision of the s. 29 penalty quanta is effective only when made by the
Authority with the approval of the Federal Government. -/
def healthPenaltyRevisionEffective (revisedByAuthority federalGovernmentApproval : Bool) : Bool :=
  revisedByAuthority && federalGovernmentApproval

/-- Section 29(1)-(2) against a given ceiling: a penalty is lawfully imposed only after an
adequate opportunity of hearing, and only up to `ceilingRs` — the as-enacted
`healthPenaltyMaxRs`, or the quantum in force after a revision under s. 29(4). -/
def healthPenaltyLawfulUnder (ceilingRs : Nat) (hearingAfforded : Bool) (penaltyRs : Nat) : Bool :=
  hearingAfforded && decide (penaltyRs ≤ ceilingRs)

/-- Section 29(1)-(2), **as-enacted default ceiling**: a penalty is lawfully imposed only after an
adequate opportunity of hearing, and only up to Rs. 1,000,000. Where the Authority has revised
the quantum with Federal Government approval (s. 29(4)), `healthPenaltyLawfulUnder` with the
revised figure governs instead. -/
def healthPenaltyLawful (hearingAfforded : Bool) (penaltyRs : Nat) : Bool :=
  healthPenaltyLawfulUnder healthPenaltyMaxRs hearingAfforded penaltyRs

/-- **Hearing before penalty (s. 29(2)):** no s. 29(1) penalty, however small, is lawful without
an opportunity of hearing — whatever the ceiling in force. -/
theorem health_penalty_requires_hearing (penaltyRs : Nat) :
    healthPenaltyLawful false penaltyRs = false ∧
    ∀ ceilingRs, healthPenaltyLawfulUnder ceilingRs false penaltyRs = false :=
  ⟨rfl, fun _ => rfl⟩

/-- **The Rs. 1,000,000 ceiling is a default, not a constant of the law (s. 29(4)):** a revision
needs both the Authority's act and the Federal Government's approval; under a revised ceiling of
Rs. 2,000,000 a penalty of Rs. 1,500,000 is within power although above the as-enacted figure. -/
theorem health_penalty_revision :
    healthPenaltyRevisionEffective true true = true ∧
    healthPenaltyRevisionEffective true false = false ∧
    healthPenaltyRevisionEffective false true = false ∧
    healthPenaltyLawful true 1500000 = false ∧
    healthPenaltyLawfulUnder 2000000 true 1500000 = true ∧
    healthPenaltyLawfulUnder 2000000 true 2000001 = false := by
  decide +kernel

def healthNonComplianceFineText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 48"
    pdfFile := healthPdf
    pdfPage := 23
    verbatim := "fails to comply with the final decision or recommendation of the Authority, the Authority may impose a fine which may extend to ten hundred thousand Rupees on such person." }

/-- Section 48: fine ceiling for failing to comply with the Authority's final decision. -/
def healthNonComplianceFineMaxRs : Nat := 10 * 100000

/-- **"Ten hundred thousand" is one million (as-enacted ceilings):** the three administrative
ceilings of ss. 22(2), 29(1) and 48 are the same Rs. 1,000,000; the false-complaint ceiling is
one-fifth of it and the inspection-information fine one-twentieth. The s. 29 figures (the general
and false-complaint ceilings) are the quanta as enacted and may be revised by the Authority with
Federal Government approval under s. 29(4), a power confined to "penalties under this section". -/
theorem health_administrative_fine_ceilings :
    healthUnlicensedFineMaxRs = 1000000 ∧ healthPenaltyMaxRs = 1000000 ∧
    healthNonComplianceFineMaxRs = 1000000 ∧
    healthFalseComplaintPenaltyMaxRs * 5 = healthPenaltyMaxRs ∧
    healthInspectionFineMaxRs * 20 = healthPenaltyMaxRs ∧
    healthPenaltyLawful true 1000000 = true ∧ healthPenaltyLawful true 1000001 = false := by
  decide +kernel

def healthUnregisteredOffenceText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 30(1)"
    pdfFile := healthPdf
    pdfPage := 19
    verbatim := "30. Offences. —(1) Whoever himself or by any other person on his behalf establishes any healthcare establishment without registration or a licence shall be punishable with imprisonment for a term which may extend to five years or with fine which may extend to one million Rupees or with both: Provided that the Board shall cause to conduct an inquiry to calculate the degree of care, damage, diligence or negligence, within a period of ninety days" }

/-- Section 30(1): establishing a healthcare establishment without registration or a licence —
up to five years, or fine up to Rs. 1,000,000, or both. -/
def healthUnregisteredEstablishmentBand : OrBothBand :=
  { maxMonths := 5 * 12, maxFineRs := 1000000 }

/-- Section 30(1) proviso: the Board's inquiry is to be conducted within 90 days. -/
def healthOffenceInquiryDays : Nat := 90

def healthObstructionOffenceText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 30(2)"
    pdfFile := healthPdf
    pdfPage := 19
    verbatim := "he shall be punishable with imprisonment for a term which may extend to six months or with fine which may extend to fifty thousand Rupees or with both." }

/-- Section 30(2): obstructing an inspection — up to six months, or fine up to Rs. 50,000, or
both. -/
def healthObstructionBand : OrBothBand :=
  { maxMonths := 6, maxFineRs := 50000 }

def healthQuackeryText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 30(3)"
    pdfFile := healthPdf
    pdfPage := 19
    verbatim := "(3) The quackery by person who does not qualify to be registered or licensed under this Act shall be non-bailable and cognizable offence punishable with seven years of imprisonment or fine which may extend to two million Rupees or with both." }

/-- Section 30(3): the term stated for quackery, in months ("seven years of imprisonment"). -/
def healthQuackeryTermMonths : Nat := 7 * 12

/-- Section 30(3): fine ceiling for quackery. -/
def healthQuackeryFineMaxRs : Nat := 2000000

/-- Section 30(3), **literal reading**: the text states a fixed "seven years of imprisonment" (no
"may extend to"), or a fine up to Rs. 2,000,000, or both. So a sentence is either exactly seven
years (with or without a fine within the ceiling) or a positive fine alone. Whether a court may
impose a shorter term is a question of construction the text does not answer. -/
def healthQuackerySentenceLiteral (months fineRs : Nat) : Bool :=
  decide (fineRs ≤ healthQuackeryFineMaxRs) &&
    (decide (months = healthQuackeryTermMonths) || (decide (months = 0) && decide (0 < fineRs)))

theorem health_offence_bands :
    healthUnregisteredEstablishmentBand = ⟨60, 1000000⟩ ∧
    healthObstructionBand = ⟨6, 50000⟩ ∧
    healthOffenceInquiryDays = 90 ∧
    healthUnregisteredEstablishmentBand.admits 60 1000000 = true ∧
    healthUnregisteredEstablishmentBand.admits 61 0 = false ∧
    healthUnregisteredEstablishmentBand.admits 0 1000001 = false ∧
    healthObstructionBand.admits 6 0 = true ∧
    healthObstructionBand.admits 7 0 = false ∧
    healthObstructionBand.admits 0 50000 = true := by
  decide +kernel

/-- **Quackery on the literal text of s. 30(3):** seven years exactly, a fine alone, or both —
but not six years eleven months, not nothing, and not a fine above two million. It is also the
only offence the Act itself declares non-bailable and cognizable. -/
theorem health_quackery_literal :
    healthQuackerySentenceLiteral 84 0 = true ∧
    healthQuackerySentenceLiteral 84 2000000 = true ∧
    healthQuackerySentenceLiteral 0 2000000 = true ∧
    healthQuackerySentenceLiteral 83 0 = false ∧
    healthQuackerySentenceLiteral 0 0 = false ∧
    healthQuackerySentenceLiteral 84 2000001 = false := by
  decide +kernel

/-- **Offence hierarchy:** the quackery term (84 months) exceeds the five-year ceiling for an
unregistered establishment, its fine ceiling is double, and the obstruction ceiling (six months,
Rs. 50,000) is one-tenth of the unregistered-establishment term and one-twentieth of its fine. -/
theorem health_offence_hierarchy :
    healthUnregisteredEstablishmentBand.maxMonths < healthQuackeryTermMonths ∧
    healthQuackeryFineMaxRs = 2 * healthUnregisteredEstablishmentBand.maxFineRs ∧
    healthObstructionBand.maxMonths * 10 = healthUnregisteredEstablishmentBand.maxMonths ∧
    healthObstructionBand.maxFineRs * 20 = healthUnregisteredEstablishmentBand.maxFineRs ∧
    healthObstructionBand.maxFineRs = healthInspectionFineMaxRs := by
  decide +kernel

def healthAppealText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 31(1)"
    pdfFile := healthPdf
    pdfPage := 19
    verbatim := "31. Appeal. —(1) An appeal may be made to the Authority against order of the Registration Board and to the Secretary, Ministry of National Health Services, Regulations and Coordination against order of the Authority within thirty days from the date of communication of the order." }

/-- Section 31(1): appeal within 30 days from the date of communication of the order. -/
def healthAppealDays : Nat := 30

/-- Section 31(1): an appeal filed on `filingDay` against an order communicated on
`communicationDay` is timely. -/
def healthAppealTimely (communicationDay filingDay : Nat) : Bool :=
  timelyAfter communicationDay filingDay healthAppealDays

def healthComplaintText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Section 34(2), (3)"
    pdfFile := healthPdf
    pdfPage := 20
    verbatim := "(2) An aggrieved person may, within sixty days from the date of knowledge of the cause of action, file a complaint against a healthcare professional or healthcare establishment by submitting an application in writing supported by an affidavit of the aggrieved person. | (3) The Authority shall not entertain an anonymous or pseudonymous complaint against a healthcare professional or healthcare establishment." }

/-- Section 34(2): complaint within 60 days from the date of knowledge of the cause of action. -/
def healthComplaintDays : Nat := 60

/-- Section 34(2)-(3): a complaint is entertainable when filed within 60 days of the date of
knowledge by the aggrieved person as an application in writing (`inWritingByAggrieved`),
supported by the aggrieved person's own affidavit (`supportedByAffidavit`), and neither
anonymous nor pseudonymous. -/
def healthComplaintEntertainable (knowledgeDay filingDay : Nat)
    (inWritingByAggrieved supportedByAffidavit anonymousOrPseudonymous : Bool) : Bool :=
  timelyAfter knowledgeDay filingDay healthComplaintDays &&
    (inWritingByAggrieved && (supportedByAffidavit && !anonymousOrPseudonymous))

/-- **Appeal and complaint clocks:** 30 days from communication (s. 31(1)); 60 days from knowledge
(s. 34(2)) — the complaint window is twice the appeal window, and the complaint clock runs from
knowledge of the cause of action, not from the event itself. -/
theorem health_appeal_and_complaint_boundaries (day : Nat) :
    healthAppealTimely day (day + 30) = true ∧
    healthAppealTimely day (day + 30 + 1) = false ∧
    healthComplaintEntertainable day (day + 60) true true false = true ∧
    healthComplaintEntertainable day (day + 60 + 1) true true false = false ∧
    healthComplaintDays = 2 * healthAppealDays :=
  ⟨(timelyAfter_boundary day 30).2.1, (timelyAfter_boundary day 30).2.2,
   z_and_intro (timelyAfter_boundary day 60).2.1 rfl,
   z_and_false_left _ (timelyAfter_boundary day 60).2.2, rfl⟩

/-- **Anonymous complaints are never entertained (s. 34(3)),** however prompt. -/
theorem health_anonymous_complaint_rejected (knowledgeDay filingDay : Nat)
    (written affidavit : Bool) :
    healthComplaintEntertainable knowledgeDay filingDay written affidavit true = false :=
  z_and_false_right _ (z_and_false_right _ (z_and_false_right _ rfl))

/-- **Form of the complaint (s. 34(2)):** an entertainable complaint is a written application by
the aggrieved person, supported by that person's affidavit, and is not anonymous or pseudonymous
— an oral complaint, or a written one without the affidavit, is not entertainable however
prompt. -/
theorem health_complaint_form {knowledgeDay filingDay : Nat} {written affidavit anon : Bool}
    (h : healthComplaintEntertainable knowledgeDay filingDay written affidavit anon = true) :
    written = true ∧ affidavit = true ∧ anon = false := by
  have hw := z_and_left (z_and_right h)
  have ha := z_and_left (z_and_right (z_and_right h))
  have hn := z_and_right (z_and_right (z_and_right h))
  cases anon
  · exact ⟨hw, ha, rfl⟩
  · exact Bool.noConfusion hn

def healthBudgetText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Sections 38(1) and 40(1)"
    pdfFile := healthPdf
    pdfPage := 21
    verbatim := "38. Budget.—(1) Within ninety days of its establishment, the Authority shall prepare and submit to the Board for its approval, a budget | it shall, not later than thirty days before the expiry of each financial year, submit to the Board for approval a budget for the next financial year | 40. Annual report, accounts and audit.—(1) Within ninety days from the end of each financial year, the Authority shall, in consultation with the Board, cause a report to be prepared" }

/-- Section 38(1): first budget within 90 days of the Authority's establishment. -/
def healthFirstBudgetDays : Nat := 90

/-- Section 38(1): later budgets not later than 30 days before the financial year expires. -/
def healthBudgetLeadDays : Nat := 30

/-- Section 40(1): annual report within 90 days from the end of the financial year. -/
def healthAnnualReportDays : Nat := 90

def healthAccountsText : StatutoryText :=
  { act := "Islamabad Healthcare Regulation Act, 2018 (XXIII of 2018)"
    citation := "Sections 40(6) and 46(2)"
    pdfFile := healthPdf
    pdfPage := 22
    verbatim := "(6) The Board shall, within one hundred and twenty days of the end of each financial year, together with the annual report of the Authority send a copy of the statement of accounts of the Authority certified by the auditors | the draft thereof shall be published in the official Gazette for eliciting public opinion thereon within a period of not less than fifteen days from the date of publication." }

/-- Section 40(6): certified accounts and auditors' report to the Federal Government within 120
days of the end of the financial year. -/
def healthAccountsDays : Nat := 120

/-- Section 46(2): minimum days for eliciting public opinion on draft rules. -/
def healthDraftRulesMinDays : Nat := 15

/-- **Year-end sequence:** the annual report (90 days) falls due 30 days before the certified
accounts (120 days), which must travel "together with the annual report". -/
theorem health_reporting_sequence :
    healthFirstBudgetDays = 90 ∧ healthBudgetLeadDays = 30 ∧ healthAnnualReportDays = 90 ∧
    healthAccountsDays = 120 ∧ healthDraftRulesMinDays = 15 ∧
    healthAnnualReportDays + 30 = healthAccountsDays := by
  decide +kernel

/-! ## 3. Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)

Verified against the official PDF (23 pages). Extends to the whole of the ICT (s. 1(2)).

The Act contains **no compounding provision** and one appeal clock (s. 33). Its Schedule-II
prescribes **fixed** rupee sums per provision (not "may extend to" ceilings).

Drafting anomalies in the PDF, recorded but not "corrected": s. 2(f) defines "Court" as
"established under section 34" (s. 34 is the wildlife check post; magistrates are in s. 32) and
s. 2(h) places the Fund in "section 11" (it is constituted by s. 10); s. 26(1) opens
"Notwithstanding anything contained in section 27"; s. 25(2) reads "imprisonment ... up to one
year, with fine in accordance with Schedule-II, or both" (no "or" before "with fine", unlike
sub-sections (3)–(6); the closing "or both" makes the disjunctive reading adopted below a
plausible construction, not a literal transcription); Schedule-II row 9 prints "Rs l0,000" with
a lower-case letter l (read as Rs. 10,000) and row 14 prints "Rs 5000"; **Schedule-II has no
row for s. 13(3)** (residing,
cultivating, polluting, hunting etc. in or around a wildlife sanctuary) or s. 14(2), although
s. 25(1) makes contraventions of ss. 12, 13 and 14 "punishable with fine in accordance with
Schedule-II".

**Scope notes.** The nine-member (5 + 4) Board is the composition as enacted: s. 3(5) empowers
the Federal Government to alter it "on need basis". The prohibitions modelled below are not
absolute: s. 12(4) applies "except as otherwise provided by this Act, rules and regulations",
and s. 16(1) "save as otherwise provided in this Act or the rules or regulations", with s. 16(2)
letting the Board permit killing and capturing by Gazette notification. Section 25(1) (fine only)
governs ss. 12–14; contraventions of ss. 16–21 fall under s. 25(2)–(6) (imprisonment, or the
Schedule-II fine, or both). -/

def wildBoardText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 3(1), (4), (5), (7)"
    pdfFile := wildPdf
    pdfPage := 6
    verbatim := "consisting of nine Board Member of which five shall be ex-officio and four non ex-officio Members, including a chairperson, as it may appoint. | (4) The Federal Government shall ensure the appointment of non ex-officio members of the Board within one hundred and twenty days from the date a vacancy arises on the Board. | (5) The Federal Government may alter the composition of the Board as provided in this section on need basis. | (7) Non ex-officio Board Members shall hold office for a term of three years and may be eligible for re-appointment for one further three year term subject to Federal Government’s approval" }

/-- Section 3(1): Board Members in total, **as enacted** (s. 3(5) lets the Federal Government
alter the composition of the Board "on need basis"). -/
def wildBoardMembers : Nat := 9

/-- Section 3(1)-(2): ex-officio Board Members, as enacted (alterable under s. 3(5)). -/
def wildBoardExOfficio : Nat := 5

/-- Section 3(1), (3): non ex-officio Board Members, as enacted (alterable under s. 3(5)). -/
def wildBoardNonExOfficio : Nat := 4

/-- Section 3(4): days from a vacancy within which a non ex-officio member is to be appointed. -/
def wildVacancyFillDays : Nat := 120

/-- Section 3(7): term of a non ex-officio member, in years. -/
def wildMemberTermYears : Nat := 3

/-- Section 3(7): number of further three-year terms ("one further three year term"). -/
def wildMemberFurtherTerms : Nat := 1

def wildMeetingText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Sections 3(7) proviso (c) and 4(2)-(4)"
    pdfFile := wildPdf
    pdfPage := 7
    verbatim := "(c) is absent from three consecutive meetings without leave of the Board. | (2) The Board shall meet as often as may be necessary for the performance of its functions not less than once in a quarter year. (3) The quorum for a meeting of the Board shall be four Board Members, including the Chair. (4) If the Chair is un-able to attend a meeting of the Board, the Board Members may elect one of the Members present to chair meeting of the Board." }

/-- Section 3(7) proviso (c): consecutive meetings missed without leave that end a non ex-officio
membership. -/
def wildDisqualifyingAbsences : Nat := 3

/-- Section 4(2): minimum Board meetings in each quarter year. -/
def wildMinMeetingsPerQuarter : Nat := 1

/-- Section 4(3): quorum of the Board, counted "including the Chair". -/
def wildBoardQuorum : Nat := 4

/-- Section 4(3)-(4): a meeting with `membersPresent` Board Members (the person presiding
included in the count) is quorate only if four are present **and** the Chair is among them
(`chairOrElectedPresiderPresent`). The flag is also satisfied, on the construction adopted here,
when the Chair is unable to attend and the members present have elected one of themselves to
chair under s. 4(4); s. 4(3) itself names only "the Chair". -/
def wildBoardQuorate (membersPresent : Nat) (chairOrElectedPresiderPresent : Bool) : Bool :=
  chairOrElectedPresiderPresent && decide (wildBoardQuorum ≤ membersPresent)

def wildConflictScopeText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 7"
    pdfFile := wildPdf
    pdfPage := 8
    verbatim := "This part shall have application to Board Members other than ex-officio Board Members." }

def wildConflictText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 8(3)"
    pdfFile := wildPdf
    pdfPage := 8
    verbatim := "(3) Upon disclosure of conflict of interest, the Board Member shall: (a) not take part nor be present in any deliberation or decision of the Board or a committee on any matter in which he has a conflict of interest; and (b) be dis-regarded for the purpose of constitution of a quorum of the Board or a committee in any meeting on any matter in which he has a conflict of interest." }

/-- Sections 4(3)-(4), 7 and 8(3)(b): quorum on a particular matter. `conflictedNonExOfficio` is
the number of members present who have disclosed a conflict of interest in that matter and are
therefore disregarded. Part III (ss. 7–8) applies only "to Board Members other than ex-officio
Board Members" (s. 7), so only **non ex-officio** members are counted in that argument; an
ex-officio member is never disregarded under s. 8(3)(b). The person presiding
(`chairOrElectedPresiderPresent`) must be the Chair or the member elected under s. 4(4), and must
not be one of the disregarded members. -/
def wildBoardQuorateOnMatter (membersPresent conflictedNonExOfficio : Nat)
    (chairOrElectedPresiderPresent : Bool) : Bool :=
  chairOrElectedPresiderPresent &&
    decide (wildBoardQuorum + conflictedNonExOfficio ≤ membersPresent)

/-- **Board arithmetic (composition as enacted, alterable under s. 3(5)):** nine members are five
ex-officio plus four non ex-officio; the quorum of four is less than half of the Board, so the
five ex-officio members alone can form a quorum when one of them presides; a non ex-officio
member can serve at most six years (3 + one further 3). "Not less than once in a quarter year"
(s. 4(2)) entails at least four meetings a year. -/
theorem wild_board_composition :
    wildBoardExOfficio + wildBoardNonExOfficio = wildBoardMembers ∧
    wildBoardQuorum = 4 ∧ 2 * wildBoardQuorum < wildBoardMembers ∧
    wildBoardQuorate wildBoardExOfficio true = true ∧
    wildMemberTermYears * (1 + wildMemberFurtherTerms) = 6 ∧
    wildVacancyFillDays = 120 ∧ wildDisqualifyingAbsences = 3 ∧
    wildMinMeetingsPerQuarter * 4 = 4 := by
  decide +kernel

theorem wild_quorum_boundary :
    wildBoardQuorate 3 true = false ∧ wildBoardQuorate 4 true = true ∧
    wildBoardQuorateOnMatter 5 2 true = false ∧ wildBoardQuorateOnMatter 6 2 true = true ∧
    wildBoardQuorateOnMatter 4 0 true = true := by
  decide +kernel

/-- **No quorum without the person presiding (s. 4(3)-(4)):** however many members attend — even
all nine — a meeting with neither the Chair nor a member elected to chair is not quorate, in
general or on any matter. -/
theorem wild_quorum_requires_presider (membersPresent conflicted : Nat) :
    wildBoardQuorate membersPresent false = false ∧
    wildBoardQuorateOnMatter membersPresent conflicted false = false :=
  ⟨rfl, rfl⟩

/-- **Conflicted members cannot make up the numbers (s. 8(3)(b)):** a meeting quorate on a matter
after disregarding conflicted non ex-officio members is a fortiori quorate in general, but not
conversely (five present with two conflicted is quorate generally and inquorate on that
matter). -/
theorem wild_conflicted_members_disregarded {membersPresent conflicted : Nat} {presider : Bool}
    (h : wildBoardQuorateOnMatter membersPresent conflicted presider = true) :
    wildBoardQuorate membersPresent presider = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (Nat.le_add_right wildBoardQuorum conflicted)
      (of_decide_eq_true (z_and_right h))))

/-- **Ex-officio members are never disregarded (s. 7):** when all five ex-officio members attend
and one of them presides, the meeting is quorate on every matter, however many conflicted
non ex-officio members are also in the room. -/
theorem wild_ex_officio_quorum_on_any_matter (conflictedNonExOfficio : Nat) :
    wildBoardQuorateOnMatter (wildBoardExOfficio + conflictedNonExOfficio)
      conflictedNonExOfficio true = true :=
  z_and_intro rfl
    (decide_eq_true (Nat.add_le_add_right (by decide : wildBoardQuorum ≤ wildBoardExOfficio)
      conflictedNonExOfficio))

def wildParkProhibitionsAText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 12(4), chapeau and (a)-(d)"
    pdfFile := wildPdf
    pdfPage := 10
    verbatim := "(4) Except as otherwise provided by this Act, rules and regulations made hereunder, the following acts shall be prohibited in a national park, namely: (a) hunting, shooting, trapping, killing, or capturing of any wild animal within a radius of two kilometers of its boundaries; | (c) introducing any exotic, alien or invasive species of wildlife; (d) firing any firearm or doing any other Act which may disturb any wild animal or interfere with its breeding place;" }

def wildParkProhibitionsBText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 12(4)(f)-(u)"
    pdfFile := wildPdf
    pdfPage := 11
    verbatim := "(g) polluting water flowing in or through it; (h) polluting or contaminating soil and ground-water in it; (i) littering and dumping of waste; (j) trespassing or pasturing cattle, or permitting cattle to trespass; (k) writing, inscribing, carving, disfiguring, defacing, painting, chalking or advertising; (l) use of vehicular transport, except on recognized roads and routes; (m) blowing of pressure horns within half kilometre of the park boundary; (n) play back music using mobile phones, audio players or any other audio-video equipment or making noise; (o) bringing in pets; (p) carrying any firearms; (q) carrying any incendiary material that can be used to light a fire; (r) kindling any fire or leaving any fire burning, in such manner as to endanger nature; (s) feeding any wild animals; (t) removal of dead leaves, humus and soil; and (u) quarrying stone or collecting any forest produce." }

/-- The twenty-one acts prohibited in a national park by s. 12(4), clauses (a) to (u), in order.
The prohibition is not absolute: the chapeau opens "Except as otherwise provided by this Act,
rules and regulations made hereunder". -/
inductive ParkClause where
  | huntingNearBoundary        -- (a)
  | damagingPlants             -- (b)
  | introducingExoticSpecies   -- (c)
  | firingOrDisturbingWildlife -- (d)
  | clearingLand               -- (e)
  | construction               -- (f)
  | pollutingWater             -- (g)
  | pollutingSoil              -- (h)
  | littering                  -- (i)
  | trespassOrPasturing        -- (j)
  | defacing                   -- (k)
  | offRoadVehicles            -- (l)
  | pressureHorns              -- (m)
  | musicOrNoise               -- (n)
  | bringingPets               -- (o)
  | carryingFirearms           -- (p)
  | carryingIncendiary         -- (q)
  | kindlingFire               -- (r)
  | feedingWildAnimals         -- (s)
  | removingLeavesHumusSoil    -- (t)
  | quarrying                  -- (u)
  deriving DecidableEq, Repr

/-- All s. 12(4) clauses, (a) to (u). -/
def parkClauses : List ParkClause :=
  [.huntingNearBoundary, .damagingPlants, .introducingExoticSpecies, .firingOrDisturbingWildlife,
   .clearingLand, .construction, .pollutingWater, .pollutingSoil, .littering,
   .trespassOrPasturing, .defacing, .offRoadVehicles, .pressureHorns, .musicOrNoise,
   .bringingPets, .carryingFirearms, .carryingIncendiary, .kindlingFire, .feedingWildAnimals,
   .removingLeavesHumusSoil, .quarrying]

/-- Section 12(4)(a): radius around a national park's boundaries, in metres, within which
hunting, shooting, trapping, killing or capturing a wild animal is prohibited ("two kilometers"). -/
def wildParkHuntingBanRadiusM : Nat := 2 * 1000

/-- Section 12(4)(m): distance from the park boundary, in metres, within which pressure horns
are prohibited ("half kilometre"). -/
def wildPressureHornRadiusM : Nat := 1000 / 2

def wildSanctuaryText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 13(3)"
    pdfFile := wildPdf
    pdfPage := 11
    verbatim := "cause any fire, or pollute water, in a wildlife sanctuary, or hunt, kill or capture any wild animal or fire any gun or other firearm within two kilometers of the boundaries thereof." }

/-- Section 13(3): distance from a wildlife sanctuary's boundaries, in metres, within which
hunting, killing, capturing or firing is prohibited. -/
def wildSanctuaryHuntingBanRadiusM : Nat := 2 * 1000

def wildBufferZoneText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 14(1), (3)"
    pdfFile := wildPdf
    pdfPage := 12
    verbatim := "(1) An area falling within 100 meters outside the boundary of a national park or a wildlife sanctuary will be considered a protected area buffer zone provided it is a state land or acquired for this purpose. | (3) No development shall take place in a buffer zone unless a No Objection Certificate is taken from the Board prior to the start of development." }

/-- Section 14(1): width of the buffer zone outside a protected area's boundary, in metres. -/
def wildBufferZoneWidthM : Nat := 100

/-- Section 14(1): a point `metresOutsideBoundary` outside a national park or sanctuary is in the
buffer zone when within 100 metres **and** on state land or land acquired for the purpose. -/
def wildInBufferZone (metresOutsideBoundary : Nat) (stateLandOrAcquired : Bool) : Bool :=
  decide (metresOutsideBoundary ≤ wildBufferZoneWidthM) && stateLandOrAcquired

/-- Section 14(3): development in a buffer zone requires the Board's prior No Objection
Certificate; outside a buffer zone s. 14(3) imposes no such requirement. -/
def wildDevelopmentPermitted (inBufferZone priorNoc : Bool) : Bool :=
  !inBufferZone || priorNoc

/-- Sections 12(4)(a) and 13(3): a point `metresOutsideBoundary` from a protected area lies
inside the two-kilometre hunting ban. -/
def wildWithinHuntingBan (metresOutsideBoundary : Nat) : Bool :=
  decide (metresOutsideBoundary ≤ wildParkHuntingBanRadiusM)

theorem wild_distances_exact :
    wildParkHuntingBanRadiusM = 2000 ∧ wildSanctuaryHuntingBanRadiusM = 2000 ∧
    wildPressureHornRadiusM = 500 ∧ wildBufferZoneWidthM = 100 ∧
    wildInBufferZone 100 true = true ∧ wildInBufferZone 101 true = false ∧
    wildInBufferZone 50 false = false ∧
    wildWithinHuntingBan 2000 = true ∧ wildWithinHuntingBan 2001 = false := by
  decide +kernel

/-- **The buffer zone is nested inside the hunting ban:** every buffer-zone point (within 100 m)
is within the two-kilometre no-hunting radius, which reaches twenty times further. -/
theorem wild_buffer_inside_hunting_ban {metres : Nat} {stateLand : Bool}
    (h : wildInBufferZone metres stateLand = true) : wildWithinHuntingBan metres = true :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_left h)) (by decide))

/-- **Private land is never buffer zone (s. 14(1) proviso),** so the NOC requirement of s. 14(3)
does not attach to it, however close to the boundary. -/
theorem wild_private_land_not_buffer (metres : Nat) (priorNoc : Bool) :
    wildInBufferZone metres false = false ∧
    wildDevelopmentPermitted (wildInBufferZone metres false) priorNoc = true :=
  ⟨z_and_false_right _ rfl,
   z_or_inl _ (congrArg (fun b => !b) (z_and_false_right _ (rfl : false = false)))⟩

def wildSurrenderText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 16(1)-(3)"
    pdfFile := wildPdf
    pdfPage := 12
    verbatim := "(1) Save as otherwise provided in this Act or the rules or regulations made hereunder, no person shall: (a) injure, hunt, kill or capture wild animals; (b) keep wild animals in captivity; (c) use hawks for hawking or dogs for coursing wild animals. (2) The Board may for public safety or protection of nature, by notification in the official Gazette, permit the killing and capturing of any wild animal by such person, at such place, and by such means as may be specified in the notification; | (3) A person who, on the coming into force of this Act, is in possession of a wild animal with or without permission shall surrender the same to the Board within three months of commencement of this Act, thereafter the Board shall forcefully seize the same." }

/-- Section 16(1)-(2): injuring, hunting, killing or capturing a wild animal, keeping one in
captivity, or hawking or coursing is prohibited **unless** the Act, the rules or the regulations
provide otherwise (`otherwiseProvidedByActRulesOrRegulations`), or — for killing and capturing
only — the Board has permitted it by Gazette notification under s. 16(2) and the act is within
the person, place and means specified (`withinBoardNotification`). -/
def wildAnimalActProhibited (otherwiseProvidedByActRulesOrRegulations
    killingOrCapturing withinBoardNotification : Bool) : Bool :=
  !otherwiseProvidedByActRulesOrRegulations && !(killingOrCapturing && withinBoardNotification)

/-- **The s. 16 prohibition has statutory exceptions:** an act covered by a Board notification
under s. 16(2) is not prohibited if it is a killing or capturing, but the notification power does
not reach keeping in captivity, hawking or coursing; absent any exception the act is prohibited. -/
theorem wild_animal_prohibition_exceptions :
    wildAnimalActProhibited false true false = true ∧
    wildAnimalActProhibited false true true = false ∧
    wildAnimalActProhibited false false true = true ∧
    wildAnimalActProhibited true false false = false := by
  decide +kernel

/-- Section 16(3): months from commencement to surrender a wild animal already in possession. -/
def wildSurrenderMonths : Nat := 3

def wildTransitionText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Sections 17(5) and 18(2) proviso"
    pdfFile := wildPdf
    pdfPage := 13
    verbatim := "shall obtain a license under this Act within three months of coming into force of this Act | shall, within three months of the coming into effect of this Act, apply to the Board for a certificate of lawful possession." }

/-- Section 17(5): months from commencement for existing facilities to obtain a licence. -/
def wildExistingLicenceMonths : Nat := 3

/-- Section 18(2) proviso: months from commencement to apply for a certificate of lawful
possession of a trophy or meat. -/
def wildLawfulPossessionMonths : Nat := 3

def wildTransitText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 22(c)"
    pdfFile := wildPdf
    pdfPage := 14
    verbatim := "or does not remain at such precincts, except in a customs warehouse, for more than 48 hours." }

/-- Section 22(c): longest stay at the railway-station or airport precincts, in hours, outside a
customs warehouse, for the transit exemption. -/
def wildTransitMaxHours : Nat := 48

/-- Section 22(c) (time limb only): a stay of `hoursAtPrecincts` hours keeps the transit
exemption if it does not exceed 48 hours, or is in a customs warehouse. -/
def wildTransitStayWithinLimit (hoursAtPrecincts : Nat) (inCustomsWarehouse : Bool) : Bool :=
  inCustomsWarehouse || decide (hoursAtPrecincts ≤ wildTransitMaxHours)

/-- **One three-month transition for everything, and a 48-hour transit limit.** -/
theorem wild_transition_and_transit :
    wildSurrenderMonths = 3 ∧ wildExistingLicenceMonths = 3 ∧ wildLawfulPossessionMonths = 3 ∧
    wildTransitMaxHours = 2 * 24 ∧
    wildTransitStayWithinLimit 48 false = true ∧ wildTransitStayWithinLimit 49 false = false ∧
    wildTransitStayWithinLimit 500 true = true := by
  decide +kernel

def wildScheduleIIPageAText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Schedule II, rows 1-15"
    pdfFile := wildPdf
    pdfPage := 22
    verbatim := "Schedule II Under section 25 Sr.No. Section Penalty 1. 12(4)(a) Rs 1,000,000 2. 12(4)(b) Rs 100,000 3. 12(4)(c) Rs 100,000 4. 12(4)(d) Rs 100,000 5. 12(4)(e) Rs 100,000 6. 12(4)(f) Rs 1,000,000 7. 12(4)(g) Rs 100,000 8. 12(4)(h) Rs 100,000 9. 12(4)(i) Rs | 10. 12(4)(j) Rs 10,000 11. 12(4)(k) Rs 10,000 12. 12(4)(l) Rs 50,000 13. 12(4)(m) Rs 10,000 14. 12(4)(n) Rs 5000 15. 12(4)(o) Rs 5,000" }

def wildScheduleIIPageBText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Schedule II, rows 16-29"
    pdfFile := wildPdf
    pdfPage := 23
    verbatim := "16. 12(4)(p) Rs 100,000 17. 12(4)(q) Rs 10,000 18. 12(4)(r) Rs 1,000,000 19. 12(4)(s) Rs 10,000 20. 12(4)(t) Rs 10,000 21. 12(4)(u) Rs 1,000,000 22. 13(2) Rs 10,000 23. 14(3) Rs 1,000,000 24. 16 Rs 1,000,000 25. 17 Rs 1,000,000 26. 18 Rs 50,000 27. 19 Rs 1,000,000 28. 20 Rs 1,000,000 29. 21 Rs 1,000,000" }

/-- Schedule-II rows 1–21: the fixed penalty, in rupees, for each s. 12(4) clause. Row 9 (clause
(i), littering) is printed "Rs l0,000" with a lower-case letter l for the digit 1 and is read as
Rs. 10,000. The verbatim quote above stops at "Rs" for that row for a mechanical reason: the
quote verifier's footnote-marker normalizer deletes a run of digits that directly follows a
letter (its rule for superscripts such as "resolution1"), which turns the PDF's "l0,000" into
"l,000" on the PDF side only, so the token exactly as printed can never match. Row 14 (clause
(n)) is printed "Rs 5000". -/
def parkClauseFineRs : ParkClause → Nat
  | .huntingNearBoundary        => 1000000
  | .damagingPlants             => 100000
  | .introducingExoticSpecies   => 100000
  | .firingOrDisturbingWildlife => 100000
  | .clearingLand               => 100000
  | .construction               => 1000000
  | .pollutingWater             => 100000
  | .pollutingSoil              => 100000
  | .littering                  => 10000
  | .trespassOrPasturing        => 10000
  | .defacing                   => 10000
  | .offRoadVehicles            => 50000
  | .pressureHorns              => 10000
  | .musicOrNoise               => 5000
  | .bringingPets               => 5000
  | .carryingFirearms           => 100000
  | .carryingIncendiary         => 10000
  | .kindlingFire               => 1000000
  | .feedingWildAnimals         => 10000
  | .removingLeavesHumusSoil    => 10000
  | .quarrying                  => 1000000

/-- The provisions whose contravention s. 25(1)–(6) sends to Schedule-II for the fine: ss. 12–14
under s. 25(1) (fine only) and ss. 16–21 under s. 25(2)–(6) (imprisonment, or the fine, or
both). -/
inductive WildProvision where
  | park (clause : ParkClause)   -- s. 12(4)(a)-(u)
  | sanctuaryEntry               -- s. 13(2)
  | sanctuaryConduct             -- s. 13(3)
  | bufferZoneDevelopment        -- s. 14(3)
  | wildAnimalProhibitions       -- s. 16
  | licences                     -- s. 17
  | lawfulPossession             -- s. 18
  | transferOfTrophyOrMeat       -- s. 19
  | importRestriction            -- s. 20
  | exportRestriction            -- s. 21
  deriving DecidableEq, Repr

/-- Schedule-II, all 29 rows: the fixed penalty for a provision, or `none` where the Schedule has
no row (s. 13(3)). -/
def scheduleIIFineRs : WildProvision → Option Nat
  | .park clause            => some (parkClauseFineRs clause)
  | .sanctuaryEntry         => some 10000
  | .sanctuaryConduct       => none
  | .bufferZoneDevelopment  => some 1000000
  | .wildAnimalProhibitions => some 1000000
  | .licences               => some 1000000
  | .lawfulPossession       => some 50000
  | .transferOfTrophyOrMeat => some 1000000
  | .importRestriction      => some 1000000
  | .exportRestriction      => some 1000000

/-- **Schedule-II distribution for the 21 national-park clauses:** four at Rs. 1,000,000
((a) hunting, (f) construction, (r) fire, (u) quarrying), seven at Rs. 100,000, one at Rs. 50,000,
seven at Rs. 10,000 and two at Rs. 5,000. -/
theorem wild_schedule_park_distribution :
    parkClauses.length = 21 ∧
    (parkClauses.filter (fun c => decide (parkClauseFineRs c = 1000000))).length = 4 ∧
    (parkClauses.filter (fun c => decide (parkClauseFineRs c = 100000))).length = 7 ∧
    (parkClauses.filter (fun c => decide (parkClauseFineRs c = 50000))).length = 1 ∧
    (parkClauses.filter (fun c => decide (parkClauseFineRs c = 10000))).length = 7 ∧
    (parkClauses.filter (fun c => decide (parkClauseFineRs c = 5000))).length = 2 ∧
    (parkClauses.map parkClauseFineRs).foldl (· + ·) 0 = 4830000 := by
  decide +kernel

/-- **Every national-park penalty lies between Rs. 5,000 and Rs. 1,000,000** — a 200-fold spread. -/
theorem wild_schedule_park_bounds (c : ParkClause) :
    5000 ≤ parkClauseFineRs c ∧ parkClauseFineRs c ≤ 1000000 := by
  cases c <;> decide

/-- `parkClauses` lists every clause. -/
theorem wild_park_clauses_complete (c : ParkClause) : parkClauses.contains c = true := by
  cases c <;> decide

theorem wild_schedule_other_rows :
    scheduleIIFineRs .sanctuaryEntry = some 10000 ∧
    scheduleIIFineRs .bufferZoneDevelopment = some 1000000 ∧
    scheduleIIFineRs .wildAnimalProhibitions = some 1000000 ∧
    scheduleIIFineRs .licences = some 1000000 ∧
    scheduleIIFineRs .lawfulPossession = some 50000 ∧
    scheduleIIFineRs .transferOfTrophyOrMeat = some 1000000 ∧
    scheduleIIFineRs .importRestriction = some 1000000 ∧
    scheduleIIFineRs .exportRestriction = some 1000000 := by
  decide +kernel

def wildParkPenaltyText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 25(1)"
    pdfFile := wildPdf
    pdfPage := 14
    verbatim := "(1) Any person who contravenes or attempts to contravene or abets in the contravention of, section 12,13,14, shall be punishable with fine in accordance with Schedule-II." }

/-- Section 25(1) is confined to "section 12,13,14": the national-park, wildlife-sanctuary and
buffer-zone provisions. -/
def wildIsProtectedAreaProvision : WildProvision → Bool
  | .park _                => true
  | .sanctuaryEntry        => true
  | .sanctuaryConduct      => true
  | .bufferZoneDevelopment => true
  | .wildAnimalProhibitions => false
  | .licences               => false
  | .lawfulPossession       => false
  | .transferOfTrophyOrMeat => false
  | .importRestriction      => false
  | .exportRestriction      => false

/-- Section 25(1): contraventions of **ss. 12, 13 and 14 only** are punishable with fine only —
the sum fixed by Schedule-II, where the Schedule has a row. For a contravention of ss. 16–21 the
result is `none`: those are not fine-only offences but are sentenced under s. 25(2)–(6)
(`wildImprisonmentCeilingMonths`, `wildSentenceLawful`), where the Schedule-II sum is one
alternative alongside imprisonment. -/
def wildProtectedAreaFineRs (p : WildProvision) : Option Nat :=
  if wildIsProtectedAreaProvision p then scheduleIIFineRs p else none

def wildOffencePenaltyText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 25(2), (5), (6), (7)"
    pdfFile := wildPdf
    pdfPage := 15
    verbatim := "punishable with imprisonment fora term which may extend up to one year, with fine in accordance with Schedule-II, or both. | (5) Any person who, in violation of section 16, uses, attempts to use or abets in using hawks for hawking or dogs for coursing wild animals shall be punishable with imprisonment for a term which may extend up to six months, or with fine in accordance with Schedule-II, or both; | (6) Any person who contravenes or attempts to contravene or abets in the contravention of, section 17, 18, 19, 20, 21 shall be punishable with imprisonment for a term which may extend up to one year, or with fine in accordance with Schedule-II, or both; | such contravention shall be punishable with a fine which may extend up to one hundred thousand rupees." }

/-- Section 25(2)-(4), (6): maximum imprisonment, in months, for killing, hunting, capturing,
injuring or keeping a wild animal (s. 16) and for contravening ss. 17–21. -/
def wildOffenceMaxMonths : Nat := 12

/-- Section 25(5): maximum imprisonment, in months, for hawking or coursing wild animals. -/
def wildHawkingMaxMonths : Nat := 6

/-- Section 25(7): fine ceiling where the Act provides no specific penalty. -/
def wildResidualFineMaxRs : Nat := 100000

/-- Section 25(1)-(6): the imprisonment ceiling, in months, for contravening a provision — `none`
for ss. 12–14 (s. 25(1) provides a fine only), six months for hawking or coursing in violation of
s. 16 (s. 25(5); `hawkingOrCoursing`), and one year for every other violation of s. 16
(s. 25(2)–(4)) and for ss. 17–21 (s. 25(6)). -/
def wildImprisonmentCeilingMonths (p : WildProvision) (hawkingOrCoursing : Bool) : Option Nat :=
  if wildIsProtectedAreaProvision p then none
  else match p, hawkingOrCoursing with
    | .wildAnimalProhibitions, true => some wildHawkingMaxMonths
    | _, _ => some wildOffenceMaxMonths

/-- Section 25(2)-(6): imprisonment up to `maxMonths`, or the fine "in accordance with
Schedule-II", or both. On the literal Schedule the fine is the fixed sum `scheduledFineRs`, so a
sentence is some punishment, a term within the ceiling, and either no fine or exactly the
scheduled fine.

For s. 25(2) (killing, hunting or capturing) this three-way alternative is a **construction**:
the sub-section prints "imprisonment ... up to one year, with fine in accordance with
Schedule-II, or both", without the "or" that sub-sections (3)–(6) place before "with fine". The
closing "or both" presupposes alternatives and supports the disjunctive reading used here, but
the text also bears a reading in which the fine accompanies the imprisonment; this check does not
settle that question. -/
def wildSentenceLawful (maxMonths scheduledFineRs months fineRs : Nat) : Bool :=
  (decide (0 < months) || decide (0 < fineRs)) &&
    (decide (months ≤ maxMonths) && (decide (fineRs = 0) || decide (fineRs = scheduledFineRs)))

/-- **Hunting a wild animal (ss. 16, 25(2), Schedule-II row 24):** up to one year, the fixed
Rs. 1,000,000 fine, or both; thirteen months is too long, and — on the literal Schedule — a
fine of Rs. 500,000 is not "in accordance with Schedule-II". Hawking carries half the term. (The
fine-only and imprisonment-only conjuncts rest, for s. 25(2), on the disjunctive reading of its
missing "or" explained at `wildSentenceLawful`; for s. 25(3)–(6) the "or" is printed.) -/
theorem wild_offence_sentences :
    wildOffenceMaxMonths = 12 ∧ wildHawkingMaxMonths * 2 = wildOffenceMaxMonths ∧
    wildSentenceLawful wildOffenceMaxMonths 1000000 12 1000000 = true ∧
    wildSentenceLawful wildOffenceMaxMonths 1000000 0 1000000 = true ∧
    wildSentenceLawful wildOffenceMaxMonths 1000000 12 0 = true ∧
    wildSentenceLawful wildOffenceMaxMonths 1000000 13 0 = false ∧
    wildSentenceLawful wildOffenceMaxMonths 1000000 0 500000 = false ∧
    wildSentenceLawful wildOffenceMaxMonths 1000000 0 0 = false ∧
    wildSentenceLawful wildHawkingMaxMonths 1000000 6 0 = true ∧
    wildSentenceLawful wildHawkingMaxMonths 1000000 7 0 = false := by
  decide +kernel

/-- **Section 25(1) is not the penalty for ss. 16–21.** Unlawful export (s. 21) has a Schedule-II
row (Rs. 1,000,000) but is not a fine-only protected-area offence: it is sentenced under
s. 25(6) with imprisonment up to one year, or that fine, or both. The same holds for every
provision outside ss. 12–14, and wherever s. 25(1) does fix a fine it is the Schedule-II sum. -/
theorem wild_fine_only_confined_to_protected_areas :
    wildProtectedAreaFineRs .exportRestriction = none ∧
    scheduleIIFineRs .exportRestriction = some 1000000 ∧
    wildImprisonmentCeilingMonths .exportRestriction false = some 12 ∧
    wildSentenceLawful wildOffenceMaxMonths 1000000 12 1000000 = true ∧
    wildImprisonmentCeilingMonths .wildAnimalProhibitions true = some 6 ∧
    wildImprisonmentCeilingMonths .wildAnimalProhibitions false = some 12 ∧
    wildImprisonmentCeilingMonths (.park .huntingNearBoundary) false = none ∧
    wildImprisonmentCeilingMonths .bufferZoneDevelopment false = none := by
  decide +kernel

/-- **Exactly one regime per provision (s. 25(1) against s. 25(2)–(6)):** a provision is either a
protected-area provision with no imprisonment, or a ss. 16–21 provision with no s. 25(1)
fine-only penalty and an imprisonment ceiling of at most one year. -/
theorem wild_penalty_regimes_exclusive (p : WildProvision) (hawking : Bool) :
    (wildIsProtectedAreaProvision p = true ∧ wildProtectedAreaFineRs p = scheduleIIFineRs p ∧
      wildImprisonmentCeilingMonths p hawking = none) ∨
    (wildIsProtectedAreaProvision p = false ∧ wildProtectedAreaFineRs p = none ∧
      (wildImprisonmentCeilingMonths p hawking = some 12 ∨
        wildImprisonmentCeilingMonths p hawking = some 6)) := by
  cases p <;> cases hawking <;> first
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩
    | exact Or.inr ⟨rfl, rfl, Or.inr rfl⟩

/-- **Schedule-II is silent on s. 13(3).** Hunting within two kilometres of a national park is
row 1 (Rs. 1,000,000) and merely entering a sanctuary is row 22 (Rs. 10,000), but the sanctuary
conduct prohibited by s. 13(3) has no row. If s. 25(7) ("no specific penalty is provided")
governs, its ceiling of Rs. 100,000 is one-tenth of the national-park hunting penalty. (Hunting
a wild animal anywhere remains separately punishable under ss. 16 and 25(2).) -/
theorem wild_schedule_silent_on_sanctuary_conduct :
    scheduleIIFineRs .sanctuaryConduct = none ∧
    wildProtectedAreaFineRs (.park .huntingNearBoundary) = some 1000000 ∧
    scheduleIIFineRs .sanctuaryEntry = some 10000 ∧
    wildResidualFineMaxRs * 10 = 1000000 := by
  decide +kernel

/-- **Every Schedule-II sum is at most Rs. 1,000,000**, the figure shared by ten of its 29
rows. -/
theorem wild_schedule_maximum (p : WildProvision) (fine : Nat)
    (h : scheduleIIFineRs p = some fine) : fine ≤ 1000000 := by
  cases p with
  | park c =>
    have hc : parkClauseFineRs c = fine := Option.some.inj h
    exact hc ▸ (wild_schedule_park_bounds c).2
  | sanctuaryConduct => exact Option.noConfusion h
  | sanctuaryEntry => exact (Option.some.inj h) ▸ (by decide)
  | bufferZoneDevelopment => exact (Option.some.inj h) ▸ (by decide)
  | wildAnimalProhibitions => exact (Option.some.inj h) ▸ (by decide)
  | licences => exact (Option.some.inj h) ▸ (by decide)
  | lawfulPossession => exact (Option.some.inj h) ▸ (by decide)
  | transferOfTrophyOrMeat => exact (Option.some.inj h) ▸ (by decide)
  | importRestriction => exact (Option.some.inj h) ▸ (by decide)
  | exportRestriction => exact (Option.some.inj h) ▸ (by decide)

def wildAppealText : StatutoryText :=
  { act := "Islamabad Nature Conservation and Wildlife Management Act, 2024 (XVI of 2024)"
    citation := "Section 33"
    pdfFile := wildPdf
    pdfPage := 16
    verbatim := "may, within thirty days of communication of such order or sentence, prefer an appeal to the Court of Session." }

/-- Section 33: appeal to the Court of Session within 30 days of communication of the
Magistrate's final order or sentence. -/
def wildAppealDays : Nat := 30

/-- Section 33: an appeal filed on `filingDay` against an order communicated on
`communicationDay` is timely. -/
def wildAppealTimely (communicationDay filingDay : Nat) : Bool :=
  timelyAfter communicationDay filingDay wildAppealDays

theorem wild_appeal_boundary (communicationDay : Nat) :
    wildAppealTimely communicationDay (communicationDay + 30) = true ∧
    wildAppealTimely communicationDay (communicationDay + 30 + 1) = false :=
  ⟨(timelyAfter_boundary communicationDay 30).2.1, (timelyAfter_boundary communicationDay 30).2.2⟩

/-! ## 4. Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)

Verified against the official PDF (18 pages; the contents page and several page headers print
the title as "Food Safety, 2021" and "Page 18 of 18"). Extends to the whole of the ICT and comes
into force on a date notified by the Government (s. 1(2)-(3)).

Drafting anomalies in the PDF, recorded but not "corrected": s. 29(4) makes "the offences under
sections 22 and 24" non-bailable, although s. 22 is the repeat-offender rule and s. 24 is
forfeiture (neither creates an offence); the Explanation defining "Company" is printed under
s. 23 (compensation) and s. 25(2) trails off into a fragment of it; s. 2(xxxi) writes "(CPS)" for
sanitary and phytosanitary conditions; s. 22(1)(a) doubles the *previous* punishment on a second
conviction, which can exceed the ceiling of the offence, while s. 22(1)(b) awards only the
"maximum punishment for the offence" (plus a business ban) on a further conviction. -/

def foodBoardPageAText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 3(2)(a)-(e)"
    pdfFile := foodPdf
    pdfPage := 7
    verbatim := "(2) The Food Authority shall consist of a Board comprising a Chairperson and following Members, namely:— (a) Chief Commissioner ICT. Chairperson (b) Representative of the Ministry of Health Regulation not below BPS-19. Member (c) Representative of the Ministry of Interior not below BPS-19. Member (d) Representative of the Government, Food Security not below BPS-19. Member (e) Two members of the National Assembly of the ICT to be nominated by the Government. Member" }

/-- Section 3(2)(a)-(e): Board seats, clause by clause (clause (e) carries two seats). -/
def foodBoardSeatsAtoE : List Nat := [1, 1, 1, 1, 2]

def foodBoardPageBText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 3(2)(f)-(i), (5), (9), (11)"
    pdfFile := foodPdf
    pdfPage := 8
    verbatim := "(f) Two food technologists or scientists to be nominated by the Government. Member (g) one representative of the Chambers of Commerce and Industry to be nominated by the Government. Member (h) one representative of Industry to be nominated by the Government. Member (i) one representative of Food Operator to be nominated by the Government. Member-cum-Secretary | (5) The Board may, with the prior approval of the Chairperson, co-opt any other person as a member. | (9) The Board shall meet at least thrice in a year. | (11) The quorum for a meeting shall be one third of the total members, the fraction being counted as one." }

/-- Section 3(2)(f)-(i): Board seats, clause by clause (clause (f) carries two seats). -/
def foodBoardSeatsFtoI : List Nat := [2, 1, 1, 1]

/-- Section 3(2): members of the Board named in the Act (before any co-option under s. 3(5)). -/
def foodBoardNamedMembers : Nat :=
  (foodBoardSeatsAtoE ++ foodBoardSeatsFtoI).foldl (· + ·) 0

/-- Section 3(9): minimum Board meetings in a year. -/
def foodMinMeetingsPerYear : Nat := 3

/-- Section 3(11): quorum is "one third of the total members, the fraction being counted as one"
— one-third rounded **up**. -/
def foodBoardQuorum (totalMembers : Nat) : Nat :=
  (totalMembers + 2) / 3

/-- Section 3(11): a meeting of a Board of `totalMembers` with `membersPresent` is quorate. -/
def foodBoardQuorate (totalMembers membersPresent : Nat) : Bool :=
  decide (foodBoardQuorum totalMembers ≤ membersPresent)

/-- **Eleven named members; quorum four.** One-third of eleven is 3⅔, and the fraction counts as
one. -/
theorem food_board_composition :
    foodBoardNamedMembers = 11 ∧ foodBoardQuorum foodBoardNamedMembers = 4 ∧
    foodBoardQuorate 11 3 = false ∧ foodBoardQuorate 11 4 = true ∧
    foodMinMeetingsPerYear = 3 := by
  decide +kernel

/-- **"The fraction being counted as one" is the ceiling of one-third:** for every Board size up
to 60, three times the quorum covers the whole membership, and the quorum is the least such
number (three times one fewer falls short). -/
theorem food_quorum_is_ceiling_of_one_third :
    ∀ n, n < 61 → n ≤ 3 * foodBoardQuorum n ∧ 3 * foodBoardQuorum n < n + 3 := by
  decide +kernel

/-- **Co-option moves the quorum (s. 3(5)):** one co-opted member (12 in all) leaves it at four;
a second (13) raises it to five. -/
theorem food_quorum_after_cooption :
    foodBoardQuorum 12 = 4 ∧ foodBoardQuorum 13 = 5 ∧ foodBoardQuorum 15 = 5 := by
  decide +kernel

def foodSeizureText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 7(3), (5)"
    pdfFile := foodPdf
    pdfPage := 10
    verbatim := "(3) A person claiming back anything seized under sub-section (1) may, within seven days of the seizure, apply to the Court and the Court may confirm such seizure, wholly or in part, or may order that it be restored to the claimant. | (5) If an application is not made within seven days under sub-section (3), the food, apparatus or utensil seized, shall be forfeited to the Food Authority." }

/-- Section 7(3): days from seizure within which the claimant may apply to the Court. -/
def foodSeizureClaimDays : Nat := 7

/-- Section 7(3): a claim filed on `claimDay` for things seized on `seizureDay` is in time. -/
def foodSeizureClaimTimely (seizureDay claimDay : Nat) : Bool :=
  timelyAfter seizureDay claimDay foodSeizureClaimDays

/-- Section 7(5): absent a timely application the seized food, apparatus or utensil is forfeited
to the Food Authority. -/
def foodSeizureForfeitedWithoutCourt (applicationMadeInTime : Bool) : Bool :=
  !applicationMadeInTime

theorem food_seizure_boundary (seizureDay : Nat) :
    foodSeizureClaimTimely seizureDay (seizureDay + 7) = true ∧
    foodSeizureClaimTimely seizureDay (seizureDay + 7 + 1) = false ∧
    foodSeizureForfeitedWithoutCourt false = true :=
  ⟨(timelyAfter_boundary seizureDay 7).2.1, (timelyAfter_boundary seizureDay 7).2.2, rfl⟩

def foodSellingText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 11"
    pdfFile := foodPdf
    pdfPage := 11
    verbatim := "11. Selling food against the law.—Any person who sells or offers for sale any adulterated food or food which is not in compliance with the provisions of this Act or the rules, shall be punished with imprisonment for a term which may extend to six months or fine which may extend to one million rupees or with both." }

/-- Section 11: selling adulterated or non-compliant food — up to six months, or fine up to
Rs. 1,000,000, or both. -/
def foodSellingAgainstLawBand : OrBothBand :=
  { maxMonths := 6, maxFineRs := 1000000 }

def foodSubstandardText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 12"
    pdfFile := foodPdf
    pdfPage := 11
    verbatim := "12. Substandard or misbranded food.— Any person who manufactures for sale, stores, sells, distributes any food which is substandard or is misbranded, shall be punished with imprisonment for a term which may extend to six months or fine which may extend to one million rupees or with both." }

/-- Section 12: substandard or misbranded food — up to six months, or fine up to Rs. 1,000,000,
or both. -/
def foodSubstandardOrMisbrandedBand : OrBothBand :=
  { maxMonths := 6, maxFineRs := 1000000 }

def foodUnsafeText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 13(a)-(c)"
    pdfFile := foodPdf
    pdfPage := 11
    verbatim := "(a) where the unsafe food does not result in injury to any person, to imprisonment for a term which may extend to six months or fine which may extend to one million rupees or with both; (b) where such unsafe food results in injury to any person, to imprisonment for a term which may extend to three years or fine which may extend to one million rupees or with both; and (c) where such unsafe food results in death of a person, to imprisonment for life or fine which may extend to five million rupees, but not less than three million, or with both." }

/-- Section 13(a): unsafe food, no injury — up to six months, or fine up to Rs. 1,000,000, or
both. -/
def foodUnsafeNoInjuryBand : OrBothBand :=
  { maxMonths := 6, maxFineRs := 1000000 }

/-- Section 13(b): unsafe food causing injury — up to three years, or fine up to Rs. 1,000,000,
or both. -/
def foodUnsafeInjuryBand : OrBothBand :=
  { maxMonths := 3 * 12, maxFineRs := 1000000 }

/-- Section 13(c): fine floor where unsafe food causes death ("not less than three million"). -/
def foodUnsafeDeathFineMinRs : Nat := 3000000

/-- Section 13(c): fine ceiling where unsafe food causes death. -/
def foodUnsafeDeathFineMaxRs : Nat := 5000000

/-- Section 13(c): "imprisonment for life or fine [between Rs. 3,000,000 and Rs. 5,000,000] or
with both". A sentence is life imprisonment alone, or a fine within the band (with or without
life imprisonment). The only custodial sentence the clause names is imprisonment for life. -/
def foodUnsafeDeathSentenceLawful (lifeImprisonment : Bool) (fineRs : Nat) : Bool :=
  (lifeImprisonment && decide (fineRs = 0)) ||
    inRange foodUnsafeDeathFineMinRs foodUnsafeDeathFineMaxRs fineRs

def foodUnhygienicText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 14"
    pdfFile := foodPdf
    pdfPage := 11
    verbatim := "under un-hygienic or unsanitary conditions, shall be punished with imprisonment for a term which may extend to six months or fine which may extend to half a million rupees or with both." }

/-- Section 14: unhygienic or unsanitary conditions — up to six months, or fine up to
Rs. 500,000 ("half a million"), or both. -/
def foodUnhygienicBand : OrBothBand :=
  { maxMonths := 6, maxFineRs := 1000000 / 2 }

def foodResidualText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 15"
    pdfFile := foodPdf
    pdfPage := 12
    verbatim := "for which no specific penalty has been provided, shall be punished with imprisonment for a term which may extend to one year or fine which may extend to half a million rupees or with both." }

/-- Section 15: contravention with no specific penalty — up to one year, or fine up to
Rs. 500,000, or both. -/
def foodResidualBand : OrBothBand :=
  { maxMonths := 12, maxFineRs := 500000 }

def foodFalseInformationText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 16"
    pdfFile := foodPdf
    pdfPage := 12
    verbatim := "provides any information or produces any document or article of food that is false or misleading, shall be punished with imprisonment for a term which may extend to six months or fine which may extend to half a million rupees or with both." }

/-- Section 16: false information — up to six months, or fine up to Rs. 500,000, or both. -/
def foodFalseInformationBand : OrBothBand :=
  { maxMonths := 6, maxFineRs := 500000 }

def foodObstructionText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 17(1)"
    pdfFile := foodPdf
    pdfPage := 12
    verbatim := "17. Obstructing the food safety officer.— (1) Any person who obstructs or impedes any food safety officer or any other authorized officer in the course of performing his duty under the Act or the rules made there under, shall be punished with imprisonment for a term which may extend to six months or fine which may extend to half a million rupees or with both." }

/-- Section 17(1) (and s. 17(2), interference with seized things): up to six months, or fine up
to Rs. 500,000, or both. -/
def foodObstructionBand : OrBothBand :=
  { maxMonths := 6, maxFineRs := 500000 }

def foodUnlicensedText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 18"
    pdfFile := foodPdf
    pdfPage := 12
    verbatim := "18. Business without license.— If any food business operator who manufacturers, sells, stores or distributes any article of food without the prescribed license, shall be punished with imprisonment for a term which may extend to six months or fine which may extend to half a million rupees or with both." }

/-- Section 18: food business without licence — up to six months, or fine up to Rs. 500,000, or
both. -/
def foodUnlicensedBand : OrBothBand :=
  { maxMonths := 6, maxFineRs := 500000 }

def foodFalseAdvertisementText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 19(1)"
    pdfFile := foodPdf
    pdfPage := 12
    verbatim := "origin, age or effects of any food or of any ingredient or constituent of the food, shall be punished with imprisonment for a term which may extend to one year or fine which may extend to two million rupees or with both." }

/-- Section 19(1) (and s. 19(2), anonymous advertisement): up to one year, or fine up to
Rs. 2,000,000, or both. -/
def foodFalseAdvertisementBand : OrBothBand :=
  { maxMonths := 12, maxFineRs := 2000000 }

def foodNonCompliantLabelText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 20(1)"
    pdfFile := foodPdf
    pdfPage := 12
    verbatim := "comply with the prescribed standards, shall be punished with imprisonment for a term which may extend to three years or fine which may extend to one million rupees or with both." }

/-- Section 20(1): preparing, packaging or labelling food not complying with prescribed
standards — up to three years, or fine up to Rs. 1,000,000, or both. -/
def foodNonCompliantLabelBand : OrBothBand :=
  { maxMonths := 3 * 12, maxFineRs := 1000000 }

def foodFalseLabelText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 20(2)"
    pdfFile := foodPdf
    pdfPage := 13
    verbatim := "(2) Any person who labels any food in a manner that is false, misleading or deceptive with regard to its character, nature, value, substance, quality or composition, shall be punished with imprisonment for a term which may extend to one year or fine which may extend to one million rupees or with both." }

/-- Section 20(2): false, misleading or deceptive labelling — up to one year, or fine up to
Rs. 1,000,000, or both. -/
def foodFalseLabelBand : OrBothBand :=
  { maxMonths := 12, maxFineRs := 1000000 }

def foodDirectionsText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 21"
    pdfFile := foodPdf
    pdfPage := 13
    verbatim := "21. Failure to comply with the directions.— If any person, without any reasonable ground, fails to comply with any order or notice issued or any directions given, under this Act or the rules made thereunder, shall be punished with imprisonment for a term which may extend to one year or fine which may extend to half a million rupees or with both." }

/-- Section 21: failure to comply with directions — up to one year, or fine up to Rs. 500,000,
or both. -/
def foodDirectionsBand : OrBothBand :=
  { maxMonths := 12, maxFineRs := 500000 }

/-- **The thirteen term-and-fine bands of ss. 11–21, exactly as enacted** (months, rupees). -/
theorem food_offence_bands_exact :
    foodSellingAgainstLawBand = ⟨6, 1000000⟩ ∧
    foodSubstandardOrMisbrandedBand = ⟨6, 1000000⟩ ∧
    foodUnsafeNoInjuryBand = ⟨6, 1000000⟩ ∧
    foodUnsafeInjuryBand = ⟨36, 1000000⟩ ∧
    foodUnhygienicBand = ⟨6, 500000⟩ ∧
    foodResidualBand = ⟨12, 500000⟩ ∧
    foodFalseInformationBand = ⟨6, 500000⟩ ∧
    foodObstructionBand = ⟨6, 500000⟩ ∧
    foodUnlicensedBand = ⟨6, 500000⟩ ∧
    foodFalseAdvertisementBand = ⟨12, 2000000⟩ ∧
    foodNonCompliantLabelBand = ⟨36, 1000000⟩ ∧
    foodFalseLabelBand = ⟨12, 1000000⟩ ∧
    foodDirectionsBand = ⟨12, 500000⟩ := by
  decide +kernel

/-- **Unsafe-food ladder (s. 13):** injury multiplies the maximum term by six (6 → 36 months) but
leaves the fine ceiling at Rs. 1,000,000; only death moves the fine, to a Rs. 3–5 million band
whose floor alone is three times the lower tiers' ceiling. -/
theorem food_unsafe_ladder :
    foodUnsafeInjuryBand.maxMonths = 6 * foodUnsafeNoInjuryBand.maxMonths ∧
    foodUnsafeInjuryBand.maxFineRs = foodUnsafeNoInjuryBand.maxFineRs ∧
    foodUnsafeDeathFineMinRs = 3 * foodUnsafeInjuryBand.maxFineRs ∧
    foodUnsafeDeathFineMaxRs = 5 * foodUnsafeInjuryBand.maxFineRs := by
  decide +kernel

/-- **Death from unsafe food (s. 13(c)):** life imprisonment alone, a fine of Rs. 3–5 million
alone, or both; a fine of Rs. 2,999,999 or Rs. 5,000,001 is outside the band even alongside life
imprisonment, and no punishment at all is not a sentence. -/
theorem food_unsafe_death_sentences :
    foodUnsafeDeathSentenceLawful true 0 = true ∧
    foodUnsafeDeathSentenceLawful false 3000000 = true ∧
    foodUnsafeDeathSentenceLawful true 5000000 = true ∧
    foodUnsafeDeathSentenceLawful false 2999999 = false ∧
    foodUnsafeDeathSentenceLawful true 2999999 = false ∧
    foodUnsafeDeathSentenceLawful true 5000001 = false ∧
    foodUnsafeDeathSentenceLawful false 0 = false := by
  decide +kernel

/-- **Mandatory minimum fine without imprisonment:** a death-case sentence that does not include
life imprisonment carries a fine of at least Rs. 3,000,000 and at most Rs. 5,000,000. -/
theorem food_unsafe_death_fine_floor {fineRs : Nat}
    (h : foodUnsafeDeathSentenceLawful false fineRs = true) :
    3000000 ≤ fineRs ∧ fineRs ≤ 5000000 :=
  inRange_sound h

/-- **Labelling outranks unsafe food without injury:** packaging food that merely fails the
prescribed standards (s. 20(1), three years) carries six times the maximum term of selling
unsafe food that injures no one (s. 13(a), six months), and false advertising (s. 19) carries
the highest ordinary fine ceiling, double that of unsafe food. -/
theorem food_band_comparisons :
    foodNonCompliantLabelBand.maxMonths = 6 * foodUnsafeNoInjuryBand.maxMonths ∧
    foodFalseAdvertisementBand.maxFineRs = 2 * foodUnsafeInjuryBand.maxFineRs ∧
    foodUnlicensedBand.maxFineRs * 2 = foodSubstandardOrMisbrandedBand.maxFineRs ∧
    foodUnhygienicBand = foodUnlicensedBand := by
  decide +kernel

def foodRepeatOffenceText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 22"
    pdfFile := foodPdf
    pdfPage := 13
    verbatim := "is subsequently convicted of the same offence, shall be liable to— (a) the double of the punishment which he had already received as previous conviction; and (b) on further commission of offence under the Act or the rules made there under, be banned to carry on the food business in addition to the award of maximum punishment for the offence. (2) The licence of such food operator shall be cancelled." }

/-- Section 22(1)(a): on a second conviction for the same offence, "the double of the punishment
which he had already received" — applied here to both the term and the fine previously imposed. -/
def foodSecondConvictionPunishment (previousMonths previousFineRs : Nat) : Nat × Nat :=
  (2 * previousMonths, 2 * previousFineRs)

/-- Section 22(1)(b): on a further conviction, the maximum punishment for the offence (months,
rupees) together with a ban on carrying on the food business. -/
def foodFurtherConvictionPunishment (band : OrBothBand) : Nat × Nat × Bool :=
  (band.maxMonths, band.maxFineRs, true)

/-- **Doubling can overshoot the offence's own ceiling.** A first sentence at the s. 12 ceiling
(six months and Rs. 1,000,000) doubles to twelve months and Rs. 2,000,000 on a second conviction
— outside the s. 12 band — while the *third* conviction attracts only the "maximum punishment
for the offence" (six months, Rs. 1,000,000) plus the business ban. The text does not resolve
the tension. -/
theorem food_repeat_doubling_overshoots :
    foodSecondConvictionPunishment 6 1000000 = (12, 2000000) ∧
    foodSubstandardOrMisbrandedBand.admits 12 2000000 = false ∧
    foodFurtherConvictionPunishment foodSubstandardOrMisbrandedBand = (6, 1000000, true) ∧
    foodSecondConvictionPunishment 3 250000 = (6, 500000) ∧
    foodSubstandardOrMisbrandedBand.admits 6 500000 = true := by
  decide +kernel

def foodCompensationText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 23(1)"
    pdfFile := foodPdf
    pdfPage := 13
    verbatim := "may direct the food operator to pay compensation to the consumer or the legal heirs of the consumer, as the case may be, an amount which is— (a) not less than one million rupees in case of death; and (b) not exceeding half a million rupees in case of injury." }

/-- Section 23(1)(a): compensation floor in case of death. -/
def foodDeathCompensationMinRs : Nat := 1000000

/-- Section 23(1)(b): compensation ceiling in case of injury ("half a million"). -/
def foodInjuryCompensationMaxRs : Nat := 500000

/-- Section 23(1): a compensation direction of `amountRs` is within the clause — a floor with no
ceiling for death (`death = true`), a ceiling with no floor for injury. -/
def foodCompensationWithinClause : Bool → Nat → Bool
  | true, amountRs => decide (foodDeathCompensationMinRs ≤ amountRs)
  | false, amountRs => decide (amountRs ≤ foodInjuryCompensationMaxRs)

/-- **Asymmetric compensation (s. 23(1)):** every death award permitted by clause (a) strictly
exceeds every injury award permitted by clause (b) — the gap between the injury ceiling and the
death floor is Rs. 500,000. -/
theorem food_compensation_death_exceeds_injury {deathRs injuryRs : Nat}
    (hd : foodCompensationWithinClause true deathRs = true)
    (hi : foodCompensationWithinClause false injuryRs = true) : injuryRs < deathRs :=
  Nat.lt_of_le_of_lt (of_decide_eq_true hi)
    (Nat.lt_of_lt_of_le (by decide) (of_decide_eq_true hd))

theorem food_compensation_boundaries :
    foodCompensationWithinClause true 1000000 = true ∧
    foodCompensationWithinClause true 999999 = false ∧
    foodCompensationWithinClause true 50000000 = true ∧
    foodCompensationWithinClause false 500000 = true ∧
    foodCompensationWithinClause false 500001 = false ∧
    foodDeathCompensationMinRs = 2 * foodInjuryCompensationMaxRs := by
  decide +kernel

def foodAuthorityActionText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 27(1)(d), (2)-(4)"
    pdfFile := foodPdf
    pdfPage := 14
    verbatim := "(d) impose fine on the food operator which may extend to one million rupees; or | (2) If the Food Authority cancels the licence or imposes fine on a food operator, the food operator may, within fifteen days of the communication of the order, prefer an appeal against such order to such Appellate Authority as may be prescribed. (3) The Food Authority or the Appellate Authority shall not pass any order relating to suspension or cancellation of the licence or imposition of fine without providing an opportunity of hearing to the food operator. (4) An order of suspension of a licence under this section shall not be passed for a period exceeding seven days at a time and, unless sooner withdrawn or the licence is cancelled, and shall cease to have effect on the expiry of the thirtieth day from the date of first such order." }

/-- Section 27(1)(d): ceiling of the fine the Food Authority itself may impose. -/
def foodAuthorityFineMaxRs : Nat := 1000000

/-- Section 27(2): days from communication of a cancellation or fine order to appeal. -/
def foodAuthorityAppealDays : Nat := 15

/-- Section 27(2): an appeal filed on `filingDay` against an order communicated on
`communicationDay` is timely. -/
def foodAuthorityAppealTimely (communicationDay filingDay : Nat) : Bool :=
  timelyAfter communicationDay filingDay foodAuthorityAppealDays

/-- Section 27(4): longest single suspension order, in days ("seven days at a time"). -/
def foodSuspensionOrderMaxDays : Nat := 7

/-- Section 27(4): suspension ceases on the expiry of this day from the date of the first order. -/
def foodSuspensionLastDay : Nat := 30

/-- Section 27(4), **duration limb only**: a single suspension order for `days` days does not
exceed "seven days at a time". -/
def foodSuspensionOrderDurationWithinLimit (days : Nat) : Bool :=
  decide (0 < days) && decide (days ≤ foodSuspensionOrderMaxDays)

/-- Section 27(3)-(4): a single suspension order for `days` days is within power only if the
food operator was first given an opportunity of hearing (s. 27(3): no order "relating to
suspension or cancellation of the licence or imposition of fine" without one) **and** the order
is within the seven-day limit. -/
def foodSuspensionOrderValid (priorHearingProvided : Bool) (days : Nat) : Bool :=
  priorHearingProvided && foodSuspensionOrderDurationWithinLimit days

/-- Section 27(1)(d), (3): a fine of `fineRs` imposed by the Food Authority is within power only
after an opportunity of hearing and up to the ceiling. -/
def foodAuthorityFineLawful (priorHearingProvided : Bool) (fineRs : Nat) : Bool :=
  priorHearingProvided && decide (fineRs ≤ foodAuthorityFineMaxRs)

/-- Section 27(4): a suspension can still be in effect on day `dayFromFirstOrder`. -/
def foodSuspensionCanSubsist (dayFromFirstOrder : Nat) : Bool :=
  decide (dayFromFirstOrder ≤ foodSuspensionLastDay)

/-- **Suspension arithmetic (s. 27(3)-(4)):** after a hearing, an order may run for one to seven
days; four successive seven-day orders reach only day 28, so keeping a licence suspended to the
thirtieth day takes at least five orders; nothing survives day 30. The Authority's own fine
ceiling equals the highest of the ordinary court fines for unsafe, substandard and mislabelled
food. -/
theorem food_authority_action_rules :
    foodAuthorityFineMaxRs = 1000000 ∧
    foodAuthorityFineMaxRs = foodSubstandardOrMisbrandedBand.maxFineRs ∧
    foodSuspensionOrderValid true 7 = true ∧ foodSuspensionOrderValid true 8 = false ∧
    foodSuspensionOrderValid true 0 = false ∧
    foodSuspensionOrderDurationWithinLimit 7 = true ∧
    foodAuthorityFineLawful true 1000000 = true ∧ foodAuthorityFineLawful true 1000001 = false ∧
    4 * foodSuspensionOrderMaxDays < foodSuspensionLastDay ∧
    foodSuspensionLastDay ≤ 5 * foodSuspensionOrderMaxDays ∧
    foodSuspensionCanSubsist 30 = true ∧ foodSuspensionCanSubsist 31 = false := by
  decide +kernel

/-- **Hearing first (s. 27(3)):** without a prior opportunity of hearing no suspension order,
however short, and no fine, however small, is within the Food Authority's power — a seven-day
duration alone does not validate the order. -/
theorem food_order_requires_hearing (days fineRs : Nat) :
    foodSuspensionOrderValid false days = false ∧
    foodAuthorityFineLawful false fineRs = false :=
  ⟨rfl, rfl⟩

def foodProcedureText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Sections 29(4), 30, 31(1), 33(3), 34"
    pdfFile := foodPdf
    pdfPage := 15
    verbatim := "(4) The offences under sections 22 and 24 of the Act shall be non-bailable. | made there under shall be filed within one year of the commission of the offence. | and impose punishment of imprisonment for a term not exceeding six months, fine or both. | (3) The Authority may distribute ten percent of the fine to its officers as will be prescribed in the rules. | may, within thirty days from the date of communication of the order, file an appeal against the final order of the Food Tribunal" }

/-- Section 29(4): the sections whose "offences" are declared non-bailable, as printed. -/
def foodNonBailableSections : List Nat := [22, 24]

/-- Section 30: prosecution to be filed within this many years of the commission of the offence. -/
def foodProsecutionLimitYears : Nat := 1

/-- Section 31(1): longest imprisonment a Food Tribunal may impose on summary trial, in months. -/
def foodSummaryTrialMaxMonths : Nat := 6

/-- Section 31(1): the full term of a band can be imposed on summary trial. -/
def foodBandWithinSummaryPower (band : OrBothBand) : Bool :=
  decide (band.maxMonths ≤ foodSummaryTrialMaxMonths)

/-- Section 33(3): percentage of a fine the Authority may distribute to its officers. -/
def foodOfficersSharePercent : Nat := 10

/-- Section 33(3): officers' share of a fine of `fineRs` rupees (rounded down). -/
def foodOfficersShareRs (fineRs : Nat) : Nat :=
  fineRs * foodOfficersSharePercent / 100

/-- Section 34: days from communication of the Tribunal's final order to appeal. -/
def foodTribunalAppealDays : Nat := 30

/-- Section 34: an appeal filed on `filingDay` against a Tribunal order communicated on
`communicationDay` is timely. -/
def foodTribunalAppealTimely (communicationDay filingDay : Nat) : Bool :=
  timelyAfter communicationDay filingDay foodTribunalAppealDays

/-- **Summary trial covers seven of the thirteen bands in full.** The six-month summary ceiling
(s. 31(1)) equals the maximum term for ss. 11, 12, 13(a), 14, 16, 17 and 18; for ss. 13(b), 15,
19, 20(1), 20(2) and 21 a Tribunal trying the case summarily cannot reach the statutory maximum. -/
theorem food_summary_trial_reach :
    ([foodSellingAgainstLawBand, foodSubstandardOrMisbrandedBand, foodUnsafeNoInjuryBand,
      foodUnhygienicBand, foodFalseInformationBand, foodObstructionBand,
      foodUnlicensedBand].all foodBandWithinSummaryPower) = true ∧
    ([foodUnsafeInjuryBand, foodResidualBand, foodFalseAdvertisementBand,
      foodNonCompliantLabelBand, foodFalseLabelBand,
      foodDirectionsBand].any foodBandWithinSummaryPower) = false := by
  decide +kernel

/-- **Two appeal clocks:** fifteen days against the Authority's own cancellation or fine
(s. 27(2)), thirty days against the Tribunal's final order (s. 34), each from communication. -/
theorem food_appeal_boundaries (day : Nat) :
    foodAuthorityAppealTimely day (day + 15) = true ∧
    foodAuthorityAppealTimely day (day + 15 + 1) = false ∧
    foodTribunalAppealTimely day (day + 30) = true ∧
    foodTribunalAppealTimely day (day + 30 + 1) = false ∧
    foodTribunalAppealDays = 2 * foodAuthorityAppealDays :=
  ⟨(timelyAfter_boundary day 15).2.1, (timelyAfter_boundary day 15).2.2,
   (timelyAfter_boundary day 30).2.1, (timelyAfter_boundary day 30).2.2, rfl⟩

theorem food_procedure_numbers :
    foodNonBailableSections = [22, 24] ∧ foodProsecutionLimitYears = 1 ∧
    foodSummaryTrialMaxMonths = 6 ∧ foodOfficersSharePercent = 10 ∧
    foodOfficersShareRs 1000000 = 100000 ∧ foodOfficersShareRs 5000000 = 500000 ∧
    foodOfficersShareRs 999 = 99 := by
  decide +kernel

def foodAnnualReportText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 43(1), (3)"
    pdfFile := foodPdf
    pdfPage := 17
    verbatim := "43. Annual report.— (1) The Food Authority shall, within three months of the close of a financial year, submit to the Government an annual performance report. | (3) The Government shall, within two months of receiving the report from the Food Authority, lay the report in both Houses of the Parliament (Majlis-e-Shoora)." }

/-- Section 43(1): months from the close of the financial year to submit the annual report. -/
def foodAnnualReportMonths : Nat := 3

/-- Section 43(3): months for the Government to lay the report before Parliament, counted from
the Government's **receipt** of the report (not from the Authority's dispatch of it). -/
def foodReportLayingMonths : Nat := 2

def foodDifficultiesText : StatutoryText :=
  { act := "Islamabad Capital Territory Food Safety Act, 2021 (L of 2021)"
    citation := "Section 47"
    pdfFile := foodPdf
    pdfPage := 18
    verbatim := "within period of two years after coming into force of this Act." }

/-- Section 47: the removal-of-difficulties power lasts two years from commencement. -/
def foodDifficultiesYears : Nat := 2

/-- **Reporting chain:** three months to submit (s. 43(1)) and two months from receipt to lay
(s. 43(3)). The sum of five months is an end-to-end ceiling from the close of the financial year
**only on the assumption that the Government receives the report on the day the Authority
submits it**: the laying clock starts at receipt, so any interval between submission and receipt
is added to the five months. The removal-of-difficulties power sunsets after two years. -/
theorem food_reporting_chain :
    foodAnnualReportMonths = 3 ∧ foodReportLayingMonths = 2 ∧
    foodAnnualReportMonths + foodReportLayingMonths = 5 ∧ foodDifficultiesYears = 2 := by
  decide +kernel

/-! ## 5. Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021
(XXV of 2021)

Verified against the official PDF (16 pages), which incorporates the substitutions made by Act
No. XXXIII of 2026 (s. 6(1)-(2): two-year certificate validity; s. 9(3): "Urdu or English"; an
omission in s. 15(4)). Extends to the "territories of the Islamabad Capital" (s. 1(2)).

The Act creates **no Commission, board or quorum**: the regulator is a "charities registration
authority ... headed by a director" (s. 3) and the appellate authority is the Chief
Commissioner, ICT, sitting alone (s. 16).

Drafting anomalies in the PDF, recorded but not "corrected": "appellate authority" and
"appellant authority" are used interchangeably; s. 13 attaches the consequences of dissolution or
de-registration to "section 10 or 11" (voluntary dissolution is s. 12); s. 18(3) states a fixed
"one year imprisonment or fine of two million Rupees or both" (no "up to"), unlike s. 20(1)(c);
s. 20(1)(b) and Schedule-II cite the Pakistan Penal Code as "Act V of 1860"; s. 12(4) caps the
delay in deciding a dissolution application at 90 days beyond the original 180 without stating
the consequence of exceeding the cap. -/

def charityAppealForwardingText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 4(g)"
    pdfFile := charityPdf
    pdfPage := 5
    verbatim := "(g) place all the appeals filed against the decisions of the registration authority before the appellant authority within thirty days of the receipt of any such appeal." }

/-- Section 4(g): days within which the registration authority places an appeal before the
appellate authority. -/
def charityAppealForwardingDays : Nat := 30

def charityNameText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 5(7)(b), (8)"
    pdfFile := charityPdf
    pdfPage := 6
    verbatim := "(b) if the registration authority so directs, within thirty days of the receipt of such direction, change its name with the approval of the registration authority. | may prefer an appeal to the appellate authority within sixty days of receipt of such decision and the decision thereon of the appellant authority shall be final." }

/-- Section 5(7)(b): days from receipt of the direction to change a contravening name. -/
def charityNameChangeDays : Nat := 30

/-- Section 5(8): days from receipt of a name decision to appeal. -/
def charityNameAppealDays : Nat := 60

def charityRegistrationDecisionText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 5(9)-(12)"
    pdfFile := charityPdf
    pdfPage := 6
    verbatim := "(9) The registration authority shall, within ninety days from the receipt of the application for registration, issue a certificate of registration or intimate to the charity or organization applying for registration of the deficiencies in the application | it shall within thirty days redress the deficiencies and resubmit its application, without the payment of fresh registration fee. (11) Where the specified time of thirty days elapsed as per sub-section (10), fresh application alongwith prescribed fee for registration shall have to be submitted by the intending charity or organization. | recorded in writing within ninety days, the application shall be deemed to have been accepted and a certificate of registration shall be issued to the charity or organization." }

/-- Section 5(9): days from receipt of the application for the authority to register, intimate
deficiencies, or reject with written reasons. -/
def charityRegistrationDecisionDays : Nat := 90

/-- Section 5(10): days to cure intimated deficiencies and resubmit without a fresh fee. -/
def charityDeficiencyCureDays : Nat := 30

/-- Section 5(10)-(11): a resubmission `daysTaken` days after the intimation needs no fresh fee
only within thirty days; after that a fresh application with the prescribed fee is required. -/
def charityResubmissionWithoutFreshFee (daysTaken : Nat) : Bool :=
  withinClock daysTaken charityDeficiencyCureDays

/-- Section 5(12): if the authority has intimated neither a flaw nor a reasoned rejection within
ninety days, the application is deemed accepted once those ninety days have run. -/
def charityDeemedRegistered (authorityIntimatedWithinClock : Bool) (daysSinceApplication : Nat) :
    Bool :=
  !authorityIntimatedWithinClock && decide (charityRegistrationDecisionDays < daysSinceApplication)

/-- **Silence registers the charity (s. 5(12)):** on day 91 of unbroken silence the application
is deemed accepted; on day 90 the authority can still act; and an authority that intimated a
flaw or rejection in time is never caught by the deeming rule. -/
theorem charity_deemed_registration :
    charityDeemedRegistered false 90 = false ∧ charityDeemedRegistered false 91 = true ∧
    charityDeemedRegistered true 91 = false ∧ charityDeemedRegistered true 1000 = false := by
  decide +kernel

theorem charity_cure_window :
    charityResubmissionWithoutFreshFee 30 = true ∧
    charityResubmissionWithoutFreshFee 31 = false := by
  decide +kernel

def charityRejectionAppealText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 5(13)"
    pdfFile := charityPdf
    pdfPage := 7
    verbatim := "(13) In the event of rejection of the application for registration, an appeal may be preferred to the appellant authority within thirty days of the receipt of the orders of rejection and the appellant authority shall decide the appeal within sixty days and the decision of which shall be final." }

/-- Section 5(13): days from receipt of the rejection order to appeal. -/
def charityRejectionAppealDays : Nat := 30

/-- Section 5(13): days within which the appellate authority decides a rejection appeal. -/
def charityRejectionAppealDecisionDays : Nat := 60

def charityValidityText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 6(1)-(2) (as substituted by Act XXXIII of 2026)"
    pdfFile := charityPdf
    pdfPage := 7
    verbatim := "(1) A certificate of registration issued by the registration authority shall be valid for two years from the date of issuance which shall be renewable after every two years on submission of annual progress reports, audited accounts, application form, fee and such other documents as may be prescribed. | (2) Application for renewal of certificate shall have to be submitted to the registration authority thirty days in advance of completion of preceding two years of registration of the charity concerned." }

/-- Section 6(1): validity of a certificate of registration, in years. -/
def charityCertificateValidityYears : Nat := 2

/-- Section 6(2): days before the two years complete by which renewal must be applied for. -/
def charityRenewalLeadDays : Nat := 30

/-- Section 6(2): a renewal application made on `applicationDay` is at least thirty days in
advance of the completion day `completionDay` of the current two years. -/
def charityRenewalApplicationTimely (completionDay applicationDay : Nat) : Bool :=
  decide (applicationDay + charityRenewalLeadDays ≤ completionDay)

/-- **Renewal lead time (s. 6(2)):** applying exactly thirty days ahead is in time; any
application less than thirty days ahead is late. -/
theorem charity_renewal_lead (applicationDay : Nat) :
    charityRenewalApplicationTimely (applicationDay + 30) applicationDay = true ∧
    ∀ completionDay, completionDay < applicationDay + 30 →
      charityRenewalApplicationTimely completionDay applicationDay = false :=
  ⟨decide_eq_true (Nat.le_refl (applicationDay + 30)),
   fun _ h => decide_eq_false (Nat.not_le_of_gt h)⟩

def charityLapseText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 15(3)-(4)"
    pdfFile := charityPdf
    pdfPage := 11
    verbatim := "provided a one month notice is served to such a charity to provide it an opportunity to produce documentary evidence of its existence for the purpose for which it was created. | renewal certificate as required under section 6 shall deem to be considered an unregistered and illegal entity and its name from the register shall be removed." }

/-- Section 15(3): notice, in months, before a defunct charity is removed from the register. -/
def charityRemovalNoticeMonths : Nat := 1

/-- Section 15(4), **lapse limb only**: a charity "which does not obtain its renewal certificate
as required under section 6" is deemed an unregistered and illegal entity. The rule bites only
once a renewal is due (`renewalDue`: the two years of the current certificate have run, s. 6(1));
a newly registered charity whose initial certificate is still unexpired has no renewal
certificate and needs none. The check says nothing about de-registration (s. 11), dissolution
(s. 12) or removal under s. 15(3). -/
def charityTreatedAsRegistered (renewalDue renewalCertificateObtained : Bool) : Bool :=
  !renewalDue || renewalCertificateObtained

def charityCharterText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Sections 7(c) and 8(1)"
    pdfFile := charityPdf
    pdfPage := 7
    verbatim := "(c) names and addresses of the initial three signatories of the charter | 8. Amendments in the charter of a registered charity. —(1) No amendment in the charter of a registered charity shall be valid unless it has been approved by two-third majority of its general body members and thereafter by the registration authority" }

/-- Section 7(c): initial signatories of the charter. -/
def charityInitialSignatories : Nat := 3

/-- Section 8(1): a charter amendment is valid only when approved by a two-third majority of the
general body members (`votesFor` of `generalBodyMembers`, of whom there must be at least one) and
**thereafter** by the registration authority (`authorityApprovedThereafter`: the authority's
approval follows the members' vote, the amendment being forwarded to it for that purpose; an
approval given before the vote does not satisfy the flag). -/
def charityAmendmentValid (votesFor generalBodyMembers : Nat)
    (authorityApprovedThereafter : Bool) : Bool :=
  decide (0 < generalBodyMembers) && (decide (votesFor ≤ generalBodyMembers) &&
    (atLeastFraction 2 3 votesFor generalBodyMembers && authorityApprovedThereafter))

/-- **Two keys for a charter amendment:** two-thirds of the general body *and*, thereafter, the
registration authority. Six of nine and seven of ten carry; five of nine and six of ten do not;
no majority, however large, dispenses with the authority's approval; and a general body of no
members approves nothing (zero votes of zero members is not a two-third majority). -/
theorem charity_amendment_two_thirds :
    charityAmendmentValid 6 9 true = true ∧ charityAmendmentValid 5 9 true = false ∧
    charityAmendmentValid 7 10 true = true ∧ charityAmendmentValid 6 10 true = false ∧
    charityAmendmentValid 9 9 false = false ∧ charityAmendmentValid 0 0 true = false ∧
    charityInitialSignatories = 3 := by
  decide +kernel

theorem charity_amendment_needs_authority {votesFor members : Nat} {approved : Bool}
    (h : charityAmendmentValid votesFor members approved = true) :
    approved = true ∧ 0 < members ∧ 2 * members ≤ 3 * votesFor :=
  ⟨z_and_right (z_and_right (z_and_right h)), of_decide_eq_true (z_and_left h),
   (atLeastFraction_sound (z_and_left (z_and_right (z_and_right h)))).2⟩

def charityAmendmentAppealText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Sections 8(5) and 9(1)(f)"
    pdfFile := charityPdf
    pdfPage := 8
    verbatim := "may be preferred to the appellate authority within thirty days of the receipt of the order of the registration authority | (f) have its own web-site within ninety days from the date of issuance of registration certificate to be linked with database of charities of the registration authority. | details of the projects undertaken by the charity during the preceding three years of reporting and list of its funding partners." }

/-- Section 8(5): days from receipt of an order disapproving a change of purposes to appeal. -/
def charityAmendmentAppealDays : Nat := 30

/-- Section 9(1)(f): days from issuance of the certificate to have a website. -/
def charityWebsiteDays : Nat := 90

/-- Section 9(1)(f): years of project history the website must show. -/
def charityWebsiteProjectYears : Nat := 3

def charityDisclosureFineText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 9(4)"
    pdfFile := charityPdf
    pdfPage := 9
    verbatim := "in which the fact that the charity is a registered body is not stated as required by that sub-section, shall be liable to a fine not exceeding one hundred thousand Rupees." }

/-- Section 9(4): fine ceiling for issuing a document that omits the registered-charity
statement. -/
def charityDisclosureFineMaxRs : Nat := 100000

def charitySuspensionText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 10(2), (4)"
    pdfFile := charityPdf
    pdfPage := 9
    verbatim := "shall appoint an administrator or a caretaker body consisting of not more than five persons, two from the government and three from the general body of the charity, who shall not be eligible for any appointment in the governing body for the next term. | (4) The governing body against which an order of suspension or dissolution is made under sub-section (1) may make appeal to the appellate authority against such order, which shall have the power to make such orders as to the re-instatement of the executive body within thirty days from the date of receipt of such appeal and the decision of the appellant authority shall be final." }

/-- Section 10(2): maximum size of a caretaker body. -/
def charityCaretakerMaxPersons : Nat := 5

/-- Section 10(2): caretaker members from the government. -/
def charityCaretakerFromGovernment : Nat := 2

/-- Section 10(2): caretaker members from the charity's general body. -/
def charityCaretakerFromGeneralBody : Nat := 3

/-- Section 10(4): days from receipt of the appeal for the appellate authority's order on
re-instatement of a suspended or dissolved governing body. This is a **decision** clock: s. 10(4)
says the governing body "may make appeal" without fixing any period within which the appeal must
be filed (contrast s. 11(2), "within thirty days of the receipt of the order"). -/
def charitySuspensionAppealDecisionDays : Nat := 30

/-- **Caretaker body:** two government plus three general-body members exhaust the cap of five,
so a full caretaker body has a general-body majority. -/
theorem charity_caretaker_composition :
    charityCaretakerFromGovernment + charityCaretakerFromGeneralBody = charityCaretakerMaxPersons ∧
    charityCaretakerFromGovernment < charityCaretakerFromGeneralBody := by
  decide +kernel

def charityDeregistrationAppealText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 11(2)"
    pdfFile := charityPdf
    pdfPage := 9
    verbatim := "may make an appeal to the appellate authority within thirty days of the receipt of the order, which shall have the power to make such orders as to the re-instatement or endorsement of the decision of registration authority as it may think fit within ninety days from the date of receipt of such appeal" }

/-- Section 11(2): days from receipt of a de-registration order to appeal. -/
def charityDeregistrationAppealDays : Nat := 30

/-- Section 11(2): days from receipt of the appeal for the appellate authority's order. -/
def charityDeregistrationAppealDecisionDays : Nat := 90

def charityDissolutionText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 12(2), (4), (5)"
    pdfFile := charityPdf
    pdfPage := 10
    verbatim := "(2) If it is proposed to dissolve any registered charity, not less than three-fifths of its executive body members may apply to the registration authority | (4) In the event of a delay of more than one hundred and eighty days in the determination of the application for de-registration moved by a charity, the application shall be deemed to have been accepted unless reasons for the delay are recorded in writing by the registration authority. Such delay shall in no case be more than ninety days beyond the specified original period of one hundred and eighty days. | registration authority may be preferred within thirty days of receipt of the order to the appellate authority" }

/-- Section 12(2): a dissolution application needs not less than three-fifths of the executive
body members. -/
def charityDissolutionApplicationValid (applicants executiveBodyMembers : Nat) : Bool :=
  decide (applicants ≤ executiveBodyMembers) && atLeastFraction 3 5 applicants executiveBodyMembers

/-- Section 12(4): days allowed for determining a dissolution application. -/
def charityDissolutionDecisionDays : Nat := 180

/-- Section 12(4): the delay may "in no case" run more than this many days beyond the 180. -/
def charityDissolutionMaxExtraDays : Nat := 90

/-- Section 12(4), first sentence: after more than 180 days the application is deemed accepted
unless the authority has recorded reasons for the delay in writing. -/
def charityDissolutionDeemedAccepted (daysPending : Nat) (delayReasonsRecorded : Bool) : Bool :=
  decide (charityDissolutionDecisionDays < daysPending) && !delayReasonsRecorded

/-- Section 12(4), second sentence: the authority is within the statutory time while the
application is not more than 180 days old, or — with recorded reasons — not more than 90 days
beyond that. (The sub-section does not state the consequence of exceeding 270 days with reasons
recorded, and none is modelled.) -/
def charityDissolutionDelayWithinStatute (daysPending : Nat) (delayReasonsRecorded : Bool) :
    Bool :=
  decide (daysPending ≤ charityDissolutionDecisionDays) ||
    (delayReasonsRecorded &&
      decide (daysPending ≤ charityDissolutionDecisionDays + charityDissolutionMaxExtraDays))

/-- Section 12(5): days from receipt of the dissolution order (or refusal) to appeal. -/
def charityDissolutionAppealDays : Nat := 30

/-- **Three-fifths of the executive body:** six of ten and five of seven may apply; five of ten
and four of seven may not; three of five is exactly enough. -/
theorem charity_dissolution_three_fifths :
    charityDissolutionApplicationValid 6 10 = true ∧
    charityDissolutionApplicationValid 5 10 = false ∧
    charityDissolutionApplicationValid 5 7 = true ∧
    charityDissolutionApplicationValid 4 7 = false ∧
    charityDissolutionApplicationValid 3 5 = true ∧
    charityDissolutionApplicationValid 2 5 = false := by
  decide +kernel

/-- **Dissolution clock (s. 12(4)):** day 180 is in time; on day 181 an unexplained delay means
deemed acceptance, while recorded reasons buy at most ninety more days (to day 270); day 271 is
outside the statute even with reasons. -/
theorem charity_dissolution_delay :
    charityDissolutionDeemedAccepted 180 false = false ∧
    charityDissolutionDeemedAccepted 181 false = true ∧
    charityDissolutionDeemedAccepted 181 true = false ∧
    charityDissolutionDelayWithinStatute 180 false = true ∧
    charityDissolutionDelayWithinStatute 181 false = false ∧
    charityDissolutionDelayWithinStatute 270 true = true ∧
    charityDissolutionDelayWithinStatute 271 true = false ∧
    charityDissolutionDecisionDays + charityDissolutionMaxExtraDays = 270 := by
  decide +kernel

/-- **Unexplained delay is always deemed acceptance, never "within the statute":** the two
predicates cannot both hold when no reasons are recorded. -/
theorem charity_dissolution_unexplained_delay {daysPending : Nat}
    (h : charityDissolutionDeemedAccepted daysPending false = true) :
    charityDissolutionDelayWithinStatute daysPending false = false :=
  z_or_false (decide_eq_false (Nat.not_le_of_gt (of_decide_eq_true (z_and_left h)))) rfl

def charityAuditTriggerText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 17(1), (3)"
    pdfFile := charityPdf
    pdfPage := 11
    verbatim := "17. Financial irregularity.— (1) On receipt of a complaint in writing alleging financial irregularities supported by one-third of the members of the governing body of registered charity or from a person or body that had contributed more than five percent of the total funds received by the charity in the last year for which final accounts are available, the registration authority, after giving the charity an opportunity of being heard, authorize an external auditor to carry out within sixty days an audit of the charity. | (3) The external auditor shall, upon authorization in writing, complete the audit and submit the audit report within sixty days: Provided that registration authority may extend the period of sixty days for another thirty days on the basis of a request in writing from the external auditor clearly stating the grounds therein." }

/-- Section 17(1): a complaint of financial irregularity triggers an external audit when
supported by one-third of the governing body members, or made by a person or body that
contributed **more than** five percent of the charity's total funds in the last year with final
accounts. Both limbs carry a positive-denominator guard. -/
def charityAuditComplaintQualifies (supportingMembers governingBodyMembers contributionRs
    totalFundsRs : Nat) : Bool :=
  (decide (0 < governingBodyMembers) &&
      atLeastFraction 1 3 supportingMembers governingBodyMembers) ||
    moreThanFraction 5 100 contributionRs totalFundsRs

/-- Section 17(3): days for the external auditor to complete the audit and report. -/
def charityAuditReportDays : Nat := 60

/-- Section 17(3) proviso: the single extension, in days. -/
def charityAuditExtensionDays : Nat := 30

/-- Section 17(3): the audit-report clock with and without the proviso's extension. -/
def charityAuditReportLimitDays : Bool → Nat
  | true => charityAuditReportDays + charityAuditExtensionDays
  | false => charityAuditReportDays

/-- Section 17(3): an audit report delivered on `reportDay` after written authorization on
`authorizationDay` is in time. -/
def charityAuditReportTimely (authorizationDay reportDay : Nat) (extensionGranted : Bool) : Bool :=
  timelyAfter authorizationDay reportDay (charityAuditReportLimitDays extensionGranted)

/-- **Audit trigger thresholds (s. 17(1)):** exactly one-third of the governing body suffices
(3 of 9; 4 of 10 but not 3 of 10); a contributor of exactly five percent does **not** qualify
("more than five percent") but one rupee more does; and with no members and no funds on record
nothing qualifies (zero-denominator guards). -/
theorem charity_audit_trigger_thresholds :
    charityAuditComplaintQualifies 3 9 0 1000 = true ∧
    charityAuditComplaintQualifies 3 10 0 1000 = false ∧
    charityAuditComplaintQualifies 4 10 0 1000 = true ∧
    charityAuditComplaintQualifies 0 9 50000 1000000 = false ∧
    charityAuditComplaintQualifies 0 9 50001 1000000 = true ∧
    charityAuditComplaintQualifies 0 0 0 0 = false ∧
    charityAuditComplaintQualifies 0 0 500 0 = false := by
  decide +kernel

/-- **Audit clock (s. 17(3)):** sixty days, or ninety with the one written extension. -/
theorem charity_audit_clock (authorizationDay : Nat) :
    charityAuditReportTimely authorizationDay (authorizationDay + 60) false = true ∧
    charityAuditReportTimely authorizationDay (authorizationDay + 60 + 1) false = false ∧
    charityAuditReportTimely authorizationDay (authorizationDay + 90) true = true ∧
    charityAuditReportTimely authorizationDay (authorizationDay + 90 + 1) true = false :=
  ⟨(timelyAfter_boundary authorizationDay 60).2.1, (timelyAfter_boundary authorizationDay 60).2.2,
   (timelyAfter_boundary authorizationDay 90).2.1, (timelyAfter_boundary authorizationDay 90).2.2⟩

def charityFrivolousComplaintText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Section 17(4), (6)"
    pdfFile := charityPdf
    pdfPage := 12
    verbatim := "the registration authority may impose an administrative fine of up to twenty-five thousand Rupees on each one of the complainants. | Appeal against an order imposing a fine in terms of this sub-section may be preferred within thirty days of such order to the appellate authority | but in no case later than sixty days from the date of removal of the members of the governing body found responsible for financial irregularities." }

/-- Section 17(4): administrative fine ceiling on **each** complainant for a vexatious or
frivolous complaint. -/
def charityFrivolousComplaintFineMaxRs : Nat := 25000

/-- Section 17(4): the largest aggregate fine on `complainants` complainants. -/
def charityFrivolousComplaintMaxTotalRs (complainants : Nat) : Nat :=
  complainants * charityFrivolousComplaintFineMaxRs

/-- Section 17(4): days from the fine order to appeal. -/
def charityFrivolousFineAppealDays : Nat := 30

/-- Section 17(6): outer limit, in days from removal, for filling governing-body vacancies. -/
def charityVacancyFillDays : Nat := 60

def charityCollectionOffenceText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Sections 18(3), 19(2), 20(1)(c)"
    pdfFile := charityPdf
    pdfPage := 13
    verbatim := "found involved in collection of funds or public solicitation for or on behalf of an unregistered, illegal or proscribed entity, shall be liable to punishment of one year imprisonment or fine of two million Rupees or both. | to respond within fifteen days to that notice. In case of no response, a second notice shall be served. In case that notice is also not responded within ten days of its issuance, it shall be presumed that the person or charity has nothing to say in his or its defence and the decision shall be made ex-parte. | (c) contravenes the provision of sub-section (4) of section 18, shall be liable to a fine upto the extent of one million Rupees or imprisonment upto six months or both." }

/-- Section 18(3): the term stated for collecting for an unregistered, illegal or proscribed
entity, in months ("one year imprisonment"). -/
def charityIllegalCollectionMonths : Nat := 12

/-- Section 18(3): the fine stated for that offence ("fine of two million Rupees"). -/
def charityIllegalCollectionFineRs : Nat := 2000000

/-- Section 18(3), **literal reading**: "one year imprisonment or fine of two million Rupees or
both" states fixed quantities with no "up to"; a sentence is the year, the two million, or both.
Whether lesser punishments are open is a question of construction the text does not answer. -/
def charityIllegalCollectionSentenceLiteral (months fineRs : Nat) : Bool :=
  (decide (months = charityIllegalCollectionMonths) &&
      (decide (fineRs = 0) || decide (fineRs = charityIllegalCollectionFineRs))) ||
    (decide (months = 0) && decide (fineRs = charityIllegalCollectionFineRs))

/-- Section 19(2): days to respond to the first show-cause notice. -/
def charityFirstNoticeDays : Nat := 15

/-- Section 19(2): days from issuance to respond to the second notice. -/
def charitySecondNoticeDays : Nat := 10

/-- Section 20(1)(c): an unregistered body's mass-media fund-raising campaign (s. 18(4)) — fine
up to Rs. 1,000,000, or imprisonment up to six months, or both. -/
def charityMediaCampaignBand : OrBothBand :=
  { maxMonths := 6, maxFineRs := 1000000 }

/-- **Section 18(3) on its literal text:** the year alone, the two million alone, or both — and
nothing in between. -/
theorem charity_illegal_collection_literal :
    charityIllegalCollectionSentenceLiteral 12 0 = true ∧
    charityIllegalCollectionSentenceLiteral 0 2000000 = true ∧
    charityIllegalCollectionSentenceLiteral 12 2000000 = true ∧
    charityIllegalCollectionSentenceLiteral 6 0 = false ∧
    charityIllegalCollectionSentenceLiteral 0 1000000 = false ∧
    charityIllegalCollectionSentenceLiteral 0 0 = false := by
  decide +kernel

/-- **The media-campaign ceilings are exactly half the s. 18(3) figures:** six months against
one year, Rs. 1,000,000 against Rs. 2,000,000. -/
theorem charity_media_campaign_half :
    charityMediaCampaignBand = ⟨6, 1000000⟩ ∧
    2 * charityMediaCampaignBand.maxMonths = charityIllegalCollectionMonths ∧
    2 * charityMediaCampaignBand.maxFineRs = charityIllegalCollectionFineRs ∧
    charityMediaCampaignBand.admits 6 1000000 = true ∧
    charityMediaCampaignBand.admits 7 0 = false ∧
    charityMediaCampaignBand.admits 0 1000001 = false := by
  decide +kernel

/-- **Earliest ex-parte decision (s. 19(2)):** fifteen days for the first notice and ten for the
second — no ex-parte decision before day 25 from the first notice, even if the second notice
issues the moment the first expires. -/
theorem charity_ex_parte_minimum :
    charityFirstNoticeDays = 15 ∧ charitySecondNoticeDays = 10 ∧
    charityFirstNoticeDays + charitySecondNoticeDays = 25 := by
  decide +kernel

def charityDisqualificationText : StatutoryText :=
  { act := "Islamabad Capital Territory Charities Registration, Regulation and Facilitation Act, 2021 (XXV of 2021)"
    citation := "Sections 20(3) and 26 proviso"
    pdfFile := charityPdf
    pdfPage := 14
    verbatim := "(3) Any person convicted under this Act shall stand disqualified for life time for becoming member of any charity or to seek employment in any charity. | Provided that this power shall not be exercised beyond the period of two years from the commencement date of this Act." }

/-- Section 20(3): a person convicted under the Act is disqualified for life from membership of,
or employment in, any charity — `yearsSinceConviction` is irrelevant. -/
def charityEligibleForMembership (convictedUnderAct : Bool) (_yearsSinceConviction : Nat) : Bool :=
  !convictedUnderAct

/-- Section 26 proviso: years from commencement during which difficulties may be removed. -/
def charityDifficultiesYears : Nat := 2

/-- **Lifetime disqualification (s. 20(3)):** no lapse of time restores eligibility. -/
theorem charity_lifetime_disqualification (years : Nat) :
    charityEligibleForMembership true years = false :=
  rfl

/-- **Appeal-filing clocks:** wherever the Act fixes a period for *filing* an appeal it is thirty
days (ss. 5(13), 8(5), 11(2), 12(5), 17(4)), except the sixty-day appeal against a name decision
(s. 5(8)). The appeal of a suspended or dissolved governing body under **s. 10(4) has no express
filing period** and is deliberately absent from this list: the thirty days in s. 10(4) is the
appellate authority's decision clock, running from its receipt of the appeal
(`charitySuspensionAppealDecisionDays`). -/
theorem charity_appeal_filing_clocks :
    charityRejectionAppealDays = 30 ∧ charityAmendmentAppealDays = 30 ∧
    charityDeregistrationAppealDays = 30 ∧ charityDissolutionAppealDays = 30 ∧
    charityFrivolousFineAppealDays = 30 ∧ charityNameAppealDays = 60 ∧
    charityNameAppealDays = 2 * charityRejectionAppealDays := by
  decide +kernel

/-- **Appellate decision clocks differ by subject:** thirty days from receipt of the appeal for a
suspended or dissolved governing body (s. 10(4)), sixty for a refused registration (s. 5(13)),
ninety for a de-registration (s. 11(2));
and the authority must forward every appeal within thirty days (s. 4(g)). -/
theorem charity_appellate_decision_clocks :
    charityAppealForwardingDays = 30 ∧ charitySuspensionAppealDecisionDays = 30 ∧
    charityRejectionAppealDecisionDays = 60 ∧ charityDeregistrationAppealDecisionDays = 90 ∧
    charitySuspensionAppealDecisionDays < charityRejectionAppealDecisionDays ∧
    charityRejectionAppealDecisionDays < charityDeregistrationAppealDecisionDays := by
  decide +kernel

/-- **Registration and compliance clocks, and the fine ladder** from Rs. 25,000 (frivolous
complaint, per complainant) through Rs. 100,000 (missing registered-charity statement) and
Rs. 1,000,000 (unregistered media campaign) to Rs. 2,000,000 (collecting for an illegal entity). -/
theorem charity_clocks_and_fines :
    charityRegistrationDecisionDays = 90 ∧ charityDeficiencyCureDays = 30 ∧
    charityNameChangeDays = 30 ∧ charityCertificateValidityYears = 2 ∧
    charityRenewalLeadDays = 30 ∧ charityWebsiteDays = 90 ∧ charityWebsiteProjectYears = 3 ∧
    charityRemovalNoticeMonths = 1 ∧ charityVacancyFillDays = 60 ∧
    charityDifficultiesYears = 2 ∧
    charityFrivolousComplaintFineMaxRs = 25000 ∧
    charityFrivolousComplaintMaxTotalRs 4 = 100000 ∧
    charityFrivolousComplaintFineMaxRs < charityDisclosureFineMaxRs ∧
    charityDisclosureFineMaxRs < charityMediaCampaignBand.maxFineRs ∧
    charityMediaCampaignBand.maxFineRs < charityIllegalCollectionFineRs ∧
    charityTreatedAsRegistered true false = false ∧
    charityTreatedAsRegistered true true = true ∧
    charityTreatedAsRegistered false false = true := by
  decide +kernel

/-! ## 6. ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)

Verified against the official PDF (15 pages). Extends to the whole of the ICT (s. 1(2)).

**The establishment quota in this PDF is "not less than one percent" (s. 24(1)) — not two
percent** — with fractions of 0.5 and above counting as a whole number (s. 24(3)). The persons who
count towards it are those registered with the Council (or its designated office) against whose
names the s. 23 register carries a fit-to-work endorsement, not every employee with a disability;
every headcount parameter below is to be read in that sense. The quota for
government departments and government-owned entities is not fixed by the Act at all: it is "as
prescribed by the Federal Government" (s. 10(3)). The Act contains **no penalty bands and no
appeal clocks**; its only monetary sanction is the monthly payment into the Fund (ss. 10(6), 25),
and non-payment goes to an arbitration council (s. 10(6)).

Drafting anomalies in the PDF, recorded but not "corrected": "establishment" (ss. 24–25) is not
defined in s. 2; the quorum is "one-fourth of the total number of the composition of the
Council" with no rounding rule; s. 2 reads "subject or contest". -/

def disabilityCouncilPageAText : StatutoryText :=
  { act := "ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)"
    citation := "Section 21(1)(a)-(e)"
    pdfFile := disabilityPdf
    pdfPage := 10
    verbatim := "shall stand reconstituted as the Council on Rights of Persons with Disabilities and shall consist of- (a) Minister–in-charge; Chairperson (b) Secretary of the Division allocated with business of this Act; Vice-Chairperson (c) two members from the Senate, one each from government and the opposition; Members (d) two members from the National Assembly one each from government and the opposition; Members (e) one representative from Ministry of Information, Broadcasting, National History and Literary Heritage not below the rank of Joint Secretary; Member" }

/-- Section 21(1)(a)-(e): Council seats, clause by clause (clauses (c) and (d) carry two seats
each). -/
def disabilityCouncilSeatsAtoE : List Nat := [1, 1, 2, 2, 1]

def disabilityCouncilPageBText : StatutoryText :=
  { act := "ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)"
    citation := "Section 21(1)(f)-(l), (3)-(5)"
    pdfFile := disabilityPdf
    pdfPage := 11
    verbatim := "(f) one representative from Ministry of Finance, Revenue and Economic Affairs not below the rank of Joint Secretary; Member (g) one representative from the Division allocated with business of education not blow the level of Joint Secretary; Member (h) one representative from the Division allocated with the business of poverty alleviation and social safety not below the rank of Joint Secretary; Member (i) An officer not below the rank of a Joint Secretary of the Division to which business of this Act stands allocated; Member (j) Chairman, Capital Development Authority (CDA); Member (k) Chief Executive or Head of National Institute of Rehabilitation Medicine (NIRM); Member (l) three persons with disability. Members | (3) The Council may co-opt any person as a member. | The tenure of the members shall be three years. | (5) The Council shall meet at-least quarterly and the quorum of each meeting shall be one-fourth of the total number of the composition of the Council." }

/-- Section 21(1)(f)-(l): Council seats, clause by clause (clause (l) carries three seats). -/
def disabilityCouncilSeatsFtoL : List Nat := [1, 1, 1, 1, 1, 1, 3]

/-- Section 21(1): members of the Council named in the Act (before any co-option under s. 21(3)). -/
def disabilityCouncilNamedMembers : Nat :=
  (disabilityCouncilSeatsAtoE ++ disabilityCouncilSeatsFtoL).foldl (· + ·) 0

/-- Section 21(1)(l): seats **specifically reserved** for persons with disability. (Nothing in
s. 21(1) prevents another named member — a Senator, say — from also being a person with
disability, so three is the number of reserved seats, not a cap on such members.) -/
def disabilityCouncilPwdSeats : Nat := 3

/-- Section 21(4): tenure of members, in years. -/
def disabilityCouncilTenureYears : Nat := 3

/-- Section 21(5): the Council "shall meet at-least quarterly" — at least one meeting in each
quarter. -/
def disabilityCouncilMinMeetingsPerQuarter : Nat := 1

/-- Section 21(5): the arithmetical consequence of meeting at least quarterly — no fewer than
four meetings in a year. This is a **necessary** condition only: four meetings held in a single
quarter reach the number without meeting "quarterly" (see `disabilityCouncilMeetsQuarterly`). -/
def disabilityCouncilMinMeetingsPerYear : Nat := 4 * disabilityCouncilMinMeetingsPerQuarter

/-- Section 21(5): given the number of meetings held in each of the four quarters of a year, the
Council has met at least quarterly. -/
def disabilityCouncilMeetsQuarterly (meetingsInEachQuarter : List Nat) : Bool :=
  decide (meetingsInEachQuarter.length = 4) &&
    meetingsInEachQuarter.all (fun m => decide (disabilityCouncilMinMeetingsPerQuarter ≤ m))

/-- Section 21(5): a meeting is quorate when the members present are at least one-fourth of the
total composition of the Council (cross-multiplied; no rounding rule is supplied by the Act and
none is invented). -/
def disabilityCouncilQuorate (totalComposition membersPresent : Nat) : Bool :=
  atLeastFraction 1 4 membersPresent totalComposition

/-- **Sixteen named members, three seats being specifically reserved for persons with
disabilities; quorum four.** (Other named members may also be persons with disabilities; the Act
reserves three seats and sets no ceiling.) -/
theorem disability_council_composition :
    disabilityCouncilNamedMembers = 16 ∧ disabilityCouncilPwdSeats = 3 ∧
    disabilityCouncilTenureYears = 3 ∧ disabilityCouncilMinMeetingsPerYear = 4 ∧
    disabilityCouncilQuorate 16 4 = true ∧ disabilityCouncilQuorate 16 3 = false := by
  decide +kernel

/-- **"At-least quarterly" is more than four meetings a year (s. 21(5)):** one meeting in each
quarter complies; four meetings crowded into one quarter reach the yearly count of four and
still do not comply; nor do three quarters out of four. -/
theorem disability_quarterly_meetings :
    disabilityCouncilMinMeetingsPerQuarter = 1 ∧
    disabilityCouncilMeetsQuarterly [1, 1, 1, 1] = true ∧
    disabilityCouncilMeetsQuarterly [2, 1, 3, 1] = true ∧
    [4, 0, 0, 0].foldl (· + ·) 0 = disabilityCouncilMinMeetingsPerYear ∧
    disabilityCouncilMeetsQuarterly [4, 0, 0, 0] = false ∧
    disabilityCouncilMeetsQuarterly [2, 2, 2, 0] = false := by
  decide +kernel

/-- **One-fourth of sixteen is exactly four:** for every attendance from 0 to 16 the Council is
quorate precisely when four or more members are present. -/
theorem disability_quorum_is_four :
    ∀ present, present < 17 → disabilityCouncilQuorate 16 present = decide (4 ≤ present) := by
  decide +kernel

/-- **Co-option raises the quorum (s. 21(3), (5)):** with one co-opted member the composition is
seventeen, four members are fewer than one-fourth (4 × 4 = 16 < 17), and five are needed. -/
theorem disability_quorum_after_cooption :
    disabilityCouncilQuorate 17 4 = false ∧ disabilityCouncilQuorate 17 5 = true ∧
    disabilityCouncilQuorate 20 5 = true := by
  decide +kernel

/-- **A quorum can sit with no holder of the three reserved seats present:** the thirteen other
named members exceed the quorum of four more than three times over. -/
theorem disability_quorum_without_pwd_members :
    disabilityCouncilQuorate disabilityCouncilNamedMembers
      (disabilityCouncilNamedMembers - disabilityCouncilPwdSeats) = true := by
  decide +kernel

def disabilityScorecardText : StatutoryText :=
  { act := "ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)"
    citation := "Section 22(7)"
    pdfFile := disabilityPdf
    pdfPage := 12
    verbatim := "issue a performance score card to each such entity and organization at least once in every three years." }

/-- Section 22(7): the longest interval, in years, between performance score cards. -/
def disabilityScorecardIntervalYears : Nat := 3

def disabilityQuotaText : StatutoryText :=
  { act := "ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)"
    citation := "Section 24(1)"
    pdfFile := disabilityPdf
    pdfPage := 12
    verbatim := "24. Establishments to employ persons with disabilities.—(1) Not less than one percent of the total number of persons employed by an establishment at any time shall be persons whose names have been registered with the Council or its designated office of the area in which such establishment is located and against whose names in the register maintained under section 23 an endorsement exists to the effect that they are fit to work." }

/-- Section 24(1): the establishment quota, in percent of the total number of persons employed. -/
def disabilityQuotaPercent : Nat := 1

def disabilityRoundingText : StatutoryText :=
  { act := "ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)"
    citation := "Section 24(2)-(3)"
    pdfFile := disabilityPdf
    pdfPage := 13
    verbatim := "shall be entitled to the terms and conditions which are not less favourable than those of the other persons employed by the establishment against similar posts. | (3) When calculating the percentage of the posts in an establishment for the purposes of employment of persons with disabilities, the fraction of 0.5 and above shall count as a whole number." }

def disabilityFitToWorkText : StatutoryText :=
  { act := "ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)"
    citation := "Section 23(3)"
    pdfFile := disabilityPdf
    pdfPage := 12
    verbatim := "(3) If the person with disability is considered by the Council fit to work, he shall be informed indicating the nature of work for which he may be employed or the trade or vocation in which he may be trained and an endorsement to that effect shall be made against his name in the register." }

/-- Sections 23 and 24(1): an employee counts towards the quota only if his name is registered
with the Council or its designated office of the area **and** the s. 23 register carries an
endorsement that he is fit to work. A person with a disability who is unregistered, or registered
but not so endorsed, does not count. -/
def disabilityCountsTowardQuota (registeredWithCouncil endorsedFitToWork : Bool) : Bool :=
  registeredWithCouncil && endorsedFitToWork

/-- Section 24(1), (3): posts an establishment employing `totalEmployed` persons must fill with
registered persons with disabilities endorsed fit to work — one percent, a fraction of 0.5 and
above counting as a whole number (round half up; by implication a fraction below 0.5 does not
count). -/
def disabilityRequiredPosts (totalEmployed : Nat) : Nat :=
  (totalEmployed * disabilityQuotaPercent + 50) / 100

/-- Section 24(1): the establishment meets the quota. `registeredFitToWorkPwdEmployed` is the
number of employees who satisfy `disabilityCountsTowardQuota` — persons registered under s. 23
with a fit-to-work endorsement — **not** the number of employees with a disability. -/
def disabilityQuotaMet (totalEmployed registeredFitToWorkPwdEmployed : Nat) : Bool :=
  decide (disabilityRequiredPosts totalEmployed ≤ registeredFitToWorkPwdEmployed)

/-- Section 24(2): the terms offered to a person with disability must be not less favourable
than those of others in similar posts (compared here on monthly pay). -/
def disabilityTermsNotLessFavourable (pwdMonthlyPayRs othersMonthlyPayRs : Nat) : Bool :=
  decide (othersMonthlyPayRs ≤ pwdMonthlyPayRs)

/-- **The quota is one percent, not two.** One post per hundred employees, two per two hundred. -/
theorem disability_quota_is_one_percent :
    disabilityQuotaPercent = 1 ∧ disabilityQuotaPercent ≠ 2 ∧
    disabilityRequiredPosts 100 = 1 ∧ disabilityRequiredPosts 200 = 2 ∧
    disabilityRequiredPosts 1000 = 10 := by
  decide +kernel

/-- **The 0.5 rule fixes the thresholds at 50, 150, 250, … employees:** 49 employees give 0.49
(no post), 50 give 0.5 (one post); 149 give one post, 150 give two. -/
theorem disability_rounding_thresholds :
    disabilityRequiredPosts 49 = 0 ∧ disabilityRequiredPosts 50 = 1 ∧
    disabilityRequiredPosts 149 = 1 ∧ disabilityRequiredPosts 150 = 2 ∧
    disabilityRequiredPosts 249 = 2 ∧ disabilityRequiredPosts 250 = 3 := by
  decide +kernel

/-- **Establishments with fewer than fifty employees owe no post:** for every size below fifty
the quota rounds to zero, and it is met with no registered, fit-to-work person employed. -/
theorem disability_small_establishments :
    ∀ n, n < 50 → disabilityRequiredPosts n = 0 ∧ disabilityQuotaMet n 0 = true := by
  decide +kernel

/-- **The obligation never falls as the workforce grows.** -/
theorem disability_required_posts_mono {m n : Nat} (h : m ≤ n) :
    disabilityRequiredPosts m ≤ disabilityRequiredPosts n :=
  z_div_le_div_right 100
    (Nat.add_le_add_right (Nat.mul_le_mul_right disabilityQuotaPercent h) 50)

def disabilityLevyText : StatutoryText :=
  { act := "ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)"
    citation := "Section 25"
    pdfFile := disabilityPdf
    pdfPage := 13
    verbatim := "25. Establishment to pay to the Fund.—An establishment which does not employ a person with disability as required by section 24 shall pay into the Fund each month the sum of money it would have paid as salary or wages to a disabled person had he been employed." }

/-- Section 25: the monthly payment into the Fund — for each post of the s. 24 quota left
unfilled, the salary or wages (`monthlyWageRs`) the establishment would have paid. Section 25
turns on employment "as required by section 24", so `registeredFitToWorkPwdEmployed` is again the
headcount of s. 23-registered employees endorsed fit to work; an employee with a disability who
is not so registered and endorsed does not reduce the levy. -/
def disabilityMonthlyLevyRs (totalEmployed registeredFitToWorkPwdEmployed monthlyWageRs : Nat) :
    Nat :=
  (disabilityRequiredPosts totalEmployed - registeredFitToWorkPwdEmployed) * monthlyWageRs

/-- **Only registration with a fit-to-work endorsement counts (ss. 23, 24(1)):** both limbs are
needed for an employee to count towards the quota or against the levy. -/
theorem disability_quota_headcount_qualification :
    disabilityCountsTowardQuota true true = true ∧
    disabilityCountsTowardQuota true false = false ∧
    disabilityCountsTowardQuota false true = false ∧
    disabilityCountsTowardQuota false false = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **A compliant establishment pays nothing into the Fund.** -/
theorem disability_levy_zero_when_quota_met {totalEmployed pwdEmployed : Nat} (wageRs : Nat)
    (h : disabilityQuotaMet totalEmployed pwdEmployed = true) :
    disabilityMonthlyLevyRs totalEmployed pwdEmployed wageRs = 0 := by
  show (disabilityRequiredPosts totalEmployed - pwdEmployed) * wageRs = 0
  rw [z_sub_eq_zero (of_decide_eq_true h), Nat.zero_mul]

/-- **Levy examples:** 300 employees owe three posts; with one filled by a registered, fit-to-work
person, the levy is two months' wages (here Rs. 40,000 each) every month; with none filled,
three. -/
theorem disability_levy_examples :
    disabilityRequiredPosts 300 = 3 ∧
    disabilityQuotaMet 300 3 = true ∧ disabilityQuotaMet 300 2 = false ∧
    disabilityMonthlyLevyRs 300 1 40000 = 80000 ∧
    disabilityMonthlyLevyRs 300 0 40000 = 120000 ∧
    disabilityMonthlyLevyRs 300 5 40000 = 0 ∧
    disabilityTermsNotLessFavourable 40000 40000 = true ∧
    disabilityTermsNotLessFavourable 39999 40000 = false := by
  decide +kernel

def disabilityGovernmentQuotaText : StatutoryText :=
  { act := "ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)"
    citation := "Section 10(3), (6)"
    pdfFile := disabilityPdf
    pdfPage := 7
    verbatim := "(3) The government shall reserve an employment quota as prescribed by the Federal Government to be periodically reviewed, at various levels for persons with disabilities in government departments, institutions, entities and corporate entities owned and managed by the government and the concerned department shall implement the allocated quota. | In the event of non-payment or non-compliance, the matter shall be brought before an arbitration council to be established for the purpose by the Council." }

/-- Section 10(3): the public-sector quota is whatever the Federal Government prescribes — an
input (`prescribedPosts`), not a number fixed by the Act. -/
def disabilityPublicSectorQuotaMet (prescribedPosts pwdEmployed : Nat) : Bool :=
  decide (prescribedPosts ≤ pwdEmployed)

/-- Section 10(6): the forum for non-payment or non-compliance. -/
inductive DisabilityEnforcementForum where
  | arbitrationCouncil
  deriving DecidableEq, Repr

/-- Section 10(6): non-payment or non-compliance "shall be brought before an arbitration
council"; the Act prescribes no fine, imprisonment or appeal period for it. -/
def disabilityNonComplianceForum : DisabilityEnforcementForum :=
  .arbitrationCouncil

def disabilityViolenceText : StatutoryText :=
  { act := "ICT Rights of Persons with Disability Act, 2020 (XXXV of 2020)"
    citation := "Section 8(3)"
    pdfFile := disabilityPdf
    pdfPage := 6
    verbatim := "an act of physical violence against a person with disability causing even a minor injury shall be deemed as grievous injury and shall be treated as an act of violence under section 335 of the Pakistan Penal Code, 1860 (Act XLV of 1860) and shall attract punishment accordingly." }

/-- Gravity of an injury for the purposes of s. 8(3). -/
inductive InjuryGrade where
  | minor
  | grievous
  deriving DecidableEq, Repr

/-- Section 8(3): physical violence against a person with disability causing even a minor injury
is deemed grievous injury. -/
def disabilityDeemedInjuryGrade : Bool → InjuryGrade → InjuryGrade
  | true, _ => .grievous
  | false, grade => grade

/-- **Deeming rule (s. 8(3)):** against a person with disability every injury, even a minor one,
is grievous; the rule never lowers a grade. -/
theorem disability_minor_injury_deemed_grievous (grade : InjuryGrade) :
    disabilityDeemedInjuryGrade true grade = .grievous ∧
    disabilityDeemedInjuryGrade false grade = grade :=
  ⟨rfl, rfl⟩

theorem disability_other_numbers :
    disabilityScorecardIntervalYears = 3 ∧
    disabilityPublicSectorQuotaMet 5 5 = true ∧ disabilityPublicSectorQuotaMet 5 4 = false ∧
    disabilityNonComplianceForum = .arbitrationCouncil := by
  decide +kernel

/-! ## 7. Islamabad Capital Territory Waqf Properties Act, 2020 (XXIX of 2020)

Verified against the official PDF (12 pages). Extends to the ICT (s. 1(2)).

Drafting anomalies in the PDF, recorded but not "corrected": s. 2(o) defines "waqf" as the
*person* who dedicates the property (the dedicator), which is the sense used in the s. 8(1)
proviso ("during the lifetime of a waqf"); s. 3(2) requires the chief administrator to be a
serving Government servant "of BPS-19" (not "not below"); the s. 25(2) fine runs from "the
benefits derived" up to "three times of the amount of income derived", two different bases, so
the band is empty whenever the benefits exceed three times the income; s. 25(3) leaves the amount
to be "calculated by the concerned district collector"; s. 10 writes "constructor" for
construction; s. 16(1) reads "and on other cases may settle a scheme". -/

def waqfChiefAdministratorText : StatutoryText :=
  { act := "Islamabad Capital Territory Waqf Properties Act, 2020 (XXIX of 2020)"
    citation := "Sections 3(2) and 6(3)"
    pdfFile := waqfPdf
    pdfPage := 5
    verbatim := "(2) No person shall be appointed as chief administrator unless he is a Muslim and serving Government servant of BPS-19. | (3) Any waqf property not registered with the chief administrator as required under sub-section (1) shall be deemed to have been notified under section 8." }

/-- Section 3(2): the pay scale named for the chief administrator. -/
def waqfChiefAdministratorBps : Nat := 19

/-- Section 3(2), literal reading: a Muslim, serving Government servant "of BPS-19". -/
def waqfChiefAdministratorEligible (muslim servingGovernmentServant : Bool) (bps : Nat) : Bool :=
  muslim && (servingGovernmentServant && decide (bps = waqfChiefAdministratorBps))

/-- Section 6(3): waqf property not registered as required is deemed notified under s. 8 (the
take-over provision). -/
def waqfDeemedNotifiedUnderSection8 (registeredWithChiefAdministrator : Bool) : Bool :=
  !registeredWithChiefAdministrator

/-- **Chief administrator (s. 3(2)):** all three limbs are required, and on the literal text an
officer of BPS-20 is no more eligible than one of BPS-18. -/
theorem waqf_chief_administrator_eligibility :
    waqfChiefAdministratorEligible true true 19 = true ∧
    waqfChiefAdministratorEligible false true 19 = false ∧
    waqfChiefAdministratorEligible true false 19 = false ∧
    waqfChiefAdministratorEligible true true 18 = false ∧
    waqfChiefAdministratorEligible true true 20 = false := by
  decide +kernel

def waqfTakeoverText : StatutoryText :=
  { act := "Islamabad Capital Territory Waqf Properties Act, 2020 (XXIX of 2020)"
    citation := "Section 8(1) and its two provisos"
    pdfFile := waqfPdf
    pdfPage := 6
    verbatim := "the chief administrator may, by notification, take over and assume the administration, control, management and maintenance of waqf property: Provided that during the lifetime of a waqf, the chief administrator shall not take over and assume the administrative control, management and maintenance of such waqf property, except with the consent of such person and on such terms and conditions as may be agreed upon between such person and the chief administrator: Provided further that the notification shall be served upon the management or the mutawalli and also affixed on some prominent part of the property which is sought to be taken over." }

/-- Section 8(1), first proviso — the **lifetime consent-and-terms gate only**: during the
dedicator's lifetime the chief administrator may take over only with the dedicator's consent
**and** on terms and conditions agreed between the dedicator and the chief administrator; both
are required. After the dedicator's death the proviso imposes no such gate. The check does not
test the other conditions of a take-over under s. 8(1): the notification itself and its service
and affixing under the second proviso (`waqfTakeoverNotificationProper`). -/
def waqfTakeoverPermitted (dedicatorAlive dedicatorConsents termsMutuallyAgreed : Bool) : Bool :=
  !dedicatorAlive || (dedicatorConsents && termsMutuallyAgreed)

/-- Section 8(1) and second proviso: the take-over is "by notification", and the notification
"shall be served upon the management or the mutawalli and also affixed on some prominent part of
the property" — service and affixing are cumulative. -/
def waqfTakeoverNotificationProper (notificationIssued servedOnManagementOrMutawalli
    affixedOnProminentPart : Bool) : Bool :=
  notificationIssued && (servedOnManagementOrMutawalli && affixedOnProminentPart)

/-- **Lifetime veto (s. 8(1), first proviso):** while the dedicator lives, take-over is barred
without consent, and equally barred where there is consent but no agreed terms and conditions
(or agreed terms without consent); after the dedicator's death the proviso requires neither. The
notification must be both served and affixed. -/
theorem waqf_takeover_consent :
    waqfTakeoverPermitted true false false = false ∧
    waqfTakeoverPermitted true true false = false ∧
    waqfTakeoverPermitted true false true = false ∧
    waqfTakeoverPermitted true true true = true ∧
    waqfTakeoverPermitted false false false = true ∧
    waqfTakeoverNotificationProper true true true = true ∧
    waqfTakeoverNotificationProper true true false = false ∧
    waqfTakeoverNotificationProper true false true = false ∧
    waqfTakeoverNotificationProper false true true = false ∧
    waqfDeemedNotifiedUnderSection8 false = true ∧
    waqfDeemedNotifiedUnderSection8 true = false := by
  decide +kernel

/-- **Consent alone is not enough during the dedicator's lifetime:** a permitted lifetime
take-over has both the dedicator's consent and mutually agreed terms. -/
theorem waqf_lifetime_takeover_needs_consent_and_terms {consents termsAgreed : Bool}
    (h : waqfTakeoverPermitted true consents termsAgreed = true) :
    consents = true ∧ termsAgreed = true :=
  ⟨z_and_left h, z_and_right h⟩

def waqfEvictionText : StatutoryText :=
  { act := "Islamabad Capital Territory Waqf Properties Act, 2020 (XXIX of 2020)"
    citation := "Sections 10, 11(1) proviso, 12(1), 13(1)"
    pdfFile := waqfPdf
    pdfPage := 7
    verbatim := "within a period of not less than thirty days of the service on him of such notice be liable to summary removal after the expiry of the period specified in the notice. | to rectify the breach within a reasonable time, not being less than thirty days or more than sixty days, to be stated in the notice and the lessee or tenant has failed to comply with such notice. | may, within sixty days of such eviction or within thirty days of the order of termination of the lease or resumption of tenancy, prefer an appeal to the chief administrator | may, within thirty days of the publication of such notification in the official Gazette, file a petition in the High Court for a declaration-" }

/-- Section 10: minimum notice, in days, to remove a building or construction before summary
removal. -/
def waqfRemovalNoticeMinDays : Nat := 30

/-- Section 10: a removal notice giving `days` days is valid. -/
def waqfRemovalNoticeValid (days : Nat) : Bool :=
  decide (waqfRemovalNoticeMinDays ≤ days)

/-- Section 11(1) proviso: the rectification period stated in the notice must be not less than
thirty and not more than sixty days. -/
def waqfRectificationNoticeValid (days : Nat) : Bool :=
  inRange 30 60 days

/-- The two administrator's orders appealable to the chief administrator under s. 12(1). -/
inductive WaqfAppealableOrder where
  | eviction             -- s. 10
  | tenancyTermination   -- s. 11
  deriving DecidableEq, Repr

/-- Section 12(1): sixty days from eviction; thirty days from an order terminating a lease or
resuming a tenancy. -/
def waqfAppealDays : WaqfAppealableOrder → Nat
  | .eviction => 60
  | .tenancyTermination => 30

/-- Section 12(1): an appeal filed on `filingDay` against an eviction or order of `eventDay` is
timely. -/
def waqfAppealTimely (order : WaqfAppealableOrder) (eventDay filingDay : Nat) : Bool :=
  timelyAfter eventDay filingDay (waqfAppealDays order)

/-- Section 13(1): days from Gazette publication of a s. 8 notification to petition the High
Court. -/
def waqfHighCourtPetitionDays : Nat := 30

/-- Section 13(1): a petition filed on `filingDay` against a notification published on
`publicationDay` is timely. -/
def waqfHighCourtPetitionTimely (publicationDay filingDay : Nat) : Bool :=
  timelyAfter publicationDay filingDay waqfHighCourtPetitionDays

theorem waqf_notice_periods :
    waqfRemovalNoticeValid 29 = false ∧ waqfRemovalNoticeValid 30 = true ∧
    waqfRemovalNoticeValid 365 = true ∧
    waqfRectificationNoticeValid 29 = false ∧ waqfRectificationNoticeValid 30 = true ∧
    waqfRectificationNoticeValid 60 = true ∧ waqfRectificationNoticeValid 61 = false := by
  decide +kernel

/-- **Every valid rectification period is also a valid removal-notice period,** but not
conversely: the s. 11 window (30–60 days) has a ceiling, the s. 10 notice (30 days or more) does
not. -/
theorem waqf_rectification_within_removal_notice {days : Nat}
    (h : waqfRectificationNoticeValid days = true) : waqfRemovalNoticeValid days = true :=
  decide_eq_true (inRange_sound h).1

/-- **Section 12(1) gives the evicted occupier twice the tenant's time:** sixty days against
thirty, each with its boundary; a petition to the High Court has thirty days from Gazette
publication. -/
theorem waqf_appeal_boundaries (day : Nat) :
    waqfAppealTimely .eviction day (day + 60) = true ∧
    waqfAppealTimely .eviction day (day + 60 + 1) = false ∧
    waqfAppealTimely .tenancyTermination day (day + 30) = true ∧
    waqfAppealTimely .tenancyTermination day (day + 30 + 1) = false ∧
    waqfHighCourtPetitionTimely day (day + 30) = true ∧
    waqfHighCourtPetitionTimely day (day + 30 + 1) = false ∧
    waqfAppealDays .eviction = 2 * waqfAppealDays .tenancyTermination :=
  ⟨(timelyAfter_boundary day 60).2.1, (timelyAfter_boundary day 60).2.2,
   (timelyAfter_boundary day 30).2.1, (timelyAfter_boundary day 30).2.2,
   (timelyAfter_boundary day 30).2.1, (timelyAfter_boundary day 30).2.2, rfl⟩

def waqfCourtText : StatutoryText :=
  { act := "Islamabad Capital Territory Waqf Properties Act, 2020 (XXIX of 2020)"
    citation := "Sections 14, 15, 16(1)"
    pdfFile := waqfPdf
    pdfPage := 8
    verbatim := "shall issue an injunctive order without hearing the Government at the first instance and in no case the injunction shall extend for a period beyond six months. | 15. Decision of the High Court shall be final.—If no appeal is preferred within thirty days, the decision of the High Court, or when there is an appeal, the decision in appeal shall be final. | of a waqf property regarding which a notification under section 8 has been issued and the gross annual income from which exceeds one hundred thousand rupees and on other cases may settle a scheme for the administration and development of such waqf property." }

/-- Section 14: the longest an injunction may extend, in months. -/
def waqfInjunctionMaxMonths : Nat := 6

/-- Section 14: an injunctive order is within the section only if the Government was heard at
the first instance and the injunction does not extend beyond six months. -/
def waqfInjunctionWithinSection (governmentHeardFirst : Bool) (months : Nat) : Bool :=
  governmentHeardFirst && decide (months ≤ waqfInjunctionMaxMonths)

/-- Section 15: days after which, absent an appeal, the High Court's decision is final. -/
def waqfHighCourtFinalityDays : Nat := 30

/-- Section 16(1): gross-annual-income threshold above which a scheme is mandatory. -/
def waqfSchemeIncomeThresholdRs : Nat := 100000

/-- Whether the chief administrator must ("shall") or may settle a scheme under s. 16(1). -/
inductive WaqfSchemeDuty where
  | mandatory
  | discretionary
  deriving DecidableEq, Repr

/-- Section 16(1): a scheme is mandatory for a property notified under s. 8 whose gross annual
income **exceeds** Rs. 100,000; "on other cases" the chief administrator "may" settle one. -/
def waqfSchemeDuty (notifiedUnderSection8 : Bool) (grossAnnualIncomeRs : Nat) : WaqfSchemeDuty :=
  if notifiedUnderSection8 && decide (waqfSchemeIncomeThresholdRs < grossAnnualIncomeRs) then
    .mandatory
  else
    .discretionary

/-- **Scheme threshold (s. 16(1)):** an income of exactly Rs. 100,000 does not "exceed" the
threshold; one rupee more does; and without a s. 8 notification no income makes a scheme
mandatory. Because an unregistered waqf is *deemed* notified under s. 8 (s. 6(3)), failing to
register a property earning more than Rs. 100,000 brings it within the mandatory limb. -/
theorem waqf_scheme_threshold :
    waqfSchemeDuty true 100000 = .discretionary ∧
    waqfSchemeDuty true 100001 = .mandatory ∧
    waqfSchemeDuty false 5000000 = .discretionary ∧
    waqfSchemeDuty (waqfDeemedNotifiedUnderSection8 false) 100001 = .mandatory := by
  decide +kernel

theorem waqf_injunction_limits :
    waqfInjunctionWithinSection true 6 = true ∧ waqfInjunctionWithinSection true 7 = false ∧
    waqfInjunctionWithinSection false 1 = false ∧ waqfHighCourtFinalityDays = 30 := by
  decide +kernel

def waqfRentText : StatutoryText :=
  { act := "Islamabad Capital Territory Waqf Properties Act, 2020 (XXIX of 2020)"
    citation := "Section 20"
    pdfFile := waqfPdf
    pdfPage := 9
    verbatim := "20. Rents and lease moneys in respect of waqf property.—Any sum due as rent or lease money in respect of waqf property, the administration whereof has been taken over and assumed by the chief administrator if not paid within thirty days of its having become due, may be recovered as arrears of land revenue" }

/-- Section 20: days after falling due within which rent or lease money must be paid. -/
def waqfRentGraceDays : Nat := 30

/-- Section 20: an unpaid sum of rent or lease money `daysSinceDue` days old may be recovered as
arrears of land revenue — but **only** in respect of waqf property "the administration whereof
has been taken over and assumed by the chief administrator" (`administrationTakenOver`). Rent of
waqf property that is merely registered, and not taken over, is outside s. 20. -/
def waqfRentRecoverableAsLandRevenue (administrationTakenOver : Bool) (daysSinceDue : Nat)
    (paid : Bool) : Bool :=
  administrationTakenOver && (!paid && decide (waqfRentGraceDays < daysSinceDue))

def waqfRecordText : StatutoryText :=
  { act := "Islamabad Capital Territory Waqf Properties Act, 2020 (XXIX of 2020)"
    citation := "Section 21(3)(d)"
    pdfFile := waqfPdf
    pdfPage := 10
    verbatim := "(d) to preserve complete record of the waqf property including auditable accounts statement, number of employees or advisers or investors or managers or accountants and their complete bio-data etc. for the last five years." }

/-- Section 21(3)(d): years of complete record the waqf manager may be required to preserve. -/
def waqfRecordYears : Nat := 5

/-- **Rent recovery is tied to take-over (s. 20):** for taken-over property an unpaid sum becomes
recoverable as land revenue on the thirty-first day; for property not taken over it never does
under s. 20, however old the arrear. -/
theorem waqf_rent_and_record :
    waqfRentRecoverableAsLandRevenue true 30 false = false ∧
    waqfRentRecoverableAsLandRevenue true 31 false = true ∧
    waqfRentRecoverableAsLandRevenue true 90 true = false ∧
    waqfRentRecoverableAsLandRevenue false 31 false = false ∧
    waqfRentRecoverableAsLandRevenue false 3650 false = false ∧ waqfRecordYears = 5 := by
  decide +kernel

def waqfOffencesText : StatutoryText :=
  { act := "Islamabad Capital Territory Waqf Properties Act, 2020 (XXIX of 2020)"
    citation := "Sections 25(1)-(3) and 26"
    pdfFile := waqfPdf
    pdfPage := 11
    verbatim := "shall be punished with imprisonment for a term which may extend to five years or with fine upto twenty-five million rupees or with both. | (2) Any person who willfully fails to comply with any requirement under section 21 shall be punished with imprisonment which shall not be less than one year but which may extend to five years and shall be liable to fine which shall not be less than the benefits derived from the waqf property but may extend to three times of the amount of income derived from the property. | for the period of factum of waqf property or an imprisonment of upto five years, or with both. | 26. Administrative sanctions.—Any person who fails to comply with any provision of this Act for any other reason shall be penalized with an amount up to twenty-five million rupees." }

/-- Section 25(1): obstructing or resisting an authority, officer or person acting under the Act
— up to five years, or fine up to Rs. 25,000,000, or both. -/
def waqfObstructionBand : OrBothBand :=
  { maxMonths := 5 * 12, maxFineRs := 25000000 }

/-- Section 25(2): wilful non-compliance with s. 21 — imprisonment of not less than one year and
up to five years, **and** a fine not less than the benefits derived from the waqf property and up
to three times the income derived from it. Both limbs are mandatory. -/
def waqfNonComplianceSentenceLawful (benefitsDerivedRs incomeDerivedRs months fineRs : Nat) :
    Bool :=
  inRange 12 60 months && inRange benefitsDerivedRs (3 * incomeDerivedRs) fineRs

/-- Section 25(3): maximum imprisonment, in months, for intentional concealment or failure to
comply with s. 7 (the monetary limb is "such amount calculated by the concerned district
collector", not a fixed sum). -/
def waqfConcealmentMaxMonths : Nat := 5 * 12

/-- Section 26: ceiling of the administrative sanction for any other non-compliance. -/
def waqfAdministrativeSanctionMaxRs : Nat := 25000000

/-- **Waqf penalty figures:** five years is the single custodial ceiling of s. 25(1), (2) and
(3); Rs. 25,000,000 is both the criminal fine ceiling of s. 25(1) and the administrative ceiling
of s. 26. -/
theorem waqf_penalty_figures :
    waqfObstructionBand = ⟨60, 25000000⟩ ∧
    waqfConcealmentMaxMonths = waqfObstructionBand.maxMonths ∧
    waqfAdministrativeSanctionMaxRs = waqfObstructionBand.maxFineRs ∧
    waqfObstructionBand.admits 60 25000000 = true ∧
    waqfObstructionBand.admits 61 0 = false ∧
    waqfObstructionBand.admits 0 25000001 = false := by
  decide +kernel

/-- **Section 25(2) examples** (benefits Rs. 400,000; income Rs. 500,000, so the fine band is
Rs. 400,000 to Rs. 1,500,000): one year with the minimum fine and five years with the maximum
are lawful; eleven months, a fine below the benefits, or a fine above three times the income are
not. -/
theorem waqf_non_compliance_examples :
    waqfNonComplianceSentenceLawful 400000 500000 12 400000 = true ∧
    waqfNonComplianceSentenceLawful 400000 500000 60 1500000 = true ∧
    waqfNonComplianceSentenceLawful 400000 500000 11 400000 = false ∧
    waqfNonComplianceSentenceLawful 400000 500000 61 400000 = false ∧
    waqfNonComplianceSentenceLawful 400000 500000 12 399999 = false ∧
    waqfNonComplianceSentenceLawful 400000 500000 12 1500001 = false := by
  decide +kernel

/-- **Mandatory minimum (s. 25(2)):** every lawful sentence carries at least one year's
imprisonment and a fine at least equal to the benefits derived. -/
theorem waqf_non_compliance_minimums {benefits income months fine : Nat}
    (h : waqfNonComplianceSentenceLawful benefits income months fine = true) :
    12 ≤ months ∧ months ≤ 60 ∧ benefits ≤ fine ∧ fine ≤ 3 * income :=
  ⟨(inRange_sound (z_and_left h)).1, (inRange_sound (z_and_left h)).2,
   (inRange_sound (z_and_right h)).1, (inRange_sound (z_and_right h)).2⟩

/-- **The s. 25(2) fine band can be empty.** The floor is measured by "benefits derived" and the
ceiling by "three times ... income derived"; where the benefits exceed three times the income no
fine satisfies both limits, so no sentence is lawful on the literal text. -/
theorem waqf_non_compliance_band_can_be_empty {benefits income : Nat}
    (h : 3 * income < benefits) (months fine : Nat) :
    waqfNonComplianceSentenceLawful benefits income months fine = false := by
  cases hs : waqfNonComplianceSentenceLawful benefits income months fine with
  | false => rfl
  | true =>
    have hr := inRange_sound (z_and_right hs)
    exact absurd (Nat.le_trans hr.1 hr.2) (Nat.not_le_of_gt h)

/-! ## 8. Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)

Verified against the official PDF (12 pages, "Updated Till 22.8.2022"; ss. 6 and 8 as amended by
the ICT Child Protection (Amendment) Act, 2022 (II of 2022)). Extends to the whole of the ICT
(s. 1(2)). The "Court" is the Family Court (s. 2(1)(k)); appeals lie to the District Judge.

The only penal provision in the Act is the fine for unlawful publication (s. 28(2)).

Drafting points in the PDF, recorded but not "corrected": s. 7(1) lists the Board in a table
numbered i–xii with the four appointed categories lettered (a)–(d), while s. 7(2) refers to
"clause (xi) of sub-section (1)"; the Minister-in-charge sits as "Patron" and the Director
General as "Secretary/Members"; s. 7(5) gives no casting vote on an equality of votes; the
initial assessment (s. 12) has no day limit ("as soon as possible"). -/

def childDefinitionText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)"
    citation := "Section 2(1)(d)"
    pdfFile := childPdf
    pdfPage := 3
    verbatim := "(d) “child” means a person who has not attained the age of eighteen years;" }

/-- Section 2(1)(d): the age, in years, a child has not attained. -/
def childAgeCeilingYears : Nat := 18

/-- Section 2(1)(d): a person of `ageYears` completed years is a child. -/
def childIsChild (ageYears : Nat) : Bool :=
  decide (ageYears < childAgeCeilingYears)

/-- **Child means under eighteen:** seventeen is a child; a person who has attained eighteen is
not. -/
theorem child_age_boundary :
    childIsChild 17 = true ∧ childIsChild 18 = false ∧ childIsChild 0 = true := by
  decide +kernel

theorem child_is_under_eighteen {ageYears : Nat} (h : childIsChild ageYears = true) :
    ageYears < 18 :=
  of_decide_eq_true h

def childBoardSetupText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)"
    citation := "Section 6 (as amended by Act II of 2022)"
    pdfFile := childPdf
    pdfPage := 5
    verbatim := "As soon as may be after the commencement of this Act, but not later than three months, the Prime Minister shall establish an Advisory Board to be known as the Islamabad Capital Territory Child Protection Advisory Board." }

/-- Section 6: months from commencement within which the Advisory Board must be established. -/
def childBoardSetupMonths : Nat := 3

def childBoardCompositionText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)"
    citation := "Section 7(1)"
    pdfFile := childPdf
    pdfPage := 6
    verbatim := "(a) one person from a non-governmental organization; (b) one expert of sociology, psychology or related social sciences; (c) one member of Islamabad High Court Bar Association; and (d) one person representing minorities. xii. Director General appointed under section 9. Secretary/Members | in-Charge Patron ii. Secretary of the Division to which subject of child protection stands allocated Chairperson iii. Secretary or his nominee not below the rank of BPS-20 of the Division to which subject of development and rehabilitation of children stands allocated. Ex-officio Member iv. Secretary, Law and Justice Division or his nominee not below the rank of BPS-20 Secretary Ex-officio Member v. Secretary, Interior Division or his nominee not below the ranks of BPS-20 Ex-officio Member vi. Inspector General of Police, Islamabad or his nominee not below the rank of SSP. Ex-officio Member vii. A representative from National Commission on the Status of Women. Ex-officio Member viii. A representative from National Commission on Human Rights. Ex-officio Member ix. Mayor, Metropolitan Corporation, ICT. Ex-officio Member x. One Member of National Assembly, elected from the Islamabad Capital Territory, to be nominated by the Prime Minister. Members xi. A total of four persons from the following categories: Members" }

/-- Section 7(1): seats on the Board, item by item (i Patron, ii Chairperson, iii–ix seven
ex-officio members, x one MNA, xi four appointed persons, xii the Director General). -/
def childBoardSeats : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1]

/-- Section 7(1) items iii–ix: the seats labelled "Ex-officio Member". -/
def childBoardLabelledExOfficio : Nat := 7

/-- Section 7(1) item xi: persons appointed from the four listed categories. -/
def childBoardAppointedPersons : Nat := 4

def childBoardMembersText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)"
    citation := "Section 7(2), (4)-(6)"
    pdfFile := childPdf
    pdfPage := 7
    verbatim := "shall be appointed by the Minister-in-charge from among persons having experience in the affairs of children and at least two of them shall be women. Each member shall be appointed for a term of three years, extendable once for another similar term. | (4) Five members, including two ex-officio members, shall constitute quorum for meeting of the Board. (5) Subject to quorum, decision taken by majority of the members present and voting shall be construed as decision of the Board. (6) The Board shall hold at least two meetings in a calendar year." }

/-- Section 7(2): minimum number of women among the four appointed persons. -/
def childBoardMinWomen : Nat := 2

/-- Section 7(2): the appointed persons include enough women (`women` of the four). -/
def childAppointeesValid (women : Nat) : Bool :=
  decide (childBoardMinWomen ≤ women) && decide (women ≤ childBoardAppointedPersons)

/-- Section 7(2): term of an appointed member, in years. -/
def childBoardTermYears : Nat := 3

/-- Section 7(2): terms an appointed member may serve ("extendable once for another similar
term"). -/
def childBoardMaxTerms : Nat := 2

/-- Section 7(4): members required for a quorum. -/
def childBoardQuorumMembers : Nat := 5

/-- Section 7(4): ex-officio members required within the quorum. -/
def childBoardQuorumExOfficio : Nat := 2

/-- Section 7(4): a meeting with `membersPresent` members, `exOfficioPresent` of them ex-officio,
is quorate. -/
def childBoardQuorate (membersPresent exOfficioPresent : Nat) : Bool :=
  decide (exOfficioPresent ≤ membersPresent) &&
    (decide (childBoardQuorumMembers ≤ membersPresent) &&
      decide (childBoardQuorumExOfficio ≤ exOfficioPresent))

/-- Section 7(5): "subject to quorum", a decision is taken by a majority of the members present
and voting. The sub-section provides no casting vote. -/
def childBoardDecisionCarries (membersPresent exOfficioPresent votesFor votesAgainst : Nat) :
    Bool :=
  childBoardQuorate membersPresent exOfficioPresent &&
    (decide (votesFor + votesAgainst ≤ membersPresent) && decide (votesAgainst < votesFor))

/-- Section 7(6): minimum Board meetings in a calendar year. -/
def childBoardMinMeetingsPerYear : Nat := 2

/-- **Fifteen seats; the quorum of five is exactly one-third of the Board.** The four appointed
persons cannot form a quorum by themselves (two ex-officio members are indispensable), and an
appointed member can serve at most six years. -/
theorem child_board_composition :
    childBoardSeats.length = 12 ∧ childBoardSeats.foldl (· + ·) 0 = 15 ∧
    childBoardLabelledExOfficio = 7 ∧ childBoardAppointedPersons = 4 ∧
    3 * childBoardQuorumMembers = childBoardSeats.foldl (· + ·) 0 ∧
    childBoardTermYears * childBoardMaxTerms = 6 ∧
    childBoardMinMeetingsPerYear = 2 ∧ childBoardSetupMonths = 3 := by
  decide +kernel

theorem child_appointees_women :
    childAppointeesValid 1 = false ∧ childAppointeesValid 2 = true ∧
    childAppointeesValid 4 = true ∧ childAppointeesValid 5 = false := by
  decide +kernel

/-- **Quorum needs both limbs (s. 7(4)):** five members with two ex-officio suffice; five members
with only one ex-officio, or four members all ex-officio, do not. -/
theorem child_quorum_examples :
    childBoardQuorate 5 2 = true ∧ childBoardQuorate 5 1 = false ∧
    childBoardQuorate 4 4 = false ∧ childBoardQuorate 15 7 = true ∧
    childBoardQuorate 5 6 = false := by
  decide +kernel

theorem child_quorum_sound {membersPresent exOfficioPresent : Nat}
    (h : childBoardQuorate membersPresent exOfficioPresent = true) :
    5 ≤ membersPresent ∧ 2 ≤ exOfficioPresent :=
  ⟨of_decide_eq_true (z_and_left (z_and_right h)),
   of_decide_eq_true (z_and_right (z_and_right h))⟩

/-- **No casting vote (s. 7(5)):** an equality of votes never produces a decision of the Board,
whatever the attendance. -/
theorem child_tied_vote_fails (membersPresent exOfficioPresent k : Nat) :
    childBoardDecisionCarries membersPresent exOfficioPresent k k = false :=
  z_and_false_right _ (z_and_false_right _ (decide_eq_false (Nat.lt_irrefl k)))

/-- **Present and voting:** abstentions do not count against a motion (3–2 with two abstaining
carries in a quorate meeting of seven), but nothing carries without a quorum. -/
theorem child_decision_examples :
    childBoardDecisionCarries 7 2 3 2 = true ∧
    childBoardDecisionCarries 7 2 2 3 = false ∧
    childBoardDecisionCarries 4 2 4 0 = false ∧
    childBoardDecisionCarries 5 2 4 2 = false := by
  decide +kernel

def childAssessmentText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)"
    citation := "Section 13(2)"
    pdfFile := childPdf
    pdfPage := 9
    verbatim := "(2) The comprehensive assessment shall be completed within thirty days of the completion of the initial assessment or exercise of emergency powers." }

/-- Section 13(2): days from the initial assessment (or the exercise of emergency powers) to
complete the comprehensive assessment. -/
def childComprehensiveAssessmentDays : Nat := 30

/-- Section 13(2): a comprehensive assessment completed on `completionDay` is in time against a
trigger on `triggerDay`. -/
def childAssessmentTimely (triggerDay completionDay : Nat) : Bool :=
  timelyAfter triggerDay completionDay childComprehensiveAssessmentDays

def childEmergencyText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)"
    citation := "Section 18(3)(b), (5)"
    pdfFile := childPdf
    pdfPage := 10
    verbatim := "(b) apply to the Court within twenty-four hours for a formal Emergency Protection order. | (5) Notwithstanding anything contained in sub-section (1) to (4), a child shall not be removed from his family, for a period exceeding three days, except through an interim order of the Court under exceptional circumstances to be recorded in writing." }

/-- Section 18(3)(b): hours within which the Child Protection Officer applies to the Court. -/
def childEmergencyApplicationHours : Nat := 24

/-- Section 18(5): days a child may be kept from his family without an interim court order. -/
def childRemovalMaxDaysWithoutOrder : Nat := 3

/-- Section 18(5), **duration limb only**: a removal lasting `daysRemoved` days satisfies the
sub-section if it does not exceed three days, or — beyond three days — if it is (i) through an
interim order of the Court **and** (ii) under exceptional circumstances recorded in writing; both
are required. For the first three days this check tests nothing but the length of the removal:
the removal must still satisfy s. 18(1)–(3) (reasonable cause to believe the child is in need of
care, immediate information to the parents or carer, interim placement, and the application to
the Court within twenty-four hours), none of which is tested here. -/
def childRemovalLawful (daysRemoved : Nat)
    (interimCourtOrder exceptionalCircumstancesRecorded : Bool) : Bool :=
  decide (daysRemoved ≤ childRemovalMaxDaysWithoutOrder) ||
    (interimCourtOrder && exceptionalCircumstancesRecorded)

/-- **Emergency timeline (s. 18):** the application to the Court is due within the first of the
three days (24 of 72 hours); on the fourth day the removal fails s. 18(5) without an interim
order, and also with an interim order that records no exceptional circumstances in writing. -/
theorem child_emergency_timeline :
    childEmergencyApplicationHours = 24 ∧
    childEmergencyApplicationHours * 3 = childRemovalMaxDaysWithoutOrder * 24 ∧
    childRemovalLawful 3 false false = true ∧ childRemovalLawful 4 false false = false ∧
    childRemovalLawful 4 true false = false ∧ childRemovalLawful 4 false true = false ∧
    childRemovalLawful 4 true true = true := by
  decide +kernel

/-- **Beyond three days only an interim court order in recorded exceptional circumstances will
do:** both limbs of the s. 18(5) exception are necessary. -/
theorem child_long_removal_needs_order {daysRemoved : Nat} {order recorded : Bool}
    (hlong : 3 < daysRemoved) (h : childRemovalLawful daysRemoved order recorded = true) :
    order = true ∧ recorded = true :=
  (z_or_elim h).elim
    (fun hd => absurd (of_decide_eq_true hd) (Nat.not_le_of_gt hlong))
    (fun ho => ⟨z_and_left ho, z_and_right ho⟩)

theorem child_assessment_boundary (triggerDay : Nat) :
    childAssessmentTimely triggerDay (triggerDay + 30) = true ∧
    childAssessmentTimely triggerDay (triggerDay + 30 + 1) = false :=
  ⟨(timelyAfter_boundary triggerDay 30).2.1, (timelyAfter_boundary triggerDay 30).2.2⟩

def childCourtText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)"
    citation := "Sections 20, 23, 24"
    pdfFile := childPdf
    pdfPage := 11
    verbatim := "20. Care of girl child.—Under no circumstances a girl-child shall be taken into care or remain under the care of a male chiId protection officer or a male caregiver. | 23. Appeal.—Any party to the proceedings may prefer an appeal against an order, including an interim order, passed by the Court, within a period of thirty days before the District Judge. 24. Review.—Where a court order is in force, any party may apply to the Court for review of the order within a period of fifteen days of passing of such order." }

/-- Section 20: a girl child may never be taken into, or remain in, the care of a male child
protection officer or male caregiver. -/
def childCarerPermitted (girlChild maleOfficerOrCaregiver : Bool) : Bool :=
  !(girlChild && maleOfficerOrCaregiver)

/-- Section 23: days to appeal to the District Judge. -/
def childAppealDays : Nat := 30

/-- Section 24: days from the passing of the order to apply for review. -/
def childReviewDays : Nat := 15

/-- Section 23: an appeal filed on `filingDay` against an order of `orderDay` is timely. -/
def childAppealTimely (orderDay filingDay : Nat) : Bool :=
  timelyAfter orderDay filingDay childAppealDays

/-- Section 24: a review application filed on `filingDay` against an order passed on `orderDay`
is timely. -/
def childReviewTimely (orderDay filingDay : Nat) : Bool :=
  timelyAfter orderDay filingDay childReviewDays

/-- **Review closes at half the appeal period:** fifteen days against thirty, so from day 16 to
day 30 only the appeal remains open. -/
theorem child_appeal_and_review (orderDay : Nat) :
    childAppealTimely orderDay (orderDay + 30) = true ∧
    childAppealTimely orderDay (orderDay + 30 + 1) = false ∧
    childReviewTimely orderDay (orderDay + 15) = true ∧
    childReviewTimely orderDay (orderDay + 15 + 1) = false ∧
    childAppealDays = 2 * childReviewDays :=
  ⟨(timelyAfter_boundary orderDay 30).2.1, (timelyAfter_boundary orderDay 30).2.2,
   (timelyAfter_boundary orderDay 15).2.1, (timelyAfter_boundary orderDay 15).2.2, rfl⟩

theorem child_review_closed_appeal_open :
    childReviewTimely 100 116 = false ∧ childAppealTimely 100 116 = true := by
  decide +kernel

/-- **Section 20 is absolute** ("under no circumstances"): the only excluded combination is a
girl child with a male officer or caregiver. -/
theorem child_girl_care_rule :
    childCarerPermitted true true = false ∧ childCarerPermitted true false = true ∧
    childCarerPermitted false true = true ∧ childCarerPermitted false false = true := by
  decide +kernel

def childPublicationText : StatutoryText :=
  { act := "Islamabad Capital Territory Child Protection Act, 2018 (XXI of 2018)"
    citation := "Section 28"
    pdfFile := childPdf
    pdfPage := 12
    verbatim := "(1) No report of a child made under the provisions of this Act shall be disclosed in media which leads to the identification of the child, nor shall any picture of such child be published, save that, for reasons to be recorded in writing, the Court may permit such disclosure, if in opinion of the Court such disclosure is in the best interests of the child. (2) Any person who contravenes the provisions of sub-section (1) shall be punishable by the Court with fine which may extend to fifty thousand rupees." }

/-- Section 28(2): fine ceiling for disclosing a child's identity or picture. -/
def childPublicationFineMaxRs : Nat := 50000

/-- Section 28(1): what the sub-section prohibits is disclosure in media of a report of a child
made under the Act "which leads to the identification of the child", and publication of any
picture of such child (the marginal note: a child "involved in any proceeding under this Act").
Such disclosure is permitted only when all three conditions hold: the Court permits it
(`courtPermits`), for reasons recorded in writing (`reasonsRecordedInWriting`), and in the
opinion of the Court the disclosure is in the best interests of the child
(`courtFindsBestInterests`). -/
def childDisclosurePermitted (courtPermits reasonsRecordedInWriting
    courtFindsBestInterests : Bool) : Bool :=
  courtPermits && (reasonsRecordedInWriting && courtFindsBestInterests)

/-- Section 28(2): a fine of `fineRs` is within the Court's power (fine only — the sub-section
provides no imprisonment). -/
def childPublicationFineLawful (fineRs : Nat) : Bool :=
  decide (fineRs ≤ childPublicationFineMaxRs)

theorem child_publication_fine_boundary :
    childPublicationFineMaxRs = 50000 ∧ childPublicationFineLawful 50000 = true ∧
    childPublicationFineLawful 50001 = false ∧
    childDisclosurePermitted false false false = false ∧
    childDisclosurePermitted true true true = true := by
  decide +kernel

/-- **Three conditions for identifying disclosure (s. 28(1)):** the Court's permission, written
reasons, and the Court's opinion that disclosure is in the child's best interests — permission
with written reasons but without that best-interests opinion does not suffice. -/
theorem child_disclosure_needs_best_interests {permits reasons bestInterests : Bool}
    (h : childDisclosurePermitted permits reasons bestInterests = true) :
    permits = true ∧ reasons = true ∧ bestInterests = true :=
  ⟨z_and_left h, z_and_left (z_and_right h), z_and_right (z_and_right h)⟩

/-! ## 9. Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023
(III of 2023)

Verified against the official PDF (5 pages). Extends to the ICT (s. 1(2)). The Act reaches only
*private* lending: the Federal or a Provincial Government and financial institutions are outside
the principal limb of the definition of "money lender" (s. 2(j)), which goes on to include the
person in charge of a lender's branch, liaison or other office and a pawn broker, and whose
Explanation deems the ICT-resident agent of a lender resident outside the ICT to be the money
lender in respect of that business.

The Act fixes a three-day clock for the justice of peace (s. 6) and thirty-day appeal clocks
(ss. 12, 13(4)) but **no clock for the trial itself**. The appeal clocks are formalized on the
face of this Act alone; the Limitation Act, 1908 overlay (ss. 4, 12(2), 29(2)(a)) is noted at
`interestAppealTimely` and not decided.

Drafting anomalies in the PDF, recorded but not "corrected": s. 5 reads "for is term which may
extend to five years"; s. 2(i) joins the three limbs of "molest" with "and"; s. 15 omits "lie"
("No suit, prosecution or other legal proceeding shall against any person"). -/

def interestMoneyLenderText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "Section 2(j) and Explanation"
    pdfFile := interestPdf
    pdfPage := 3
    verbatim := "(j) “money lender” means a person, other than the Federal or Provincial Government or a financial institution, who lends money on interest or deals in interest based transactions and includes any person appointed by him to be in-charge of a branch office or branch offices or a liaison office or any other office by whatever name called, of his principal place of business and a pawn broker who carries on the business, of taking goods and chattels In pawn or pledge for a loan, offering payday loans, small personal loans or credit chits; Explanation.—Where a money lender is resident outside the Islamabad Capital Territory, the agent of such person resident in that area, shall be deemed to be the money lender in respect of that business for the purposes of this Act;" }

/-- Section 2(j), principal ("means") limb: a person — other than the Federal or a Provincial
Government or a financial institution — who lends money on interest or deals in interest based
transactions. -/
def interestIsPrincipalMoneyLender (federalOrProvincialGovernment financialInstitution
    lendsOnInterestOrInterestBasedTransactions : Bool) : Bool :=
  !federalOrProvincialGovernment &&
    (!financialInstitution && lendsOnInterestOrInterestBasedTransactions)

/-- Section 2(j) with its inclusive limbs and Explanation. A person is a "money lender" if he is
within the principal limb (`interestIsPrincipalMoneyLender`) **or** within one of the extensions,
recorded by `deemedLocalAgentOrBranchOrPawnbroker`:

* a person appointed by a money lender to be in-charge of a branch office, liaison office or any
  other office, by whatever name called, of the lender's principal place of business;
* a pawn broker who carries on the business of taking goods and chattels in pawn or pledge for a
  loan, offering payday loans, small personal loans or credit chits;
* under the Explanation, the agent, resident in the ICT, of a money lender resident outside the
  ICT — deemed to be the money lender "in respect of that business".

Such a person is a money lender although he does not himself lend on interest. The words "other
than the Federal or Provincial Government or a financial institution" are printed inside the
principal limb; this function follows that placement and does not read the carve-out into the
inclusive limbs (whether it should be so read is a question of construction left to the flag,
which is to be set only for a person genuinely within one of the three extensions). -/
def interestIsMoneyLender (federalOrProvincialGovernment financialInstitution
    lendsOnInterestOrInterestBasedTransactions deemedLocalAgentOrBranchOrPawnbroker : Bool) :
    Bool :=
  interestIsPrincipalMoneyLender federalOrProvincialGovernment financialInstitution
      lendsOnInterestOrInterestBasedTransactions ||
    deemedLocalAgentOrBranchOrPawnbroker

/-- **Governments and financial institutions are not "money lenders" by reason of lending on
interest:** the principal limb of s. 2(j) excludes them, so the prohibition of s. 3 is confined
to private lending. (The conjuncts take the extension flag as `false`: a Government or bank that
merely lends.) -/
theorem interest_government_and_banks_excluded (lends : Bool) :
    interestIsMoneyLender true false lends false = false ∧
    interestIsMoneyLender false true lends false = false ∧
    interestIsMoneyLender false false true false = true :=
  ⟨rfl, rfl, rfl⟩

/-- **Office in-charges, pawn brokers and local agents are money lenders (s. 2(j) and
Explanation):** a person within one of the extensions is a money lender whatever the other
facts — in particular the ICT-resident agent of a lender resident outside the ICT, who does not
himself lend at all, is deemed to be the money lender in respect of that business. -/
theorem interest_deemed_money_lenders (government institution lends : Bool) :
    interestIsMoneyLender government institution lends true = true ∧
    interestIsMoneyLender false false false true = true ∧
    interestIsMoneyLender false false false false = false :=
  ⟨z_or_inr _ rfl, rfl, rfl⟩

def interestLendingPenaltyText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "Section 3(2)"
    pdfFile := interestPdf
    pdfPage := 4
    verbatim := "(2) Whoever contravenes the provisions of sub-section (1) shall be punished with imprisonment of either description which may extend to ten years but shall not be less than three years and shall also be liable to fine not exceeding one million rupees." }

/-- Section 3(2): private money lending on interest — imprisonment of not less than three and up
to ten years, and also liable to fine not exceeding Rs. 1,000,000. -/
def interestLendingBand : TermAndFineBand :=
  { minMonths := 3 * 12, maxMonths := 10 * 12, maxFineRs := 1000000 }

def interestAbetmentText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "Section 4"
    pdfFile := interestPdf
    pdfPage := 4
    verbatim := "4. Punishment for Abetment.— Whoever intentionally and willfully abets, engages, assists or aids the money lender in lending money or in recovery of interest or in interest based transaction in contravention of sub-section (1) of section 3 shall also be liable to the same punishment as provided in sub-section (2) of section 3 of this Act." }

/-- Section 4: abetment carries "the same punishment as provided in sub-section (2) of section
3". -/
def interestAbetmentBand : TermAndFineBand :=
  interestLendingBand

def interestMolestationText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "Section 5"
    pdfFile := interestPdf
    pdfPage := 4
    verbatim := "shall be punished with imprisonment of either description for is term which may extend to five years and shall also be liable to fine up to five hundred thousand rupees." }

/-- Section 5: molesting a borrower or debtor — imprisonment up to five years (no minimum), and
also liable to fine up to Rs. 500,000. -/
def interestMolestationBand : TermAndFineBand :=
  { minMonths := 0, maxMonths := 5 * 12, maxFineRs := 500000 }

/-- **The bands exactly as enacted** (months, months, rupees). -/
theorem interest_bands_exact :
    interestLendingBand = ⟨36, 120, 1000000⟩ ∧
    interestAbetmentBand = interestLendingBand ∧
    interestMolestationBand = ⟨0, 60, 500000⟩ := by
  decide +kernel

/-- **Money-lending band boundaries (s. 3(2)):** three years is the floor and ten the ceiling;
one month short or one month over is unlawful, as is a fine of Rs. 1,000,001. -/
theorem interest_lending_boundaries :
    interestLendingBand.admits 36 0 = true ∧
    interestLendingBand.admits 35 1000000 = false ∧
    interestLendingBand.admits 120 1000000 = true ∧
    interestLendingBand.admits 121 0 = false ∧
    interestLendingBand.admits 60 1000001 = false := by
  decide +kernel

/-- **Mandatory minimum of three years:** every sentence within s. 3(2) — and, by s. 4, every
sentence for abetment — carries at least 36 and at most 120 months' imprisonment and a fine of
at most Rs. 1,000,000. -/
theorem interest_lending_mandatory_minimum {months fineRs : Nat}
    (h : interestAbetmentBand.admits months fineRs = true) :
    36 ≤ months ∧ months ≤ 120 ∧ fineRs ≤ 1000000 :=
  ⟨(TermAndFineBand.admits_sound h).2.1, (TermAndFineBand.admits_sound h).2.2.1,
   (TermAndFineBand.admits_sound h).2.2.2⟩

/-- **No fine-only sentence for lending, abetment or molestation:** in each band imprisonment is
the primary punishment and the fine is "also" imposed. -/
theorem interest_fine_alone_never_suffices (fineRs : Nat) :
    interestLendingBand.admits 0 fineRs = false ∧
    interestAbetmentBand.admits 0 fineRs = false ∧
    interestMolestationBand.admits 0 fineRs = false :=
  ⟨TermAndFineBand.fine_only_rejected _ fineRs, TermAndFineBand.fine_only_rejected _ fineRs,
   TermAndFineBand.fine_only_rejected _ fineRs⟩

/-- **Molestation is punished at half the lending ceilings and without a floor:** five years
against ten, Rs. 500,000 against Rs. 1,000,000, and (unlike s. 3(2)) a one-month term is within
the band. -/
theorem interest_molestation_half :
    2 * interestMolestationBand.maxMonths = interestLendingBand.maxMonths ∧
    2 * interestMolestationBand.maxFineRs = interestLendingBand.maxFineRs ∧
    interestMolestationBand.admits 1 0 = true ∧
    interestMolestationBand.admits 60 500000 = true ∧
    interestMolestationBand.admits 61 0 = false ∧
    interestMolestationBand.admits 12 500001 = false := by
  decide +kernel

def interestComplaintText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "Sections 6, 8, 9"
    pdfFile := interestPdf
    pdfPage := 4
    verbatim := "6. Complaint.— A justice of peace shall, within three days on receipt of any application or complaint with regard to the commission of an offence under this Act, order the local police to, register a case against such person or group of persons. | 8. Offences to be tried by Court.— No Court inferior to that of Judicial Magistrate of the first class shall try an offence under this Act | an offence under this Act shall be cognizable, non-compoundable and non-bailable." }

/-- Section 6: days from receipt of a complaint within which the justice of peace orders the
police to register a case. -/
def interestRegistrationOrderDays : Nat := 3

/-- Section 6: an order made on `orderDay` on a complaint received on `receiptDay` is in time. -/
def interestRegistrationOrderTimely (receiptDay orderDay : Nat) : Bool :=
  timelyAfter receiptDay orderDay interestRegistrationOrderDays

/-- Procedural classification of an offence. -/
structure OffenceClassification where
  cognizable : Bool
  compoundable : Bool
  bailable : Bool
  deriving DecidableEq, Repr

/-- Section 9: offences under the Act are cognizable, non-compoundable and non-bailable. -/
def interestOffenceClassification : OffenceClassification :=
  { cognizable := true, compoundable := false, bailable := false }

theorem interest_complaint_and_classification (receiptDay : Nat) :
    interestRegistrationOrderTimely receiptDay (receiptDay + 3) = true ∧
    interestRegistrationOrderTimely receiptDay (receiptDay + 3 + 1) = false ∧
    interestOffenceClassification = ⟨true, false, false⟩ :=
  ⟨(timelyAfter_boundary receiptDay 3).2.1, (timelyAfter_boundary receiptDay 3).2.2, rfl⟩

def interestPrincipalAmountText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "Section 2(l)"
    pdfFile := interestPdf
    pdfPage := 3
    verbatim := "(l) “principal amount” in relation to loan means the amount actually lent to the debtor; and" }

def interestAdjustmentText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "Sections 7 and 10"
    pdfFile := interestPdf
    pdfPage := 4
    verbatim := "every obligation of any debtor or borrower to pay interest on debt or such part of interest shall stand extinguished. | 10. Adjustment of principal amount.— The trial court, if it is proved that the money lender committed an offence under this Act, shall order that the interest already paid to the money lender is considered as payment towards the principal amount: Provided that where the amount of interest paid by a borrower exceeds the principal amount, the court shall order the money lender to return such excess amount to the borrower." }

/-- Section 7: on commencement every obligation to pay interest on a debt stands extinguished —
whatever interest was contracted for, none remains payable. -/
def interestPayableAfterCommencement (_contractedInterestRs : Nat) : Nat :=
  0

/-- Section 10: principal still outstanding once interest already paid is treated as payment
towards the principal. `principalLentRs` is the "principal amount" of s. 2(l) — the amount
actually lent; `principalAlreadyPaidRs` is what the borrower has already repaid as principal;
`interestPaidRs` is the interest already paid, which the order treats as a further payment
towards the principal. Both payments are deducted. -/
def interestOutstandingPrincipal (principalLentRs principalAlreadyPaidRs interestPaidRs : Nat) :
    Nat :=
  principalLentRs - (principalAlreadyPaidRs + interestPaidRs)

/-- Section 10 proviso, literal text: "where the amount of interest paid by a borrower exceeds the
principal amount, the court shall order the money lender to return such excess amount" — the
excess of the interest paid over the principal amount (the amount actually lent, s. 2(l)). The
proviso compares interest paid with the principal amount and does not mention repayments of
principal. -/
def interestExcessToReturn (principalLentRs interestPaidRs : Nat) : Nat :=
  interestPaidRs - principalLentRs

/-- Arithmetic only: the amount by which everything the borrower has paid (principal repayments
plus interest) exceeds the amount lent. It coincides with the s. 10 proviso refund when no
principal has been repaid and can be larger otherwise. The proviso, read literally, orders the
return only of interest exceeding the principal amount; whether the further overpayment that
arises when principal repayments and interest together exceed the amount lent is also returnable
is a question of construction this definition does not decide. -/
def interestTotalOverpayment (principalLentRs principalAlreadyPaidRs interestPaidRs : Nat) : Nat :=
  (principalAlreadyPaidRs + interestPaidRs) - principalLentRs

/-- Section 10: the adjustment-and-refund order is made by the trial court **only "if it is
proved that the money lender committed an offence under this Act"**. Where that is proved the
order fixes the outstanding principal and the proviso refund; otherwise s. 10 yields no order
(`none`) — although s. 7 has in any case extinguished the obligation to pay interest. -/
def interestAdjustmentOrder (offenceByMoneyLenderProved : Bool)
    (principalLentRs principalAlreadyPaidRs interestPaidRs : Nat) : Option (Nat × Nat) :=
  if offenceByMoneyLenderProved then
    some (interestOutstandingPrincipal principalLentRs principalAlreadyPaidRs interestPaidRs,
      interestExcessToReturn principalLentRs interestPaidRs)
  else none

/-- **Section 10 accounting identity:** what remains owing plus everything already paid (as
principal or as interest) always equals the amount lent plus the total overpayment — once
interest is counted towards the principal, the borrower's payments are measured against exactly
the amount lent. -/
theorem interest_adjustment_conservation (principalLentRs principalAlreadyPaidRs
    interestPaidRs : Nat) :
    interestOutstandingPrincipal principalLentRs principalAlreadyPaidRs interestPaidRs +
        (principalAlreadyPaidRs + interestPaidRs) =
      principalLentRs +
        interestTotalOverpayment principalLentRs principalAlreadyPaidRs interestPaidRs := by
  show principalLentRs - (principalAlreadyPaidRs + interestPaidRs) +
      (principalAlreadyPaidRs + interestPaidRs) =
    principalLentRs + ((principalAlreadyPaidRs + interestPaidRs) - principalLentRs)
  by_cases h : principalAlreadyPaidRs + interestPaidRs ≤ principalLentRs
  · rw [z_sub_add_cancel h, z_sub_eq_zero h, Nat.add_zero]
  · have h' : principalLentRs ≤ principalAlreadyPaidRs + interestPaidRs :=
      Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [z_sub_eq_zero h', Nat.zero_add, Nat.add_comm principalLentRs, z_sub_add_cancel h']

/-- **Never both a balance and an overpayment:** if the payments made (principal and interest)
do not exceed the amount lent there is no overpayment and no proviso refund; if they reach it,
nothing remains outstanding. -/
theorem interest_adjustment_exclusive (principalLentRs principalAlreadyPaidRs
    interestPaidRs : Nat) :
    (principalAlreadyPaidRs + interestPaidRs ≤ principalLentRs →
      interestTotalOverpayment principalLentRs principalAlreadyPaidRs interestPaidRs = 0 ∧
      interestExcessToReturn principalLentRs interestPaidRs = 0) ∧
    (principalLentRs ≤ principalAlreadyPaidRs + interestPaidRs →
      interestOutstandingPrincipal principalLentRs principalAlreadyPaidRs interestPaidRs = 0) :=
  ⟨fun h => ⟨z_sub_eq_zero h,
      z_sub_eq_zero (Nat.le_trans (Nat.le_add_left interestPaidRs principalAlreadyPaidRs) h)⟩,
   fun h => z_sub_eq_zero h⟩

/-- **The literal proviso refund and the arithmetical overpayment:** the refund of interest in
excess of the principal amount never exceeds the borrower's total overpayment, and the two are
the same figure whenever no principal has been repaid. -/
theorem interest_refund_within_overpayment (principalLentRs principalAlreadyPaidRs
    interestPaidRs : Nat) :
    interestExcessToReturn principalLentRs interestPaidRs ≤
      interestTotalOverpayment principalLentRs principalAlreadyPaidRs interestPaidRs ∧
    interestTotalOverpayment principalLentRs 0 interestPaidRs =
      interestExcessToReturn principalLentRs interestPaidRs := by
  refine ⟨Nat.sub_le_sub_right (Nat.le_add_left interestPaidRs principalAlreadyPaidRs)
    principalLentRs, ?_⟩
  show (0 + interestPaidRs) - principalLentRs = interestPaidRs - principalLentRs
  rw [Nat.zero_add]

/-- **Worked examples (s. 10):** on a Rs. 100,000 loan with no principal repaid, Rs. 30,000 of
interest paid leaves Rs. 70,000 owing; Rs. 100,000 paid clears it exactly; Rs. 130,000 paid means
a Rs. 30,000 refund. Where Rs. 40,000 of principal has already been repaid, the same Rs. 30,000
of interest leaves Rs. 30,000 owing, not Rs. 70,000. Where Rs. 40,000 of principal and
Rs. 80,000 of interest have been paid, nothing is owing and the borrower is Rs. 20,000 over,
though the interest alone does not exceed the principal amount, so the literal proviso figure is
nil. Without proof of an offence by the money lender there is no s. 10 order at all. -/
theorem interest_adjustment_examples :
    interestOutstandingPrincipal 100000 0 30000 = 70000 ∧
    interestExcessToReturn 100000 30000 = 0 ∧
    interestOutstandingPrincipal 100000 0 100000 = 0 ∧
    interestExcessToReturn 100000 100000 = 0 ∧
    interestOutstandingPrincipal 100000 0 130000 = 0 ∧
    interestExcessToReturn 100000 130000 = 30000 ∧
    interestOutstandingPrincipal 100000 40000 30000 = 30000 ∧
    interestOutstandingPrincipal 100000 40000 80000 = 0 ∧
    interestExcessToReturn 100000 80000 = 0 ∧
    interestTotalOverpayment 100000 40000 80000 = 20000 ∧
    interestAdjustmentOrder true 100000 40000 30000 = some (30000, 0) ∧
    interestAdjustmentOrder false 100000 40000 30000 = none ∧
    interestPayableAfterCommencement 45000 = 0 := by
  decide +kernel

def interestAppealText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "Sections 12, 13(4), 16"
    pdfFile := interestPdf
    pdfPage := 5
    verbatim := "may within thirty days of such decision, sentence or order prefer an appeal under the provisions contained in chapter XXXI of the Code. | (4) An appeal shall, lie from an order passed, by a Court under sub-section (2) within thirty days excluding the time for obtaining a certified copy of the order | and within one hundred and twenty days from the commencement of this Act, make Rules for carrying out the purposes of this Act." }

/-- Section 12: days from the trial court's decision, sentence or order to appeal. -/
def interestAppealDays : Nat := 30

/-- Section 12, **on the face of this Act alone**: an appeal filed on `filingDay` against a
decision of `decisionDay` is within the thirty days the section states. This is not the whole
law of limitation for the appeal. Section 12 appeals are preferred to a court "under the
provisions contained in chapter XXXI of the Code", and by s. 29(2)(a) of the Limitation Act, 1908
the provisions of ss. 4 (court closed when the period expires) and 12(2) (the time requisite for
obtaining a copy of the sentence or order appealed from) of that Act apply to a period
prescribed by a special or local law unless expressly excluded by it. This Act nowhere mentions
the Limitation Act; whether its general overriding clause (s. 14) amounts to such an express
exclusion is not decided here. `interestAppealTimelyExcluding` gives the arithmetic when such
time is excluded. -/
def interestAppealTimely (decisionDay filingDay : Nat) : Bool :=
  timelyAfter decisionDay filingDay interestAppealDays

/-- Section 12 read with whatever time the general law excludes: an appeal is timely when filed
within thirty days plus `excludedDays` (for example the time requisite for obtaining a copy under
s. 12(2) of the Limitation Act, 1908, where s. 29(2)(a) of that Act applies it). Whether and how
much time is excluded is an input; this definition does not decide it. -/
def interestAppealTimelyExcluding (decisionDay filingDay excludedDays : Nat) : Bool :=
  timelyAfter decisionDay filingDay (interestAppealDays + excludedDays)

/-- Section 13(4): days to appeal an order recording satisfaction of a loan, "excluding the time
for obtaining a certified copy of the order". -/
def interestDepositAppealDays : Nat := 30

/-- Section 13(4): an appeal filed on `filingDay` against an order of `orderDay` is timely, the
`certifiedCopyDays` spent obtaining the certified copy being excluded. -/
def interestDepositAppealTimely (orderDay filingDay certifiedCopyDays : Nat) : Bool :=
  timelyAfter orderDay filingDay (interestDepositAppealDays + certifiedCopyDays)

/-- Section 16: days from commencement within which the Federal Government may make Rules. -/
def interestRulesDays : Nat := 120

/-- **Two thirty-day appeals; only s. 13(4) excludes copying time in terms.** On the face of the
Act, s. 13(4) expressly excludes "the time for obtaining a certified copy of the order" and s. 12
is silent, and the arithmetic below is that facial text and nothing more. It is **not** a claim
that a s. 12 appellant has no copying time in law: the Limitation Act, 1908 (ss. 4, 12(2),
29(2)(a)) applies its own exclusions to special-law appeal periods that do not expressly exclude
them (see `interestAppealTimely`, `interest_copy_time_example`). -/
theorem interest_appeal_clocks (day copyDays : Nat) :
    interestAppealTimely day (day + 30) = true ∧
    interestAppealTimely day (day + 30 + 1) = false ∧
    interestDepositAppealTimely day (day + (30 + copyDays)) copyDays = true ∧
    interestDepositAppealTimely day (day + (30 + copyDays) + 1) copyDays = false ∧
    interestRulesDays = 120 :=
  ⟨(timelyAfter_boundary day 30).2.1, (timelyAfter_boundary day 30).2.2,
   (timelyAfter_boundary day (30 + copyDays)).2.1,
   (timelyAfter_boundary day (30 + copyDays)).2.2, rfl⟩

/-- **Copy-time example.** With ten copying days a s. 13(4) appeal on day 40 is in time and on
day 41 late. A s. 12 appeal on day 31 is outside the thirty days stated in s. 12 read alone, and
is in time once ten days are excluded — which is the result if s. 12(2) of the Limitation Act,
1908 applies to it. Which of the last two conjuncts states the law is not decided here. -/
theorem interest_copy_time_example :
    interestDepositAppealTimely 100 140 10 = true ∧
    interestDepositAppealTimely 100 141 10 = false ∧
    interestAppealTimely 100 131 = false ∧
    interestAppealTimelyExcluding 100 131 10 = true ∧
    interestAppealTimelyExcluding 100 131 0 = interestAppealTimely 100 131 := by
  decide +kernel

/-! ## 10. Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021 (XLIX of 2021)

Verified against the official PDF (5 pages). Extends to the ICT (s. 1(2)).

The Act fixes **no fine or imprisonment of its own** (s. 4(1) refers to the Pakistan Penal Code
and other enactments), provides **no inquiry procedure and no appeal**, and its only clock is the
six-month rule-making period (s. 8(1)). Its service penalties (s. 4(2)) attach, on the text, only
to violations "in educational, care institutions, and in other alternative care setting". An
incident that falls in **none** of those three settings — one occurring only at a work place or
only within the Juvenile Justice System, both of which s. 3(2) also covers — is outside s. 4(2).
The settings overlap, however (s. 2(1)(a) even defines "care institutions" to include an
educational institution): a work-place or juvenile-justice incident that *also* takes place in
an educational institution, a care institution or another alternative care setting remains
within s. 4(2).

Drafting points in the PDF, recorded but not "corrected": s. 4(2) is ungrammatical ("shall be in
addition to other enactment, who violate"), and its minor penalty (iv) speaks of loss "caused to
government" although the sub-section also governs private institutions; s. 2(2) puts "words and
expression" in quotation marks. -/

def corporalChildText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021 (XLIX of 2021)"
    citation := "Section 2(1)(b)"
    pdfFile := corporalPdf
    pdfPage := 2
    verbatim := "(b) “child” means any person under the age of eighteen years;" }

/-- Section 2(1)(b): the age, in years, under which a person is a child. -/
def corporalChildAgeCeilingYears : Nat := 18

/-- Section 2(1)(b): a person of `ageYears` completed years is a child. -/
def corporalIsChild (ageYears : Nat) : Bool :=
  decide (ageYears < corporalChildAgeCeilingYears)

def corporalProhibitionText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021 (XLIX of 2021)"
    citation := "Section 3(2)"
    pdfFile := corporalPdf
    pdfPage := 3
    verbatim := "corporal punishment of children by any person is prohibited in all its forms, at work place, in schools and other educational institutions including formal, non-formal, and religious, both public and private, in child care institutions including foster care, rehabilitation centers and any other alternative care settings, both public and private, and in the Juvenile Justice System." }

/-- The settings enumerated in s. 3(2). (Section 3(1) separately declares, without reference to
any setting, that the child "shall not be made subject to corporal punishment".) -/
inductive CorporalSetting where
  | workPlace
  | educationalInstitution
  | childCareInstitution
  | alternativeCareSetting
  | juvenileJusticeSystem
  deriving DecidableEq, Repr

/-- Section 3(2): corporal punishment of a child is prohibited in every enumerated setting, public
or private, "notwithstanding anything contained in section 89 of the Pakistan Penal Code". -/
def corporalPunishmentProhibited (victimAgeYears : Nat) (_setting : CorporalSetting) : Bool :=
  corporalIsChild victimAgeYears

/-- **One age line across the two child statutes:** the Corporal Punishment Act ("under the age of
eighteen years") and the Child Protection Act ("has not attained the age of eighteen years")
classify every age identically. -/
theorem corporal_child_matches_child_protection (ageYears : Nat) :
    corporalIsChild ageYears = childIsChild ageYears :=
  rfl

theorem corporal_age_boundary :
    corporalIsChild 17 = true ∧ corporalIsChild 18 = false := by
  decide +kernel

/-- **No setting-based exception (s. 3(2)):** for a child the prohibition holds in every
enumerated setting, and it never extends to a person who has reached eighteen. -/
theorem corporal_prohibited_in_every_setting (setting : CorporalSetting) :
    corporalPunishmentProhibited 17 setting = true ∧
    corporalPunishmentProhibited 18 setting = false :=
  ⟨rfl, rfl⟩

def corporalPenaltiesText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021 (XLIX of 2021)"
    citation := "Section 4(2)-(3)"
    pdfFile := corporalPdf
    pdfPage := 4
    verbatim := "(2) The following minor and major penalties shall be in addition to other enactment, who violate the provisions of section 3 of this Act in educational, care institutions, and in other alternative care setting:— (a) Minor penalties: (i) censure; (ii) withholding, for a specific period, promotion or increment, otherwise than for unfitness for promotion or financial advancement in accordance with the rules or orders pertaining to the service or post; (iii) stoppage from promotion, for a specific period, at an efficiency bar in the time-scale, otherwise than for unfitness to cross such bar; and (iv) recovery from pay of the whole or any part of any pecuniary loss caused to government by negligence or breach of orders; and (b) Major penalties: (i) demotion to a lower post or time-scale, or to a lower stage in a time scale; (ii) compulsory retirement; (iii) removal from service; and (iv) dismissal from service. (3) Removal from service does not, but dismissal from service does, disqualify for future employment." }

/-- The eight service penalties of s. 4(2), in statutory order. -/
inductive CorporalServicePenalty where
  | censure
  | withholdingPromotionOrIncrement
  | stoppageAtEfficiencyBar
  | recoveryFromPay
  | demotion
  | compulsoryRetirement
  | removalFromService
  | dismissalFromService
  deriving DecidableEq, Repr

/-- Section 4(2)(a): the minor penalties. -/
def corporalMinorPenalties : List CorporalServicePenalty :=
  [.censure, .withholdingPromotionOrIncrement, .stoppageAtEfficiencyBar, .recoveryFromPay]

/-- Section 4(2)(b): the major penalties. -/
def corporalMajorPenalties : List CorporalServicePenalty :=
  [.demotion, .compulsoryRetirement, .removalFromService, .dismissalFromService]

/-- Section 4(2), one setting at a time: the service penalties attach to violations "in
educational, care institutions, and in other alternative care setting"; the work place and the
Juvenile Justice System are not named in this sub-section. An incident may fall in more than one
setting — use `corporalServicePenaltiesApplyToIncident` for the incident as a whole. -/
def corporalServicePenaltiesApply : CorporalSetting → Bool
  | .educationalInstitution => true
  | .childCareInstitution => true
  | .alternativeCareSetting => true
  | .workPlace => false
  | .juvenileJusticeSystem => false

/-- Section 4(2) for an incident: `settings` lists every s. 3(2) setting in which the incident
took place. The service penalties apply when **at least one** of them is an educational
institution, a care institution or another alternative care setting; they are excluded only when
the incident falls in none of the three. -/
def corporalServicePenaltiesApplyToIncident (settings : List CorporalSetting) : Bool :=
  settings.any corporalServicePenaltiesApply

/-- Section 4(3): dismissal from service disqualifies for future employment; removal from service
(and every lesser penalty) does not. -/
def corporalDisqualifiesForFutureEmployment : CorporalServicePenalty → Bool
  | .dismissalFromService => true
  | _ => false

/-- **Four minor and four major penalties,** with no penalty in both lists and every penalty in
one of them. -/
theorem corporal_penalty_lists :
    corporalMinorPenalties.length = 4 ∧ corporalMajorPenalties.length = 4 ∧
    (corporalMinorPenalties.all (fun p => !corporalMajorPenalties.contains p)) = true := by
  decide +kernel

theorem corporal_penalty_lists_exhaustive (p : CorporalServicePenalty) :
    (corporalMinorPenalties.contains p || corporalMajorPenalties.contains p) = true := by
  cases p <;> decide

/-- **Only dismissal disqualifies (s. 4(3)):** of the eight penalties exactly one bars future
employment, and it is a major penalty; removal from service — also major — does not. -/
theorem corporal_only_dismissal_disqualifies (p : CorporalServicePenalty)
    (h : corporalDisqualifiesForFutureEmployment p = true) : p = .dismissalFromService := by
  cases p <;> first | rfl | exact Bool.noConfusion h

theorem corporal_removal_versus_dismissal :
    corporalDisqualifiesForFutureEmployment .removalFromService = false ∧
    corporalDisqualifiesForFutureEmployment .dismissalFromService = true ∧
    corporalDisqualifiesForFutureEmployment .compulsoryRetirement = false := by
  decide +kernel

/-- **A gap between prohibition and service penalty:** s. 3(2) prohibits corporal punishment in
all five settings, but s. 4(2) names only three of them. An incident falling in **none** of the
three — at a work place only, in the Juvenile Justice System only, or in those two together —
attracts only s. 4(1) (the Penal Code and other enactments). The exclusion goes no further: a
work-place or juvenile-justice incident that also occurs in an educational institution, a care
institution or an alternative care setting remains covered by s. 4(2). -/
theorem corporal_service_penalty_gap :
    corporalPunishmentProhibited 10 .workPlace = true ∧
    corporalServicePenaltiesApply .workPlace = false ∧
    corporalPunishmentProhibited 10 .juvenileJusticeSystem = true ∧
    corporalServicePenaltiesApply .juvenileJusticeSystem = false ∧
    corporalServicePenaltiesApply .educationalInstitution = true ∧
    corporalServicePenaltiesApply .childCareInstitution = true ∧
    corporalServicePenaltiesApply .alternativeCareSetting = true ∧
    corporalServicePenaltiesApplyToIncident [.workPlace] = false ∧
    corporalServicePenaltiesApplyToIncident [.juvenileJusticeSystem] = false ∧
    corporalServicePenaltiesApplyToIncident [.workPlace, .juvenileJusticeSystem] = false ∧
    corporalServicePenaltiesApplyToIncident [.workPlace, .educationalInstitution] = true ∧
    corporalServicePenaltiesApplyToIncident [.juvenileJusticeSystem, .childCareInstitution] = true ∧
    corporalServicePenaltiesApplyToIncident
      [.juvenileJusticeSystem, .alternativeCareSetting] = true := by
  decide +kernel

/-- **Overlap keeps s. 4(2) alive:** adding a work-place or juvenile-justice character to an
incident never removes it from s. 4(2), and an incident is outside the sub-section exactly when
none of its settings is one of the three covered ones. -/
theorem corporal_service_penalties_overlap (s : CorporalSetting) (settings : List CorporalSetting) :
    corporalServicePenaltiesApplyToIncident (s :: settings) =
      (corporalServicePenaltiesApply s || corporalServicePenaltiesApplyToIncident settings) ∧
    corporalServicePenaltiesApplyToIncident (.workPlace :: settings) =
      corporalServicePenaltiesApplyToIncident settings ∧
    corporalServicePenaltiesApplyToIncident (.juvenileJusticeSystem :: settings) =
      corporalServicePenaltiesApplyToIncident settings ∧
    corporalServicePenaltiesApplyToIncident [] = false :=
  ⟨rfl, rfl, rfl, rfl⟩

def corporalCognizanceText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021 (XLIX of 2021)"
    citation := "Section 5"
    pdfFile := corporalPdf
    pdfPage := 4
    verbatim := "5. Cognizance of Offence.—Cognizance of offence under this Act shall be taken by a court of a magistrate upon complaint by the child on whom punishment is inflicted or the parent of such child or his next of kin." }

/-- Who presents the complaint on which a magistrate is asked to take cognizance. -/
inductive CorporalComplainant where
  | childPunished
  | parent
  | nextOfKin
  | otherPerson
  deriving DecidableEq, Repr

/-- Section 5: cognizance is taken on the complaint of the child, the child's parent, or his next
of kin. -/
def corporalComplaintCompetent : CorporalComplainant → Bool
  | .childPunished => true
  | .parent => true
  | .nextOfKin => true
  | .otherPerson => false

/-- **Closed class of complainants (s. 5):** the child, a parent or the next of kin — a teacher,
neighbour or NGO is not named. -/
theorem corporal_complainants :
    corporalComplaintCompetent .childPunished = true ∧
    corporalComplaintCompetent .parent = true ∧
    corporalComplaintCompetent .nextOfKin = true ∧
    corporalComplaintCompetent .otherPerson = false := by
  decide +kernel

def corporalPrivateInstitutionText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021 (XLIX of 2021)"
    citation := "Sections 6(3) and 8(1)"
    pdfFile := corporalPdf
    pdfPage := 5
    verbatim := "for entertaining complaints of corporal punishment; failing which will make them liable to the cancelation of registration. | 8. Rules.—(1) The Federal Government may, by notification in the official Gazette, make rules within six months after commencement of this Act." }

/-- Section 6(3): a private institution that fails to give the written undertaking at
registration is liable to cancellation of its registration. -/
def corporalRegistrationLiableToCancellation (undertakingSubmitted : Bool) : Bool :=
  !undertakingSubmitted

/-- Section 8(1): months after commencement within which the Federal Government may make rules. -/
def corporalRulesMonths : Nat := 6

theorem corporal_private_institutions_and_rules :
    corporalRegistrationLiableToCancellation false = true ∧
    corporalRegistrationLiableToCancellation true = false ∧
    corporalRulesMonths = 6 ∧ corporalChildAgeCeilingYears = childAgeCeilingYears := by
  decide +kernel

end Statutes.IslamabadCapitalTerritory
