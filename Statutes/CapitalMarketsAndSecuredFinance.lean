import Statutes.Source

/-! # Federal capital-markets, secured-finance, modaraba, investment-arbitration and admiralty rules

Formalization of exact statutory registration / perfection / priority clocks,
capital and shareholding floors and caps, creditor- and investor-protection
rules, governance and voting rules, appeal clocks and penalty ceilings across
eight federal statutes, each rule verified directly against the supplied
official Pakistan Code PDF and preceded by the verbatim text it formalizes:

1. **Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)**
   (as amended by Act XXXIII of 2021): 5-year registration term and repeatable
   5-year extensions filed in the last 6 months (ss. 23(2)(f), 24(2A)),
   15-working-day termination statement (s. 26(1)), 10-day modification after a
   name / identity change and the resulting gap in effectiveness (s. 30(2)),
   15-day rectification demand, 20-day show-cause ceiling and 4-day deemed
   postal receipt (ss. 31, 65(2)), 10-year record retention (s. 32(3)), the
   residual priority order (s. 35) with asymmetry and transitivity, the stated
   maximum amount (s. 39(1)), the 10-day acquisition-security-interest
   super-priority with the statutory Illustration (s. 42), bailee and banker's
   liens (ss. 43, 45) — the "before / after" tests of ss. 30(2) and 43 compare
   event instants, so same-day order counts — the 14-day enforcement demand and its Rs. 10 million
   dispensation proviso (s. 59(2)), the 20% / 60-day fresh-election right
   (s. 61), 14-day material information (s. 64(2)) and the 6-month transitional
   period (s. 73). *The Act creates no offence and prescribes no penalty.*
2. **Futures Market Act, 2016 (XIV of 2016)**: > 50% / ≥ 20% / ≥ 10% control
   thresholds (s. 2(2), (30), (50)), Rs. 500 million paid-up capital net of losses for a
   futures exchange and a clearing house, cumulative for a dual exchange
   (ss. 4(1)(a), 23(1)(a)), 7 / 14 / 30-day public consultation
   (ss. 7(3), 26(5), 114(4), 116(3)), 30-day decision after interim suspension
   (s. 11(2)), 3 + 3 month trading suspension against open-ended licence
   suspension (ss. 13(2), 65(5)), 30-day deemed cessation (ss. 16(2), 33(2),
   96(4)), 3 / 4-month reporting and 10-year records (ss. 18, 20, 35, 37, 63(3),
   68), 2-day defaulter report (s. 39(4)), 6 + 3 month TRE licensing (s. 47(3)),
   1-year licence and renewal one month before expiry (s. 52(3)), 7-day
   notifications (ss. 56 — an outer ceiling on an "as soon as is practicable"
   duty — and 67), customer-asset segregation (s. 62(1)),
   misconduct orders (s. 94), the offence and penalty bands of s. 104 and the
   60-day appeal with its adjournment limits (s. 106). *Board structure and
   independence are left to Commission directions (s. 115(2)(b)); the Act fixes
   no numbers for them.*
3. **Central Depositories Act, 1997 (XIX of 1997)**: record day for meetings
   (s. 5(4)), proportional bonus entitlement without fractions (s. 10(2)),
   damages-only relief (s. 11), pledgee-only release of a pledge (s. 12),
   reference day for inspection (s. 17(2)), exchange-member settlement rule
   (s. 26), fine and imprisonment ceilings (s. 28), 30-day review / 60-day
   appeal (s. 32) and the Schedule's 5-day transfer registration and nominee
   carve-out from "subsidiary".
4. **Stock Exchanges (Corporatisation, Demutualization and Integration) Act,
   2012 (XV of 2012)** (as amended by Act XXII of 2015): the 30 / 45 (120) /
   30 / 30 / 7 / 7-day corporatisation timetable (ss. 3–6), the **60% blocked /
   40% free** split of every initial shareholder's allotment with suspended
   voting (ss. 5(1)(c), 9(1)(c)), board and 40% capital limits on TRE
   certificate holders (s. 10), divestment of the blocked 60% — not more than
   40% to strategic investors, not less than 20% to the public, the remainder to
   financial institutions (s. 12(1)), extendable by the Commission (s. 12(1)
   proviso), the 51% strategic-investor ceiling after 3 years, relaxable after
   4 years (s. 13(2), (4)), 1% / 5% holding limits (s. 14), TRE registration and
   issuance clocks (s. 16), 15-day integration objections (s. 18(1)) and penalty
   ceilings (s. 19(2)).
5. **Corporate Restructuring Companies Act, 2016 (XXXII of 2016)** (as amended
   by Act XXXII of 2021): non-performing asset after more than one year of
   arrears (s. 2(1)(x)), approval / public-company / licence conditions (s. 4),
   transfer conditions and obligor notice (ss. 6, 8), the two-thirds-in-value
   scheme threshold, 14-calendar-day affidavit, 30-day leave petition and
   five-member, Gazette-notified Board of qualified professionals (s. 8A),
   90-day special bench (s. 8B) and the Rs. 50
   million + Rs. 200,000-a-day fine (s. 13). *The Act fixes no minimum capital
   and no tenure or quorum for the Board.*
6. **Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980
   (XXXI of 1980)**: Rs. 2.5 million paid-up capital (s. 5(1)(b)), Religious
   Board certificate (s. 10), minimum subscription, 15-day refund and 30-day
   certificates (s. 13), 6-month accounts (s. 14), 10% own subscription (save a
   s. 38 Gazette exemption) and 10%
   remuneration cap (ss. 17(3), 18), 10% enquiry threshold (s. 21), 12-month /
   90-day voluntary winding-up declaration (s. 22), the failure-to-file and
   > 50% loss grounds (s. 23),
   1-year winding up (s. 27(4)), 30 / 30 / 30 / 60-day appeals (ss. 19, 22, 30,
   32), punishment and penalty ceilings (ss. 31, 32, 41A), 30-day compliance
   notice (s. 36) and the 90% distribution test (s. 37). *The Religious Board's
   composition is left to rules (s. 9); no other capital tier appears in the
   Ordinance.*
7. **Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)**:
   registration of awards for the unsatisfied balance (s. 3), binding on the
   Government only as a party (s. 5), the Articles given the force of law
   (s. 8(1)), and — from the scheduled ICSID Convention — Council voting
   (Art. 7), terms and Panels (Arts. 10, 13, 15), uneven Tribunals, the 90-day
   constitution default and the nationality rule (Arts. 37–39), majority
   decisions (Art. 48), the 45-day supplementary decision (Art. 49(2)), 90-day
   / 3-year revision with provisional or ordered stay (Art. 51), 120-day /
   3-year annulment before a three-member ad hoc Committee with provisional or
   ordered stay (Art. 52), and the
   amendment, entry-into-force and denunciation clocks (Arts. 65–71).
8. **Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980)**:
   which High Courts sit in Admiralty (s. 3(1)), the eighteen heads of claim
   (s. 3(2)), actions in rem and the sister-ship rule (s. 4(2), (4), (7)),
   collision actions in personam (s. 5), the 2-year maritime-lien period (s. 6),
   the 30-day appeal to a Bench of two or more Judges and the judgment-or-final-
   order, one-lac and leave gates to the Supreme Court (s. 7), and the Federation's immunity from
   proceedings in rem (s. 9(2)). *Thirty days is the only appeal period in the
   Ordinance.*

Conventions. Percentages and fractions are compared by exact cross-multiplication
with no rounding; a denominator that must be positive is guarded explicitly.
Time points are natural-number indices in the provision's own unit (days,
working days, months, years) and are never converted into days (a statutory
"one year" is written as twelve months only in `fmaLicenceTermMonths` and
`modWindingUpTimely`); where a provision counts in years from an event and
precision matters, the anniversary date is taken as an argument rather than
computed. Where a provision turns on which of two events came first, the events
are `EventTime` instants (day plus same-day sequence). `Within limit trigger action` always includes
the chronological lower bound `trigger ≤ action`. Quotations reproduce the PDF
text (including its misprints) with only printer footnote markers removed. All
public theorems are kernel-checked with **zero axioms**. -/

namespace Statutes.CapitalMarketsAndSecuredFinance

private def fistaPdf : String :=
  "pdfs/administrator27f4302cf2520b106248552251687fba-2279556927e7.pdf"

private def fmaPdf : String :=
  "pdfs/administrator3b803701deccedb42d063004cef696b7-f94216b8d2a4.pdf"

private def cdaPdf : String :=
  "pdfs/administratoradaacbf03195f8ecadcf31db4a69c76d-01737c2c2ad7.pdf"

private def sedPdf : String :=
  "pdfs/administrator5f9c1f760dd21b9897220e63ea22d7c9-d77a26784a2e.pdf"

private def crcPdf : String :=
  "pdfs/administratord4de6784c485fadf5492d4b769c9a4ac-0c4dcc1c1466.pdf"

private def modPdf : String :=
  "pdfs/administratorc3c2d650c60a91b19394127ca461b283-6972cf9d4330.pdf"

private def iidPdf : String :=
  "pdfs/administrator8b9fe2715cfed1b257d1ecdbfe04b1ea-4520f01f6b43.pdf"

private def admPdf : String :=
  "pdfs/administratorb34362be18405a0754066473ad4b3b23-086167441688.pdf"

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

private theorem z_mul_lt_cancel_left {a b k : Nat} (h : k * a < k * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hba : b ≤ a := Nat.le_of_not_lt hab
    exact absurd h (Nat.not_lt_of_ge (Nat.mul_le_mul_left k hba))

private theorem z_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

private theorem z_add_left_cancel_le {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  rw [Nat.add_comm a b, Nat.add_comm a c] at h
  exact z_le_of_add_le_add_right h

private theorem z_add_sub_cancel_left (a b : Nat) : a + b - a = b := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]; exact ih

private theorem z_max_eq_left {a b : Nat} (h : b ≤ a) : max a b = a := by
  rw [Nat.max_def]
  by_cases hab : a ≤ b
  · rw [if_pos hab]; exact Nat.le_antisymm h hab
  · rw [if_neg hab]

private theorem z_max_eq_right {a b : Nat} (h : a ≤ b) : max a b = b := by
  rw [Nat.max_def, if_pos h]

/-- Percentage / fraction comparisons by exact cross-multiplication:
`k * a ≤ (k * m) * b ↔ a ≤ m * b` for `k > 0`. -/
private theorem z_pct_le_iff (k m a b : Nat) (hk : 0 < k) : k * a ≤ k * m * b ↔ a ≤ m * b := by
  rw [z_mul_assoc]
  exact ⟨z_mul_le_cancel_left hk, Nat.mul_le_mul_left k⟩

/-- Strict comparison scaled on the right: `k * a < (k * m) * b ↔ a < m * b` for `k > 0`. -/
private theorem z_pct_lt_iff_right (k m a b : Nat) (hk : 0 < k) : k * a < k * m * b ↔ a < m * b := by
  rw [z_mul_assoc]
  exact ⟨z_mul_lt_cancel_left, z_mul_lt_mul_left hk⟩

/-- A number cannot be both even and odd: `2 * j ≠ 2 * k + 1`. -/
private theorem z_even_ne_odd : ∀ (j k : Nat), 2 * j ≠ 2 * k + 1 := by
  intro j
  induction j with
  | zero => intro k h; exact Nat.noConfusion h
  | succ j ih =>
    intro k h
    cases k with
    | zero =>
      rw [Nat.mul_succ] at h
      exact Nat.noConfusion (Nat.succ.inj h)
    | succ k =>
      rw [Nat.mul_succ, Nat.mul_succ] at h
      exact ih k (Nat.succ.inj (Nat.succ.inj h))

/-! ### Shared statutory-clock vocabulary

`Within limit trigger action` is the house reading of "within `limit` days
(months, working days, …) of `trigger`": the act cannot precede its trigger
(`trigger ≤ action`) and must occur no later than `trigger + limit`. The unit is
whatever unit the quoted provision uses; no unit is ever converted. -/

def Within (limit trigger action : Nat) : Prop :=
  trigger ≤ action ∧ action ≤ trigger + limit

instance (limit trigger action : Nat) : Decidable (Within limit trigger action) :=
  inferInstanceAs (Decidable (trigger ≤ action ∧ action ≤ trigger + limit))

/-- A longer limit admits everything a shorter one does. -/
theorem within_mono {l l' t a : Nat} (hl : l ≤ l') (h : Within l t a) : Within l' t a :=
  ⟨h.1, Nat.le_trans h.2 (Nat.add_le_add_left hl t)⟩

/-- Two consecutive clocks compose additively. -/
theorem within_chain {l1 l2 a b c : Nat} (h1 : Within l1 a b) (h2 : Within l2 b c) :
    Within (l1 + l2) a c := by
  have h3 : b + l2 ≤ a + l1 + l2 := Nat.add_le_add_right h1.2 l2
  rw [Nat.add_assoc] at h3
  exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h2.2 h3⟩

/-- The last permitted moment is exactly `trigger + limit`. -/
theorem within_last (l t : Nat) : Within l t (t + l) :=
  ⟨Nat.le_add_right t l, Nat.le_refl _⟩

/-- One unit after `trigger + limit` is out of time. -/
theorem within_first_late (l t : Nat) : ¬ Within l t (t + l + 1) :=
  fun h => Nat.not_succ_le_self (t + l) h.2

/-- Nothing done before the trigger counts. -/
theorem within_not_before {l t a : Nat} (h : a < t) : ¬ Within l t a :=
  fun hw => Nat.lt_irrefl a (Nat.lt_of_lt_of_le h hw.1)

/-- Total of a list of successive periods. -/
def totalOf : List Nat → Nat
  | [] => 0
  | x :: xs => x + totalOf xs

/-- Every listed period is at most `cap`. -/
def eachAtMost (cap : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ cap ∧ eachAtMost cap xs

/-- Periods individually capped at `cap` total at most `cap * (number of periods)`. -/
theorem totalOf_le_of_eachAtMost (cap : Nat) (l : List Nat) (h : eachAtMost cap l) :
    totalOf l ≤ cap * l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx : x ≤ cap := h.1
    have hxs : totalOf xs ≤ cap * xs.length := ih h.2
    show x + totalOf xs ≤ cap * (xs.length + 1)
    rw [Nat.mul_succ, Nat.add_comm x]
    exact z_add_le_add hxs hx

/-- `n` periods each of exactly `cap` are individually compliant and total `cap * n`. -/
theorem totalOf_replicate (cap n : Nat) :
    (List.replicate n cap).length = n ∧ eachAtMost cap (List.replicate n cap) ∧
      totalOf (List.replicate n cap) = cap * n := by
  induction n with
  | zero => exact ⟨rfl, True.intro, rfl⟩
  | succ n ih =>
    refine ⟨congrArg Nat.succ ih.1, ⟨Nat.le_refl cap, ih.2.1⟩, ?_⟩
    show cap + totalOf (List.replicate n cap) = cap * (n + 1)
    rw [ih.2.2, Nat.mul_succ, Nat.add_comm]

/-- "`statutory`, or such later / longer / higher figure as may be allowed": the
statutory figure applies unless a regulator has fixed another one, and a figure
fixed below the statutory one has no effect (it is not "later" / "higher"). -/
def orLater (statutory : Nat) : Option Nat → Nat
  | none => statutory
  | some allowed => max statutory allowed

/-- An "or such later / higher" power can never reduce the statutory figure. -/
theorem orLater_ge (statutory : Nat) (allowed : Option Nat) : statutory ≤ orLater statutory allowed := by
  cases allowed with
  | none => exact Nat.le_refl statutory
  | some a => exact z_le_max_left statutory a

/-- An event instant, for provisions that turn on which of two events came first
("perfected before the bailment was created", "after such change but before
filing") rather than on a day count. `day` is the calendar-day index used by the
statutory clocks; `seq` orders events falling on the same day — a time of day
(e.g. minutes after midnight) or a registry / transaction sequence number; only
its order is used. -/
structure EventTime where
  day : Nat
  seq : Nat

/-- `a` strictly precedes `b`: an earlier day, or the same day and an earlier
`seq`. -/
def EventTime.before (a b : EventTime) : Prop :=
  a.day < b.day ∨ (a.day = b.day ∧ a.seq < b.seq)

instance (a b : EventTime) : Decidable (a.before b) :=
  inferInstanceAs (Decidable (a.day < b.day ∨ (a.day = b.day ∧ a.seq < b.seq)))

/-- `a` is at or before `b`. -/
def EventTime.atOrBefore (a b : EventTime) : Prop :=
  a.before b ∨ a = b

/-- No event precedes itself. -/
theorem EventTime.before_irrefl (a : EventTime) : ¬ a.before a :=
  fun h => h.elim (Nat.lt_irrefl _) (fun he => Nat.lt_irrefl _ he.2)

/-- Precedence is asymmetric. -/
theorem EventTime.before_asymm {a b : EventTime} (h : a.before b) : ¬ b.before a := by
  intro h'
  cases h with
  | inl hd =>
    cases h' with
    | inl hd' => exact Nat.lt_irrefl _ (Nat.lt_trans hd hd')
    | inr he' =>
      rw [he'.1] at hd
      exact Nat.lt_irrefl _ hd
  | inr he =>
    cases h' with
    | inl hd' =>
      rw [he.1] at hd'
      exact Nat.lt_irrefl _ hd'
    | inr he' => exact Nat.lt_irrefl _ (Nat.lt_trans he.2 he'.2)

/-- What happens at or before `b` does not come after it. -/
theorem EventTime.not_before_of_atOrBefore {a b : EventTime} (h : a.atOrBefore b) :
    ¬ b.before a := by
  cases h with
  | inl hab => exact EventTime.before_asymm hab
  | inr he =>
    rw [he]
    exact EventTime.before_irrefl b

/-! ## 1. Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016) -/

def fistaRegistrationTermText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 23(2)(f)"
    pdfFile := fistaPdf
    pdfPage := 18
    verbatim := "(f) term of the registration up to a maximum of five years;" }

/-- Longest term (in years) a financing statement may state under s. 23(2)(f). -/
def fistaMaxRegistrationTermYears : Nat := 5

/-- A stated registration term complies with s. 23(2)(f) when it does not exceed
five years. -/
def fistaRegistrationTermValid (termYears : Nat) : Prop :=
  termYears ≤ fistaMaxRegistrationTermYears

def fistaExtensionText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 24(2A) (first part)"
    pdfFile := fistaPdf
    pdfPage := 19
    verbatim := "The term of a registration may for a maximum period of five years from its expiry be extended at any time within six months before the then-current expiry date by filing a modification" }

def fistaExtensionRepeatText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 24(2A) (continued)"
    pdfFile := fistaPdf
    pdfPage := 20
    verbatim := "statement to that effect. The term of a registration may be extended in this way more than once." }

/-- Filing window for an extension under s. 24(2A). `sixMonthsBeforeExpiry` is
the calendar date six months before the then-current expiry date (supplied, not
computed, so that no month-to-day conversion is invented). The modification
statement must be filed on or after that date and *before* the expiry date. -/
def fistaExtensionFilingTimely (sixMonthsBeforeExpiry filingDate expiryDate : Nat) : Prop :=
  sixMonthsBeforeExpiry ≤ filingDate ∧ filingDate < expiryDate

/-- Each extension adds at most five years from the expiry it extends. -/
def fistaExtensionTermValid (extensionYears : Nat) : Prop :=
  extensionYears ≤ 5

/-- Total registered life (years): the initial term plus every extension. -/
def fistaRegistrationLifeYears (initialYears : Nat) (extensionYears : List Nat) : Nat :=
  initialYears + totalOf extensionYears

/-- A filing on the expiry date itself is not "before the then-current expiry
date". -/
theorem fista_extension_not_on_expiry_date (windowOpens expiryDate : Nat) :
    ¬ fistaExtensionFilingTimely windowOpens expiryDate expiryDate :=
  fun h => Nat.lt_irrefl expiryDate h.2

/-- With `n` extensions the registration can run for at most `5 * (n + 1)` years. -/
theorem fista_registration_life_bound (initialYears : Nat) (extensionYears : List Nat)
    (h0 : fistaRegistrationTermValid initialYears) (h : eachAtMost 5 extensionYears) :
    fistaRegistrationLifeYears initialYears extensionYears ≤ 5 * (extensionYears.length + 1) := by
  dsimp only [fistaRegistrationLifeYears]
  rw [Nat.mul_succ, Nat.add_comm initialYears]
  exact z_add_le_add (totalOf_le_of_eachAtMost 5 extensionYears h) h0

/-- Because s. 24(2A) allows extension "more than once", the Act sets no aggregate
ceiling: for every `n` there is a compliant chain of `n` extensions reaching
exactly `5 * (n + 1)` years. -/
theorem fista_registration_no_aggregate_cap (n : Nat) :
    ∃ extensionYears : List Nat, extensionYears.length = n ∧ eachAtMost 5 extensionYears ∧
      fistaRegistrationLifeYears 5 extensionYears = 5 * (n + 1) := by
  have h := totalOf_replicate 5 n
  refine ⟨List.replicate n 5, h.1, h.2.1, ?_⟩
  dsimp only [fistaRegistrationLifeYears]
  rw [h.2.2, Nat.mul_succ, Nat.add_comm]

def fistaTerminationText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 26(1)"
    pdfFile := fistaPdf
    pdfPage := 20
    verbatim := "A secured creditor shall, in relation to a registered financing statement, file a termination statement in the register within fifteen working days from the date of payment or satisfaction, in full, of the obligation to which the registered financing statement relates." }

/-- s. 26(1): the termination statement is due within fifteen *working* days from
full payment or satisfaction (both arguments are working-day indices). -/
def fistaTerminationFilingTimely (satisfiedWorkingDay filedWorkingDay : Nat) : Prop :=
  Within 15 satisfiedWorkingDay filedWorkingDay

/-- The fifteenth working day is in time; the sixteenth is not. -/
theorem fista_termination_deadline (d : Nat) :
    fistaTerminationFilingTimely d (d + 15) ∧ ¬ fistaTerminationFilingTimely d (d + 16) :=
  ⟨within_last 15 d, within_first_late 15 d⟩

def fistaNameChangeText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 30(2)"
    pdfFile := fistaPdf
    pdfPage := 21
    verbatim := "If the secured creditor fails to file a modification statement in relation to a registered financing statement in respect of a change under | within ten days of acquiring actual knowledge of such change | shall be ineffective against- (a) a competing security interest that has been perfected after such change but before filing of the modification statement by the secured creditor; and (b) a purchaser, lessee or licensee acquiring rights in the collateral after such change but before filing of the modification statement by the secured creditor." }

/-- Default under s. 30(2), viewed over the complete history: the secured creditor
acquired actual knowledge of the name / identity-number change on day `k` and
filed no modification statement by day `k + 10`. Without actual knowledge the
ten-day clock never starts. -/
def fistaModificationDefault : Option Nat → Option Nat → Prop
  | none, _ => False
  | some _, none => True
  | some knowledgeDay, some filedDay => knowledgeDay + 10 < filedDay

/-- "before filing of the modification statement": always true if none was ever
filed. Compared as event instants, so a same-day filing counts only if it came
first. -/
def fistaBeforeModification : Option EventTime → EventTime → Prop
  | none, _ => True
  | some filedAt, at_ => at_.before filedAt

/-- s. 30(2)(a)–(b): the registered financing statement is ineffective against a
competing interest perfected (or a purchaser, lessee or licensee acquiring
rights) at `thirdPartyAt` when the creditor defaulted (the ten-day clock counts
whole days from actual knowledge, `knowledgeDay`, to the day of filing) and the
third party came in *after* the change but *before* the modification statement
was filed. The two "after / before" conditions compare event instants
(`EventTime`), so a change at 9 a.m. precedes a purchase at 10 a.m. the same
day. -/
def fistaIneffectiveAgainst (changeAt : EventTime) (knowledgeDay : Option Nat)
    (modificationFiledAt : Option EventTime) (thirdPartyAt : EventTime) : Prop :=
  fistaModificationDefault knowledgeDay (modificationFiledAt.map EventTime.day) ∧
    changeAt.before thirdPartyAt ∧ fistaBeforeModification modificationFiledAt thirdPartyAt

/-- A modification filed within ten days of actual knowledge never triggers
s. 30(2), whoever intervened in the meantime. -/
theorem fista_timely_modification_keeps_effect (changeAt : EventTime) (knowledgeDay : Nat)
    (filedAt thirdPartyAt : EventTime) (h : filedAt.day ≤ knowledgeDay + 10) :
    ¬ fistaIneffectiveAgainst changeAt (some knowledgeDay) (some filedAt) thirdPartyAt := by
  intro hi
  have hd : knowledgeDay + 10 < filedAt.day := hi.1
  exact Nat.lt_irrefl filedAt.day (Nat.lt_of_le_of_lt h hd)

/-- No actual knowledge, no s. 30(2) default. -/
theorem fista_no_knowledge_no_default (changeAt : EventTime) (filed : Option EventTime)
    (thirdPartyAt : EventTime) :
    ¬ fistaIneffectiveAgainst changeAt none filed thirdPartyAt :=
  fun hi => hi.1

/-- Interests perfected (or rights acquired) at or before the change — on an
earlier day or earlier the same day — are untouched. -/
theorem fista_pre_change_third_party_unaffected (changeAt : EventTime) (k : Option Nat)
    (f : Option EventTime) (thirdPartyAt : EventTime) (h : thirdPartyAt.atOrBefore changeAt) :
    ¬ fistaIneffectiveAgainst changeAt k f thirdPartyAt :=
  fun hi => EventTime.not_before_of_atOrBefore h hi.2.1

/-- A late modification still cures prospectively: nobody arriving at or after
its filing can invoke s. 30(2). -/
theorem fista_late_modification_cures_prospectively (changeAt : EventTime) (k : Option Nat)
    (filedAt thirdPartyAt : EventTime) (h : filedAt.atOrBefore thirdPartyAt) :
    ¬ fistaIneffectiveAgainst changeAt k (some filedAt) thirdPartyAt :=
  fun hi => EventTime.not_before_of_atOrBefore h hi.2.2

/-- Worked gap: change and knowledge on day 0, modification only on day 20; a
competitor perfecting on day 5 takes free of the registration. -/
theorem fista_late_modification_gap_example :
    fistaIneffectiveAgainst ⟨0, 0⟩ (some 0) (some ⟨20, 0⟩) ⟨5, 0⟩ :=
  ⟨(by decide : 0 + 10 < 20), Or.inl (by decide), Or.inl (by decide)⟩

/-- Same-day order matters: with the change at 9 a.m. (minute 540) on day 0 and
the modification filed late on day 20, a purchaser acquiring rights at 10 a.m.
the same day takes free of the registration, while one who acquired at 8 a.m.,
before the change, does not. -/
theorem fista_same_day_change_before_purchase_example :
    fistaIneffectiveAgainst ⟨0, 540⟩ (some 0) (some ⟨20, 0⟩) ⟨0, 600⟩ ∧
      ¬ fistaIneffectiveAgainst ⟨0, 540⟩ (some 0) (some ⟨20, 0⟩) ⟨0, 480⟩ :=
  ⟨⟨(by decide : 0 + 10 < 20), Or.inr ⟨rfl, by decide⟩, Or.inl (by decide)⟩,
    fista_pre_change_third_party_unaffected _ _ _ _ (Or.inl (Or.inr ⟨rfl, by decide⟩))⟩

def fistaRectificationDemandText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 31(2)"
    pdfFile := fistaPdf
    pdfPage := 22
    verbatim := "A demand under sub-section (1) shall require the secured creditor to file, at its own expense, a modification statement or termination statement, as applicable, within fifteen days from the date of receiving such demand." }

/-- s. 31(2): the secured creditor has fifteen days from receiving a written
rectification demand to file the modification or termination statement. -/
def fistaRectificationFilingTimely (demandReceivedDay filedDay : Nat) : Prop :=
  Within 15 demandReceivedDay filedDay

def fistaDeemedReceiptText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 65(2)"
    pdfFile := fistaPdf
    pdfPage := 34
    verbatim := "A notice or demand given in accordance with sub-section (1) shall be deemed to have been given and received - (a) on the day of actual delivery, where the notice is sent by a courier; or (b) four days after the notice has been posted, where the notice is sent by registered post with acknowledgement due." }

/-- Modes of service for Part IV notices and demands under s. 65(1). -/
inductive FistaServiceMode where
  | courier
  | registeredPost
  deriving DecidableEq, Repr

/-- s. 65(2): deemed day of receipt. For a courier the argument is the day of
actual delivery; for registered post it is the day of posting. -/
def fistaDeemedReceiptDay : FistaServiceMode → Nat → Nat
  | FistaServiceMode.courier, deliveryDay => deliveryDay
  | FistaServiceMode.registeredPost, postedDay => postedDay + 4

/-- A demand posted by registered post on day `p` gives the secured creditor until
day `p + 19` (4 days' deemed receipt + 15 days), and not a day longer. -/
theorem fista_posted_demand_deadline (p : Nat) :
    fistaRectificationFilingTimely (fistaDeemedReceiptDay FistaServiceMode.registeredPost p) (p + 19) ∧
      ¬ fistaRectificationFilingTimely (fistaDeemedReceiptDay FistaServiceMode.registeredPost p) (p + 20) :=
  ⟨within_last 15 (p + 4), within_first_late 15 (p + 4)⟩

def fistaRegistrarShowCauseText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 31(4)"
    pdfFile := fistaPdf
    pdfPage := 22
    verbatim := "the registrar shall cause a written notice to be sent to the secured creditor calling upon him to show cause, within a time not exceeding twenty days from the date of receiving such notice, as to why the modification statement or termination statement, as applicable, should not be filed." }

/-- s. 31(4): the time the registrar allows for showing cause may not exceed
twenty days from receipt of the notice. -/
def fistaShowCauseTimeValid (allowedDays : Nat) : Prop :=
  allowedDays ≤ 20

/-- Cause shown on `responseDay` is within a valid show-cause period. -/
def fistaShowCauseTimely (allowedDays noticeReceivedDay responseDay : Nat) : Prop :=
  fistaShowCauseTimeValid allowedDays ∧ Within allowedDays noticeReceivedDay responseDay

/-- Whatever period the registrar fixes, a show-cause notice posted by registered
post on day `q` can keep the matter open no later than day `q + 24`. -/
theorem fista_show_cause_outer_bound (allowedDays q responseDay : Nat)
    (h : fistaShowCauseTimely allowedDays
      (fistaDeemedReceiptDay FistaServiceMode.registeredPost q) responseDay) :
    responseDay ≤ q + 24 := by
  have hw : Within 20 (q + 4) responseDay := within_mono h.1 h.2
  exact hw.2

def fistaRecordRetentionText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 32(3)"
    pdfFile := fistaPdf
    pdfPage := 22
    verbatim := "the Registry shall retain records of a registered financing statement and any modification statement and termination statement in respect thereof for a period of ten years from the date on which the termination statement was filed pursuant to section 26 or section 31." }

/-- s. 32(3): years for which the Registry keeps the records after the
termination statement was filed. -/
def fistaRecordRetentionYears : Nat := 10

/-- The Registry must still hold the records `yearsSinceTermination` whole years
after the termination statement was filed. -/
def fistaRecordsMustStillBeHeld (yearsSinceTermination : Nat) : Prop :=
  yearsSinceTermination < fistaRecordRetentionYears

/-- The retention period is twice the longest single registration term. -/
theorem fista_retention_twice_max_term :
    fistaRecordRetentionYears = 2 * fistaMaxRegistrationTermYears := by
  decide

def fistaGeneralPriorityText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 35(a)–(b)"
    pdfFile := fistaPdf
    pdfPage := 23
    verbatim := "(a) between security interests that have not been perfected, the first in time to create the security interest shall prevail; (b) a perfected security interest has priority over a security interest that has not been perfected" }

def fistaGeneralPriorityPerfectedText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 35(c)"
    pdfFile := fistaPdf
    pdfPage := 24
    verbatim := "(c) between perfected security interests, the first in time to perfect the security interest in accordance with section 14 shall prevail." }

/-- Residual priority rule of s. 35 ("unless otherwise provided in this Part V")
between interests `A` and `B` in the same collateral, each described by its
creation time and (if perfected) its perfection time:
(a) both unperfected — first to be created; (b) perfected beats unperfected;
(c) both perfected — first to perfect. -/
def fistaGeneralPriority (createdA : Nat) (perfectedA : Option Nat)
    (createdB : Nat) (perfectedB : Option Nat) : Prop :=
  match perfectedA, perfectedB with
  | some pa, some pb => pa < pb
  | some _, none => True
  | none, some _ => False
  | none, none => createdA < createdB

/-- s. 35(b): a perfected interest outranks an unperfected one however much
earlier the latter was created. -/
theorem fista_perfected_beats_unperfected (createdA perfectedAt createdB : Nat) :
    fistaGeneralPriority createdA (some perfectedAt) createdB none ∧
      ¬ fistaGeneralPriority createdB none createdA (some perfectedAt) :=
  ⟨True.intro, fun h => h⟩

/-- The s. 35 ordering never ranks two interests ahead of each other. -/
theorem fista_general_priority_asymmetric (ca cb : Nat) (pa pb : Option Nat)
    (h : fistaGeneralPriority ca pa cb pb) : ¬ fistaGeneralPriority cb pb ca pa := by
  cases pa with
  | none =>
    cases pb with
    | none =>
      intro h'
      have h1 : ca < cb := h
      have h2 : cb < ca := h'
      exact Nat.lt_irrefl ca (Nat.lt_trans h1 h2)
    | some b => exact False.elim h
  | some a =>
    cases pb with
    | none => exact fun h' => h'
    | some b =>
      intro h'
      have h1 : a < b := h
      have h2 : b < a := h'
      exact Nat.lt_irrefl a (Nat.lt_trans h1 h2)

/-- The s. 35 ordering is transitive, so it can never produce a priority circle
among three interests. -/
theorem fista_general_priority_transitive (ca cb cc : Nat) (pa pb pc : Option Nat)
    (h1 : fistaGeneralPriority ca pa cb pb) (h2 : fistaGeneralPriority cb pb cc pc) :
    fistaGeneralPriority ca pa cc pc := by
  cases pa <;> cases pb <;> cases pc <;>
    first
    | exact False.elim h1
    | exact False.elim h2
    | exact True.intro
    | exact Nat.lt_trans h1 h2

def fistaPriorityLimitText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 39(1)"
    pdfFile := fistaPdf
    pdfPage := 24
    verbatim := "If a financing statement or Form 10 is required to state a maximum amount secured, then the priority of a security interest that is perfected by that financing statement or Form 10 is limited to the maximum amount as stated in the registered financing statement or Form 10, as applicable." }

/-- s. 39(1): amount of the secured obligation that enjoys the interest's
priority. `statedMaximum = none` means no maximum had to be stated (e.g. an
absolute transfer of receivables under s. 23(2)(g)). -/
def fistaPriorityCoveredAmount (statedMaximum : Option Nat) (amountOwed : Nat) : Nat :=
  match statedMaximum with
  | none => amountOwed
  | some maximum => min amountOwed maximum

/-- Priority never extends beyond the stated maximum nor beyond what is owed. -/
theorem fista_priority_covered_amount_bounds (maximum amountOwed : Nat) :
    fistaPriorityCoveredAmount (some maximum) amountOwed ≤ maximum ∧
      fistaPriorityCoveredAmount (some maximum) amountOwed ≤ amountOwed :=
  ⟨z_min_le_right amountOwed maximum, z_min_le_left amountOwed maximum⟩

def fistaAcquisitionPriorityText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 42(1)"
    pdfFile := fistaPdf
    pdfPage := 25
    verbatim := "An acquisition security interest in collateral that is perfected by registration as provided under this Act within ten days of the date on which the customer takes possession of the collateral shall have priority over all other competing security interests in the same collateral irrespective of the time of perfection of such competing security interests." }

def fistaAcquisitionIllustrationText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 42, Illustration"
    pdfFile := fistaPdf
    pdfPage := 25
    verbatim := "of Customer B (an entity) that was perfected by registration in the register on 1st December. | Customer B leases a car from Secured Creditor C pursuant to a finance lease agreement on 1st February. | Secured Creditor C also perfects its security interest in the car by registration in the register on 4th February. Secured Creditor C will have priority over Secured Creditor A." }

/-- s. 42(1) super-priority of an acquisition security interest (the Act's
purchase-money interest): it must be perfected by registration no later than ten
days after the customer takes possession. Only the outer limit is modelled: the
sub-section does not exclude registration *before* possession, and s. 23(3)
expressly allows a financing statement to be filed in advance. -/
def fistaAcquisitionSuperPriority (possessionDay registrationDay : Nat) : Prop :=
  registrationDay ≤ possessionDay + 10

/-- Day ten after possession qualifies; day eleven does not. -/
theorem fista_acquisition_grace_boundary (possessionDay : Nat) :
    fistaAcquisitionSuperPriority possessionDay (possessionDay + 10) ∧
      ¬ fistaAcquisitionSuperPriority possessionDay (possessionDay + 11) :=
  ⟨Nat.le_refl _, Nat.not_succ_le_self (possessionDay + 10)⟩

/-- The statutory Illustration, counting days from 1 December (day 0): the car is
leased on 1 February (day 62) and C registers on 4 February (day 65). Under
s. 35(c) alone A, perfected on day 0, would rank first; C nevertheless qualifies
for s. 42(1) super-priority, and would have lost it by registering on
12 February (day 73). -/
theorem fista_acquisition_illustration :
    fistaGeneralPriority 0 (some 0) 62 (some 65) ∧
      fistaAcquisitionSuperPriority 62 65 ∧ ¬ fistaAcquisitionSuperPriority 62 73 := by
  refine ⟨?_, ?_, ?_⟩
  · show 0 < 65
    decide
  · show 65 ≤ 62 + 10
    decide
  · show ¬ 73 ≤ 62 + 10
    decide

def fistaBaileeLienText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 43"
    pdfFile := fistaPdf
    pdfPage := 25
    verbatim := "A secured creditor shall have priority over a bailee having a lien in respect of the collateral under section 170 of the Contract Act, 1872 (IX of 1872), provided the security interest was perfected before the bailment was created." }

/-- s. 43: the secured creditor outranks a bailee's s. 170 Contract Act lien only
if the security interest was perfected before the bailment was created. The two
events are compared as event instants (`EventTime`), so perfection at 9 a.m.
precedes a bailment created at noon the same day. -/
def fistaSecuredCreditorBeatsBailee : Option EventTime → EventTime → Prop
  | none, _ => False
  | some perfectedAt, bailmentCreatedAt => perfectedAt.before bailmentCreatedAt

/-- Perfecting at the very moment of the bailment (or later, or never) is not
"before the bailment was created". -/
theorem fista_bailee_keeps_priority_unless_earlier_perfection (bailmentAt perfectedAt : EventTime)
    (h : bailmentAt.atOrBefore perfectedAt) :
    ¬ fistaSecuredCreditorBeatsBailee (some perfectedAt) bailmentAt ∧
      ¬ fistaSecuredCreditorBeatsBailee none bailmentAt :=
  ⟨fun hs => EventTime.not_before_of_atOrBefore h hs, fun hn => hn⟩

/-- Same-day order decides: perfection at 9 a.m. (minute 540) beats a bailment
created at noon (minute 720) on the same day; perfection at noon on that day,
simultaneous with the bailment, does not. -/
theorem fista_same_day_perfection_before_bailment_example :
    fistaSecuredCreditorBeatsBailee (some ⟨0, 540⟩) ⟨0, 720⟩ ∧
      ¬ fistaSecuredCreditorBeatsBailee (some ⟨0, 720⟩) ⟨0, 720⟩ :=
  ⟨Or.inr ⟨rfl, by decide⟩, EventTime.before_irrefl _⟩

def fistaBankersLienText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 45"
    pdfFile := fistaPdf
    pdfPage := 25
    verbatim := "under section 171 of the Contract Act, 1872 (IX of 1872) shall have priority over a secured creditor unless such bank has in writing waived of its bankers' lien." }

/-- s. 45: a bank's banker's lien prevails over the secured creditor unless the
bank has waived the lien in writing. -/
def fistaBankersLienPrevails (waivedInWriting : Bool) : Prop :=
  waivedInWriting = false

/-- Only a written waiver displaces the banker's lien. -/
theorem fista_bankers_lien_displaced_only_by_written_waiver (waivedInWriting : Bool) :
    ¬ fistaBankersLienPrevails waivedInWriting ↔ waivedInWriting = true := by
  cases waivedInWriting
  · exact ⟨fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ h => Bool.noConfusion h⟩

def fistaDemandNoticeText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 59(2) and proviso"
    pdfFile := fistaPdf
    pdfPage := 31
    verbatim := "the secured creditor may give a written notice of demand to the customer in writing and require the customer to satisfy his obligation within fourteen days from the date of receipt of the notice. | Provided that the secured creditor may dispense with such notice if -(a) in the reasonable opinion of the secured creditor, the collateral is in danger of being wasted, misappropriated or is perishable; or (b) the amount of finance exceeds ten million rupees and the security agreement provides for such dispensation." }

/-- s. 59(2): the customer has fourteen days from receipt of the notice of
demand to satisfy the obligation. -/
def fistaDemandSatisfactionTimely (noticeReceivedDay satisfiedDay : Nat) : Prop :=
  Within 14 noticeReceivedDay satisfiedDay

/-- Proviso to s. 59(2): the notice may be dispensed with if (a) the collateral
is, in the creditor's reasonable opinion, in danger of being wasted or
misappropriated or is perishable, or (b) the finance *exceeds* ten million
rupees *and* the security agreement provides for dispensation. -/
def fistaDemandNoticeDispensable (collateralAtRisk : Bool) (financeRupees : Nat)
    (agreementAllowsDispensation : Bool) : Prop :=
  collateralAtRisk = true ∨ (10000000 < financeRupees ∧ agreementAllowsDispensation = true)

/-- Finance of exactly Rs. 10,000,000 does not "exceed" ten million rupees, so a
contractual dispensation clause alone is not enough at that figure. -/
theorem fista_demand_notice_ten_million_boundary :
    ¬ fistaDemandNoticeDispensable false 10000000 true ∧
      fistaDemandNoticeDispensable false 10000001 true := by
  refine ⟨?_, Or.inr ⟨by decide, rfl⟩⟩
  intro h
  cases h with
  | inl hr => exact Bool.noConfusion hr
  | inr hb => exact absurd hb.1 (by decide)

/-- Size alone never dispenses with the notice: without a dispensation clause and
without collateral at risk the notice stands whatever the amount. -/
theorem fista_demand_notice_size_alone_insufficient (financeRupees : Nat) :
    ¬ fistaDemandNoticeDispensable false financeRupees false := by
  intro h
  cases h with
  | inl hr => exact Bool.noConfusion hr
  | inr hb => exact Bool.noConfusion hb.2

def fistaFreshElectionText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 61"
    pdfFile := fistaPdf
    pdfPage := 32
    verbatim := "where a secured creditor acquires twenty percent or more of the voting securities of a company in his own name upon enforcement of a security interest over securities, he may require the company to hold a fresh election of directors in accordance with the procedure laid down in section 178 of the Companies Act, 2017 (XIX of 2017) within sixty days of the secured creditor requesting the same." }

/-- s. 61: a secured creditor who acquires 20% or more of a company's voting
securities in his own name on enforcement may require a fresh election of
directors (`totalVotingSecurities > 0` guards the percentage). -/
def fistaMayRequireFreshElection (acquired totalVotingSecurities : Nat) : Prop :=
  0 < totalVotingSecurities ∧ 20 * totalVotingSecurities ≤ 100 * acquired

/-- The election must be held within sixty days of the creditor's request. -/
def fistaFreshElectionTimely (requestDay electionDay : Nat) : Prop :=
  Within 60 requestDay electionDay

/-- The 20% trigger is exactly "at least one share in five". -/
theorem fista_fresh_election_iff_one_fifth (acquired total : Nat) :
    fistaMayRequireFreshElection acquired total ↔ 0 < total ∧ total ≤ 5 * acquired := by
  dsimp only [fistaMayRequireFreshElection]
  constructor
  · exact fun h => ⟨h.1, (z_pct_le_iff 20 5 total acquired (by decide)).mp h.2⟩
  · exact fun h => ⟨h.1, (z_pct_le_iff 20 5 total acquired (by decide)).mpr h.2⟩

/-- Exactly 20 of 100 voting securities suffices; 19 of 100 does not. -/
theorem fista_fresh_election_boundary :
    fistaMayRequireFreshElection 20 100 ∧ ¬ fistaMayRequireFreshElection 19 100 := by
  dsimp only [fistaMayRequireFreshElection]
  decide

def fistaMaterialInformationText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 64(2)"
    pdfFile := fistaPdf
    pdfPage := 33
    verbatim := "A secured creditor shall, upon receiving a written demand under sub-section (1), provide the material information to the customer within fourteen days of receiving the demand." }

/-- s. 64(2): material information is due within fourteen days of the customer's
written demand being received. -/
def fistaMaterialInformationTimely (demandReceivedDay providedDay : Nat) : Prop :=
  Within 14 demandReceivedDay providedDay

/-- The customer's fourteen-day information right and fourteen-day payment window
are equally long, and both are shorter than the creditor's own fifteen-day
rectification window. -/
theorem fista_fourteen_day_windows_within_fifteen (t a : Nat)
    (h : fistaMaterialInformationTimely t a) :
    fistaDemandSatisfactionTimely t a ∧ fistaRectificationFilingTimely t a :=
  ⟨h, within_mono (by decide) h⟩

def fistaTransitionalPeriodText : StatutoryText :=
  { act := "Financial Institutions (Secured Transactions) Act, 2016 (XXXI of 2016)"
    citation := "Section 73(1)(c), (3)–(4)"
    pdfFile := fistaPdf
    pdfPage := 35
    verbatim := "“transitional period” means the period of six months after the | Upon perfection under sub-section (2), a prior security interest shall retain priority from the date it was perfected under prior law and shall have priority over a security interest created and perfected after the commencement of this Act. | If a prior security interest is perfected after the transitional period, such prior security interest shall be deemed to have priority from the date of actual perfection in the event of a conflict with a security interest created and perfected after the commencement of this Act or a prior security interest perfected during the transitional period." }

/-- s. 73(1)(c): length of the transitional period, in months, after the
notification operationalising the Registry. -/
def fistaTransitionalPeriodMonths : Nat := 6

/-- s. 73(3)–(4): date from which a prior security interest ranks once perfected
under the Act — its prior-law perfection date if it is perfected during the
transitional period, otherwise only the date of actual perfection. -/
def fistaPriorInterestPriorityDate (priorLawPerfectionDate actualPerfectionDate : Nat)
    (perfectedInTransitionalPeriod : Bool) : Nat :=
  if perfectedInTransitionalPeriod = true then priorLawPerfectionDate else actualPerfectionDate

/-- Missing the transitional period can only postpone, never improve, the
priority date of a prior security interest. -/
theorem fista_transitional_delay_never_improves (priorLawDate actualDate : Nat)
    (h : priorLawDate ≤ actualDate) :
    fistaPriorInterestPriorityDate priorLawDate actualDate true ≤
      fistaPriorInterestPriorityDate priorLawDate actualDate false :=
  h

/-! ## 2. Futures Market Act, 2016 (XIV of 2016) -/

def fmaMajorityShareholderText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 2(30)"
    pdfFile := fmaPdf
    pdfPage := 10
    verbatim := "“majority shareholder” means shareholder who holds, owns or control, directly or indirectly, more than fifty per cent of the shares having voting rights in a company or who, for other reasons, has domination or control of the company and includes group of shareholders who collectively own more than fifty per cent of shares or otherwise have that domination or control;" }

/-- Numeric limb of the "majority shareholder" definition: more than fifty per
cent of the shares having voting rights. (The definition also reaches anyone who
"for other reasons, has domination or control"; that limb is not numeric.) -/
def fmaMajorityByHolding (votingSharesHeld totalVotingShares : Nat) : Prop :=
  50 * totalVotingShares < 100 * votingSharesHeld

/-- "More than fifty per cent" is exactly "more than half". -/
theorem fma_majority_iff_more_than_half (held total : Nat) :
    fmaMajorityByHolding held total ↔ total < 2 * held :=
  z_pct_lt_iff_right 50 2 total held (by decide)

/-- Two holders of disjoint blocks cannot both be majority shareholders by
holding. -/
theorem fma_no_two_disjoint_majority_holders (heldA heldB total : Nat)
    (hDisjoint : heldA + heldB ≤ total)
    (hA : fmaMajorityByHolding heldA total) : ¬ fmaMajorityByHolding heldB total := by
  intro hB
  have a : total < 2 * heldA := (fma_majority_iff_more_than_half heldA total).mp hA
  have b : total < 2 * heldB := (fma_majority_iff_more_than_half heldB total).mp hB
  have hsum : total + total < 2 * heldA + 2 * heldB := Nat.add_lt_add a b
  rw [← Nat.mul_add] at hsum
  have hcap : 2 * (heldA + heldB) ≤ 2 * total := Nat.mul_le_mul_left 2 hDisjoint
  rw [Nat.two_mul total] at hcap
  exact Nat.lt_irrefl (total + total) (Nat.lt_of_lt_of_le hsum hcap)

def fmaAssociateText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 2(2)(a)(iii), (b)"
    pdfFile := fmaPdf
    pdfPage := 7
    verbatim := "(iii) any company in which that individual, or any of the persons mentioned in paragraph (i), has control of twenty per cent or more of the voting power in that company, whether such control is exercised individually or jointly; and | (b) a company, means another company in which the first mentioned company has control of not less than twenty per cent of the voting power in that company," }

/-- Associate-by-control test: control of twenty per cent or more of the voting
power of a company (`totalVotingPower > 0` guards the percentage). -/
def fmaAssociateByControl (votingPowerControlled totalVotingPower : Nat) : Prop :=
  0 < totalVotingPower ∧ 20 * totalVotingPower ≤ 100 * votingPowerControlled

def fmaSubstantialShareholderText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 2(50)"
    pdfFile := fmaPdf
    pdfPage := 13
    verbatim := "(a) the nominal value of which is equal to or more than ten per cent of the issued share capital of the company; or (b) which enables the person to exercise or control the exercise of ten per cent or more of the voting power at a general meeting of the company;" }

/-- "Substantial shareholder": an interest in shares whose nominal value is at
least 10% of issued share capital, *or* which carries control of at least 10% of
the voting power at a general meeting. Each percentage limb is guarded by a
positive base (`0 < issuedNominal`, `0 < totalVotingPower`), so a zero base
(e.g. no voting power at all) never satisfies a limb vacuously. -/
def fmaSubstantialShareholder (nominalHeld issuedNominal votingPowerControlled totalVotingPower : Nat) :
    Prop :=
  (0 < issuedNominal ∧ 10 * issuedNominal ≤ 100 * nominalHeld) ∨
    (0 < totalVotingPower ∧ 10 * totalVotingPower ≤ 100 * votingPowerControlled)

/-- Holding no shares of a company with 100 units of issued capital and no voting
power is not a substantial shareholding: the empty voting base does not satisfy
the voting limb. -/
theorem fma_substantial_shareholder_needs_positive_base :
    ¬ fmaSubstantialShareholder 0 100 0 0 ∧ fmaSubstantialShareholder 0 100 10 100 := by
  dsimp only [fmaSubstantialShareholder]
  decide

/-- The three control thresholds are nested on a common voting base (one vote per
voting share): a majority holding (> 50%) is an associate-level holding (≥ 20%),
which in turn is a substantial holding (≥ 10%). -/
theorem fma_control_thresholds_nested (held total nominalHeld issuedNominal : Nat)
    (hpos : 0 < total) (h : fmaMajorityByHolding held total) :
    fmaAssociateByControl held total ∧
      fmaSubstantialShareholder nominalHeld issuedNominal held total := by
  have h50 : 50 * total ≤ 100 * held := Nat.le_of_lt h
  have h20 : 20 * total ≤ 50 * total := Nat.mul_le_mul_right total (by decide)
  have h10 : 10 * total ≤ 50 * total := Nat.mul_le_mul_right total (by decide)
  exact ⟨⟨hpos, Nat.le_trans h20 h50⟩, Or.inr ⟨hpos, Nat.le_trans h10 h50⟩⟩

def fmaExchangeCapitalText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 4(1)(a)"
    pdfFile := fmaPdf
    pdfPage := 13
    verbatim := "(a) it has, and maintains at all times, a minimum paid-up capital (net of losses) of five hundred million rupees or such higher amount as may be notified by the Commission:" }

def fmaExchangeCapitalAdditiveText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 4(1)(a), second proviso"
    pdfFile := fmaPdf
    pdfPage := 14
    verbatim := "Provided further that if the public company referred to in sub-section (1) is a securities exchange the requirement referred to in clause (a) shall be in addition to any other minimum paid up capital required for a securities exchange." }

def fmaClearingHouseCapitalText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 23(1)(a)"
    pdfFile := fmaPdf
    pdfPage := 29
    verbatim := "(a) it has, and maintains at all times, a minimum paid-up capital (net of losses) of five hundred million rupees or such higher amount as may be notified by the Commission;" }

/-- Statutory minimum paid-up capital (net of losses), in rupees, of a futures
exchange (s. 4(1)(a)) and of a clearing house (s. 23(1)(a)). -/
def fmaStatutoryMinPaidUpCapital : Nat := 500000000

/-- Capital test of ss. 4(1)(a) and 23(1)(a): paid-up capital *net of losses* must
reach Rs. 500 million or the higher notified amount. For a futures exchange that
is also a securities exchange the second proviso to s. 4(1)(a) adds the
securities-exchange minimum on top (`otherSecuritiesExchangeMinimum`; use `0`
for a clearing house or a stand-alone futures exchange). The first proviso
(transitional time for pre-existing commodity exchanges) is not modelled. -/
def fmaCapitalCompliant (paidUpCapital accumulatedLosses : Nat) (notifiedHigherAmount : Option Nat)
    (otherSecuritiesExchangeMinimum : Nat) : Prop :=
  orLater fmaStatutoryMinPaidUpCapital notifiedHigherAmount + otherSecuritiesExchangeMinimum +
      accumulatedLosses ≤ paidUpCapital

/-- Whatever the Commission notifies, a compliant company has at least Rs. 500
million of paid-up capital left after deducting its losses. -/
theorem fma_capital_floor (paidUp losses : Nat) (notified : Option Nat) (otherMin : Nat)
    (h : fmaCapitalCompliant paidUp losses notified otherMin) :
    500000000 + losses ≤ paidUp := by
  have h1 : 500000000 ≤ orLater fmaStatutoryMinPaidUpCapital notified + otherMin :=
    Nat.le_trans (orLater_ge fmaStatutoryMinPaidUpCapital notified) (Nat.le_add_right _ otherMin)
  exact Nat.le_trans (Nat.add_le_add_right h1 losses) h

/-- A dual-licensed exchange must hold the two minimums cumulatively. -/
theorem fma_dual_exchange_capital_is_cumulative (paidUp losses otherMin : Nat)
    (h : fmaCapitalCompliant paidUp losses none otherMin) :
    500000000 + otherMin ≤ paidUp :=
  Nat.le_trans (Nat.le_add_right _ losses) h

/-- "Net of losses" bites: Rs. 700 million of paid-up capital with Rs. 250 million
of accumulated losses fails the test, while Rs. 750 million passes. -/
theorem fma_capital_net_of_losses_example :
    ¬ fmaCapitalCompliant 700000000 250000000 none 0 ∧
      fmaCapitalCompliant 750000000 250000000 none 0 := by
  refine ⟨?_, ?_⟩
  · show ¬ 500000000 + 0 + 250000000 ≤ 700000000
    decide
  · show 500000000 + 0 + 250000000 ≤ 750000000
    decide

def fmaExchangeRegulationConsultationText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 7(3)"
    pdfFile := fmaPdf
    pdfPage := 20
    verbatim := "The power to make regulations conferred by this section on the futures exchange shall be subject to the condition of previous placement of the said regulations on the website of the futures exchange along with the rationale for eliciting public opinion thereon within a period of not less than seven days starting from the date of its placement on the website: Provided that, on an application by the futures exchange, the Commission may waive the condition of eliciting public opinion in cases requiring immediate implementation of proposed regulation." }

def fmaClearingHouseRegulationConsultationText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 26(5)"
    pdfFile := fmaPdf
    pdfPage := 33
    verbatim := "The power to make regulations conferred by this section on the clearing house shall be subject to the condition of previous publication of the said regulations on the website of clearing house along with a rational for eliciting public opinion thereon within a period of not less than seven days from the date of its placement on website: Provided that, on an application by the clearing house, the Commission may waive the condition of placement of proposed regulations on the website of the clearing house in cases requiring the immediate implementation of a proposed regulation." }

def fmaCommissionRegulationConsultationText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 114(4)"
    pdfFile := fmaPdf
    pdfPage := 76
    verbatim := "Before any regulations are made or amended under this Act the Commission shall publish a draft of the regulations in the official Gazette and place it on its website for eliciting public opinion on the draft regulations for a period of not less than fourteen days starting from the date of its placement on the website." }

def fmaRulesConsultationText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 116(3)"
    pdfFile := fmaPdf
    pdfPage := 77
    verbatim := "The power to make rules under this section shall be subject to the condition of previous publication and before making any rules the draft thereof shall be published in the official Gazette and also be placed on the website of the Commission for soliciting public opinion thereon within a period of not less than thirty days starting from the date of its placement on the website." }

/-- The four makers of subordinate instruments under the Act. -/
inductive FmaRuleMaker where
  | futuresExchange
  | clearingHouse
  | commission
  | federalGovernment
  deriving DecidableEq, Repr

/-- Minimum public-comment period (days from placement on the website):
7 for exchange and clearing-house regulations (ss. 7(3), 26(5)), 14 for
Commission regulations (s. 114(4)), 30 for Federal Government rules (s. 116(3)). -/
def fmaMinConsultationDays : FmaRuleMaker → Nat
  | FmaRuleMaker.futuresExchange => 7
  | FmaRuleMaker.clearingHouse => 7
  | FmaRuleMaker.commission => 14
  | FmaRuleMaker.federalGovernment => 30

/-- Only the consultation attached to exchange and clearing-house regulations
can be waived by the Commission (provisos to ss. 7(3), 26(5)). -/
def fmaConsultationWaivable : FmaRuleMaker → Bool
  | FmaRuleMaker.futuresExchange => true
  | FmaRuleMaker.clearingHouse => true
  | FmaRuleMaker.commission => false
  | FmaRuleMaker.federalGovernment => false

/-- The consultation condition is met if the draft stayed open for at least the
minimum period, or the Commission validly waived it. -/
def fmaConsultationSatisfied (maker : FmaRuleMaker) (daysOpen : Nat) (waivedByCommission : Bool) :
    Prop :=
  fmaMinConsultationDays maker ≤ daysOpen ∨
    (fmaConsultationWaivable maker = true ∧ waivedByCommission = true)

/-- Thirty days of consultation satisfies every maker's requirement. -/
theorem fma_thirty_day_consultation_always_suffices (maker : FmaRuleMaker) (waived : Bool) :
    fmaConsultationSatisfied maker 30 waived := by
  cases maker <;> exact Or.inl (by decide)

/-- The Commission cannot waive the consultation on its own regulations or on
Federal Government rules: thirteen (resp. twenty-nine) days is never enough. -/
theorem fma_commission_and_rules_consultation_not_waivable :
    ¬ fmaConsultationSatisfied FmaRuleMaker.commission 13 true ∧
      ¬ fmaConsultationSatisfied FmaRuleMaker.federalGovernment 29 true := by
  refine ⟨?_, ?_⟩ <;> intro h <;> cases h with
    | inl hd => exact absurd hd (by decide)
    | inr hw => exact Bool.noConfusion hw.1

def fmaInterimSuspensionText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 11(2), proviso"
    pdfFile := fmaPdf
    pdfPage := 21
    verbatim := "the futures exchange may, after recording reasons in writing, immediately suspend futures broker till the time an opportunity of hearing is provided to the futures broker and a final decision is taken within a period of not more than thirty days." }

/-- Proviso to s. 11(2): where a futures broker is suspended before being heard,
the hearing must be given and the final decision taken within thirty days. -/
def fmaInterimSuspensionDecisionTimely (suspensionDay finalDecisionDay : Nat) : Prop :=
  Within 30 suspensionDay finalDecisionDay

/-- Day thirty is the last day for the final decision. -/
theorem fma_interim_suspension_deadline (d : Nat) :
    fmaInterimSuspensionDecisionTimely d (d + 30) ∧
      ¬ fmaInterimSuspensionDecisionTimely d (d + 31) :=
  ⟨within_last 30 d, within_first_late 30 d⟩

def fmaTradingSuspensionText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 13(2)"
    pdfFile := fmaPdf
    pdfPage := 23
    verbatim := "the suspension shall be for a period not exceeding three months, provided that the Commission may, if it considers it necessary, extend the suspension for one further period not exceeding three months at the expiry of which" }

/-- s. 13(2): an emergency suspension of trading lasts at most three months and
may be extended for *one* further period of at most three months. -/
def fmaTradingSuspensionValid (initialMonths : Nat) : Option Nat → Prop
  | none => initialMonths ≤ 3
  | some extensionMonths => initialMonths ≤ 3 ∧ extensionMonths ≤ 3

/-- Total length of a trading suspension. -/
def fmaTradingSuspensionTotalMonths (initialMonths : Nat) : Option Nat → Nat
  | none => initialMonths
  | some extensionMonths => initialMonths + extensionMonths

/-- A market can be kept suspended under s. 13(2) for six months at the very
most. -/
theorem fma_trading_suspension_at_most_six_months (initialMonths : Nat) (extension : Option Nat)
    (h : fmaTradingSuspensionValid initialMonths extension) :
    fmaTradingSuspensionTotalMonths initialMonths extension ≤ 6 := by
  cases extension with
  | none =>
    have h1 : initialMonths ≤ 3 := h
    exact Nat.le_trans h1 (by decide)
  | some e =>
    have h1 : initialMonths ≤ 3 ∧ e ≤ 3 := h
    exact z_add_le_add h1.1 h1.2

def fmaLicenceSuspensionText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 65(5)"
    pdfFile := fmaPdf
    pdfPage := 52
    verbatim := "suspension shall be for a period not exceeding three months, provided that the Commission may, if it considers it necessary, extend the suspension for such further periods not exceeding three months at any time at the expiry of which" }

/-- s. 65(5): a licence suspended for breach of the financial resources
regulations is suspended for at most three months, extendable for "such further
periods" of at most three months each — with no limit on their number. -/
def fmaLicenceSuspensionValid (initialMonths : Nat) (extensionMonths : List Nat) : Prop :=
  initialMonths ≤ 3 ∧ eachAtMost 3 extensionMonths

/-- Unlike the single extension of s. 13(2), s. 65(5) sets no aggregate ceiling:
for every `n` a valid suspension of `3 * (n + 1)` months exists. -/
theorem fma_licence_suspension_no_aggregate_cap (n : Nat) :
    ∃ extensionMonths : List Nat, extensionMonths.length = n ∧
      fmaLicenceSuspensionValid 3 extensionMonths ∧ 3 + totalOf extensionMonths = 3 * (n + 1) := by
  have h := totalOf_replicate 3 n
  refine ⟨List.replicate n 3, h.1, ⟨Nat.le_refl 3, h.2.1⟩, ?_⟩
  rw [h.2.2, Nat.mul_succ, Nat.add_comm]

def fmaDeemedCessationText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 16(2)"
    pdfFile := fmaPdf
    pdfPage := 26
    verbatim := "(a) it has ceased to operate its futures market for more than thirty days unless it has obtained prior written approval of the Commission to do so; or (b) it has ceased to operate such futures market under a direction issued by the Commission under section 12 or section 13." }

def fmaClearingHouseDeemedCessationText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 33(2)"
    pdfFile := fmaPdf
    pdfPage := 37
    verbatim := "(a) it has ceased to operate its clearing facility for more than thirty days unless it has obtained prior approval of the Commission to do so; or (b) it has ceased to operate such clearing facility under a direction issued by the Commission under section 31 or power exercised under section 32." }

def fmaLicensedPersonDeemedCessationText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 96(4)"
    pdfFile := fmaPdf
    pdfPage := 66
    verbatim := "(a) he has ceased to carry on the business for which he is licensed for more than thirty days unless he has obtained prior approval of the Commission not to do so; or (b) he has ceased to carry on business under a direction issued by the Commission under section 54." }

/-- Deemed cessation of business (ss. 16(2), 33(2), 96(4)): (a) operations have
stopped for *more than* thirty days without the Commission's prior approval, or
(b) they stopped under a direction of the Commission. -/
def fmaDeemedCeased (daysCeased : Nat) (priorApproval ceasedUnderCommissionDirection : Bool) : Prop :=
  (30 < daysCeased ∧ priorApproval = false) ∨ ceasedUnderCommissionDirection = true

/-- Thirty days of unapproved inactivity is not yet deemed cessation; the
thirty-first day is. Prior approval switches limb (a) off altogether. -/
theorem fma_deemed_cessation_boundary (daysCeased : Nat) :
    ¬ fmaDeemedCeased 30 false false ∧ fmaDeemedCeased 31 false false ∧
      ¬ fmaDeemedCeased daysCeased true false := by
  refine ⟨?_, Or.inl ⟨by decide, rfl⟩, ?_⟩
  · intro h
    cases h with
    | inl ha => exact absurd ha.1 (by decide)
    | inr hb => exact Bool.noConfusion hb
  · intro h
    cases h with
    | inl ha => exact Bool.noConfusion ha.2
    | inr hb => exact Bool.noConfusion hb

def fmaExchangeAccountsText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 18(2)"
    pdfFile := fmaPdf
    pdfPage := 26
    verbatim := "A futures exchange shall, within three months of the close of each financial year, send to the Commission or such later time as allowed by the Commission, audited financial statements along with auditor’s report of the futures exchange for the financial year, including such other items as may be prescribed." }

def fmaExchangeAnnualReportText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 20(1)"
    pdfFile := fmaPdf
    pdfPage := 27
    verbatim := "A futures exchange shall, within four months of the close of its financial year or such later time as allowed by the Commission, submit to the Commission an annual report that includes-" }

def fmaClearingHouseAccountsText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 35(2)"
    pdfFile := fmaPdf
    pdfPage := 37
    verbatim := "The clearing house shall, within three months after the end of each financial year or such later time as may be prescribed by the Commission, send to the Commission audited financial statements" }

def fmaClearingHouseAnnualReportText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 37(1)"
    pdfFile := fmaPdf
    pdfPage := 38
    verbatim := "A clearing house shall, within four months on the close of its financial year or such later time as may be allowed by the Commission, give to the Commission an annual report which shall include-" }

/-- ss. 18(2), 35(2): audited financial statements of a futures exchange or
clearing house are due within three months of the financial year-end, or such
later time as the Commission allows. Months elapsed are counted with any part
of a month as a whole month. -/
def fmaAuditedStatementsTimely (monthsAfterYearEnd : Nat) (laterTimeAllowed : Option Nat) : Prop :=
  monthsAfterYearEnd ≤ orLater 3 laterTimeAllowed

/-- ss. 20(1), 37(1): the annual report is due within four months, or such later
time as the Commission allows. -/
def fmaAnnualReportTimely (monthsAfterYearEnd : Nat) (laterTimeAllowed : Option Nat) : Prop :=
  monthsAfterYearEnd ≤ orLater 4 laterTimeAllowed

/-- Statements sent within the unextended three months are always in time, and
any moment that is in time for them is in time for an unextended annual report. -/
theorem fma_statements_precede_annual_report (monthsAfterYearEnd : Nat) (allowed : Option Nat)
    (h : monthsAfterYearEnd ≤ 3) :
    fmaAuditedStatementsTimely monthsAfterYearEnd allowed ∧
      fmaAnnualReportTimely monthsAfterYearEnd none :=
  ⟨Nat.le_trans h (orLater_ge 3 allowed), Nat.le_trans h (by decide)⟩

def fmaRecordPreservationText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 18(5)"
    pdfFile := fmaPdf
    pdfPage := 27
    verbatim := "The accounting and other records required to be reported under this section shall be preserved by the futures exchange for a period of ten years or such longer period as may be prescribed." }

/-- ss. 18(5) (futures exchange) and 35(6) (clearing house), in like terms:
records are preserved for ten years or such longer period as may be prescribed.
(Section 63(3), for regulated persons, is worded differently; see
`fmaRegulatedPersonRecordsPreserved`.) -/
def fmaRecordPreservationYears (prescribedLongerPeriod : Option Nat) : Nat :=
  orLater 10 prescribedLongerPeriod

/-- No prescription can take the preservation period below ten years. -/
theorem fma_records_kept_at_least_ten_years (prescribed : Option Nat) :
    10 ≤ fmaRecordPreservationYears prescribed :=
  orLater_ge 10 prescribed

def fmaRegulatedPersonRecordsText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 63(3)"
    pdfFile := fmaPdf
    pdfPage := 50
    verbatim := "The accounting and other records required to be maintained under this section shall be preserved by the regulated person for a period of not less than ten years from the date on which they are made, and shall at all reasonable times be open to inspection by the Commission or by any person appointed by the Commission." }

/-- s. 63(3): a regulated person keeps each accounting or other record for not
less than ten years *from the date on which it is made* (there is no "or such
longer period as may be prescribed" clause), and the records are at all
reasonable times open to inspection by the Commission or its appointee.
`tenthAnniversaryOfMaking` is the calendar date ten years after the record was
made, supplied rather than computed; `disposalDay` is when it ceases to be
kept. -/
def fmaRegulatedPersonRecordsPreserved (tenthAnniversaryOfMaking disposalDay : Nat)
    (openToInspection : Bool) : Prop :=
  tenthAnniversaryOfMaking ≤ disposalDay ∧ openToInspection = true

/-- Records kept to the tenth anniversary but withheld from the Commission's
inspection do not satisfy s. 63(3); disposal a day early fails too. -/
theorem fma_regulated_person_records_need_inspection_and_ten_years (anniversary : Nat) :
    fmaRegulatedPersonRecordsPreserved anniversary anniversary true ∧
      ¬ fmaRegulatedPersonRecordsPreserved anniversary anniversary false ∧
      ¬ fmaRegulatedPersonRecordsPreserved (anniversary + 1) anniversary true :=
  ⟨⟨Nat.le_refl _, rfl⟩, fun h => Bool.noConfusion h.2,
    fun h => Nat.not_succ_le_self anniversary h.1⟩

def fmaDefaulterReportText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 39(4)(a)"
    pdfFile := fmaPdf
    pdfPage := 39
    verbatim := "(a) make the report available for inspection by the creditor within two days of the receipt of such request; and" }

/-- s. 39(4)(a): a defaulter must let a requesting creditor inspect the clearing
house's default-proceedings report within two days of the request. -/
def fmaDefaulterReportInspectionTimely (requestReceivedDay availableDay : Nat) : Prop :=
  Within 2 requestReceivedDay availableDay

/-- The second day after the request is the last day. -/
theorem fma_defaulter_report_deadline (d : Nat) :
    fmaDefaulterReportInspectionTimely d (d + 2) ∧
      ¬ fmaDefaulterReportInspectionTimely d (d + 3) :=
  ⟨within_last 2 d, within_first_late 2 d⟩

def fmaTreLicensingText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 47(3)"
    pdfFile := fmaPdf
    pdfPage := 42
    verbatim := "Any person to whom issued a TRE certificate shall obtain licence as a futures broker not later than six months from the date of issuance of such TRE certificate and shall commence business not later than three months from the date of obtaining such licence." }

/-- s. 47(3): a TRE certificate holder must be licensed as a futures broker not
later than six months from issuance of the certificate. -/
def fmaTreLicenceTimely (treIssuedMonth licensedMonth : Nat) : Prop :=
  Within 6 treIssuedMonth licensedMonth

/-- s. 47(3): business must start not later than three months from licensing. -/
def fmaTreCommencementTimely (licensedMonth commencedMonth : Nat) : Prop :=
  Within 3 licensedMonth commencedMonth

/-- Compliance with both limbs puts at most nine months between issuance of the
TRE certificate and commencement of business. -/
theorem fma_tre_to_business_within_nine_months (issued licensed commenced : Nat)
    (h1 : fmaTreLicenceTimely issued licensed) (h2 : fmaTreCommencementTimely licensed commenced) :
    Within 9 issued commenced :=
  within_chain h1 h2

def fmaLicenceTermText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 52(3)"
    pdfFile := fmaPdf
    pdfPage := 44
    verbatim := "a licence granted under this section shall be granted for a period of one year and may be renewed for further period of one year, provided that- (a) the regulated person applies for renewal of licence one month prior to the expiry of his licence;" }

/-- s. 52(3): a licence (and each renewal) runs for one year, i.e. twelve months. -/
def fmaLicenceTermMonths : Nat := 12

/-- s. 52(3)(a): the renewal application must be made at least one month before
the licence expires (month indices; the licence was granted in `grantMonth`). -/
def fmaRenewalApplicationTimely (grantMonth applicationMonth : Nat) : Prop :=
  grantMonth ≤ applicationMonth ∧ applicationMonth + 1 ≤ grantMonth + fmaLicenceTermMonths

/-- The renewal application therefore has to be lodged within the first eleven
months of the licence year. -/
theorem fma_renewal_application_within_eleven_months (grantMonth applicationMonth : Nat) :
    fmaRenewalApplicationTimely grantMonth applicationMonth ↔
      Within 11 grantMonth applicationMonth :=
  ⟨fun h => ⟨h.1, Nat.le_of_succ_le_succ h.2⟩, fun h => ⟨h.1, Nat.succ_le_succ h.2⟩⟩

def fmaChangeNotificationText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 56"
    pdfFile := fmaPdf
    pdfPage := 47
    verbatim := "the regulated person shall as soon as is practicable and in any event within seven days give to the Commission notice in writing of the event concerned." }

/-- s. 56, **outer ceiling only**: notice of cessation of business or of a change
in registered particulars must in any event reach the Commission within seven
days. Meeting this ceiling is necessary but not sufficient; s. 56 independently
requires notice "as soon as is practicable" (see
`fmaChangeNotificationCompliant`). -/
def fmaChangeNotificationWithinOuterCeiling (eventDay noticeDay : Nat) : Prop :=
  Within 7 eventDay noticeDay

/-- s. 56 in full: notice given as soon as is practicable (`asSoonAsPracticable`,
a finding of fact) *and* in any event within seven days. -/
def fmaChangeNotificationCompliant (asSoonAsPracticable : Bool) (eventDay noticeDay : Nat) : Prop :=
  asSoonAsPracticable = true ∧ fmaChangeNotificationWithinOuterCeiling eventDay noticeDay

/-- Notice on day seven is within the ceiling yet still breaches s. 56 if it
could practicably have been given sooner. -/
theorem fma_change_notice_ceiling_not_sufficient (d : Nat) :
    fmaChangeNotificationWithinOuterCeiling d (d + 7) ∧
      ¬ fmaChangeNotificationCompliant false d (d + 7) ∧
      fmaChangeNotificationCompliant true d (d + 7) :=
  ⟨within_last 7 d, fun h => Bool.noConfusion h.1, ⟨rfl, within_last 7 d⟩⟩

def fmaAuditorAppointmentText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 67(1), (3)"
    pdfFile := fmaPdf
    pdfPage := 52
    verbatim := "Within one month after becoming licensed under this Act, a regulated person, other than a representative, shall appoint an auditor approved by the Commission, to perform the functions required of an auditor | A regulated person shall, within seven days of the appointment of an auditor, notify to the Commission in writing name and address of the auditor." }

/-- s. 67(3): the auditor's name and address must reach the Commission within
seven days of the appointment (which itself is due within one month of
licensing under s. 67(1)). -/
def fmaAuditorNotificationTimely (appointmentDay noticeDay : Nat) : Prop :=
  Within 7 appointmentDay noticeDay

/-- Both seven-day limits (the s. 56 outer ceiling and s. 67(3)) expire at the end
of the seventh day. -/
theorem fma_seven_day_notification_deadlines (d : Nat) :
    (fmaChangeNotificationWithinOuterCeiling d (d + 7) ∧
        ¬ fmaChangeNotificationWithinOuterCeiling d (d + 8)) ∧
      (fmaAuditorNotificationTimely d (d + 7) ∧ ¬ fmaAuditorNotificationTimely d (d + 8)) :=
  ⟨⟨within_last 7 d, within_first_late 7 d⟩, ⟨within_last 7 d, within_first_late 7 d⟩⟩

def fmaRegulatedPersonAccountsText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 68"
    pdfFile := fmaPdf
    pdfPage := 52
    verbatim := "A regulated person, other than a representative, shall | shall lodge those documents with the Commission not later than four months after the close of the financial year," }

/-- s. 68: a regulated person *other than a representative* must lodge its audited
accounts not later than four months after the financial year-end; the section
states no power to extend. (Representatives are outside s. 68 altogether; the
predicate is meant only for the regulated persons it covers.) -/
def fmaRegulatedPersonAccountsTimely (monthsAfterYearEnd : Nat) : Prop :=
  monthsAfterYearEnd ≤ 4

/-- A regulated person meeting s. 68 would also have met an exchange's
unextended annual-report deadline, but not necessarily its three-month
accounts deadline (month four is the counter-example). -/
theorem fma_regulated_person_accounts_vs_exchange (monthsAfterYearEnd : Nat)
    (h : fmaRegulatedPersonAccountsTimely monthsAfterYearEnd) :
    fmaAnnualReportTimely monthsAfterYearEnd none ∧
      (fmaRegulatedPersonAccountsTimely 4 ∧ ¬ fmaAuditedStatementsTimely 4 none) :=
  ⟨h, by show (4 : Nat) ≤ 4; decide, by show ¬ (4 : Nat) ≤ 3; decide⟩

def fmaCustomerAssetsText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 62(1)"
    pdfFile := fmaPdf
    pdfPage := 49
    verbatim := "(a) treat and deal with all customer assets received by him from a customer to margin, guarantee or secure contracts in futures trading, or accruing to a customer as a result of such trading, as belonging to that customer; (b) account for in a separate trust account, designated or evidenced as such, for all the customer assets received from the customer or accruing to the customer pursuant to clause (a); and (c) not commingle customer assets with the assets of the regulated person." }

/-- s. 62(1): customer assets must be treated as the customer's, accounted for in
a separate trust account, and never commingled with the regulated person's own
assets. -/
def fmaCustomerAssetsCompliant (treatedAsCustomers heldInSeparateTrustAccount commingledWithOwn : Bool) :
    Prop :=
  treatedAsCustomers = true ∧ heldInSeparateTrustAccount = true ∧ commingledWithOwn = false

/-- Any commingling breaches s. 62(1) even if a trust account exists. -/
theorem fma_commingling_always_breaches (treated separate : Bool) :
    ¬ fmaCustomerAssetsCompliant treated separate true :=
  fun h => Bool.noConfusion h.2.2

def fmaMisconductPenaltyText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 94(2)–(3)"
    pdfFile := fmaPdf
    pdfPage := 63
    verbatim := "(a) not exceeding fifty million rupees; (b) not exceeding the amount of any profit gained or loss avoided by the licensed person as a result of the misconduct in question; | A licensed person ordered to make a payment under sub-section (2) shall pay the sum to the Commission within 15 days, or such further period as the Commission may specify by notice under section 98, after the order has taken effect." }

/-- s. 94(2)(a)–(b): for misconduct the Commission may order, separately or
together, a penalty of at most Rs. 50 million and a sum not exceeding the profit
gained or loss avoided. (Clause (c), reimbursement of investigation costs, is
not capped numerically and is left out.) -/
def fmaMisconductOrdersValid (fixedPenalty disgorgement profitGainedOrLossAvoided : Nat) : Prop :=
  fixedPenalty ≤ 50000000 ∧ disgorgement ≤ profitGainedOrLossAvoided

/-- s. 94(3): payment is due within fifteen days after the order takes effect, or
such further period as the Commission specifies. -/
def fmaMisconductPaymentTimely (orderEffectiveDay paidDay : Nat) (furtherPeriodDays : Option Nat) :
    Prop :=
  Within (orLater 15 furtherPeriodDays) orderEffectiveDay paidDay

/-- Clauses (a) and (b) together can never cost more than Rs. 50 million plus the
whole benefit of the misconduct. -/
theorem fma_misconduct_orders_total_bound (fixedPenalty disgorgement benefit : Nat)
    (h : fmaMisconductOrdersValid fixedPenalty disgorgement benefit) :
    fixedPenalty + disgorgement ≤ 50000000 + benefit :=
  z_add_le_add h.1 h.2

/-- Payment within the bare fifteen days is in time whatever further period was
specified. -/
theorem fma_misconduct_payment_fifteen_days_safe (t a : Nat) (further : Option Nat)
    (h : Within 15 t a) : fmaMisconductPaymentTimely t a further :=
  within_mono (orLater_ge 15 further) h

def fmaInsiderTradingPenaltyText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 104(1)"
    pdfFile := fmaPdf
    pdfPage := 70
    verbatim := "(a) in the case of an individual, to imprisonment of either description for a term which may extend to three years or to a fine which may extend to two hundred million rupees or three times the amount of gain made or loss avoided by such person, or loss suffered by another person, whichever amount is higher; and (b) in the case of a company, to a fine which may extend to three hundred million rupees or three times the amount of gain made or loss avoided by such company, or loss suffered by another person, whichever amount is higher." }

/-- Who is being punished. -/
inductive FmaOffender where
  | individual
  | company
  deriving DecidableEq, Repr

/-- s. 104(1): ceiling of the fine for insider trading — the higher of Rs. 200
million (individual) / Rs. 300 million (company) and three times `amount`, the
gain made or loss avoided by the offender or the loss suffered by another
person. -/
def fmaInsiderFineCap : FmaOffender → Nat → Nat
  | FmaOffender.individual, amount => max 200000000 (3 * amount)
  | FmaOffender.company, amount => max 300000000 (3 * amount)

/-- Sentences open under the literal words of s. 104(1). For an individual clause
(a) offers imprisonment up to three years *or* a fine up to the cap; unlike
s. 104(2)(a) and (3)(a) it does not add "or both". A company can only be
fined. -/
def fmaInsiderSentenceValid : FmaOffender → Nat → Nat → Nat → Prop
  | FmaOffender.individual, imprisonmentYears, fine, amount =>
      (imprisonmentYears ≤ 3 ∧ fine = 0) ∨
        (imprisonmentYears = 0 ∧ fine ≤ fmaInsiderFineCap FmaOffender.individual amount)
  | FmaOffender.company, imprisonmentYears, fine, amount =>
      imprisonmentYears = 0 ∧ fine ≤ fmaInsiderFineCap FmaOffender.company amount

/-- For an individual the treble-amount limb overtakes the fixed Rs. 200 million
only once the amount reaches Rs. 66,666,667. -/
theorem fma_insider_cap_individual_crossover (amount : Nat) :
    (amount ≤ 66666666 → fmaInsiderFineCap FmaOffender.individual amount = 200000000) ∧
      (66666667 ≤ amount → fmaInsiderFineCap FmaOffender.individual amount = 3 * amount) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact z_max_eq_left (Nat.le_trans (Nat.mul_le_mul_left 3 h) (by decide))
  · exact z_max_eq_right (Nat.le_trans (by decide) (Nat.mul_le_mul_left 3 h))

/-- For a company the crossover is exactly Rs. 100 million. -/
theorem fma_insider_cap_company_crossover (amount : Nat) :
    (amount ≤ 100000000 → fmaInsiderFineCap FmaOffender.company amount = 300000000) ∧
      (100000000 ≤ amount → fmaInsiderFineCap FmaOffender.company amount = 3 * amount) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact z_max_eq_left (Nat.le_trans (Nat.mul_le_mul_left 3 h) (by decide))
  · exact z_max_eq_right (Nat.le_trans (by decide) (Nat.mul_le_mul_left 3 h))

def fmaMarketAbusePenaltyText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 104(2)"
    pdfFile := fmaPdf
    pdfPage := 70
    verbatim := "(a) in case of an individual to imprisonment of either description for a term which may extend to three years or a fine not exceeding two hundred million rupees or both; and (b) in the case of a company, to a fine which may extend to three hundred million rupees." }

/-- s. 104(2): other market abuses (ss. 76–80) — an individual faces imprisonment
up to three years, a fine up to Rs. 200 million, "or both"; a company a fine up
to Rs. 300 million. -/
def fmaMarketAbuseSentenceValid : FmaOffender → Nat → Nat → Prop
  | FmaOffender.individual, imprisonmentYears, fine => imprisonmentYears ≤ 3 ∧ fine ≤ 200000000
  | FmaOffender.company, imprisonmentYears, fine => imprisonmentYears = 0 ∧ fine ≤ 300000000

/-- Drafting asymmetry: a combined sentence of imprisonment *and* fine is open for
market abuse under s. 104(2)(a) ("or both") but not, on its literal words, for
insider trading under s. 104(1)(a). -/
theorem fma_insider_trading_lacks_or_both (amount : Nat) :
    fmaMarketAbuseSentenceValid FmaOffender.individual 1 1 ∧
      ¬ fmaInsiderSentenceValid FmaOffender.individual 1 1 amount := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro h
  cases h with
  | inl ha => exact absurd ha.2 (by decide)
  | inr hb => exact absurd hb.1 (by decide)

/-- The insider-trading fine ceiling is never below the market-abuse ceiling. -/
theorem fma_insider_cap_at_least_market_abuse_cap (amount : Nat) :
    200000000 ≤ fmaInsiderFineCap FmaOffender.individual amount ∧
      300000000 ≤ fmaInsiderFineCap FmaOffender.company amount :=
  ⟨z_le_max_left _ _, z_le_max_left _ _⟩

def fmaUnlicensedPenaltyText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 104(3)"
    pdfFile := fmaPdf
    pdfPage := 70
    verbatim := "(a) in the case of an individual, to a fine not exceeding two hundred and fifty million rupees or imprisonment for a term not exceeding three years or to both; (b) in the case of a company, to a fine not exceeding four hundred million rupees; and (c) in the case of a continuing offence, to a further fine not exceeding two hundred thousand rupees for every day or part thereof during which the offence continues." }

/-- s. 104(3)(a)–(b): basic fine ceiling for operating without a licence. -/
def fmaUnlicensedFineCap : FmaOffender → Nat
  | FmaOffender.individual => 250000000
  | FmaOffender.company => 400000000

/-- s. 104(3)(c): with a continuing offence a further fine of up to Rs. 200,000
accrues "for every day or part thereof"; `daysOrPartDays` counts each started
day. -/
def fmaUnlicensedMaxFine (offender : FmaOffender) (daysOrPartDays : Nat) : Nat :=
  fmaUnlicensedFineCap offender + 200000 * daysOrPartDays

/-- Operating without a licence carries a higher fixed fine ceiling than insider
trading or market abuse, for individuals and companies alike. -/
theorem fma_unlicensed_fixed_cap_exceeds_abuse_caps :
    200000000 < fmaUnlicensedFineCap FmaOffender.individual ∧
      300000000 < fmaUnlicensedFineCap FmaOffender.company := by
  decide

/-- The continuing-offence fine grows without bound and never falls below the
basic ceiling. -/
theorem fma_unlicensed_max_fine_monotone (offender : FmaOffender) (d1 d2 : Nat) (h : d1 ≤ d2) :
    fmaUnlicensedFineCap offender ≤ fmaUnlicensedMaxFine offender d1 ∧
      fmaUnlicensedMaxFine offender d1 ≤ fmaUnlicensedMaxFine offender d2 :=
  ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_left 200000 h) _⟩

def fmaGeneralPenaltyIndividualText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 104(4)(i)"
    pdfFile := fmaPdf
    pdfPage := 70
    verbatim := "the accused person shall be liable to pay, by way of penalty,- (i) in the case of an individual, such sum which may extend to one hundred million rupees; and" }

def fmaGeneralPenaltyTiersText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 104(4)(ii), (5), (6)"
    pdfFile := fmaPdf
    pdfPage := 71
    verbatim := "(ii) in the case of a company, such sum which may extend to two hundred million rupees. | (5) Where the offence under sub-section (4) involved fraud, deceit or deliberate disregard of the regulatory requirement the accused person shall be liable to pay by way of penalty,- (a) in the case of an individual, such sum which may extend to one hundred million rupees; and (b) in the case of a company, such sum which may extend to two hundred million rupees. | (6) Where the offence under sub-section (4) involved fraud, deceit or deliberate disregard of the regulatory requirement and such offence resulted in substantial losses or created a significant risk of substantial losses to other persons or resulted in substantial pecuniary gain to the person who committed the offence, the accused person shall be liable to pay, by way of penalty,- (a) in the case of an individual, such sum which may extend to one hundred million rupees or twice the amount of loss caused or gain made, whichever is higher; and (b) in the case of a company, such sum which may extend to two hundred million rupees or twice the amount of loss caused or gain made, whichever is higher." }

/-- The three tiers of administrative penalty in s. 104(4)–(6). -/
inductive FmaPenaltyTier where
  | basic
  | deliberate
  /-- s. 104(6): a deliberate offence that resulted in substantial losses, *or*
  created a significant risk of substantial losses to other persons (even if no
  loss actually occurred), *or* resulted in substantial pecuniary gain to the
  offender. -/
  | deliberateWithSubstantialLossRiskOrGain
  deriving DecidableEq, Repr

/-- Penalty ceilings of s. 104(4)–(6): Rs. 100 million (individual) / Rs. 200
million (company); in the gravest tier, the higher of that figure and twice the
loss caused or gain made. Where the tier is reached by a significant *risk* of
substantial losses with no actual loss or gain, `lossOrGain` is 0 and the
ceiling is the fixed figure. -/
def fmaPenaltyCap : FmaPenaltyTier → FmaOffender → Nat → Nat
  | FmaPenaltyTier.basic, FmaOffender.individual, _ => 100000000
  | FmaPenaltyTier.basic, FmaOffender.company, _ => 200000000
  | FmaPenaltyTier.deliberate, FmaOffender.individual, _ => 100000000
  | FmaPenaltyTier.deliberate, FmaOffender.company, _ => 200000000
  | FmaPenaltyTier.deliberateWithSubstantialLossRiskOrGain, FmaOffender.individual, lossOrGain =>
      max 100000000 (2 * lossOrGain)
  | FmaPenaltyTier.deliberateWithSubstantialLossRiskOrGain, FmaOffender.company, lossOrGain =>
      max 200000000 (2 * lossOrGain)

/-- Drafting anomaly: sub-section (5) (fraud, deceit or deliberate disregard)
prescribes exactly the ceilings already set by sub-section (4). -/
theorem fma_deliberate_tier_adds_nothing (offender : FmaOffender) (lossOrGain : Nat) :
    fmaPenaltyCap FmaPenaltyTier.deliberate offender lossOrGain =
      fmaPenaltyCap FmaPenaltyTier.basic offender lossOrGain := by
  cases offender <;> rfl

/-- Only sub-section (6) can lift the ceiling, and it never lowers it. -/
theorem fma_gravest_tier_at_least_basic (offender : FmaOffender) (lossOrGain : Nat) :
    fmaPenaltyCap FmaPenaltyTier.basic offender lossOrGain ≤
      fmaPenaltyCap FmaPenaltyTier.deliberateWithSubstantialLossRiskOrGain offender lossOrGain := by
  cases offender
  · exact z_le_max_left 100000000 (2 * lossOrGain)
  · exact z_le_max_left 200000000 (2 * lossOrGain)

/-- A s. 104(6) case reached by a significant risk of substantial losses alone
(no actual loss or gain, `lossOrGain = 0`) is capped at the fixed figure. -/
theorem fma_risk_only_gravest_tier_cap (offender : FmaOffender) :
    fmaPenaltyCap FmaPenaltyTier.deliberateWithSubstantialLossRiskOrGain offender 0 =
      fmaPenaltyCap FmaPenaltyTier.basic offender 0 := by
  cases offender <;> rfl

def fmaAppealText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 106(1)"
    pdfFile := fmaPdf
    pdfPage := 71
    verbatim := "Any person aggrieved by the final decision of the Commission may, within sixty days of the decision communicated to him, prefer appeal to the Court." }

/-- s. 106(1): appeal to the Court within sixty days of the final decision being
communicated to the appellant. -/
def fmaAppealTimely (decisionCommunicatedDay appealDay : Nat) : Prop :=
  Within 60 decisionCommunicatedDay appealDay

/-- Day sixty is in time; day sixty-one is not. -/
theorem fma_appeal_deadline (d : Nat) :
    fmaAppealTimely d (d + 60) ∧ ¬ fmaAppealTimely d (d + 61) :=
  ⟨within_last 60 d, within_first_late 60 d⟩

def fmaAppealAdjournmentText : StatutoryText :=
  { act := "Futures Market Act, 2016 (XIV of 2016)"
    citation := "Section 106(4) (continued)"
    pdfFile := fmaPdf
    pdfPage := 72
    verbatim := "the Court may adjourn the hearing for maximum of two dates and such adjournment shall not be more than fifteen days at any one time or for more than thirty days in all." }

/-- s. 106(4): at most two adjournments, none longer than fifteen days, and not
more than thirty days in all. -/
def fmaAppealAdjournmentsValid (adjournmentDays : List Nat) : Prop :=
  adjournmentDays.length ≤ 2 ∧ eachAtMost 15 adjournmentDays ∧ totalOf adjournmentDays ≤ 30

/-- The thirty-day aggregate is implied by the other two limits (2 × 15 = 30); it
adds no independent constraint. -/
theorem fma_adjournment_aggregate_cap_redundant (adjournmentDays : List Nat)
    (hCount : adjournmentDays.length ≤ 2) (hEach : eachAtMost 15 adjournmentDays) :
    fmaAppealAdjournmentsValid adjournmentDays :=
  ⟨hCount, hEach, Nat.le_trans (totalOf_le_of_eachAtMost 15 adjournmentDays hEach)
    (Nat.mul_le_mul_left 15 hCount)⟩

/-! ## 3. Central Depositories Act, 1997 (XIX of 1997) -/

def cdaRecordDayText : StatutoryText :=
  { act := "Central Depositories Act, 1997 (XIX of 1997)"
    citation := "Section 5(4)"
    pdfFile := cdaPdf
    pdfPage := 8
    verbatim := "who is named in the central depository register, at the close of business hours of the central depository on the day before the first day of the period of closure of register of members of an issuer as the holder of book‑entry securities representing securities carrying voting rights in issuer, shall be regarded as a member of the issuer for the purpose of attending and exercising all rights at a general meeting of the members of the issuer in respect of which the register of members has been closed." }

/-- s. 5(4): the record day for a general meeting is the day before the first day
of the issuer's book closure. -/
def cdaRecordDay (firstDayOfClosure : Nat) : Nat :=
  firstDayOfClosure - 1

/-- s. 5(4): an account-holder or sub-account holder is regarded as a member for
the meeting if, at the close of business on the record day, the central
depository register names that person as the holder of book-entry securities
representing securities **carrying voting rights** in that issuer. Being named as
holder only of non-voting securities of the issuer does not count.
`namedAsVotingSecuritiesHolderAtCloseOn d` records whether the person was so
named on day `d`; `0 < firstDayOfClosure` guarantees that a preceding day
exists. -/
def cdaRegardedAsMember (firstDayOfClosure : Nat)
    (namedAsVotingSecuritiesHolderAtCloseOn : Nat → Bool) : Prop :=
  0 < firstDayOfClosure ∧
    namedAsVotingSecuritiesHolderAtCloseOn (cdaRecordDay firstDayOfClosure) = true

/-- The record day is immediately followed by the first day of closure. -/
theorem cda_record_day_is_eve_of_closure (firstDayOfClosure : Nat) (h : 0 < firstDayOfClosure) :
    cdaRecordDay firstDayOfClosure + 1 = firstDayOfClosure := by
  cases firstDayOfClosure with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n => rfl

/-- Entitlement turns on the record day alone: two histories of voting-securities
entries in the register that agree on that day give the same answer, whatever
was bought or sold before or after. -/
theorem cda_membership_depends_only_on_record_day (firstDayOfClosure : Nat)
    (historyA historyB : Nat → Bool)
    (h : historyA (cdaRecordDay firstDayOfClosure) = historyB (cdaRecordDay firstDayOfClosure)) :
    cdaRegardedAsMember firstDayOfClosure historyA ↔
      cdaRegardedAsMember firstDayOfClosure historyB := by
  dsimp only [cdaRegardedAsMember]
  rw [h]

def cdaBonusEntitlementText : StatutoryText :=
  { act := "Central Depositories Act, 1997 (XIX of 1997)"
    citation := "Section 10(2) and proviso"
    pdfFile := cdaPdf
    pdfPage := 11
    verbatim := "proportion to the other securities of the same issuer standing in their accounts and | Provided that fractional entitlements to book‑entry securities relating to the bonus securities shall not be credited by the central depository to the relevant accounts and sub‑accounts but the book‑entry securities representing such fractional entitlements shall be consolidated and dealt with in accordance with the regulations." }

/-- s. 10(2): a holder's bonus entitlement is proportional to the holding,
`holding * bonusAllotted / totalHoldings`. The relation splits it, without
rounding, into the whole securities `credited` to the account and the
fractional remainder `fractionNumerator / totalHoldings`, which the proviso
forbids crediting. (`fractionNumerator < totalHoldings` also forces
`totalHoldings > 0`.) -/
def cdaBonusSplit (holding totalHoldings bonusAllotted credited fractionNumerator : Nat) : Prop :=
  holding * bonusAllotted = credited * totalHoldings + fractionNumerator ∧
    fractionNumerator < totalHoldings

private theorem cda_split_le {t w1 f1 w2 f2 : Nat} (h : w1 * t + f1 = w2 * t + f2) (hf1 : f1 < t) :
    w2 ≤ w1 := by
  by_cases hle : w2 ≤ w1
  · exact hle
  · have hlt : w1 + 1 ≤ w2 := Nat.lt_of_not_ge hle
    have h1 : (w1 + 1) * t ≤ w2 * t := Nat.mul_le_mul_right t hlt
    rw [Nat.succ_mul] at h1
    have h2 : w1 * t + f1 < w1 * t + t := Nat.add_lt_add_left hf1 (w1 * t)
    have h3 : w1 * t + f1 < w2 * t + f2 :=
      Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (Nat.le_add_right _ f2))
    rw [h] at h3
    exact absurd h3 (Nat.lt_irrefl _)

/-- The split is unique: the Act leaves no discretion over how many whole bonus
securities are credited or how large the uncredited fraction is. -/
theorem cda_bonus_split_unique (holding totalHoldings bonusAllotted c1 f1 c2 f2 : Nat)
    (h1 : cdaBonusSplit holding totalHoldings bonusAllotted c1 f1)
    (h2 : cdaBonusSplit holding totalHoldings bonusAllotted c2 f2) : c1 = c2 ∧ f1 = f2 := by
  have e : c1 * totalHoldings + f1 = c2 * totalHoldings + f2 := h1.1.symm.trans h2.1
  have hc : c1 = c2 := Nat.le_antisymm (cda_split_le e.symm h2.2) (cda_split_le e h1.2)
  rw [hc] at e
  exact ⟨hc, z_add_left_cancel e⟩

/-- Because fractions are withheld, two holders who together hold everything are
credited with no more whole securities than were allotted to the depository. -/
theorem cda_bonus_credits_never_exceed_allotment
    (holdingA holdingB totalHoldings bonusAllotted cA fA cB fB : Nat)
    (hAll : holdingA + holdingB = totalHoldings)
    (hA : cdaBonusSplit holdingA totalHoldings bonusAllotted cA fA)
    (hB : cdaBonusSplit holdingB totalHoldings bonusAllotted cB fB) :
    cA + cB ≤ bonusAllotted := by
  have hT : 0 < totalHoldings := Nat.lt_of_le_of_lt (Nat.zero_le fA) hA.2
  have e : (holdingA + holdingB) * bonusAllotted =
      (cA * totalHoldings + fA) + (cB * totalHoldings + fB) := by
    rw [z_add_mul, hA.1, hB.1]
  rw [hAll] at e
  have hle : cA * totalHoldings + cB * totalHoldings ≤
      (cA * totalHoldings + fA) + (cB * totalHoldings + fB) :=
    z_add_le_add (Nat.le_add_right _ fA) (Nat.le_add_right _ fB)
  rw [← e, ← z_add_mul, Nat.mul_comm (cA + cB) totalHoldings] at hle
  exact z_mul_le_cancel_left hT hle

def cdaNoRectificationText : StatutoryText :=
  { act := "Central Depositories Act, 1997 (XIX of 1997)"
    citation := "Section 11"
    pdfFile := cdaPdf
    pdfPage := 11
    verbatim := "the aggrieved party may apply to the Court for relief and the Court may award damages to the aggrieved party but shall not order rectification of the central depository register." }

/-- Remedies a party might seek over a wrongful entry or transfer. -/
inductive CdaRelief where
  | damages
  | rectificationOfRegister
  deriving DecidableEq, Repr

/-- s. 11: the High Court may award damages but shall not order rectification of
the central depository register. -/
def cdaCourtMayGrant : CdaRelief → Bool
  | CdaRelief.damages => true
  | CdaRelief.rectificationOfRegister => false

/-- Damages are the only relief the Court can grant under s. 11. -/
theorem cda_only_damages_available (relief : CdaRelief) :
    cdaCourtMayGrant relief = true ↔ relief = CdaRelief.damages := by
  cases relief
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => CdaRelief.noConfusion h⟩

def cdaPledgeBlockText : StatutoryText :=
  { act := "Central Depositories Act, 1997 (XIX of 1997)"
    citation := "Section 12(4)–(5)"
    pdfFile := cdaPdf
    pdfPage := 11
    verbatim := "The central depository system shall only allow the pledgee to remove the block from the pledged book-entry securities in such manner that they are available to the pledgor for the purpose of handling them. (5) The central depository system shall not allow the pledgor to handle the pledged book-entry securities save upon the removal by the pledgee of the block from such pledged" }

/-- The two sides of a pledge of book-entry securities. -/
inductive CdaPledgeParty where
  | pledgor
  | pledgee
  deriving DecidableEq, Repr

/-- s. 12(4): state of the block after `requestedBy` asks the system to remove
it — only the pledgee's request has any effect. -/
def cdaBlockAfterRemovalRequest : CdaPledgeParty → Bool → Bool
  | CdaPledgeParty.pledgee, _ => false
  | CdaPledgeParty.pledgor, blocked => blocked

/-- s. 12(5): the pledgor may handle the securities only once the block is off. -/
def cdaPledgorMayHandle (blocked : Bool) : Prop :=
  blocked = false

/-- The pledgor can never free pledged securities unilaterally; the pledgee
always can. -/
theorem cda_only_pledgee_releases_pledge :
    ¬ cdaPledgorMayHandle (cdaBlockAfterRemovalRequest CdaPledgeParty.pledgor true) ∧
      cdaPledgorMayHandle (cdaBlockAfterRemovalRequest CdaPledgeParty.pledgee true) :=
  ⟨fun h => Bool.noConfusion h, rfl⟩

def cdaInspectionText : StatutoryText :=
  { act := "Central Depositories Act, 1997 (XIX of 1997)"
    citation := "Section 17(2) and provisos"
    pdfFile := cdaPdf
    pdfPage := 13
    verbatim := "The information made available upon any request for inspection under sub-section (1) shall be correct as of the close of business hours of the central depository on its first working day in the month preceding the month in which the request for inspection is made: | the information made available upon any request for inspection shall be correct as of the close of business hours of the central depository on the day before the first day of the latest period of closure of register of members | Provided further that where notice of a general meeting of the members or debenture holders or of the holders of any other equity or non-equity securities of the issuer has been issued, the information made available upon any request for inspection under sub-section (1) shall be correct as of the close of business hours of the central depository on the third day before the date of receiving the request for inspection." }

/-- First proviso to s. 17(2): if a book closure began after the default
reference day, the information is correct as of the day before the first day of
the latest closure. -/
def cdaClosureAdjustedDay (firstWorkingDayOfPrecedingMonth : Nat) : Option Nat → Nat
  | none => firstWorkingDayOfPrecedingMonth
  | some latestClosureFirstDay =>
      if firstWorkingDayOfPrecedingMonth < latestClosureFirstDay then latestClosureFirstDay - 1
      else firstWorkingDayOfPrecedingMonth

/-- s. 17(2): the day as of which register information supplied on inspection must
be correct — by default the depository's first working day in the month
preceding the request; after a later book closure, the eve of that closure; and,
once notice of a general meeting has been issued (second proviso, which
overrides), the third day before the request was received (day indices are
taken to start early enough that this day exists). -/
def cdaInspectionAsOfDay (firstWorkingDayOfPrecedingMonth : Nat) (latestClosureFirstDay : Option Nat) :
    Bool → Nat → Nat
  | true, requestReceivedDay => requestReceivedDay - 3
  | false, _ => cdaClosureAdjustedDay firstWorkingDayOfPrecedingMonth latestClosureFirstDay

/-- Once a meeting notice is out, neither the monthly reference day nor any book
closure matters. -/
theorem cda_meeting_notice_overrides (fwA fwB : Nat) (closureA closureB : Option Nat)
    (requestDay : Nat) :
    cdaInspectionAsOfDay fwA closureA true requestDay =
      cdaInspectionAsOfDay fwB closureB true requestDay :=
  rfl

/-- Without a meeting notice the reference day is never earlier than the first
working day of the preceding month. -/
theorem cda_inspection_not_before_default_day (fw : Nat) (closure : Option Nat) (requestDay : Nat) :
    fw ≤ cdaInspectionAsOfDay fw closure false requestDay := by
  cases closure with
  | none => exact Nat.le_refl fw
  | some c =>
    show fw ≤ (if fw < c then c - 1 else fw)
    by_cases h : fw < c
    · rw [if_pos h]
      cases c with
      | zero => exact absurd h (Nat.not_lt_zero fw)
      | succ n => exact Nat.le_of_lt_succ h
    · rw [if_neg h]
      exact Nat.le_refl fw

/-- A closure that began on or before the default reference day changes nothing
("subsequent to" is strict). -/
theorem cda_earlier_closure_ignored (fw c requestDay : Nat) (h : c ≤ fw) :
    cdaInspectionAsOfDay fw (some c) false requestDay = fw := by
  show (if fw < c then c - 1 else fw) = fw
  rw [if_neg (Nat.not_lt_of_ge h)]

def cdaSettlementText : StatutoryText :=
  { act := "Central Depositories Act, 1997 (XIX of 1997)"
    citation := "Section 26(1)–(2)"
    pdfFile := cdaPdf
    pdfPage := 15
    verbatim := "no transfer of book-entry securities shall be effected on the central depository system unless at least one party to the transaction in respect of which the transfer of book-entry securities is sought to be effected is a member of a stock exchange. | a central depository shall make regulations prescribing transactions, other than the transactions referred to in that sub-section," }

/-- s. 26: a book-entry transfer may be effected only if at least one party to the
underlying transaction is a stock-exchange member, or the transaction is of a
kind prescribed by the depository's regulations under sub-section (2). -/
def cdaTransferMayBeEffected (partyAIsExchangeMember partyBIsExchangeMember
    prescribedByRegulations : Bool) : Prop :=
  partyAIsExchangeMember = true ∨ partyBIsExchangeMember = true ∨ prescribedByRegulations = true

/-- A transfer between two non-members stands or falls with the regulations. -/
theorem cda_non_member_transfer_needs_regulation (prescribed : Bool) :
    cdaTransferMayBeEffected false false prescribed ↔ prescribed = true := by
  constructor
  · intro h
    cases h with
    | inl ha => exact Bool.noConfusion ha
    | inr hr =>
      cases hr with
      | inl hb => exact Bool.noConfusion hb
      | inr hp => exact hp
  · exact fun hp => Or.inr (Or.inr hp)

def cdaOffencesText : StatutoryText :=
  { act := "Central Depositories Act, 1997 (XIX of 1997)"
    citation := "Section 28(1)–(2)"
    pdfFile := cdaPdf
    pdfPage := 16
    verbatim := "punishable with a fine which may extend to five hundred thousand rupees and to a further fine not exceeding ten thousand rupees for every day if such contravention continues after the imposition of the fine. | be punishable with a fine which may extend to one million rupees and to a further fine not exceeding twenty thousand rupees for every day after the first contravention during which the contravention continues or with imprisonment for a term which may extend to five years, or with both." }

/-- s. 28(1): ceiling of the fine for a knowing and wilful contravention — Rs.
500,000 plus up to Rs. 10,000 for every day the contravention continues *after
the imposition of the fine*. -/
def cdaGeneralMaxFine (daysContinuingAfterFine : Nat) : Nat :=
  500000 + 10000 * daysContinuingAfterFine

/-- s. 28(2): ceiling of the fine for handling book-entry securities without
authority (s. 24) — Rs. 1,000,000 plus up to Rs. 20,000 for every day *after the
first contravention* during which it continues. -/
def cdaUnauthorisedHandlingMaxFine (daysContinuingAfterFirstContravention : Nat) : Nat :=
  1000000 + 20000 * daysContinuingAfterFirstContravention

/-- s. 28(2): the s. 24 offence may also (or instead) carry imprisonment of up to
five years. -/
def cdaUnauthorisedHandlingSentenceValid (fine daysContinuing imprisonmentYears : Nat) : Prop :=
  fine ≤ cdaUnauthorisedHandlingMaxFine daysContinuing ∧ imprisonmentYears ≤ 5

/-- For the same number of continuing days the s. 24 ceiling is exactly twice the
general one. -/
theorem cda_unauthorised_handling_fine_is_double (days : Nat) :
    cdaUnauthorisedHandlingMaxFine days = 2 * cdaGeneralMaxFine days := by
  dsimp only [cdaUnauthorisedHandlingMaxFine, cdaGeneralMaxFine]
  rw [Nat.mul_add, ← z_mul_assoc]

/-- Without any continuing contravention the ceilings are Rs. 500,000 and Rs.
1,000,000, and one more Rupee is unlawful. -/
theorem cda_basic_fine_ceilings :
    cdaGeneralMaxFine 0 = 500000 ∧ cdaUnauthorisedHandlingMaxFine 0 = 1000000 ∧
      ¬ cdaUnauthorisedHandlingSentenceValid 1000001 0 0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  exact absurd h.1 (by decide)

def cdaReviewAppealText : StatutoryText :=
  { act := "Central Depositories Act, 1997 (XIX of 1997)"
    citation := "Section 32"
    pdfFile := cdaPdf
    pdfPage := 17
    verbatim := "(a) aggrieved by any order or sentence passed under sub-section (1) of section 31 may, within thirty days of such order or sentence for a review of such order or sentence; or (b) aggrieved by any order or sentence passed under sub-section (1) of section 31, may within sixty days of such order or sentence, prefer an appeal to the" }

/-- s. 32(a): review of an order imposing a fine may be sought within thirty days
of the order. -/
def cdaReviewTimely (orderDay applicationDay : Nat) : Prop :=
  Within 30 orderDay applicationDay

/-- s. 32(b): an appeal to the Authority lies within sixty days of the order. -/
def cdaAppealTimely (orderDay appealDay : Nat) : Prop :=
  Within 60 orderDay appealDay

/-- Whoever is still in time for review is in time for appeal; between days 31
and 60 only the appeal remains. -/
theorem cda_review_window_inside_appeal_window (orderDay day : Nat) :
    (cdaReviewTimely orderDay day → cdaAppealTimely orderDay day) ∧
      (cdaAppealTimely orderDay (orderDay + 45) ∧ ¬ cdaReviewTimely orderDay (orderDay + 45)) := by
  refine ⟨within_mono (by decide), ⟨Nat.le_add_right _ _, Nat.add_le_add_left (by decide) _⟩, ?_⟩
  intro h
  exact absurd (z_add_left_cancel_le h.2) (by decide)

def cdaTransferRegistrationText : StatutoryText :=
  { act := "Central Depositories Act, 1997 (XIX of 1997)"
    citation := "Schedule, clause (c) (proviso added to Companies Ordinance, 1984, s. 74(1))"
    pdfFile := cdaPdf
    pdfPage := 20
    verbatim := "within five days after an application is made for the registration of the transfer of any; shares debentures or debenture stock to a central depository, register such transfer in the name of the central depository" }

/-- Schedule, cl. (c): a company must register a transfer of shares or debentures
to a central depository within five days after the application for
registration. -/
def cdaDepositoryTransferRegistrationTimely (applicationDay registrationDay : Nat) : Prop :=
  Within 5 applicationDay registrationDay

/-- Day five is the last day; day six is late. -/
theorem cda_depository_transfer_registration_deadline (d : Nat) :
    cdaDepositoryTransferRegistrationTimely d (d + 5) ∧
      ¬ cdaDepositoryTransferRegistrationTimely d (d + 6) :=
  ⟨within_last 5 d, within_first_late 5 d⟩

def cdaSubsidiaryCarveOutText : StatutoryText :=
  { act := "Central Depositories Act, 1997 (XIX of 1997)"
    citation := "Schedule, clause (b) (proviso added to Companies Ordinance, 1984, s. 3(1)(b))"
    pdfFile := cdaPdf
    pdfPage := 20
    verbatim := "where a central depository holds more than fifty per cent of the voting securities of a company, such company shall not be deemed to be a subsidiary of the central depository save where such voting securities are held beneficially by the central depository in its own behalf" }

/-- Schedule, cl. (b): a holding of more than fifty per cent of a company's voting
securities makes the company the depository's subsidiary only where those
securities are held beneficially by the depository on its own behalf — never
where it holds as nominee for account-holders. -/
def cdaHoldingMakesSubsidiary (votingSecuritiesHeld totalVotingSecurities : Nat)
    (heldBeneficiallyOnOwnBehalf : Bool) : Prop :=
  50 * totalVotingSecurities < 100 * votingSecuritiesHeld ∧ heldBeneficiallyOnOwnBehalf = true

/-- Even a 100% nominee holding does not create a subsidiary; exactly 50% held
beneficially does not either ("more than fifty per cent"). -/
theorem cda_nominee_or_half_holding_no_subsidiary (total : Nat) :
    ¬ cdaHoldingMakesSubsidiary total total false ∧ ¬ cdaHoldingMakesSubsidiary 50 100 true := by
  refine ⟨fun h => Bool.noConfusion h.2, ?_⟩
  intro h
  exact absurd h.1 (by decide)

/-! ## 4. Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012) -/

def sedCommitteeRatificationText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 3(1)"
    pdfFile := sedPdf
    pdfPage := 5
    verbatim := "The members of a stock exchange shall not later than thirty days from the commencement of this Act, in a meeting of the stock exchange, ratify the creation and constitution of the demutualization committee existing at such commencement." }

/-- s. 3(1): the members must ratify the demutualization committee not later than
thirty days from commencement of the Act. -/
def sedCommitteeRatificationTimely (commencementDay ratificationDay : Nat) : Prop :=
  Within 30 commencementDay ratificationDay

def sedCommitteePriceText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 3(3) and proviso"
    pdfFile := sedPdf
    pdfPage := 6
    verbatim := "The committee shall be fully empowered and bound to accept any price offered for the sale of shares by the strategic investor that is equal to or greater than the valuation carried out under section 4, | Provided that the decision whether to accept or reject an offer from a strategic investor, if the price offered is less than the approved valuation, shall be made in a meeting of the initial shareholders of the stock exchange through a majority vote, unless the members while constituting the committee, gave such authority to the committee." }

/-- s. 3(3): the committee is bound to accept a strategic investor's price that
is equal to or greater than the approved valuation. -/
def sedCommitteeBoundToAccept (offerPrice valuation : Nat) : Prop :=
  valuation ≤ offerPrice

/-- Proviso to s. 3(3): an offer *below* valuation is accepted either by the
committee, if the members gave it that authority when constituting it, or by a
majority vote at a meeting of the initial shareholders (modelled as more than
half of the votes cast). -/
def sedBelowValuationOfferAccepted (committeeAuthorised committeeAccepts : Bool)
    (votesFor votesCast : Nat) : Prop :=
  (committeeAuthorised = true ∧ committeeAccepts = true) ∨
    (committeeAuthorised = false ∧ votesCast < 2 * votesFor)

/-- Every offer falls on exactly one side of the valuation line: binding on the
committee, or below valuation and so within the proviso. -/
theorem sed_offer_binding_or_below_valuation (offerPrice valuation : Nat) :
    (sedCommitteeBoundToAccept offerPrice valuation ∨ offerPrice < valuation) ∧
      ¬ (sedCommitteeBoundToAccept offerPrice valuation ∧ offerPrice < valuation) := by
  refine ⟨?_, fun h => Nat.lt_irrefl offerPrice (Nat.lt_of_lt_of_le h.2 h.1)⟩
  cases Nat.lt_or_ge offerPrice valuation with
  | inl hlt => exact Or.inr hlt
  | inr hge => exact Or.inl hge

/-- Without delegated authority a tied shareholder vote does not accept a
below-valuation offer. -/
theorem sed_tied_vote_rejects_below_valuation_offer (committeeAccepts : Bool) (votes : Nat) :
    ¬ sedBelowValuationOfferAccepted false committeeAccepts votes (2 * votes) := by
  intro h
  cases h with
  | inl ha => exact Bool.noConfusion ha.1
  | inr hb => exact Nat.lt_irrefl (2 * votes) hb.2

def sedSubmissionText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 4(1) and proviso to clause (a)"
    pdfFile := sedPdf
    pdfPage := 6
    verbatim := "Within forty-five days of the commencement of this Act, each stock exchange shall, submit to the Commission the following, | Provided that the Commission may, on a reasoned request made by the stock exchange, extend the time for the submission of the valuation of the stock exchange till 120 days from the commencement of this Act;" }

/-- s. 4(1): the corporatisation package is due within forty-five days of
commencement. -/
def sedSubmissionTimely (commencementDay submissionDay : Nat) : Prop :=
  Within 45 commencementDay submissionDay

/-- Days from commencement allowed for the investment-bank valuation: 45, or 120
if the Commission extends time on a reasoned request. -/
def sedValuationDeadlineDays : Bool → Nat
  | false => 45
  | true => 120

/-- Proviso to s. 4(1)(a): timeliness of the valuation alone. -/
def sedValuationSubmissionTimely (commencementDay submissionDay : Nat) (extended : Bool) : Prop :=
  Within (sedValuationDeadlineDays extended) commencementDay submissionDay

/-- The extension buys exactly seventy-five further days for the valuation and
for nothing else. -/
theorem sed_valuation_extension_window (commencementDay : Nat) :
    sedValuationSubmissionTimely commencementDay (commencementDay + 120) true ∧
      ¬ sedValuationSubmissionTimely commencementDay (commencementDay + 46) false ∧
      ¬ sedSubmissionTimely commencementDay (commencementDay + 46) :=
  ⟨within_last 120 commencementDay, within_first_late 45 commencementDay,
    within_first_late 45 commencementDay⟩

def sedCommissionApprovalText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 4(2)"
    pdfFile := sedPdf
    pdfPage := 7
    verbatim := "Within thirty days of receipt of the information submitted by a stock exchange under sub-section (1), the Commission shall, subject to the provisions of sub-section (4), approve and communicate to the stock exchange the following namely:" }

/-- s. 4(2): the Commission approves and communicates within thirty days of
receiving the information. -/
def sedCommissionApprovalTimely (informationReceivedDay approvalDay : Nat) : Prop :=
  Within 30 informationReceivedDay approvalDay

def sedCorporatisationStepsText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 5(1)"
    pdfFile := sedPdf
    pdfPage := 8
    verbatim := "Within thirty days of being granted approval under sub-section (2) of section 4 or a determination under sub-section (6) of section 4, the stock exchange shall- | (c) deposit in a blocked account sixty per cent of shares allotted to each initial shareholder and hold these in the blocked account until such time as these shares are disposed of in accordance with section 12;" }

/-- s. 5(1): the memorandum is adopted, shares allotted and the blocked account
funded within thirty days of the approval. -/
def sedCorporatisationStepsTimely (approvalDay adoptionDay : Nat) : Prop :=
  Within 30 approvalDay adoptionDay

/-- s. 5(1)(c): of the shares allotted to an initial shareholder exactly sixty per
cent go into the blocked account; the rest stay free. -/
def sedBlockedAccountSplit (allotted blocked free : Nat) : Prop :=
  blocked + free = allotted ∧ 100 * blocked = 60 * allotted

/-- The free portion is therefore exactly forty per cent of the allotment. -/
theorem sed_free_shares_are_forty_percent (allotted blocked free : Nat)
    (h : sedBlockedAccountSplit allotted blocked free) : 100 * free = 40 * allotted := by
  have e : 100 * blocked + 100 * free = 60 * allotted + 40 * allotted := by
    rw [← Nat.mul_add, h.1, ← z_add_mul]
  rw [h.2] at e
  exact z_add_left_cancel e

def sedRegistrarFilingText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Sections 5(3) and 6(1)"
    pdfFile := sedPdf
    pdfPage := 9
    verbatim := "Within seven days of the adoption of the memorandum and articles of association as aforesaid, the stock exchange shall deliver to the Registrar, | Within seven days of receipt of the information mentioned in sub-section (3) of section 5 and after confirmation from the Commission, the Registrar shall issue a certificate of re-registration" }

/-- s. 5(3): the documents reach the Registrar within seven days of adoption. -/
def sedRegistrarFilingTimely (adoptionDay filingDay : Nat) : Prop :=
  Within 7 adoptionDay filingDay

/-- s. 6(1): the Registrar issues the certificate of re-registration within seven
days of receiving them (and after the Commission's confirmation). -/
def sedReRegistrationTimely (filingDay certificateDay : Nat) : Prop :=
  Within 7 filingDay certificateDay

/-- If every step is taken in time and nothing is extended, demutualization (the
certificate of re-registration, s. 8) follows commencement of the Act by at most
45 + 30 + 30 + 7 + 7 = 119 days. -/
theorem sed_demutualization_within_119_days
    (commencement submission approval adoption filing certificate : Nat)
    (h1 : sedSubmissionTimely commencement submission)
    (h2 : sedCommissionApprovalTimely submission approval)
    (h3 : sedCorporatisationStepsTimely approval adoption)
    (h4 : sedRegistrarFilingTimely adoption filing)
    (h5 : sedReRegistrationTimely filing certificate) :
    Within 119 commencement certificate :=
  within_chain (within_chain (within_chain (within_chain h1 h2) h3) h4) h5

def sedBlockedVotingText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 9(1)(c)"
    pdfFile := sedPdf
    pdfPage := 10
    verbatim := "(c) the right to exercise the voting power attached to these shares shall remain suspended till the time of sale of these shares in accordance with section 12." }

/-- s. 9(1)(c): votes an initial shareholder can exercise — the allotment less the
shares still sitting unsold in the blocked account, whose voting power is
suspended. -/
def sedExercisableVotes (allotted blockedUnsold : Nat) : Nat :=
  allotted - blockedUnsold

/-- Until the blocked shares are sold, an initial shareholder votes only forty per
cent of the allotment. -/
theorem sed_initial_voting_power_is_forty_percent (allotted blocked free : Nat)
    (h : sedBlockedAccountSplit allotted blocked free) :
    100 * sedExercisableVotes allotted blocked = 40 * allotted := by
  have hfree : sedExercisableVotes allotted blocked = free := by
    dsimp only [sedExercisableVotes]
    rw [← h.1]
    exact z_add_sub_cancel_left blocked free
  rw [hfree]
  exact sed_free_shares_are_forty_percent allotted blocked free h

def sedBoardText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 10(1)–(3)"
    pdfFile := sedPdf
    pdfPage := 11
    verbatim := "TRE certificate holders or connected persons of TRE certificate holders shall not hold the majority on the board of directors of any stock exchange, or hold more than forty per cent of the total paid up capital of the stock exchange. | Within thirty days of the date of demutualization, the stock exchange shall hold an election of directors: | the chairman of the Board of any stock exchange shall always be from amongst those directors who do not represent the TRE certificate holders or their connected persons." }

/-- s. 10(1), (3): TRE certificate holders and their connected persons may not
hold the majority of board seats (more than half), and the chairman must come
from the directors who do not represent them. -/
def sedBoardCompliant (treDirectors totalDirectors : Nat) (chairmanRepresentsTreHolders : Bool) :
    Prop :=
  2 * treDirectors ≤ totalDirectors ∧ chairmanRepresentsTreHolders = false

/-- s. 10(1): the same group may not hold more than forty per cent of the total
paid-up capital. -/
def sedTreCapitalCompliant (heldByTreGroup totalPaidUpCapital : Nat) : Prop :=
  100 * heldByTreGroup ≤ 40 * totalPaidUpCapital

/-- s. 10(2): the first election of directors is held within thirty days of the
date of demutualization. -/
def sedFirstElectionTimely (demutualizationDay electionDay : Nat) : Prop :=
  Within 30 demutualizationDay electionDay

/-- On a board with an odd number `2 * k + 1` of seats the TRE group can fill at
most `k` of them. -/
theorem sed_tre_directors_on_odd_board (treDirectors k : Nat) (chairman : Bool)
    (h : sedBoardCompliant treDirectors (2 * k + 1) chairman) : treDirectors ≤ k := by
  by_cases hle : treDirectors ≤ k
  · exact hle
  · have hgt : k + 1 ≤ treDirectors := Nat.lt_of_not_ge hle
    have h2 : 2 * (k + 1) ≤ 2 * treDirectors := Nat.mul_le_mul_left 2 hgt
    have h3 : 2 * k + 1 + 1 ≤ 2 * k + 1 := Nat.le_trans h2 h.1
    exact absurd h3 (Nat.not_succ_le_self _)

/-- The forty-per-cent capital ceiling is "at most two shares in five". -/
theorem sed_tre_capital_cap_iff_two_fifths (held total : Nat) :
    sedTreCapitalCompliant held total ↔ 5 * held ≤ 2 * total := by
  dsimp only [sedTreCapitalCompliant]
  constructor
  · intro h
    have h1 : 20 * (5 * held) ≤ 20 * (2 * total) := by
      rw [← z_mul_assoc, ← z_mul_assoc]
      exact h
    exact z_mul_le_cancel_left (by decide) h1
  · intro h
    have h1 : 20 * (5 * held) ≤ 20 * (2 * total) := Nat.mul_le_mul_left 20 h
    rw [← z_mul_assoc, ← z_mul_assoc] at h1
    exact h1

/-- **Post-divestment snapshot.** Once the blocked sixty per cent has been sold
under s. 12, the initial shareholders (who all receive TRE certificates under
s. 5(1)(e)) are left with the free forty per cent, which sits exactly at the
s. 10(1) ceiling: it complies, and a single further share would not. Before the
sale the blocked shares remain the initial shareholders' own (unsold) holdings,
with only their voting suspended under s. 9(1)(c); this theorem says nothing
about whether those full pre-divestment holdings comply with s. 10(1) — it
measures the free forty-per-cent subset alone against the forty-per-cent
threshold. -/
theorem sed_post_divestment_free_shares_sit_exactly_at_tre_cap (allotted blocked free : Nat)
    (h : sedBlockedAccountSplit allotted blocked free) :
    sedTreCapitalCompliant free allotted ∧ ¬ sedTreCapitalCompliant (free + 1) allotted := by
  have hfree : 100 * free = 40 * allotted := sed_free_shares_are_forty_percent allotted blocked free h
  refine ⟨Nat.le_of_eq hfree, ?_⟩
  intro hc
  have hc' : 100 * (free + 1) ≤ 40 * allotted := hc
  rw [Nat.mul_succ, hfree] at hc'
  exact Nat.lt_irrefl (40 * allotted)
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hc')

def sedDivestmentText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 12(1)"
    pdfFile := sedPdf
    pdfPage := 11
    verbatim := "The Commission may at any time not later than two years from the date of demutualization direct the stock exchange and its shareholders to do one or more of the following, namely:- (a) to enter into an agreement with a strategic investor, within one year of such direction, for the sale of not more than forty percent of its total issued share capital out of the shares lying in the blocked account; (b) to sell to the general public through an offer for sale, not less than twenty percent of its total issued share capital out of the shares lying in the blocked account within one hundred and eighty days of the direction in accordance with applicable laws; (c) to enter into agreements with and to sell to local financial institutions any shares remaining in the blocked account after sale of shares to the strategic investor and the general public, within one year of the direction:" }

/-- s. 12(1): the Commission may give its divestment direction at any time not
later than two years from the date of demutualization. `secondAnniversaryDay`
is the calendar date two years after demutualization, supplied by the caller
(no day count is assumed for a year), so the test is exact to the day. -/
def sedDivestmentDirectionTimely (demutualizationDay secondAnniversaryDay directionDay : Nat) : Prop :=
  demutualizationDay ≤ directionDay ∧ directionDay ≤ secondAnniversaryDay

/-- Dates, not calendar years, decide: after demutualization on 1 January 2022
(day 0; second anniversary 1 January 2024 = day 730), a direction on 1 January
2024 is in time, but one on 31 December 2024 (day 1095) is not, even though the
calendar years differ only by two. -/
theorem sed_divestment_direction_uses_anniversary_date :
    sedDivestmentDirectionTimely 0 730 730 ∧ ¬ sedDivestmentDirectionTimely 0 730 1095 := by
  dsimp only [sedDivestmentDirectionTimely]
  decide

def sedDivestmentProvisoText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 12(1), proviso"
    pdfFile := sedPdf
    pdfPage := 12
    verbatim := "Provided that the Commission may extend the period for compliance upon an application by the stock exchange setting out the reasons for not being able to comply with the said order within the specified time." }

/-- s. 12(1)(b): the offer for sale to the general public is made within one
hundred and eighty days of the direction — or by such later date as the
Commission fixes when, under the proviso to s. 12(1), it extends the period for
compliance on the stock exchange's application (`extendedDeadlineDay`; an
"extension" to an earlier date has no effect). Clauses (a) and (c) each allow
one year, likewise extendable. -/
def sedPublicOfferTimely (directionDay offerDay : Nat) (extendedDeadlineDay : Option Nat) : Prop :=
  directionDay ≤ offerDay ∧ offerDay ≤ orLater (directionDay + 180) extendedDeadlineDay

/-- Without an extension the default 180-day clock applies exactly; an extension
can only enlarge it (an offer on day 200 is late unless the period was
extended to cover it). -/
theorem sed_public_offer_extension (d offer : Nat) (ext : Option Nat)
    (h : sedPublicOfferTimely d offer none) :
    (sedPublicOfferTimely d offer none ↔ Within 180 d offer) ∧ sedPublicOfferTimely d offer ext ∧
      ¬ sedPublicOfferTimely 0 200 none ∧ sedPublicOfferTimely 0 200 (some 240) :=
  ⟨Iff.rfl, ⟨h.1, Nat.le_trans h.2 (orLater_ge (d + 180) ext)⟩,
    fun h' => absurd h'.2 (by decide), ⟨Nat.zero_le _, by decide⟩⟩

/-- Destination of the sixty per cent lying in the blocked account when all three
limbs of s. 12(1) are directed: (a) not more than 40% of total issued capital to
strategic investors, (b) not less than 20% to the general public, (c) whatever
remains to local financial institutions. Bonus and right shares later added to
the blocked shares (s. 9(1)(a), proviso) are outside this snapshot. -/
def sedDivestmentPlanValid (totalIssued strategicShares publicShares institutionShares : Nat) :
    Prop :=
  100 * strategicShares ≤ 40 * totalIssued ∧ 20 * totalIssued ≤ 100 * publicShares ∧
    100 * (strategicShares + publicShares + institutionShares) = 60 * totalIssued

/-- Because the public must receive at least 20%, strategic investors and
financial institutions *together* can take at most 40% of the issued capital,
and the public at most the whole 60%. -/
theorem sed_non_public_buyers_capped_at_forty_percent
    (totalIssued strategicShares publicShares institutionShares : Nat)
    (h : sedDivestmentPlanValid totalIssued strategicShares publicShares institutionShares) :
    100 * (strategicShares + institutionShares) ≤ 40 * totalIssued ∧
      100 * publicShares ≤ 60 * totalIssued := by
  have e : 100 * (strategicShares + publicShares + institutionShares) = 60 * totalIssued := h.2.2
  rw [Nat.add_right_comm, Nat.mul_add] at e
  have h1 : 100 * (strategicShares + institutionShares) + 20 * totalIssued ≤
      100 * (strategicShares + institutionShares) + 100 * publicShares :=
    Nat.add_le_add_left h.2.1 _
  rw [e] at h1
  have e2 : 40 * totalIssued + 20 * totalIssued = 60 * totalIssued :=
    (z_add_mul 40 20 totalIssued).symm
  rw [← e2] at h1
  refine ⟨z_le_of_add_le_add_right h1, ?_⟩
  rw [← e]
  exact Nat.le_add_left _ _

/-- The headline split is itself a valid plan: of 100 shares, 40 to a strategic
investor and 20 to the public exhaust the blocked 60, leaving nothing for
financial institutions. -/
theorem sed_headline_divestment_plan : sedDivestmentPlanValid 100 40 20 0 := by
  dsimp only [sedDivestmentPlanValid]
  decide

def sedSealedValuationText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 12(3)"
    pdfFile := sedPdf
    pdfPage := 12
    verbatim := "In case if no agreement for the sale of shares of the stock exchange is reached with any strategic investor within one year of the direction given by the Commission or within such time as may be extended by the Commission, the Commission may open the sealed envelop containing the valuation of the shares." }

/-- s. 12(1)(a), (3): the agreement with a strategic investor is due within one
year of the direction (or such time as the Commission extends); only if none is
reached in that time may the Commission open the sealed envelope containing the
valuation. `firstAnniversaryOfDirection` is the calendar date one year after the
direction and `extendedDeadlineDay` any later date fixed by extension, both
supplied by the caller so the test is exact to the day. -/
def sedSealedValuationMayBeOpened (firstAnniversaryOfDirection currentDay : Nat)
    (extendedDeadlineDay : Option Nat) (agreementReached : Bool) : Prop :=
  agreementReached = false ∧ orLater firstAnniversaryOfDirection extendedDeadlineDay < currentDay

/-- The envelope stays sealed up to and including the first anniversary of the
direction and for good once an agreement has been reached; an extension can only
keep it sealed longer. -/
theorem sed_sealed_valuation_stays_sealed (firstAnniversary currentDay : Nat) (extended : Option Nat)
    (reached : Bool) (h : sedSealedValuationMayBeOpened firstAnniversary currentDay extended reached) :
    reached = false ∧ firstAnniversary < currentDay :=
  ⟨h.1, Nat.lt_of_le_of_lt (orLater_ge firstAnniversary extended) h.2⟩

def sedStrategicTopUpText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 13(2)(a)–(b)"
    pdfFile := sedPdf
    pdfPage := 12
    verbatim := "A strategic investor may acquire such further shares of a stock exchange in which it is a strategic investor to enable it to increase its shareholding up to fifty one percent of the total paid up capital, subject to the following conditions, namely:- (a) the prior approval of the Commission is obtained for such further acquisition of shares; (b) the further acquisition is made not less than three years after it acquires shares under section 12; and" }

def sedStrategicTopUpOfferText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 13(2)(c), (4)"
    pdfFile := sedPdf
    pdfPage := 13
    verbatim := "(c) the shares are purchased from the market by making a public offer in a transparent manner. | The Commission may, by order in writing and reasons to be recorded, relax any one or all of the restrictions provided in sub-sections (1) to (3) after four years of date of demutualization." }

/-- s. 13(2): a strategic investor may buy further shares so as to reach up to
fifty-one per cent of total paid-up capital, provided (a) the Commission gave
prior approval, (b) at least three years (completed) have passed since it
acquired shares under s. 12, and (c) the shares are bought from the market by a
transparent public offer. s. 13(4): after four years of the date of
demutualization the Commission may, by order in writing with reasons recorded,
relax any one or all of the restrictions of sub-sections (1) to (3);
`commissionRelaxedAfterFourYears` records such an order covering the
restriction(s) this acquisition would otherwise fail, in which case the terms of
the order (not modelled) govern instead of the statutory conditions. -/
def sedStrategicTopUpAllowed (holdingAfter totalPaidUpCapital : Nat) (priorApproval : Bool)
    (completedYearsSinceSection12Acquisition : Nat) (publicOfferInMarket : Bool)
    (commissionRelaxedAfterFourYears : Bool) : Prop :=
  commissionRelaxedAfterFourYears = true ∨
    (100 * holdingAfter ≤ 51 * totalPaidUpCapital ∧ priorApproval = true ∧
      3 ≤ completedYearsSinceSection12Acquisition ∧ publicOfferInMarket = true)

/-- A strategic investor sitting exactly at the 51% ceiling holds more than half
of the capital — a "majority shareholder" by holding in the sense of the Futures
Market Act definition formalized above. -/
theorem sed_strategic_ceiling_is_majority (holding totalPaidUp : Nat) (hpos : 0 < totalPaidUp)
    (h : 100 * holding = 51 * totalPaidUp) : fmaMajorityByHolding holding totalPaidUp := by
  dsimp only [fmaMajorityByHolding]
  rw [h]
  have e : 51 * totalPaidUp = 50 * totalPaidUp + totalPaidUp := Nat.succ_mul 50 totalPaidUp
  rw [e]
  exact Nat.lt_add_of_pos_right hpos

/-- Absent a s. 13(4) relaxation, two years after the s. 12 purchase the top-up
is still barred, whatever the approvals, and 52 shares in 100 is above the
ceiling at any time; a relaxation order made after four years from
demutualization can lift those restrictions. -/
theorem sed_strategic_top_up_limits (approval offer : Bool) (years : Nat) :
    ¬ sedStrategicTopUpAllowed 51 100 approval 2 offer false ∧
      ¬ sedStrategicTopUpAllowed 52 100 approval years offer false ∧
      sedStrategicTopUpAllowed 52 100 approval 2 offer true :=
  ⟨fun h => h.elim (fun e => Bool.noConfusion e) (fun h => absurd h.2.2.1 (by decide)),
    fun h => h.elim (fun e => Bool.noConfusion e) (fun h => absurd h.1 (by decide)), Or.inl rfl⟩

def sedHoldingLimitText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 14(1)–(3)"
    pdfFile := sedPdf
    pdfPage := 13
    verbatim := "If an initial shareholder, a member of the general public (including a company) or a TRE certificate holder directly or indirectly acquires more than one percent of the shares of a stock exchange, the Commission may direct such | If a financial institution other than a financial institution who acquire shares under section 12, directly or indirectly acquires more than five percent of the shares of a stock exchange, | The limits on the holding of shares by persons mentioned in sub-sections (1) and (2) may be amended by the Commission from time to time if deemed necessary." }

/-- Classes of holder relevant to s. 14. Strategic investors and financial
institutions that bought under s. 12 fall outside both sub-sections. -/
inductive SedHolderClass where
  | initialShareholder
  | generalPublic
  | treCertificateHolder
  | otherFinancialInstitution
  | section12Acquirer
  deriving DecidableEq, Repr

/-- Statutory holding limits (per cent of the exchange's shares) of s. 14(1)–(2). -/
def sedStatutoryHoldingLimitPercent : SedHolderClass → Option Nat
  | SedHolderClass.initialShareholder => some 1
  | SedHolderClass.generalPublic => some 1
  | SedHolderClass.treCertificateHolder => some 1
  | SedHolderClass.otherFinancialInstitution => some 5
  | SedHolderClass.section12Acquirer => none

/-- s. 14(3): the Commission may amend the limits; an amended figure replaces the
statutory one for a class that has one. -/
def sedApplicableLimitPercent (holder : SedHolderClass) (amendedLimit : Option Nat) : Option Nat :=
  match sedStatutoryHoldingLimitPercent holder, amendedLimit with
  | none, _ => none
  | some statutory, none => some statutory
  | some _, some amended => some amended

/-- A holding exceeds a percentage limit ("more than … percent"). -/
def sedExceedsLimit : Option Nat → Nat → Nat → Prop
  | none, _, _ => False
  | some limitPercent, held, totalShares => limitPercent * totalShares < 100 * held

/-- s. 14: the Commission may direct divestment once the applicable limit is
exceeded (directly or indirectly, i.e. counting connected persons' shares). -/
def sedDivestmentMayBeDirected (holder : SedHolderClass) (held totalShares : Nat)
    (amendedLimit : Option Nat) : Prop :=
  sedExceedsLimit (sedApplicableLimitPercent holder amendedLimit) held totalShares

/-- Exactly one per cent is not "more than one percent"; one share above it is.
A s. 12 acquirer can never be reached under s. 14. -/
theorem sed_holding_limit_boundaries (held total : Nat) (amended : Option Nat) :
    ¬ sedDivestmentMayBeDirected SedHolderClass.generalPublic 1 100 none ∧
      sedDivestmentMayBeDirected SedHolderClass.generalPublic 2 100 none ∧
      ¬ sedDivestmentMayBeDirected SedHolderClass.section12Acquirer held total amended := by
  refine ⟨?_, ?_, ?_⟩
  · show ¬ 1 * 100 < 100 * 1
    decide
  · show 1 * 100 < 100 * 2
    decide
  · cases amended <;> exact fun h => h

/-- Absent any amendment, a holding large enough to expose a financial
institution (> 5%) would expose any ordinary holder (> 1%). -/
theorem sed_institution_limit_is_laxer (held total : Nat)
    (h : sedDivestmentMayBeDirected SedHolderClass.otherFinancialInstitution held total none) :
    sedDivestmentMayBeDirected SedHolderClass.generalPublic held total none ∧
      sedDivestmentMayBeDirected SedHolderClass.initialShareholder held total none ∧
      sedDivestmentMayBeDirected SedHolderClass.treCertificateHolder held total none := by
  have h5 : 5 * total < 100 * held := h
  have h1 : 1 * total < 100 * held :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right total (by decide)) h5
  exact ⟨h1, h1, h1⟩

def sedInitialTreText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 16(1) and proviso"
    pdfFile := sedPdf
    pdfPage := 14
    verbatim := "An initial shareholder who is issued a TRE certificate under section 5 shall, if not already registered as a broker with the Commission, be entitled to be so registered not later than two years from the date of demutualization provided that he meets the fit and proper criteria: Provided that such TRE certificate holder shall commence business not later than six months from the date of registration as a broker." }

/-- s. 16(1): an initial shareholder may be registered as a broker not later than
two years from the date of demutualization. `secondAnniversaryDay` is the
calendar date two years after demutualization, supplied by the caller, so the
test is exact to the day. -/
def sedInitialHolderRegistrationTimely (demutualizationDay secondAnniversaryDay registrationDay : Nat) :
    Prop :=
  demutualizationDay ≤ registrationDay ∧ registrationDay ≤ secondAnniversaryDay

/-- Proviso to s. 16(1): business must then start not later than six months from
registration. -/
def sedInitialHolderCommencementTimely (registrationMonth commencementMonth : Nat) : Prop :=
  Within 6 registrationMonth commencementMonth

def sedTransfereeTreText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 16(3)"
    pdfFile := sedPdf
    pdfPage := 14
    verbatim := "shall get himself registered as a broker not later than six months from the date of acquiring the TRE certificate, and shall commence business not later than twelve months from the date of acquiring the TRE certificate." }

/-- s. 16(3): a person acquiring a TRE certificate from an initial shareholder
must be registered within six months, and in business within twelve months, both
counted from the acquisition. -/
def sedTransfereeTreCompliant (acquiredMonth registeredMonth commencedMonth : Nat) : Prop :=
  Within 6 acquiredMonth registeredMonth ∧ registeredMonth ≤ commencedMonth ∧
    Within 12 acquiredMonth commencedMonth

def sedNewTreText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 16(7)"
    pdfFile := sedPdf
    pdfPage := 14
    verbatim := "Any person who is issued a new TRE certificate shall get himself registered as a broker not later than six months from the date of issuance of such TRE certificate and shall commence business not later than three months from the date of registration as a broker." }

/-- s. 16(7): the holder of a newly issued TRE certificate must be registered
within six months of issuance and start business within three months of
registration. -/
def sedNewTreCompliant (issuedMonth registeredMonth commencedMonth : Nat) : Prop :=
  Within 6 issuedMonth registeredMonth ∧ Within 3 registeredMonth commencedMonth

/-- The new-certificate clock of s. 16(7) is the very clock that s. 47(3) of the
Futures Market Act, 2016 applies to futures-exchange TRE certificates. -/
theorem sed_new_tre_clock_matches_futures_act (issued registered commenced : Nat) :
    sedNewTreCompliant issued registered commenced ↔
      (fmaTreLicenceTimely issued registered ∧ fmaTreCommencementTimely registered commenced) :=
  Iff.rfl

/-- A newly issued certificate allows nine months in all, a transferred one
twelve: any timetable good enough for a new certificate would also satisfy the
transferee rule. -/
theorem sed_new_tre_timetable_satisfies_transferee_rule (start registered commenced : Nat)
    (h : sedNewTreCompliant start registered commenced) :
    Within 9 start commenced ∧ sedTransfereeTreCompliant start registered commenced := by
  have h9 : Within 9 start commenced := within_chain h.1 h.2
  exact ⟨h9, h.1, h.2.1, within_mono (by decide) h9⟩

def sedTreIssuanceText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 16(4)–(5)"
    pdfFile := sedPdf
    pdfPage := 14
    verbatim := "A stock exchange shall not issue new TRE certificates to any person within a period of four years from the commencement of this Act unless two-third majority of TRE certificate holders of a stock exchange decide otherwise. | a stock exchange shall offer for issuance of fifteen TRE certificates each year for the period of nine years in the manner prescribed by the Commission" }

/-- The three regimes for issuing new TRE certificates under s. 16(4)–(6). -/
inductive SedTreIssuancePhase where
  | moratorium
  | annualQuota
  | unrestricted
  deriving DecidableEq, Repr

/-- Regime in force `completedYears` whole years after commencement of the Act: no
new certificates for four years (s. 16(4)), then fifteen a year for nine years
(s. 16(5)), then no restriction (s. 16(6)). -/
def sedTreIssuancePhase (completedYears : Nat) : SedTreIssuancePhase :=
  if completedYears < 4 then SedTreIssuancePhase.moratorium
  else if completedYears < 13 then SedTreIssuancePhase.annualQuota
  else SedTreIssuancePhase.unrestricted

/-- s. 16(5): certificates to be offered in each quota year. -/
def sedAnnualTreOffer : Nat := 15

/-- s. 16(4): the moratorium yields only to a two-third majority of the TRE
certificate holders. -/
def sedMoratoriumLifted (votesFor treCertificateHolders : Nat) : Prop :=
  0 < treCertificateHolders ∧ 2 * treCertificateHolders ≤ 3 * votesFor

/-- The regime changes exactly at the fourth and thirteenth anniversaries, and the
nine quota years offer 135 certificates in all. -/
theorem sed_tre_issuance_timeline :
    sedTreIssuancePhase 3 = SedTreIssuancePhase.moratorium ∧
      sedTreIssuancePhase 4 = SedTreIssuancePhase.annualQuota ∧
      sedTreIssuancePhase 12 = SedTreIssuancePhase.annualQuota ∧
      sedTreIssuancePhase 13 = SedTreIssuancePhase.unrestricted ∧
      sedAnnualTreOffer * (13 - 4) = 135 := by
  decide

/-- Two holders out of three lift the moratorium; a bare majority (51 of 100) does
not. -/
theorem sed_moratorium_two_thirds_boundary :
    sedMoratoriumLifted 2 3 ∧ sedMoratoriumLifted 67 100 ∧ ¬ sedMoratoriumLifted 66 100 ∧
      ¬ sedMoratoriumLifted 51 100 := by
  dsimp only [sedMoratoriumLifted]
  decide

def sedIntegrationObjectionText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 18(1)"
    pdfFile := sedPdf
    pdfPage := 15
    verbatim := "requiring the stakeholders to intimate directly to the Commission in writing, within the 15th day from the date of such publication, the reasons, if any, why the Commission should not approve the scheme of integration." }

/-- s. 18(1): stakeholders' objections to a scheme of integration must reach the
Commission "within the 15th day" from newspaper publication. -/
def sedIntegrationObjectionTimely (publicationDay objectionDay : Nat) : Prop :=
  Within 15 publicationDay objectionDay

/-- The fifteenth day is in time; the sixteenth is not. -/
theorem sed_integration_objection_deadline (d : Nat) :
    sedIntegrationObjectionTimely d (d + 15) ∧ ¬ sedIntegrationObjectionTimely d (d + 16) :=
  ⟨within_last 15 d, within_first_late 15 d⟩

def sedPenaltyText : StatutoryText :=
  { act := "Stock Exchanges (Corporatisation, Demutualization and Integration) Act, 2012 (XV of 2012)"
    citation := "Section 19(2)"
    pdfFile := sedPdf
    pdfPage := 17
    verbatim := "(a) direct the stock exchange to pay to the Commission by way of penalty a sum not exceeding twenty million rupees or suspend or cancel the registration of the stock exchange; (b) direct each director responsible for such failure to pay to the Commission from his own sources by way of penalty a sum not exceeding one million rupees or suspend or remove such director from the Board of the stock exchange; (c) direct each shareholder guilty of an offence under this Act to pay to the Commission from his own sources by way of penalty a sum not exceeding one million rupees; (d) direct each TRE certificate holder guilty of an offence under this Act to pay to the Commission from his own sources by way of penalty a sum not exceeding one million rupees; and (e) direct each committee member guilty of an offence under this Act to pay to the Commission from his own sources by way of penalty a sum not exceeding one million rupees." }

/-- Persons who can be penalised under s. 19(2). -/
inductive SedOffender where
  | stockExchange
  | director
  | shareholder
  | treCertificateHolder
  | committeeMember
  deriving DecidableEq, Repr

/-- s. 19(2): penalty ceilings — Rs. 20 million for the exchange, Rs. 1 million
(from his own sources) for each director, shareholder, TRE certificate holder or
committee member. -/
def sedMaxPenalty : SedOffender → Nat
  | SedOffender.stockExchange => 20000000
  | SedOffender.director => 1000000
  | SedOffender.shareholder => 1000000
  | SedOffender.treCertificateHolder => 1000000
  | SedOffender.committeeMember => 1000000

/-- The exchange's ceiling is twenty times that of any individual offender. -/
theorem sed_exchange_penalty_twenty_times_individual (offender : SedOffender)
    (h : offender ≠ SedOffender.stockExchange) :
    sedMaxPenalty SedOffender.stockExchange = 20 * sedMaxPenalty offender := by
  cases offender
  · exact absurd rfl h
  · rfl
  · rfl
  · rfl
  · rfl

/-! ## 5. Corporate Restructuring Companies Act, 2016 (XXXII of 2016) -/

def crcNonPerformingAssetText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 2(1)(x)"
    pdfFile := crcPdf
    pdfPage := 4
    verbatim := "means a financial asset held on the books of a financial institution with respect to which the obligor has been in arrears for more than one year on any payment obligation or which has been classified by the financial institution as a loss in its books in accordance with the applicable laws and includes all security interests with respect thereto;" }

/-- s. 2(1)(x): a financial asset is non-performing once the obligor has been in
arrears for *more than one year* on any payment obligation, or the financial
institution has classified it as a loss. `firstAnniversaryOfDefault` is the date
one year after the payment fell due (supplied, so that no day count is assumed
for a year). -/
def crcNonPerformingAsset (firstAnniversaryOfDefault today : Nat) (classifiedAsLoss : Bool) : Prop :=
  firstAnniversaryOfDefault < today ∨ classifiedAsLoss = true

/-- On the anniversary itself the arrears are not yet "more than one year" old,
but a loss classification makes the asset non-performing at once. -/
theorem crc_non_performing_boundary (anniversary today : Nat) :
    ¬ crcNonPerformingAsset anniversary anniversary false ∧
      crcNonPerformingAsset anniversary (anniversary + 1) false ∧
      crcNonPerformingAsset anniversary today true := by
  refine ⟨?_, Or.inl (Nat.lt_succ_self anniversary), Or.inr rfl⟩
  intro h
  cases h with
  | inl hlt => exact Nat.lt_irrefl anniversary hlt
  | inr hb => exact Bool.noConfusion hb

def crcLicensingText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 4(1)–(2)"
    pdfFile := crcPdf
    pdfPage := 5
    verbatim := "No Corporate Restructuring Company shall be incorporated without the prior approval of the Commission. | No Corporate Restructuring Company shall carry on business unless it is established as a public limited company under the Companies Act and holds a licence issued in this behalf by the" }

def crcLicenceCancellationText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 13(3)"
    pdfFile := crcPdf
    pdfPage := 14
    verbatim := "Upon cancellation of the licence, the functions and carrying on the business of a Corporate Restructuring Company shall cease" }

/-- ss. 4, 13(3): a Corporate Restructuring Company may carry on business only if
it was incorporated with the Commission's prior approval, is a public limited
company, and holds a (subsisting) licence. The Act itself fixes no minimum
capital; licence conditions are left to the Commission. -/
def crcMayCarryOnBusiness (incorporatedWithPriorApproval isPublicLimitedCompany
    holdsSubsistingLicence : Bool) : Prop :=
  incorporatedWithPriorApproval = true ∧ isPublicLimitedCompany = true ∧
    holdsSubsistingLicence = true

/-- Once the licence is cancelled the business must cease, whatever else is in
order. -/
theorem crc_no_business_without_licence (approved isPublic : Bool) :
    ¬ crcMayCarryOnBusiness approved isPublic false :=
  fun h => Bool.noConfusion h.2.2

def crcTransferText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 6(1)(a)"
    pdfFile := crcPdf
    pdfPage := 7
    verbatim := "a financial institution may, with the prior approval of its Board of Directors, transfer and assign its non•performing assets to a Corporate Restructuring Company, other than a Corporate Restructuring Company | controlled by such financial institution or its affiliates," }

/-- s. 6(1)(a): a financial institution may transfer its non-performing assets to
a Corporate Restructuring Company with the prior approval of its own board, but
not to one controlled by the institution or its affiliates. -/
def crcTransferPermitted (boardApproval transfereeControlledByTransferorGroup : Bool) : Prop :=
  boardApproval = true ∧ transfereeControlledByTransferorGroup = false

/-- A transfer to a captive restructuring company is never permitted. -/
theorem crc_no_transfer_to_controlled_company (boardApproval : Bool) :
    ¬ crcTransferPermitted boardApproval true :=
  fun h => Bool.noConfusion h.2

def crcObligorNoticeText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 8(1)–(2)"
    pdfFile := crcPdf
    pdfPage := 9
    verbatim := "A Corporate Restructuring Company may, on or after the vesting date, give a duly signed and sealed notice of transfer | A transfer and assignment agreement shall not be effective as against the obligors of the non•performing assets transferred by such agreement until due notice thereof is provided to such" }

/-- s. 8(1)–(2): the transfer binds an obligor on `day` only if due notice has been
given to him, and notice can be given only on or after the vesting date. -/
def crcEffectiveAgainstObligor (vestingDay : Nat) : Option Nat → Nat → Prop
  | none, _ => False
  | some noticeDay, day => vestingDay ≤ noticeDay ∧ noticeDay ≤ day

/-- Vesting (s. 6(1)(b)) and effectiveness against the obligor can come apart:
without notice the transfer never binds him, and with notice it binds him only
from the notice day, never from an earlier day. -/
theorem crc_obligor_bound_only_from_notice (vestingDay noticeDay day : Nat) :
    ¬ crcEffectiveAgainstObligor vestingDay none day ∧
      (day < noticeDay → ¬ crcEffectiveAgainstObligor vestingDay (some noticeDay) day) ∧
      (noticeDay < vestingDay → ¬ crcEffectiveAgainstObligor vestingDay (some noticeDay) day) := by
  refine ⟨fun h => h, fun hlt h => ?_, fun hlt h => ?_⟩
  · have h2 : noticeDay ≤ day := h.2
    exact Nat.lt_irrefl day (Nat.lt_of_lt_of_le hlt h2)
  · have h1 : vestingDay ≤ noticeDay := h.1
    exact Nat.lt_irrefl noticeDay (Nat.lt_of_lt_of_le hlt h1)

def crcSchemeThresholdText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 8A(1)"
    pdfFile := crcPdf
    pdfPage := 10
    verbatim := "A Corporate Restructuring Company, holding at least two-third in value of the principal amount payable to the secured financial institutions, may present a scheme to the" }

/-- s. 8A(1): a Corporate Restructuring Company may present a scheme if it holds
at least two-thirds in value of the principal payable to the secured financial
institutions (`totalSecuredPrincipal > 0` guards the fraction). -/
def crcMayPresentScheme (principalHeld totalSecuredPrincipal : Nat) : Prop :=
  0 < totalSecuredPrincipal ∧ 2 * totalSecuredPrincipal ≤ 3 * principalHeld

/-- The creditors outside the presenting company's block hold at most one third
of the secured principal. -/
theorem crc_scheme_dissent_at_most_one_third (principalHeld others total : Nat)
    (hSum : principalHeld + others = total) (h : crcMayPresentScheme principalHeld total) :
    3 * others ≤ total := by
  have e : 3 * principalHeld + 3 * others = 2 * total + total := by
    rw [← Nat.mul_add, hSum]
    exact Nat.succ_mul 2 total
  have h1 : 2 * total + 3 * others ≤ 3 * principalHeld + 3 * others :=
    Nat.add_le_add_right h.2 _
  rw [e] at h1
  exact z_add_left_cancel_le h1

/-- Two companies holding disjoint blocks can never both reach the two-thirds
threshold, so competing schemes from independent blocks are impossible. -/
theorem crc_scheme_threshold_unique_holder (heldA heldB total : Nat)
    (hDisjoint : heldA + heldB ≤ total) (hA : crcMayPresentScheme heldA total) :
    ¬ crcMayPresentScheme heldB total := by
  intro hB
  have hsum : 2 * total + 2 * total ≤ 3 * heldA + 3 * heldB := z_add_le_add hA.2 hB.2
  rw [← Nat.mul_add 3 heldA heldB] at hsum
  have hcap : 3 * (heldA + heldB) ≤ 3 * total := Nat.mul_le_mul_left 3 hDisjoint
  have h4 : 2 * total + 2 * total ≤ 3 * total := Nat.le_trans hsum hcap
  have e : 3 * total = 2 * total + total := Nat.succ_mul 2 total
  rw [e] at h4
  have h5 : 2 * total ≤ total := z_add_left_cancel_le h4
  rw [Nat.two_mul] at h5
  exact Nat.lt_irrefl total (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hA.1) h5)

/-- Exactly two-thirds suffices (2 of 3; 200 of 300); 199 of 300 does not. -/
theorem crc_scheme_threshold_boundary :
    crcMayPresentScheme 2 3 ∧ crcMayPresentScheme 200 300 ∧ ¬ crcMayPresentScheme 199 300 := by
  dsimp only [crcMayPresentScheme]
  decide

def crcAffidavitText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 8A(2)(b), (3)"
    pdfFile := crcPdf
    pdfPage := 10
    verbatim := "secured financial institutions shall be required to swear, within fourteen calendar days of such notice, an affidavit | may impose a penalty on such a person of an amount not exceeding fifty million Rupees" }

/-- s. 8A(2)(b): each secured financial institution must swear its affidavit of
claim within fourteen calendar days of the company's notice. -/
def crcAffidavitTimely (noticeDay affidavitDay : Nat) : Prop :=
  Within 14 noticeDay affidavitDay

/-- s. 8A(3): ceiling (rupees) of the penalty for a false, incomplete or late
affidavit. -/
def crcAffidavitMaxPenalty : Nat := 50000000

/-- The fourteenth calendar day is the last day for the affidavit. -/
theorem crc_affidavit_deadline (d : Nat) :
    crcAffidavitTimely d (d + 14) ∧ ¬ crcAffidavitTimely d (d + 15) :=
  ⟨within_last 14 d, within_first_late 14 d⟩

def crcBoardAppealText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 8A(9)"
    pdfFile := crcPdf
    pdfPage := 11
    verbatim := "Any person aggrieved by the order of the Corporate Restructuring Board may, within thirty days of the date of such order, file a petition for leave to appeal in the High Court having jurisdiction." }

/-- s. 8A(9): a petition for leave to appeal against the Board's order lies to the
High Court within thirty days of the order. -/
def crcLeaveToAppealTimely (orderDay petitionDay : Nat) : Prop :=
  Within 30 orderDay petitionDay

def crcSpecialBenchText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 8B(2)"
    pdfFile := crcPdf
    pdfPage := 13
    verbatim := "The special benches as constituted under sub-section (1) shall decide the cases in accordance with the procedure prescribed through rules, if any, within ninety days from the date of institution of the case." }

/-- s. 8B(2): a special bench of the High Court decides a case under the Act within
ninety days of its institution. -/
def crcSpecialBenchDecisionTimely (institutionDay decisionDay : Nat) : Prop :=
  Within 90 institutionDay decisionDay

/-- Where a timely petition under s. 8A(9) is itself decided within the s. 8B(2)
period, no more than 120 days separate the Board's order from the High Court's
decision. -/
theorem crc_board_order_to_bench_decision_within_120_days (orderDay petitionDay decisionDay : Nat)
    (h1 : crcLeaveToAppealTimely orderDay petitionDay)
    (h2 : crcSpecialBenchDecisionTimely petitionDay decisionDay) :
    Within 120 orderDay decisionDay :=
  within_chain h1 h2

def crcBoardSizeText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 8A(14)(b)"
    pdfFile := crcPdf
    pdfPage := 11
    verbatim := "means a board notified by the Federal Government in the official Gazette comprising of not more than five members who shall be professionals having experience and sound knowledge of dealing with company law or recovery of non-performing assets or restructuring and rehabilitation of companies in financial distress," }

/-- s. 8A(14)(b): the Corporate Restructuring Board comprises not more than five
members. -/
def crcBoardSizeValid (members : Nat) : Prop :=
  members ≤ 5

/-- s. 8A(14)(b) in full, as far as the Act itself fixes it: the Board must be
notified by the Federal Government in the official Gazette, have not more than
five members, and every member must be a professional with experience and sound
knowledge of company law, recovery of non-performing assets, or restructuring
and rehabilitation of financially distressed companies. Subject to that, its
functions, composition, appointment, governance, remuneration and detailed
eligibility may be prescribed by rules (cl. (b)(i)–(vi)); the Act fixes no tenure
and no quorum. -/
def crcBoardConstitutionValid (notifiedInOfficialGazette : Bool) (members : Nat)
    (allMembersQualifiedProfessionals : Bool) : Prop :=
  notifiedInOfficialGazette = true ∧ crcBoardSizeValid members ∧
    allMembersQualifiedProfessionals = true

/-- Five members are permitted; a sixth is not; and a five-member Board is
validly constituted only if Gazette-notified and made up of qualified
professionals. -/
theorem crc_board_size_boundary : crcBoardSizeValid 5 ∧ ¬ crcBoardSizeValid 6 ∧
    crcBoardConstitutionValid true 5 true ∧ ¬ crcBoardConstitutionValid false 5 true ∧
    ¬ crcBoardConstitutionValid true 5 false := by
  dsimp only [crcBoardConstitutionValid, crcBoardSizeValid]
  decide

def crcPenaltyText : StatutoryText :=
  { act := "Corporate Restructuring Companies Act, 2016 (XXXII of 2016)"
    citation := "Section 13(1)"
    pdfFile := crcPdf
    pdfPage := 14
    verbatim := "be liable to a fine of an amount not exceeding fifty million rupees and for a further fine of two hundred thousand rupees for every day, after the first day, during which the contravention continues." }

/-- s. 13(1): largest fine after `daysOfContravention` days of contravention — up
to Rs. 50 million, plus a further fine of Rs. 200,000 for every day *after the
first* during which the contravention continues. -/
def crcMaxFine (daysOfContravention : Nat) : Nat :=
  50000000 + 200000 * (daysOfContravention - 1)

/-- On the first day only the Rs. 50 million ceiling applies; each later day adds
Rs. 200,000. -/
theorem crc_max_fine_by_day (laterDays : Nat) :
    crcMaxFine 1 = 50000000 ∧ crcMaxFine (laterDays + 1) = 50000000 + 200000 * laterDays :=
  ⟨rfl, rfl⟩

/-- After 250 further days the daily fines alone equal the Rs. 50 million basic
ceiling, which is also the s. 8A(3) affidavit-penalty ceiling. -/
theorem crc_daily_fines_match_basic_ceiling :
    crcMaxFine 251 = 2 * crcAffidavitMaxPenalty := by
  decide

/-! ## 6. Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980) -/

def modCapitalText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 5(1)(b), (f)"
    pdfFile := modPdf
    pdfPage := 5
    verbatim := "(b) that, being a company solely engaged in the floatation and management of modaraba, it has a paid up capital of not less than two and a half million rupees; | (f) that, being a company also engaged in business other than floatation and management of modaraba, it has paid up capital of such amount and of such nature as may be prescribed." }

/-- s. 5(1)(b): minimum paid-up capital (rupees) of a company solely engaged in
floating and managing modarabas. -/
def modMinPaidUpCapital : Nat := 2500000

/-- s. 5(1)(b), (f): capital limb of eligibility for registration. A company with
other business as well must instead hold the capital prescribed by rules
(`prescribedForMixedBusiness`); the Ordinance fixes no figure for it. -/
def modCapitalEligible (solelyModarabaBusiness : Bool) (paidUpCapital prescribedForMixedBusiness : Nat) :
    Prop :=
  match solelyModarabaBusiness with
  | true => modMinPaidUpCapital ≤ paidUpCapital
  | false => prescribedForMixedBusiness ≤ paidUpCapital

/-- Rs. 2,500,000 is enough for a pure modaraba company; Rs. 2,499,999 is not. -/
theorem mod_capital_floor_boundary (prescribed : Nat) :
    modCapitalEligible true 2500000 prescribed ∧ ¬ modCapitalEligible true 2499999 prescribed := by
  refine ⟨?_, ?_⟩
  · show 2500000 ≤ 2500000
    decide
  · show ¬ 2500000 ≤ 2499999
    decide

def modReligiousBoardText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 10"
    pdfFile := modPdf
    pdfPage := 7
    verbatim := "the Registrar shall not permit the floatation of a modaraba unless the Religious Board has certified in writing that the modaraba is not a business opposed to the Injunctions of Islam." }

/-- ss. 10–11: the Registrar may authorise a floatation only with the Religious
Board's written certificate and on being satisfied that it is in the public
interest. (The Board's composition is left to rules by s. 9.) -/
def modFloatationMayBeAuthorised (religiousBoardCertified publicInterestSatisfied : Bool) : Prop :=
  religiousBoardCertified = true ∧ publicInterestSatisfied = true

/-- Nothing replaces the Religious Board's certificate. -/
theorem mod_no_floatation_without_certificate (publicInterest : Bool) :
    ¬ modFloatationMayBeAuthorised false publicInterest :=
  fun h => Bool.noConfusion h.1

def modMinimumSubscriptionText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 13(1)"
    pdfFile := modPdf
    pdfPage := 7
    verbatim := "No allotment of Modaraba Certificates shall be made unless a prospectus approved by the Registrar has been issued and the minimum amount stated in the prospectus to be the amount which must be raised in order to provide for the business operation and expenses has been subscribed." }

/-- s. 13(1): certificates may be allotted only after an approved prospectus has
issued and the minimum amount stated in it has been subscribed. -/
def modAllotmentPermitted (approvedProspectusIssued : Bool) (minimumAmount subscribed : Nat) : Prop :=
  approvedProspectusIssued = true ∧ minimumAmount ≤ subscribed

def modRefundText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 13(3)–(4)"
    pdfFile := modPdf
    pdfPage := 8
    verbatim := "If the subscription referred to in sub-section (1) has not been received by the date specified in the prospectus, all moneys received from the applicants shall be refunded to them within fifteen days of the said date | The modaraba company shall issue Modaraba Certificates within thirty days from the date of allotment." }

/-- s. 13(3): if the minimum subscription is not in by the date specified in the
prospectus, all application money is refunded within fifteen days of that
date. -/
def modRefundTimely (specifiedDate refundDay : Nat) : Prop :=
  Within 15 specifiedDate refundDay

/-- s. 13(4): certificates are issued within thirty days from allotment. -/
def modCertificateIssueTimely (allotmentDay issueDay : Nat) : Prop :=
  Within 30 allotmentDay issueDay

/-- An under-subscribed issue can never be allotted, so the only lawful course is
the refund, due by the fifteenth day. -/
theorem mod_undersubscribed_issue_must_refund (prospectus : Bool) (minimum subscribed d : Nat)
    (h : subscribed < minimum) :
    ¬ modAllotmentPermitted prospectus minimum subscribed ∧
      (modRefundTimely d (d + 15) ∧ ¬ modRefundTimely d (d + 16)) :=
  ⟨fun ha => Nat.lt_irrefl subscribed (Nat.lt_of_lt_of_le h ha.2),
    within_last 15 d, within_first_late 15 d⟩

def modAccountsText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 14(1), (3)"
    pdfFile := modPdf
    pdfPage := 8
    verbatim := "company shall, within six months from the close of the accounting year of the modaraba, prepare and circulate to the holders of Modaraba Certificates: | The modaraba company shall submit five copies of the accounts, statements and reports" }

/-- s. 14(1): annual accounts, auditor's report and the company's report are
circulated within six months of the close of the modaraba's accounting year. -/
def modAnnualAccountsTimely (monthsAfterYearEnd : Nat) : Prop :=
  monthsAfterYearEnd ≤ 6

/-- s. 14(3): copies to be lodged with the Registrar at the same time. -/
def modRegistrarCopies : Nat := 5

/-- A modaraba company has two months more than a futures-market regulated person
(s. 68 of the Futures Market Act, formalized above) to produce its accounts. -/
theorem mod_accounts_window_longer_than_futures_brokers (monthsAfterYearEnd : Nat)
    (h : fmaRegulatedPersonAccountsTimely monthsAfterYearEnd) :
    modAnnualAccountsTimely monthsAfterYearEnd ∧
      (modAnnualAccountsTimely 6 ∧ ¬ fmaRegulatedPersonAccountsTimely 6) := by
  refine ⟨Nat.le_trans h (by decide), ?_, ?_⟩
  · show 6 ≤ 6
    decide
  · show ¬ 6 ≤ 4
    decide

def modSubscriptionText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 17(3)"
    pdfFile := modPdf
    pdfPage := 9
    verbatim := "A modaraba company shall subscribe in each modaraba floated by it not less than ten percent of the total amount of Modaraba Certificates offered for subscription." }

def modExemptionText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 38"
    pdfFile := modPdf
    pdfPage := 16
    verbatim := "The Federal Government may, by notification in the official Gazette, exempt from the requirements of sub-section (1) and (3) of section 17 a company or a body corporate formed under any law and owned or controlled by the Federal" }

/-- s. 17(3): the modaraba company must itself subscribe at least ten per cent of
the certificates offered in every modaraba it floats — unless it is a company or
body corporate owned or controlled (directly or through a company or
corporation) by the Federal or a Provincial Government that the Federal
Government has exempted by notification in the official Gazette under s. 38
(`gazetteExemptUnderS38`). -/
def modCompanySubscriptionCompliant (subscribedByCompany totalOffered : Nat)
    (gazetteExemptUnderS38 : Bool) : Prop :=
  gazetteExemptUnderS38 = true ∨ 10 * totalOffered ≤ 100 * subscribedByCompany

/-- For a non-exempt modaraba company the ten-per-cent stake is "at least one
tenth"; an exempt one need subscribe nothing. -/
theorem mod_company_subscription_iff_one_tenth (subscribed totalOffered : Nat) :
    (modCompanySubscriptionCompliant subscribed totalOffered false ↔
        totalOffered ≤ 10 * subscribed) ∧
      modCompanySubscriptionCompliant 0 totalOffered true :=
  ⟨⟨fun h => h.elim (fun e => Bool.noConfusion e)
        (z_pct_le_iff 10 10 totalOffered subscribed (by decide)).mp,
      fun h => Or.inr ((z_pct_le_iff 10 10 totalOffered subscribed (by decide)).mpr h)⟩,
    Or.inl rfl⟩

def modRemunerationText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 18"
    pdfFile := modPdf
    pdfPage := 9
    verbatim := "The remuneration of a modaraba company in respect of a modaraba floated by it shall be a fixed percentage of the net annual profits of the modaraba and shall not exceed ten percent of such net annual profits computed in the manner to be prescribed." }

/-- s. 18: the management company's remuneration is a fixed percentage of the
modaraba's net annual profits and may not exceed ten per cent of them. -/
def modRemunerationCompliant (remuneration netAnnualProfit : Nat) : Prop :=
  100 * remuneration ≤ 10 * netAnnualProfit

/-- The cap is "at most one tenth of net annual profits"; in a year without profit
no remuneration at all is payable. -/
theorem mod_remuneration_cap (remuneration netAnnualProfit : Nat) :
    (modRemunerationCompliant remuneration netAnnualProfit ↔ 10 * remuneration ≤ netAnnualProfit) ∧
      (modRemunerationCompliant remuneration 0 → remuneration = 0) := by
  have key : ∀ p : Nat, modRemunerationCompliant remuneration p ↔ 10 * remuneration ≤ p := by
    intro p
    dsimp only [modRemunerationCompliant]
    constructor
    · intro h
      have h1 : 10 * (10 * remuneration) ≤ 10 * p := by
        rw [← z_mul_assoc]
        exact h
      exact z_mul_le_cancel_left (by decide) h1
    · intro h
      have h1 : 10 * (10 * remuneration) ≤ 10 * p := Nat.mul_le_mul_left 10 h
      rw [← z_mul_assoc] at h1
      exact h1
  refine ⟨key netAnnualProfit, fun h => ?_⟩
  have h0 : 10 * remuneration ≤ 0 := (key 0).mp h
  cases remuneration with
  | zero => rfl
  | succ r =>
    rw [Nat.mul_succ] at h0
    exact absurd h0 (Nat.not_succ_le_zero _)

def modEnquiryText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 21(1)"
    pdfFile := modPdf
    pdfPage := 11
    verbatim := "The Registrar may, on his own motion or on an application made by the holders of Modaraba Certificates the value of which is not less than ten percent of the total subscribed amount of the modaraba," }

/-- s. 21(1): certificate holders may apply for an enquiry if their certificates
are worth not less than ten per cent of the modaraba's total subscribed
amount. -/
def modHoldersMayRequestEnquiry (valueHeldByApplicants totalSubscribed : Nat) : Prop :=
  0 < totalSubscribed ∧ 10 * totalSubscribed ≤ 100 * valueHeldByApplicants

/-- The mandatory ten-per-cent stake of a non-exempt management company would by
itself meet the enquiry threshold of a fully subscribed modaraba. -/
theorem mod_company_stake_meets_enquiry_threshold (stake total : Nat) (hpos : 0 < total)
    (h : modCompanySubscriptionCompliant stake total false) : modHoldersMayRequestEnquiry stake total :=
  ⟨hpos, h.elim (fun e => Bool.noConfusion e) id⟩

def modVoluntaryWindingUpText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 22(1)(a)–(b)"
    pdfFile := modPdf
    pdfPage := 12
    verbatim := "all the directors of the modaraba company shall make a declaration verified by an affidavit | of Modaraba Certificates and all their other dues in full within a period of twelve months, from the date of expiry of the period fixed for the modaraba | the declaration referred to in clause (a) shall be supported by a report of the auditor of the modaraba on the affairs of the modaraba and shall have no effect unless it is filed with and approved by the Registrar within ninety days of the" }

/-- s. 22(1): for a voluntary winding up (a) *all* the directors must make a
declaration, verified by affidavit, that the modaraba can pay all liabilities and
certificate holders' dues in full within twelve months of its expiry or
accomplishment, and (b) the declaration must be supported by the auditor's report
on the modaraba's affairs (`allDirectorsAffidavitAndAuditorReport` records both
prerequisites); it has no effect unless filed with and approved by the Registrar
within ninety days of that date (`filedAndApprovedDay` is the approval date,
filing necessarily preceding it). -/
def modSolvencyDeclarationEffective (allDirectorsAffidavitAndAuditorReport : Bool)
    (declaredDischargeMonths expiryDay filedAndApprovedDay : Nat) : Prop :=
  allDirectorsAffidavitAndAuditorReport = true ∧ declaredDischargeMonths ≤ 12 ∧
    Within 90 expiryDay filedAndApprovedDay

/-- Approval on day ninety-one comes too late: the declaration then has no effect
under s. 22(1)(b); so does a declaration lacking any director's affidavit or the
auditor's report, however promptly approved. -/
theorem mod_solvency_declaration_deadline (months d : Nat) (h : months ≤ 12) :
    modSolvencyDeclarationEffective true months d (d + 90) ∧
      ¬ modSolvencyDeclarationEffective true months d (d + 91) ∧
      ¬ modSolvencyDeclarationEffective false months d (d + 90) :=
  ⟨⟨rfl, h, within_last 90 d⟩, fun hd => within_first_late 90 d hd.2.2,
    fun hd => Bool.noConfusion hd.1⟩

def modFailureToFileText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 23(1)(i)"
    pdfFile := modPdf
    pdfPage := 12
    verbatim := "modaraba shall be wound up by the Tribunal on an application made by the Registrar if | the declaration referred to in section 22 has not been filed with the Registrar within the period specified in that section;" }

/-- s. 23(1)(i): a ground for winding up by the Tribunal, on the Registrar's
application, is that the s. 22 declaration has not been **filed** with the
Registrar within the ninety-day period (`filedDay = none`: never filed). This is
distinct from s. 22(1)(b): a declaration filed in time but approved late is
without effect under s. 22(1)(b), yet its filing was not late, so s. 23(1)(i)
does not reach it. -/
def modFailureToFileGround (expiryDay : Nat) : Option Nat → Prop
  | none => True
  | some filedDay => expiryDay + 90 < filedDay

/-- Filed on day 80 but approved on day 91: the declaration is ineffective under
s. 22(1)(b), but the s. 23(1)(i) failure-to-file ground is not made out; a
declaration never filed, or filed on day 91, does make it out. -/
theorem mod_late_approval_vs_failure_to_file (d : Nat) :
    ¬ modSolvencyDeclarationEffective true 12 d (d + 91) ∧
      ¬ modFailureToFileGround d (some (d + 80)) ∧ modFailureToFileGround d none ∧
      modFailureToFileGround d (some (d + 91)) :=
  ⟨fun hd => within_first_late 90 d hd.2.2,
    fun hf => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hf (Nat.add_le_add_left (by decide : 80 ≤ 90) d)),
    True.intro, Nat.add_lt_add_left (by decide : 90 < 91) d⟩

def modLossesText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 23(1)(ii)(b)"
    pdfFile := modPdf
    pdfPage := 12
    verbatim := "(b) the accumulated losses of the modaraba exceed fifty percent of the total amount subscribed by the holders of the Modaraba Certificates; or" }

/-- s. 23(1)(ii)(b): ground for winding up by the Tribunal — accumulated losses
exceeding fifty per cent of the amount subscribed by certificate holders. -/
def modLossGroundForWindingUp (accumulatedLosses totalSubscribed : Nat) : Prop :=
  50 * totalSubscribed < 100 * accumulatedLosses

/-- The ground is "losses of more than half the subscription"; losses of exactly
half do not suffice. -/
theorem mod_loss_ground_iff_more_than_half (losses subscribed : Nat) :
    (modLossGroundForWindingUp losses subscribed ↔ subscribed < 2 * losses) ∧
      ¬ modLossGroundForWindingUp losses (2 * losses) := by
  have key : ∀ s : Nat, modLossGroundForWindingUp losses s ↔ s < 2 * losses :=
    fun s => z_pct_lt_iff_right 50 2 s losses (by decide)
  exact ⟨key subscribed, fun h => Nat.lt_irrefl _ ((key (2 * losses)).mp h)⟩

def modWindingUpPeriodText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 27(4)"
    pdfFile := modPdf
    pdfPage := 14
    verbatim := "The winding up proceedings shall be completed within a period of one year from the date of appointment of the liquidator unless the Tribunal, for special reasons to be recorded in writing, extends the period." }

/-- s. 27(4): winding-up proceedings are completed within one year (twelve months)
of the liquidator's appointment unless the Tribunal, for special reasons
recorded in writing, extends the period. -/
def modWindingUpTimely (monthsSinceLiquidatorAppointed : Nat) (extendedToMonths : Option Nat) : Prop :=
  monthsSinceLiquidatorAppointed ≤ orLater 12 extendedToMonths

/-- Completion within twelve months is always in time. -/
theorem mod_winding_up_twelve_months_safe (months : Nat) (extended : Option Nat) (h : months ≤ 12) :
    modWindingUpTimely months extended :=
  Nat.le_trans h (orLater_ge 12 extended)

def modCancellationAppealText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 19(4)"
    pdfFile := modPdf
    pdfPage := 10
    verbatim := "A modaraba company aggrieved by an order of the Registrar under subsection (1) may | within thirty days of the date of the order." }

def modDeclarationAppealText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 22(2)"
    pdfFile := modPdf
    pdfPage := 12
    verbatim := "Any person aggrieved by the decision of the Registrar under clause (b) of sub-section (1) | within thirty days of the day on which the decision is" }

def modTribunalAppealText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 30(1)"
    pdfFile := modPdf
    pdfPage := 14
    verbatim := "Any person aggrieved by any order judgment, decree or sentence of the Tribunal may, within thirty days of such order, judgment decree or sentence, prefer an appeal to the" }

def modPenaltyAppealText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 32(2)"
    pdfFile := modPdf
    pdfPage := 15
    verbatim := "Any person aggrieved by an order passed under sub-section (1) may, within sixty days of such order, prefer an appeal to the Commission." }

/-- The four appeals the Ordinance provides. -/
inductive ModAppeal where
  | registrarCancellation
  | registrarDeclarationDecision
  | tribunalDecision
  | registrarPenalty
  deriving DecidableEq, Repr

/-- Where each appeal lies. -/
inductive ModAppellateForum where
  | commission
  | highCourt
  deriving DecidableEq, Repr

/-- Appeal periods in days: thirty for cancellation of registration (s. 19(4)),
for refusal of a winding-up declaration (s. 22(2)) and for Tribunal decisions
(s. 30(1)); sixty for a Registrar's penalty order (s. 32(2)). -/
def modAppealDays : ModAppeal → Nat
  | ModAppeal.registrarCancellation => 30
  | ModAppeal.registrarDeclarationDecision => 30
  | ModAppeal.tribunalDecision => 30
  | ModAppeal.registrarPenalty => 60

/-- Appeals from the Registrar go to the Commission; appeals from the Tribunal go
to the High Court. -/
def modAppealForum : ModAppeal → ModAppellateForum
  | ModAppeal.registrarCancellation => ModAppellateForum.commission
  | ModAppeal.registrarDeclarationDecision => ModAppellateForum.commission
  | ModAppeal.tribunalDecision => ModAppellateForum.highCourt
  | ModAppeal.registrarPenalty => ModAppellateForum.commission

/-- An appeal is in time if brought within the period that runs from the order. -/
def modAppealTimely (appeal : ModAppeal) (orderDay appealDay : Nat) : Prop :=
  Within (modAppealDays appeal) orderDay appealDay

/-- Thirty days is always safe; the only appeal with a longer period is the one
against a Registrar's penalty, and the only one leaving the Commission is the
one from the Tribunal. -/
theorem mod_appeal_structure (appeal : ModAppeal) (orderDay appealDay : Nat) :
    (Within 30 orderDay appealDay → modAppealTimely appeal orderDay appealDay) ∧
      (modAppealDays appeal = 60 ↔ appeal = ModAppeal.registrarPenalty) ∧
      (modAppealForum appeal = ModAppellateForum.highCourt ↔ appeal = ModAppeal.tribunalDecision) := by
  cases appeal
  · exact ⟨fun h => h, ⟨fun h => absurd h (by decide), fun h => ModAppeal.noConfusion h⟩,
      ⟨fun h => ModAppellateForum.noConfusion h, fun h => ModAppeal.noConfusion h⟩⟩
  · exact ⟨fun h => h, ⟨fun h => absurd h (by decide), fun h => ModAppeal.noConfusion h⟩,
      ⟨fun h => ModAppellateForum.noConfusion h, fun h => ModAppeal.noConfusion h⟩⟩
  · exact ⟨fun h => h, ⟨fun h => absurd h (by decide), fun h => ModAppeal.noConfusion h⟩,
      ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · exact ⟨within_mono (by decide), ⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨fun h => ModAppellateForum.noConfusion h, fun h => ModAppeal.noConfusion h⟩⟩

def modAppealBenchText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 30(2)"
    pdfFile := modPdf
    pdfPage := 15
    verbatim := "An appeal under sub-section (1) shall be heard by a Bench of two Judges of the High Court" }

/-- s. 30(2): an appeal from the Tribunal is heard by a Bench of two Judges. -/
def modAppealBenchValid (judges : Nat) : Prop :=
  judges = 2

/-- A single Judge cannot hear the appeal. -/
theorem mod_appeal_bench_not_single_judge : ¬ modAppealBenchValid 1 ∧ modAppealBenchValid 2 := by
  dsimp only [modAppealBenchValid]
  decide

def modPunishmentText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 31"
    pdfFile := modPdf
    pdfPage := 15
    verbatim := "shall be punishable with imprisonment of either description for a term which may extend to three years and with fine which may extend to five hundred thousand rupees. (2) Where the contravention referred to in sub-section (1) has caused loss to the modaraba or any other person, a further fine to the extent of the loss shall be imposed." }

/-- s. 31: a contravention of ss. 4, 10, 13, 14, 16 or 17 is punishable with
imprisonment up to three years *and* a fine up to Rs. 500,000; where loss was
caused, a further fine to the extent of the loss is mandatory. -/
def modSection31SentenceValid (imprisonmentYears baseFine furtherFine lossCaused : Nat) : Prop :=
  imprisonmentYears ≤ 3 ∧ baseFine ≤ 500000 ∧ furtherFine = lossCaused

/-- The total fine is never below the loss caused and never more than Rs. 500,000
above it. -/
theorem mod_section31_total_fine_bounds (years baseFine furtherFine loss : Nat)
    (h : modSection31SentenceValid years baseFine furtherFine loss) :
    loss ≤ baseFine + furtherFine ∧ baseFine + furtherFine ≤ 500000 + loss := by
  rw [h.2.2]
  exact ⟨Nat.le_add_left loss baseFine, Nat.add_le_add_right h.2.1 loss⟩

def modPenaltyText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 32(1)"
    pdfFile := modPdf
    pdfPage := 15
    verbatim := "Government by way of penalty such sum not exceeding one hundred thousand rupees as may be specified in the order and, in the case of a continuing default, a further sum calculated at a rate not exceeding one thousand rupees for every day after the issue of such order during which the refusal, failure or contravention continues." }

/-- s. 32(1): ceiling of the Registrar's penalty — Rs. 100,000 plus, for a
continuing default, up to Rs. 1,000 for every day after the issue of the
order. -/
def modRegistrarMaxPenalty (daysContinuingAfterOrder : Nat) : Nat :=
  100000 + 1000 * daysContinuingAfterOrder

def modNoDoubleProceedingText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 33(3)"
    pdfFile := modPdf
    pdfPage := 16
    verbatim := "No prosecution for an offence against this Ordinance or the rules shall be instituted in respect of the same facts on which a penalty has been imposed under section 32." }

/-- s. 33(3): a prosecution may not be instituted on facts for which a s. 32
penalty has already been imposed. -/
def modProsecutionMayBeInstituted (penaltyAlreadyImposedOnSameFacts : Bool) : Prop :=
  penaltyAlreadyImposedOnSameFacts = false

/-- The criminal fine ceiling of s. 31 is five times the basic administrative
ceiling of s. 32, but the two can never be stacked on the same facts once the
penalty has been imposed. -/
theorem mod_penalty_and_prosecution_not_cumulative :
    500000 = 5 * modRegistrarMaxPenalty 0 ∧ ¬ modProsecutionMayBeInstituted true :=
  ⟨by decide, fun h => Bool.noConfusion h⟩

def modEnforcementText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 36(1)"
    pdfFile := modPdf
    pdfPage := 16
    verbatim := "fails to make good the default within thirty days of the service of a notice to the modaraba company requiring it to do so," }

/-- s. 36(1): the Registrar may apply to the Tribunal for a compliance order only
once the default has remained unremedied for thirty days after service of the
notice. -/
def modComplianceApplicationAvailable (noticeServedDay applicationDay : Nat)
    (defaultMadeGoodInTime : Bool) : Prop :=
  defaultMadeGoodInTime = false ∧ noticeServedDay + 30 < applicationDay

/-- No application on or before the thirtieth day, and none at all if the default
was made good within the period. -/
theorem mod_compliance_application_not_before_day_31 (noticeDay applicationDay : Nat) :
    ¬ modComplianceApplicationAvailable noticeDay (noticeDay + 30) false ∧
      modComplianceApplicationAvailable noticeDay (noticeDay + 31) false ∧
      ¬ modComplianceApplicationAvailable noticeDay applicationDay true :=
  ⟨fun h => Nat.lt_irrefl _ h.2, ⟨rfl, Nat.lt_succ_self _⟩, fun h => Bool.noConfusion h.1⟩

def modTaxExemptionText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 37"
    pdfFile := modPdf
    pdfPage := 16
    verbatim := "The income of a modaraba shall be exempt from tax under the Income Tax Ordinance, 1979 (XXXI of 1979) if not less than ninety per cent of its profits in a year is" }

/-- s. 37 (as printed, referring to the Income Tax Ordinance, 1979): a modaraba's
income is exempt if not less than ninety per cent of its profits in a year is
distributed to certificate holders. -/
def modDistributionQualifiesForExemption (distributed profits : Nat) : Prop :=
  90 * profits ≤ 100 * distributed

/-- The distribution test is "at least nine tenths"; 89 of 100 fails it. -/
theorem mod_exemption_iff_nine_tenths (distributed profits : Nat) :
    (modDistributionQualifiesForExemption distributed profits ↔ 9 * profits ≤ 10 * distributed) ∧
      ¬ modDistributionQualifiesForExemption 89 100 := by
  refine ⟨?_, ?_⟩
  · dsimp only [modDistributionQualifiesForExemption]
    constructor
    · intro h
      have h1 : 10 * (9 * profits) ≤ 10 * (10 * distributed) := by
        rw [← z_mul_assoc, ← z_mul_assoc]
        exact h
      exact z_mul_le_cancel_left (by decide) h1
    · intro h
      have h1 : 10 * (9 * profits) ≤ 10 * (10 * distributed) := Nat.mul_le_mul_left 10 h
      rw [← z_mul_assoc, ← z_mul_assoc] at h1
      exact h1
  · show ¬ 90 * 100 ≤ 100 * 89
    decide

def modRegulationsText : StatutoryText :=
  { act := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980 (XXXI of 1980)"
    citation := "Section 41A"
    pdfFile := modPdf
    pdfPage := 18
    verbatim := "published in the manner considered most appropriate by the Commission for eliciting public opinion thereon within a period of not less than fourteen days from the date of publication. | be punishable with a fine which may extend to one hundred thousand rupees and, where the contravention is a continuing one, with a further fine which may extend to one thousand rupees for every day after the first during which such contravention continues." }

/-- s. 41A(1), proviso: draft regulations must be open for public opinion for not
less than fourteen days from publication. -/
def modRegulationConsultationCompliant (daysOpen : Nat) : Prop :=
  14 ≤ daysOpen

/-- s. 41A(2): largest fine a regulation may attach to its contravention — Rs.
100,000 plus Rs. 1,000 for every day after the first. -/
def modRegulationMaxFine (daysOfContravention : Nat) : Nat :=
  100000 + 1000 * (daysOfContravention - 1)

/-- The Commission's fourteen-day consultation minimum is the same under the
Modaraba Ordinance and under s. 114(4) of the Futures Market Act, 2016. -/
theorem mod_consultation_matches_futures_act (daysOpen : Nat) :
    modRegulationConsultationCompliant daysOpen ↔
      fmaConsultationSatisfied FmaRuleMaker.commission daysOpen false := by
  constructor
  · exact fun h => Or.inl h
  · intro h
    cases h with
    | inl hd => exact hd
    | inr hw => exact Bool.noConfusion hw.1

/-- The two daily accruals start one day apart: the s. 32 penalty counts every day
after the order, the s. 41A fine every day after the first day of
contravention. -/
theorem mod_daily_accrual_offsets (days : Nat) :
    modRegulationMaxFine (days + 1) = modRegistrarMaxPenalty days ∧
      modRegulationMaxFine 1 = 100000 :=
  ⟨rfl, rfl⟩

/-! ## 7. Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)

Sections 3–8 are domestic law. The Schedule sets out the ICSID Convention, of
which s. 8(1) gives the force of law only to the privileges-and-immunities
Articles; the Convention's procedural clocks formalized below are quoted from
the Schedule as treaty text governing the arbitration itself. -/

def iidAwardRenderedText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Section 3(1)"
    pdfFile := iidPdf
    pdfPage := 2
    verbatim := "An award shall be deemed to have been rendered pursuant to the Convention on the date on which certified copies of the award were dispatched to the parties." }

/-- s. 3(1) (and Art. 49(1) of the Convention): an award is deemed rendered on the
date its certified copies were dispatched to the parties, not on the date it was
signed. -/
def iidAwardRenderedDay (_signedDay certifiedCopiesDispatchedDay : Nat) : Nat :=
  certifiedCopiesDispatchedDay

/-- The date of signature plays no part. -/
theorem iid_rendered_day_ignores_signature (signedA signedB dispatched : Nat) :
    iidAwardRenderedDay signedA dispatched = iidAwardRenderedDay signedB dispatched :=
  rfl

def iidRegistrationBalanceText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Section 3(4)"
    pdfFile := iidPdf
    pdfPage := 3
    verbatim := "If at the date of the application for registration the pecuniary obligations imposed by the award have been partly satisfied, the award shall be registered only in respect of the balance, and accordingly if those obligations have been wholly satisfied, the award shall not be registered." }

/-- s. 3(4): an award can be registered in the High Court only while some of its
pecuniary obligations remain unsatisfied. -/
def iidAwardRegistrable (pecuniaryObligations satisfied : Nat) : Prop :=
  satisfied < pecuniaryObligations

/-- s. 3(4): the award is registered only in respect of the balance. (The
reasonable costs of registration are added under s. 3(3).) -/
def iidRegistrableBalance (pecuniaryObligations satisfied : Nat) : Nat :=
  pecuniaryObligations - satisfied

/-- A registrable award is registered for a positive balance which, with the part
already satisfied, makes up the whole award. -/
theorem iid_registered_balance_exact (obligations satisfied : Nat)
    (h : iidAwardRegistrable obligations satisfied) :
    iidRegistrableBalance obligations satisfied + satisfied = obligations ∧
      0 < iidRegistrableBalance obligations satisfied := by
  have e : obligations - satisfied + satisfied = obligations := z_sub_add_cancel (Nat.le_of_lt h)
  refine ⟨e, Nat.pos_of_ne_zero ?_⟩
  intro h0
  have h0' : obligations - satisfied = 0 := h0
  rw [h0', Nat.zero_add] at e
  have hlt : satisfied < obligations := h
  rw [e] at hlt
  exact Nat.lt_irrefl obligations hlt

/-- A wholly satisfied award cannot be registered and leaves no balance. -/
theorem iid_satisfied_award_not_registrable (obligations : Nat) :
    ¬ iidAwardRegistrable obligations obligations ∧
      iidRegistrableBalance obligations obligations = 0 :=
  ⟨Nat.lt_irrefl obligations, Nat.sub_self obligations⟩

def iidGovernmentBoundText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Section 5, proviso"
    pdfFile := iidPdf
    pdfPage := 3
    verbatim := "Provided that sections 3 and 4 shall not be binding on the Government in the case of awards to which it is not a party." }

/-- s. 5: registration and its effects bind the Federal Government only in respect
of awards to which it is a party. -/
def iidRegistrationBindsGovernment (governmentIsPartyToAward : Bool) : Prop :=
  governmentIsPartyToAward = true

/-- An award between other parties does not bind the Government under ss. 3–4. -/
theorem iid_government_not_bound_by_others_awards : ¬ iidRegistrationBindsGovernment false :=
  fun h => Bool.noConfusion h

def iidForceOfLawText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Section 8(1)"
    pdfFile := iidPdf
    pdfPage := 3
    verbatim := "anything to the contrary in any law, the provisions of Articles 18, 19, 20, 21(a) and 22 of Convention as it applies to Articles 21(a), 23(1) and 24 shall have the force of law." }

/-- s. 8(1): Convention Articles (by number) any part of which is given the force
of law in Pakistan — Articles 18, 19, 20, 21(a), 22 (as it applies to 21(a)),
23(1) and 24. -/
def iidArticleGivenForceOfLaw (article : Nat) : Prop :=
  article = 18 ∨ article = 19 ∨ article = 20 ∨ article = 21 ∨ article = 22 ∨ article = 23 ∨
    article = 24

/-- Every Article so listed lies in Articles 18–24 (status, immunities and
privileges). -/
theorem iid_force_of_law_confined_to_articles_18_to_24 (article : Nat)
    (h : iidArticleGivenForceOfLaw article) : 18 ≤ article ∧ article ≤ 24 := by
  cases h with
  | inl h => rw [h]; decide
  | inr h => cases h with
    | inl h => rw [h]; decide
    | inr h => cases h with
      | inl h => rw [h]; decide
      | inr h => cases h with
        | inl h => rw [h]; decide
        | inr h => cases h with
          | inl h => rw [h]; decide
          | inr h => cases h with
            | inl h => rw [h]; decide
            | inr h => rw [h]; decide

/-- Scope caveat: the Articles on constituting the Tribunal (38), rectification
(49), revision (51), annulment (52) and recognition and enforcement (53–54) are
*not* among those given the force of law by s. 8(1); awards are enforced
domestically through ss. 3–4. -/
theorem iid_procedural_articles_not_given_force_of_law :
    ¬ iidArticleGivenForceOfLaw 38 ∧ ¬ iidArticleGivenForceOfLaw 49 ∧
      ¬ iidArticleGivenForceOfLaw 51 ∧ ¬ iidArticleGivenForceOfLaw 52 ∧
      ¬ iidArticleGivenForceOfLaw 53 ∧ ¬ iidArticleGivenForceOfLaw 54 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun h => absurd (iid_force_of_law_confined_to_articles_18_to_24 _ h) (by decide)

def iidCouncilVotingText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 7(1)–(4)"
    pdfFile := iidPdf
    pdfPage := 7
    verbatim := "at the request of not less than five members of the Council. | Each member of the Administrative Council shall have one vote and, except as otherwise herein provided, all matters before the Council shall be decided by a majority of the votes cast. | A quorum for any meeting of the administrative Council shall be a majority of its members. | The Administrative Council may establish, by a majority of two-thirds of its members, a" }

/-- Art. 7(1): the Secretary-General convenes a meeting at the request of not less
than five members. -/
def iidMeetingRequestValid (requestingMembers : Nat) : Prop :=
  5 ≤ requestingMembers

/-- Art. 7(3): a quorum is a majority of the Council's members. -/
def iidCouncilQuorate (membersPresent members : Nat) : Prop :=
  members < 2 * membersPresent

/-- Art. 7(2): ordinary matters are decided by a majority of the votes cast. -/
def iidCouncilOrdinaryDecision (votesFor votesCast : Nat) : Prop :=
  votesCast < 2 * votesFor

/-- Arts. 2, 6(1), 7(4), 10(1), 66(1), 67: decisions requiring "a majority of
two-thirds of its members" (of all members, not merely of those voting). -/
def iidCouncilTwoThirds (votesFor members : Nat) : Prop :=
  2 * members ≤ 3 * votesFor

/-- The members who carry a two-thirds decision are by themselves a quorum. -/
theorem iid_two_thirds_supporters_form_quorum (votesFor members : Nat) (hpos : 0 < members)
    (h : iidCouncilTwoThirds votesFor members) : iidCouncilQuorate votesFor members := by
  by_cases hq : members < 2 * votesFor
  · exact hq
  · have hle : 2 * votesFor ≤ members := Nat.le_of_not_lt hq
    have h1 : 2 * (2 * votesFor) ≤ 2 * members := Nat.mul_le_mul_left 2 hle
    have h2 : 2 * (2 * votesFor) ≤ 3 * votesFor := Nat.le_trans h1 h
    rw [← z_mul_assoc] at h2
    have e : 2 * 2 * votesFor = 3 * votesFor + votesFor := Nat.succ_mul 3 votesFor
    rw [e] at h2
    cases votesFor with
    | zero =>
      have h0 : 2 * members ≤ 0 := h
      have hm : members ≤ 2 * members := by
        rw [Nat.two_mul]
        exact Nat.le_add_right members members
      exact absurd (Nat.le_trans hm h0) (Nat.not_le_of_gt hpos)
    | succ v =>
      exact absurd h2 (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos v)))

/-- An ordinary decision can pass with far less support: in a Council of 100, a
bare quorum of 51 can decide by 26 votes, which is nowhere near two-thirds of
the members. -/
theorem iid_ordinary_majority_far_below_two_thirds :
    iidCouncilQuorate 51 100 ∧ iidCouncilOrdinaryDecision 26 51 ∧ ¬ iidCouncilTwoThirds 26 100 ∧
      iidCouncilTwoThirds 67 100 ∧ ¬ iidCouncilTwoThirds 66 100 := by
  dsimp only [iidCouncilQuorate, iidCouncilOrdinaryDecision, iidCouncilTwoThirds]
  decide

def iidSecretaryGeneralTermText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 10(1)"
    pdfFile := iidPdf
    pdfPage := 7
    verbatim := "for a term of service not exceeding six years and shall be eligible for re-election." }

/-- Art. 10(1): each term of the Secretary-General or a Deputy may not exceed six
years (re-election is allowed). -/
def iidSecretaryGeneralTermValid (termYears : Nat) : Prop :=
  termYears ≤ 6

def iidPanelText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Articles 13 and 15(1)"
    pdfFile := iidPdf
    pdfPage := 8
    verbatim := "Each Contracting State may designate to each Panel four persons who may but need not be | The Chairman may designate ten persons to each Panel. | Panel members shall serve for renewable periods of six years." }

/-- Art. 13: largest possible size of a Panel — four designees per Contracting
State and ten designees of the Chairman. -/
def iidMaxPanelSize (contractingStates : Nat) : Nat :=
  4 * contractingStates + 10

/-- Art. 15(1): Panel members serve for renewable periods of six years. -/
def iidPanelTermYears : Nat := 6

/-- Each further Contracting State enlarges each Panel by at most four seats, and
a full Panel term equals the longest term of a Secretary-General. -/
theorem iid_panel_arithmetic (contractingStates : Nat) :
    iidMaxPanelSize (contractingStates + 1) = iidMaxPanelSize contractingStates + 4 ∧
      iidSecretaryGeneralTermValid iidPanelTermYears ∧
      ¬ iidSecretaryGeneralTermValid (iidPanelTermYears + 1) := by
  refine ⟨?_, by show (6 : Nat) ≤ 6; decide, by show ¬ (6 + 1 : Nat) ≤ 6; decide⟩
  dsimp only [iidMaxPanelSize]
  rw [Nat.mul_succ, Nat.add_right_comm]

def iidTribunalSizeText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 37(2)"
    pdfFile := iidPdf
    pdfPage := 14
    verbatim := "The Tribunal shall consist of a sole arbitrator or any uneven number of arbitrators appointed as the parties shall agree. (b) Where the parties do not agree upon the number of arbitrators and the method of their appointment, the Tribunal shall consist of three arbitrators," }

/-- Art. 37(2)(a): the Tribunal is a sole arbitrator or any uneven number of
arbitrators. -/
def iidTribunalSizeValid (arbitrators : Nat) : Prop :=
  ∃ k : Nat, arbitrators = 2 * k + 1

/-- Art. 37(2)(b): three arbitrators where the parties have not agreed. -/
def iidDefaultTribunalSize : Nat := 3

/-- A sole arbitrator and the default three are valid; no even number is. -/
theorem iid_tribunal_size_parity (j : Nat) :
    iidTribunalSizeValid 1 ∧ iidTribunalSizeValid iidDefaultTribunalSize ∧
      ¬ iidTribunalSizeValid (2 * j) := by
  refine ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ?_⟩
  intro h
  cases h with
  | intro k hk => exact z_even_ne_odd j k hk

def iidTribunalMajorityText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 48(1)"
    pdfFile := iidPdf
    pdfPage := 16
    verbatim := "The Tribunal shall decide questions by a majority of the votes of all its members." }

/-- Art. 48(1): a question is decided by a majority of the votes of *all* members
of the Tribunal. -/
def iidTribunalDecides (votesFor members : Nat) : Prop :=
  members < 2 * votesFor

/-- Why the number must be uneven: if every member of a validly sized Tribunal
votes one way or the other, exactly one side has the required majority — a
deadlock is impossible. -/
theorem iid_uneven_tribunal_never_deadlocks (votesFor votesAgainst members : Nat)
    (hSize : iidTribunalSizeValid members) (hAll : votesFor + votesAgainst = members) :
    (iidTribunalDecides votesFor members ∨ iidTribunalDecides votesAgainst members) ∧
      ¬ (iidTribunalDecides votesFor members ∧ iidTribunalDecides votesAgainst members) := by
  have hsum : 2 * votesFor + 2 * votesAgainst = members + members := by
    rw [← Nat.mul_add, hAll, Nat.two_mul]
  refine ⟨?_, ?_⟩
  · by_cases ha : members < 2 * votesFor
    · exact Or.inl ha
    · by_cases hb : members < 2 * votesAgainst
      · exact Or.inr hb
      · have ha' : 2 * votesFor ≤ members := Nat.le_of_not_lt ha
        have hb' : 2 * votesAgainst ≤ members := Nat.le_of_not_lt hb
        have heq : 2 * votesFor = members := by
          cases Nat.eq_or_lt_of_le ha' with
          | inl h => exact h
          | inr hlt =>
            have h1 : 2 * votesFor + 2 * votesAgainst < members + members :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt _) (Nat.add_le_add_left hb' _)
            rw [hsum] at h1
            exact absurd h1 (Nat.lt_irrefl _)
        cases hSize with
        | intro k hk => exact absurd (heq.trans hk) (z_even_ne_odd votesFor k)
  · intro h
    have h1 : members + members < 2 * votesFor + 2 * votesAgainst := Nat.add_lt_add h.1 h.2
    rw [hsum] at h1
    exact Nat.lt_irrefl _ h1

def iidConstitutionDefaultText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 38"
    pdfFile := iidPdf
    pdfPage := 14
    verbatim := "If the Tribunal shall not have been constituted within 90 days after notice of registration of the request has been dispatched by the Secretary-General in accordance with paragraph (3) of Article 36, or such other period as the parties may agree, the Chairman shall, at the request of either party and after consulting both parties as far as possible, appoint the arbitrator or arbitrators not yet" }

/-- Art. 38: period for constituting the Tribunal — ninety days after dispatch of
the notice of registration, "or such other period as the parties may agree"
(which may be shorter or longer). -/
def iidConstitutionPeriodDays : Option Nat → Nat
  | none => 90
  | some agreedDays => agreedDays

/-- Art. 38: once that period has run out without a Tribunal, the Chairman
appoints the missing arbitrators at the request of either party. -/
def iidChairmanMayAppoint (noticeDispatchedDay requestDay : Nat) (agreedPeriodDays : Option Nat)
    (tribunalConstituted requestedByAParty : Bool) : Prop :=
  tribunalConstituted = false ∧ requestedByAParty = true ∧
    noticeDispatchedDay + iidConstitutionPeriodDays agreedPeriodDays < requestDay

/-- By default the Chairman's power arises on day ninety-one, not on day ninety;
and never while the Tribunal is complete or without a party's request. -/
theorem iid_chairman_appointment_boundary (d requestDay : Nat) (agreed : Option Nat) (flag : Bool) :
    ¬ iidChairmanMayAppoint d (d + 90) none false true ∧
      iidChairmanMayAppoint d (d + 91) none false true ∧
      ¬ iidChairmanMayAppoint d requestDay agreed true flag ∧
      ¬ iidChairmanMayAppoint d requestDay agreed flag false :=
  ⟨fun h => Nat.lt_irrefl _ h.2.2, ⟨rfl, rfl, Nat.lt_succ_self _⟩,
    fun h => Bool.noConfusion h.1, fun h => Bool.noConfusion h.2.1⟩

def iidNationalityText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 39"
    pdfFile := iidPdf
    pdfPage := 14
    verbatim := "The majority of the arbitrators shall be nationals of States other than the Contracting State party to the dispute and the Contracting State whose national is a party to the dispute; provided, however, that the foregoing provisions of this Article shall not apply if the sole arbitrator or each individual member of the Tribunal has been appointed by agreement of the parties." }

/-- Art. 39: the majority of arbitrators must be nationals of third States, unless
the sole arbitrator or each individual member was appointed by agreement of the
parties. -/
def iidNationalityRuleSatisfied (thirdStateNationals arbitrators : Nat)
    (eachAppointedByAgreement : Bool) : Prop :=
  eachAppointedByAgreement = true ∨ arbitrators < 2 * thirdStateNationals

/-- On the default three-member Tribunal the two party-appointed arbitrators
cannot both be co-nationals of the parties: one third-State national is not
enough, two are. A sole arbitrator not agreed by the parties must be a
third-State national. -/
theorem iid_nationality_rule_on_default_tribunal :
    ¬ iidNationalityRuleSatisfied 1 3 false ∧ iidNationalityRuleSatisfied 2 3 false ∧
      ¬ iidNationalityRuleSatisfied 0 1 false ∧ iidNationalityRuleSatisfied 0 3 true := by
  dsimp only [iidNationalityRuleSatisfied]
  decide

def iidSupplementaryDecisionText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 49(2)"
    pdfFile := iidPdf
    pdfPage := 16
    verbatim := "The Tribunal upon the request of a party made within 45 days after the date on which the award was rendered may after notice to the other party decide any question which it had omitted to decide in the award, | The periods of time provided for under paragraph (2) of Article 51 and paragraph (2) of Article 52 shall run from the date on which the decision was rendered." }

/-- Art. 49(2): a request to decide an omitted question or to rectify an error must
be made within forty-five days after the award was rendered. -/
def iidSupplementaryRequestTimely (awardRenderedDay requestDay : Nat) : Prop :=
  Within 45 awardRenderedDay requestDay

/-- Art. 49(2), last sentence: where such a decision is given, the periods of
Art. 51(2) and Art. 52(2) run from the date of that decision instead of the
award. Only those periods move: the award's own rendition date (e.g. for the
Art. 51(1) requirement that the fact was unknown "when the award was rendered")
is unchanged. -/
def iidPostAwardClockStartDay (awardRenderedDay : Nat) : Option Nat → Nat
  | none => awardRenderedDay
  | some supplementaryDecisionDay => supplementaryDecisionDay

def iidRevisionText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 51(1)–(2)"
    pdfFile := iidPdf
    pdfPage := 17
    verbatim := "provided that when the award was rendered that fact was unknown to the Tribunal and to the applicant and that the applicant's ignorance of that fact was not due to negligence. | The application shall be made within 90 days after the discovery of such fact and in any event within three years after the date on which the award was rendered." }

/-- Art. 51(1)–(2), timing: an application for revision must be made within
ninety days after discovery of the decisive fact and in any event within three
years after the award was rendered. Two different dates are in play:
* `awardDay` is the date the *original* award was rendered. The fact must have
  been unknown when the award was rendered (Art. 51(1)), so discovery cannot
  precede it: `awardDay ≤ discoveryDay`. A later Art. 49(2) supplementary
  decision does not move this date — a fact discovered between the award and
  that decision still qualifies.
* `threeYearLimitDay` is the calendar date three years after the date from
  which the Art. 51(2) periods run — `iidPostAwardClockStartDay`, i.e. the
  award or, under Art. 49(2), the supplementary decision — supplied so that no
  day count is assumed for a year.
The ninety days run from discovery. (The other Art. 51(1) conditions — the fact
was also unknown to the Tribunal, is decisive, and the applicant's ignorance was
not negligent — are matters of admissibility, not timing, and are not modelled
here.) -/
def iidRevisionApplicationTimely (awardDay discoveryDay applicationDay threeYearLimitDay : Nat) :
    Prop :=
  awardDay ≤ discoveryDay ∧ Within 90 discoveryDay applicationDay ∧
    applicationDay ≤ threeYearLimitDay

def iidAnnulmentText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 52(2)"
    pdfFile := iidPdf
    pdfPage := 17
    verbatim := "The application shall be made within 120 days after the date on which the award was rendered except that when annulment is requested on the ground of corruption such application shall be made within 120 days after discovery of the corruption and in any event within three years after the date on which the award was rendered." }

/-- Art. 52(2): an application for annulment must be made within 120 days after the
award was rendered; on the ground of corruption (first argument `true`), within
120 days after discovery of the corruption and in any event within three years
after the award was rendered. `clockStartDay` is the date from which the periods
run (the award, or an Art. 49(2) supplementary decision) and `threeYearLimitDay`
the calendar date three years after it. The corruption limb does **not** require
the corruption to be discovered after the award: corruption discovered while the
proceedings were pending still starts its own 120 days on discovery. As in the
ordinary limb, the application itself cannot precede `clockStartDay`. -/
def iidAnnulmentApplicationTimely : Bool → Nat → Nat → Nat → Nat → Prop
  | false, clockStartDay, _, applicationDay, _ => Within 120 clockStartDay applicationDay
  | true, clockStartDay, discoveryDay, applicationDay, threeYearLimitDay =>
      clockStartDay ≤ applicationDay ∧ Within 120 discoveryDay applicationDay ∧
        applicationDay ≤ threeYearLimitDay

/-- Facts that make a revision application timely would also make a
corruption-based annulment application timely (90 ≤ 120 days from discovery,
same three-year long-stop), provided the application is not made before the date
from which the annulment periods run. -/
theorem iid_revision_window_inside_corruption_annulment_window
    (awardDay clockStart discovery application limit : Nat)
    (hStart : clockStart ≤ application)
    (h : iidRevisionApplicationTimely awardDay discovery application limit) :
    iidAnnulmentApplicationTimely true clockStart discovery application limit :=
  ⟨hStart, within_mono (by decide) h.2.1, h.2.2⟩

/-- No discovery, however late, survives the three-year long-stop. -/
theorem iid_three_year_long_stop (awardDay clockStart discovery application limit : Nat)
    (hLate : limit < application) :
    ¬ iidRevisionApplicationTimely awardDay discovery application limit ∧
      ¬ iidAnnulmentApplicationTimely true clockStart discovery application limit :=
  ⟨fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hLate h.2.2),
    fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hLate h.2.2)⟩

/-- Corruption discovered on day 500 can still found an annulment application on
day 600 (taking day 1095, the earliest a third anniversary can fall, as the
long-stop), although the ordinary 120-day period expired on day 120. -/
theorem iid_late_discovered_corruption_example :
    iidAnnulmentApplicationTimely true 0 500 600 1095 ∧
      ¬ iidAnnulmentApplicationTimely false 0 500 600 1095 ∧
      iidAnnulmentApplicationTimely false 0 0 120 1095 := by
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ 600 ∧ Within 120 500 600 ∧ 600 ≤ 1095
    decide
  · show ¬ Within 120 0 600
    decide
  · show Within 120 0 120
    decide

/-- Corruption discovered on day 90, before the award is rendered on day 100, and
an application filed on day 110 fits both the 120 days from discovery and the
three-year long-stop (day 1195 taken as the third anniversary). -/
theorem iid_corruption_discovered_before_award_example :
    iidAnnulmentApplicationTimely true 100 90 110 1195 := by
  show 100 ≤ 110 ∧ Within 120 90 110 ∧ 110 ≤ 1195
  decide

/-- A decisive fact discovered on day 30, after the award (day 0) but before an
Art. 49(2) supplementary decision (day 60), still founds a revision application
made on day 100: what matters is that the fact was unknown when the *award* was
rendered, and the long-stop runs from the decision (third anniversary taken as
day 1155). -/
theorem iid_fact_found_before_supplementary_decision_example :
    iidRevisionApplicationTimely 0 30 100 1155 ∧ iidPostAwardClockStartDay 0 (some 60) = 60 := by
  refine ⟨?_, rfl⟩
  show 0 ≤ 30 ∧ Within 90 30 100 ∧ 100 ≤ 1155
  decide

/-- A supplementary decision under Art. 49(2) restarts the ordinary annulment
period from its own date. -/
theorem iid_supplementary_decision_restarts_annulment_clock (awardDay decisionDay : Nat) :
    iidAnnulmentApplicationTimely false (iidPostAwardClockStartDay awardDay (some decisionDay)) 0
      (decisionDay + 120) 0 :=
  within_last 120 decisionDay

def iidAdHocCommitteeText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 52(3)"
    pdfFile := iidPdf
    pdfPage := 17
    verbatim := "On receipt of the request the Chairman shall forthwith appoint from the Panel of Arbitrators an ad hoc Committee of three persons." }

/-- Art. 52(3): annulment applications go to an ad hoc Committee of three. -/
def iidAdHocCommitteeSize : Nat := 3

/-- The Committee has an uneven number of members, so (Art. 48 applying mutatis
mutandis under Art. 52(4)) two of its three votes decide. -/
theorem iid_ad_hoc_committee_decides_by_two :
    iidTribunalSizeValid iidAdHocCommitteeSize ∧ iidTribunalDecides 2 iidAdHocCommitteeSize ∧
      ¬ iidTribunalDecides 1 iidAdHocCommitteeSize := by
  refine ⟨⟨1, rfl⟩, ?_, ?_⟩
  · show 3 < 2 * 2
    decide
  · show ¬ 3 < 2 * 1
    decide

def iidRevisionStayText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 51(4)"
    pdfFile := iidPdf
    pdfPage := 17
    verbatim := "The Tribunal may, if it considers that the circumstances so require, stay enforcement of the award pending its decision. If the applicant requests a stay of enforcement of the award in his application, enforcement shall be stayed provisionally until the Tribunal rules on such request." }

def iidProvisionalStayText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 52(5)"
    pdfFile := iidPdf
    pdfPage := 18
    verbatim := "The Committee may, if it considers that the circumstances so require, stay enforcement of the award pending its decision. If the applicant requests a stay of enforcement of the award in his application, enforcement shall be stayed provisionally until the Committee rules on such request." }

/-- Arts. 51(4) and 52(5), in identical terms for the two bodies: the **Tribunal**
hearing a revision application (Art. 51(4)) and the **ad hoc Committee** hearing
an annulment application (Art. 52(5)). Enforcement of the award is stayed
(i) provisionally, without any decision, from an application that itself
requests a stay until that body rules on the request; or (ii) whenever the body,
considering that the circumstances so require, has expressly ordered a stay
pending its decision (`stayOrdered`) — a discretionary power that does not
depend on a request having been made in the application. -/
def iidEnforcementStayed (stayRequestedInApplication ruledOnRequest stayOrdered : Bool) : Prop :=
  (stayRequestedInApplication = true ∧ ruledOnRequest = false) ∨ stayOrdered = true

/-- The automatic stay depends on the request being made *in the application* and
ends with the ruling: a refused request leaves the award enforceable, and without
such a request there is no stay unless one is ordered. An express order stays
enforcement even where the application asked for none. -/
theorem iid_provisional_stay_scope (stayOrdered : Bool) :
    iidEnforcementStayed true false stayOrdered ∧ ¬ iidEnforcementStayed false false false ∧
      ¬ iidEnforcementStayed true true false ∧ iidEnforcementStayed false false true ∧
      iidEnforcementStayed false true true := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_, Or.inr rfl, Or.inr rfl⟩
  · intro h
    cases h with
    | inl ha => exact Bool.noConfusion ha.1
    | inr hb => exact Bool.noConfusion hb
  · intro h
    cases h with
    | inl ha => exact Bool.noConfusion ha.2
    | inr hb => exact Bool.noConfusion hb

def iidAmendmentText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Articles 65, 66(1) and 68(2)"
    pdfFile := iidPdf
    pdfPage := 21
    verbatim := "amendment shall be communicated to the Secretary-General not less than 90 days prior to the meeting | Each amendment shall enter into force 30 days after dispatch by the depository of the | This Convention shall enter into force 30 days after the date of deposit of the twentieth" }

/-- Art. 65: the text of a proposed amendment must reach the Secretary-General not
less than ninety days before the Council meeting that is to consider it. -/
def iidAmendmentNoticeTimely (communicatedDay meetingDay : Nat) : Prop :=
  communicatedDay + 90 ≤ meetingDay

/-- Arts. 66(1), 68(2): entry into force thirty days after the depositary's
notification (amendments) or after deposit of an instrument (the Convention). -/
def iidEntryIntoForceDay (dispatchOrDepositDay : Nat) : Nat :=
  dispatchOrDepositDay + 30

/-- Art. 68(2): instruments of ratification needed for the Convention itself to
enter into force. -/
def iidRatificationsForEntryIntoForce : Nat := 20

/-- No amendment can be in force sooner than 120 days after its text was
communicated: at least 90 days to the meeting, then 30 days after a notification
that cannot precede the meeting. -/
theorem iid_amendment_minimum_lead_time (communicatedDay meetingDay dispatchDay : Nat)
    (hNotice : iidAmendmentNoticeTimely communicatedDay meetingDay)
    (hOrder : meetingDay ≤ dispatchDay) :
    communicatedDay + 120 ≤ iidEntryIntoForceDay dispatchDay := by
  have h1 : communicatedDay + 90 ≤ dispatchDay := Nat.le_trans hNotice hOrder
  exact Nat.add_le_add_right h1 30

def iidDenunciationText : StatutoryText :=
  { act := "Arbitration (International Investment Disputes) Act, 2011 (IX of 2011)"
    citation := "Schedule, Article 71"
    pdfFile := iidPdf
    pdfPage := 22
    verbatim := "The denunciation shall take effect six months after receipt of such notice." }

/-- Art. 71: a denunciation takes effect six months after the depositary receives
the notice (month indices). -/
def iidDenunciationEffectiveMonth (noticeReceivedMonth : Nat) : Nat :=
  noticeReceivedMonth + 6

/-- A denunciation is never effective in the first six months after notice. -/
theorem iid_denunciation_not_immediate (noticeReceivedMonth month : Nat)
    (h : month < noticeReceivedMonth + 6) : month ≠ iidDenunciationEffectiveMonth noticeReceivedMonth :=
  fun he => by
    rw [he] at h
    exact Nat.lt_irrefl (noticeReceivedMonth + 6) h

/-! ## 8. Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980) -/

def admCourtsText : StatutoryText :=
  { act := "Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980)"
    citation := "Section 3(1)"
    pdfFile := admPdf
    pdfPage := 3
    verbatim := "The Sind High Court and the High Court of Baluchistan shall have and exercise, within their respective territorial jurisdiction, Admiralty, jurisdiction as is in this Ordinance provided and the Lahore High Court and the Peshawar High Court shall, within their respective territorial jurisdiction, have and exercise the said jurisdiction in cases in which any question or claim relating to aircraft is to be determined." }

/-- The High Courts named in s. 3(1) (spelt as in the Ordinance). -/
inductive AdmHighCourt where
  | sind
  | baluchistan
  | lahore
  | peshawar
  deriving DecidableEq, Repr

/-- s. 3(1): the Sind and Baluchistan High Courts have the full Admiralty
jurisdiction; the Lahore and Peshawar High Courts have it only where a question
or claim relating to aircraft is to be determined (second argument). -/
def admCourtHasJurisdiction : AdmHighCourt → Bool → Bool
  | AdmHighCourt.sind, _ => true
  | AdmHighCourt.baluchistan, _ => true
  | AdmHighCourt.lahore, aircraftQuestion => aircraftQuestion
  | AdmHighCourt.peshawar, aircraftQuestion => aircraftQuestion

/-- A cause involving no aircraft question can be heard only in the Sind or
Baluchistan High Court; an aircraft question opens all four. -/
theorem adm_ship_only_causes_confined_to_coastal_courts (court : AdmHighCourt) :
    (admCourtHasJurisdiction court false = true ↔
        (court = AdmHighCourt.sind ∨ court = AdmHighCourt.baluchistan)) ∧
      admCourtHasJurisdiction court true = true := by
  cases court
  · exact ⟨⟨fun _ => Or.inl rfl, fun _ => rfl⟩, rfl⟩
  · exact ⟨⟨fun _ => Or.inr rfl, fun _ => rfl⟩, rfl⟩
  · refine ⟨⟨fun h => Bool.noConfusion h, fun h => ?_⟩, rfl⟩
    cases h with
    | inl h1 => exact AdmHighCourt.noConfusion h1
    | inr h2 => exact AdmHighCourt.noConfusion h2
  · refine ⟨⟨fun h => Bool.noConfusion h, fun h => ?_⟩, rfl⟩
    cases h with
    | inl h1 => exact AdmHighCourt.noConfusion h1
    | inr h2 => exact AdmHighCourt.noConfusion h2

def admClaimsAtoHText : StatutoryText :=
  { act := "Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980)"
    citation := "Section 3(2)(a)–(h)"
    pdfFile := admPdf
    pdfPage := 3
    verbatim := "(a) any claim to the possession or ownership of a ship | (b) any question arising between the | (c) any claim in respect of a mortgage of or charge on a ship or any share therein; | (d) any claim for damage done by a ship; | (e) any claim for damage received by a ship; | (f) any claim for loss of life or personal injury | (g) any claim for loss of or damage to goods carried in a ship; | (h) any claim arising out of any agreement relating to the carriage of goods in a ship" }

def admClaimsItoRText : StatutoryText :=
  { act := "Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980)"
    citation := "Section 3(2)(i)–(r)"
    pdfFile := admPdf
    pdfPage := 4
    verbatim := "(i) any action or claim in the nature of salvage | (j) any claim in the nature of towage | (k) any claim in the nature of pilot age | any claim in respect of necessaries supplied to a ship; | (m) any claim in respect of the construction, repair or equipment of a ship or dock | (n) any claim by a master or members of the crew of a ship for wages | (o) any claim by a master, shipper, charterer or agent in respect of disbursements | (p) any claim arising out of an act which is or is claimed to be a general average | (q) any claim arising out of bottomry or respondentia; | (r) any claim for the forfeiture or condemnation of a ship" }

/-- The eighteen heads of Admiralty jurisdiction, clauses (a)–(r) of s. 3(2), in
statutory order. -/
inductive AdmClaim where
  | possessionOrOwnership
  | coOwnerDispute
  | mortgageOrCharge
  | damageDoneByShip
  | damageReceivedByShip
  | lossOfLifeOrPersonalInjury
  | cargoLossOrDamage
  | carriageOrHireAgreement
  | salvage
  | towage
  | pilotage
  | necessaries
  | constructionRepairOrDock
  /-- Clause (n): crew claims for wages *and* claims for money or property
  recoverable as wages or in the manner of wages — so not every clause (n) claim
  relates to wages (see s. 4(7)). -/
  | wages
  | disbursements
  | generalAverage
  | bottomryOrRespondentia
  | forfeitureAndResidual
  deriving DecidableEq, Repr

def admInRemText : StatutoryText :=
  { act := "Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980)"
    citation := "Section 4(2), (4)"
    pdfFile := admPdf
    pdfPage := 5
    verbatim := "The Admiralty jurisdiction of the High Court may in the cases mentioned in clauses (a) to (d), (i) and (r) of sub-section (2) of section 3 be invoked by an action in rem against the ship or property in question. | In the case of any such claim as is mentioned in clauses (e) to (h) and (j) to (q) of sub-section (2) of section 3, being a claim arising in connection with a ship, where the person who would be liable on the claim in an action in personam was, when the cause of action arose, the owner or charterer of, or in possession or in control of the ship, the Admiralty jurisdiction of the High Court may, whether the claim gives rise to a maritime lien on the ship or not, be invoked by an action in rem against____ (a) that ship, if at the time when the action is brought it is beneficially owned as respects majority shares therein by that person; or (b) any other ship which, at the time when the action is brought, is beneficially owned as aforesaid." }

/-- s. 4(2): claims in clauses (a) to (d), (i) and (r) may be pursued by an action
in rem against the ship or property in question. -/
def admInRemAgainstPropertyInQuestion : AdmClaim → Bool
  | AdmClaim.possessionOrOwnership => true
  | AdmClaim.coOwnerDispute => true
  | AdmClaim.mortgageOrCharge => true
  | AdmClaim.damageDoneByShip => true
  | AdmClaim.salvage => true
  | AdmClaim.forfeitureAndResidual => true
  | _ => false

/-- s. 4(4): claims in clauses (e) to (h) and (j) to (q) are the "sister-ship"
class. -/
def admSisterShipClass : AdmClaim → Bool
  | AdmClaim.damageReceivedByShip => true
  | AdmClaim.lossOfLifeOrPersonalInjury => true
  | AdmClaim.cargoLossOrDamage => true
  | AdmClaim.carriageOrHireAgreement => true
  | AdmClaim.towage => true
  | AdmClaim.pilotage => true
  | AdmClaim.necessaries => true
  | AdmClaim.constructionRepairOrDock => true
  | AdmClaim.wages => true
  | AdmClaim.disbursements => true
  | AdmClaim.generalAverage => true
  | AdmClaim.bottomryOrRespondentia => true
  | _ => false

/-- s. 4(4) limb **only** (before the s. 4(7) bar): for a sister-ship-class claim
arising in connection with a ship, an action in rem lies against a ship — *that*
ship (cl. (a)) or *any other* ship (cl. (b)) — only if the person who would be
liable in personam was, when the cause of action arose, the owner or charterer
of, or in possession or control of, the ship concerned, and at the time the
action is brought the target ship is beneficially owned as respects majority
shares by that person. Use `admSisterShipActionPermitted` for the overall answer,
which also applies s. 4(7). (The separate route of s. 4(3), where a maritime
lien or other charge exists, is not affected.) -/
def admS4Sub4SisterShipLimb (claim : AdmClaim)
    (liablePersonWasOwnerChartererOrInControl : Bool)
    (targetSharesOwnedByLiablePerson targetTotalShares : Nat) : Prop :=
  admSisterShipClass claim = true ∧ liablePersonWasOwnerChartererOrInControl = true ∧
    targetTotalShares < 2 * targetSharesOwnedByLiablePerson

/-- Sub-sections (2) and (4) divide the eighteen heads of claim between them with
no overlap and no gap. -/
theorem adm_in_rem_classes_partition (claim : AdmClaim) :
    (admInRemAgainstPropertyInQuestion claim = true ∨ admSisterShipClass claim = true) ∧
      ¬ (admInRemAgainstPropertyInQuestion claim = true ∧ admSisterShipClass claim = true) := by
  cases claim <;> decide

/-- A half share is not a majority share: a ship owned fifty-fifty by the liable
person cannot be arrested under s. 4(4). -/
theorem adm_half_share_is_not_majority (claim : AdmClaim) (wasInControl : Bool) (shares : Nat) :
    ¬ admS4Sub4SisterShipLimb claim wasInControl shares (2 * shares) :=
  fun h => Nat.lt_irrefl _ h.2.2

/-- The charterer's case: where the person liable was only the charterer and owns
no share in the ship concerned, s. 4(4)(a) gives no action in rem against that
ship, yet cl. (b) reaches any other ship of which he beneficially owns the
majority shares. -/
theorem adm_charterer_liability_reaches_only_his_own_ships (claim : AdmClaim) (totalShares owned
    otherTotal : Nat) (hClass : admSisterShipClass claim = true) (hMajority : otherTotal < 2 * owned) :
    ¬ admS4Sub4SisterShipLimb claim true 0 totalShares ∧
      admS4Sub4SisterShipLimb claim true owned otherTotal :=
  ⟨fun h => Nat.not_lt_zero totalShares h.2.2, ⟨hClass, rfl, hMajority⟩⟩

def admWagesText : StatutoryText :=
  { act := "Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980)"
    citation := "Section 4(7)"
    pdfFile := admPdf
    pdfPage := 6
    verbatim := "jurisdiction of the High Court shall not be invoked by an action in rem in the case of any such claim as is mentioned in paragraph (n) of subsection (2) of section 3 unless the claim relates wholly or partly to wages, including any sum allotted out of wages or adjudged by a competent authority under the relevant law to be due by way of wages." }

/-- s. 4(7): a clause (n) claim cannot be pursued in rem unless it relates wholly
or partly to wages. -/
def admInRemBarredBySection47 (claim : AdmClaim) (relatesWhollyOrPartlyToWages : Bool) : Prop :=
  claim = AdmClaim.wages ∧ relatesWhollyOrPartlyToWages = false

/-- The bar touches clause (n) alone and falls away as soon as any part of the
claim is for wages. -/
theorem adm_wages_bar_scope (claim : AdmClaim) (relates : Bool) :
    ¬ admInRemBarredBySection47 claim true ∧
      (admInRemBarredBySection47 claim relates → claim = AdmClaim.wages) :=
  ⟨fun h => Bool.noConfusion h.2, fun h => h.1⟩

/-- s. 4(4) read with s. 4(7) ("Notwithstanding anything in the preceding
provision of this section"): a sister-ship action in rem is permitted only if
the s. 4(4) limb is satisfied *and* the claim is not a clause (n) claim barred
by s. 4(7) for want of any wages element. -/
def admSisterShipActionPermitted (claim : AdmClaim) (liablePersonWasOwnerChartererOrInControl : Bool)
    (targetSharesOwnedByLiablePerson targetTotalShares : Nat) (relatesWhollyOrPartlyToWages : Bool) :
    Prop :=
  admS4Sub4SisterShipLimb claim liablePersonWasOwnerChartererOrInControl
      targetSharesOwnedByLiablePerson targetTotalShares ∧
    ¬ admInRemBarredBySection47 claim relatesWhollyOrPartlyToWages

/-- A clause (n) claim for benefits only (no wages element) satisfies the s. 4(4)
limb against a ship majority-owned by the liable person, yet no action in rem is
permitted; once any part of the claim is for wages, it is. -/
theorem adm_benefits_only_crew_claim_no_sister_ship_arrest :
    admS4Sub4SisterShipLimb AdmClaim.wages true 51 100 ∧
      ¬ admSisterShipActionPermitted AdmClaim.wages true 51 100 false ∧
      admSisterShipActionPermitted AdmClaim.wages true 51 100 true :=
  ⟨⟨rfl, rfl, by decide⟩, fun h => h.2 ⟨rfl, rfl⟩,
    ⟨⟨rfl, rfl, by decide⟩, fun hb => Bool.noConfusion hb.2⟩⟩

/-- For every claim outside clause (n) the s. 4(7) bar is idle, so the combined
test coincides with the s. 4(4) limb. -/
theorem adm_sister_ship_permitted_iff_limb_outside_clause_n (claim : AdmClaim)
    (inControl : Bool) (owned total : Nat) (relates : Bool) (hn : claim ≠ AdmClaim.wages) :
    admSisterShipActionPermitted claim inControl owned total relates ↔
      admS4Sub4SisterShipLimb claim inControl owned total :=
  ⟨fun h => h.1, fun h => ⟨h, fun hb => hn hb.1⟩⟩

def admFederationText : StatutoryText :=
  { act := "Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980)"
    citation := "Section 9(2)"
    pdfFile := admPdf
    pdfPage := 7
    verbatim := "Nothing in this Ordinance shall be deemed to authorise proceedings in rem in respect of any claim against the Federation or the arrest, detention or sale of any ship or aircraft of the Pakistan Navy or the Pakistan Air Force or of any cargo or other property belonging to the Federation." }

/-- s. 9(2): no proceedings in rem on a claim against the Federation, and no
arrest, detention or sale of ships or aircraft of the Pakistan Navy or Air Force
or of cargo or other property belonging to the Federation. -/
def admInRemExcludedBySection92 (claimAgainstFederation targetIsNavyAirForceOrFederationProperty : Bool) :
    Prop :=
  claimAgainstFederation = true ∨ targetIsNavyAirForceOrFederationProperty = true

/-- Either limb alone is enough to shut out the action in rem. -/
theorem adm_federation_immunity_either_limb (flag : Bool) :
    admInRemExcludedBySection92 true flag ∧ admInRemExcludedBySection92 flag true ∧
      ¬ admInRemExcludedBySection92 false false := by
  refine ⟨Or.inl rfl, Or.inr rfl, ?_⟩
  intro h
  cases h with
  | inl ha => exact Bool.noConfusion ha
  | inr hb => exact Bool.noConfusion hb

def admCollisionText : StatutoryText :=
  { act := "Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980)"
    citation := "Section 5(1), (2), (4)"
    pdfFile := admPdf
    pdfPage := 6
    verbatim := "(a) the defendant has his ordinary residence or a place of business within Pakistan; or (b) the cause of action arose within the internal or territorial waters of Pakistan; or (c) an action arising out of the same incident or series of incidents is proceeding in the court or has been heard and determined in the court. | No court shall entertain an action in personam to enforce a claim to which this section applies until any proceedings previously brought by the plaintiff in any court outside Pakistan against the same defendant in respect of the same incident or series of incidents have been discontinued or otherwise come to an end. | shall not apply to any action or counter-claim if the defendant thereto submits or has agreed to submit to the jurisdiction of the Court." }

/-- s. 5: an action in personam on a collision-type claim (s. 5(6)) may be
entertained if the defendant submits or has agreed to submit to the
jurisdiction (sub-s. (4)); otherwise only if one of the three connecting factors
of sub-s. (1) is present — (a) the defendant's ordinary residence or place of
business in Pakistan, (b) the cause of action arising in the internal or
territorial waters of Pakistan, (c) a related action in the court — *and*
(sub-s. (2)) no earlier foreign proceedings by the plaintiff against the same
defendant on the same incident are still on foot. -/
def admCollisionActionEntertainable (defendantResidentOrBusinessInPakistan
    causeAroseInPakistanWaters relatedActionInCourt foreignProceedingsStillPending
    defendantSubmits : Bool) : Prop :=
  defendantSubmits = true ∨
    ((defendantResidentOrBusinessInPakistan = true ∨ causeAroseInPakistanWaters = true ∨
        relatedActionInCourt = true) ∧ foreignProceedingsStillPending = false)

/-- Submission cures everything; without it neither a connecting factor alone
(foreign proceedings pending) nor the absence of foreign proceedings alone (no
connecting factor) is enough. -/
theorem adm_collision_jurisdiction_gates (a b c pending : Bool) :
    admCollisionActionEntertainable a b c pending true ∧
      ¬ admCollisionActionEntertainable a b c true false ∧
      ¬ admCollisionActionEntertainable false false false pending false := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro h
    cases h with
    | inl hs => exact Bool.noConfusion hs
    | inr hn => exact Bool.noConfusion hn.2
  · intro h
    cases h with
    | inl hs => exact Bool.noConfusion hs
    | inr hn =>
      cases hn.1 with
      | inl ha => exact Bool.noConfusion ha
      | inr hbc =>
        cases hbc with
        | inl hb => exact Bool.noConfusion hb
        | inr hc => exact Bool.noConfusion hc

def admMaritimeLienText : StatutoryText :=
  { act := "Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980)"
    citation := "Section 6"
    pdfFile := admPdf
    pdfPage := 7
    verbatim := "No action shall be brought before the High Court to enforce a maritime lien for the damage sustained in consequence of collision wheresoever occurring or any other maritime lien unless proceedings therein are commenced within two years from the date of the damage occurring or the maritime lien arising, subject to the discretion of the High Court to extend this period." }

/-- s. 6: proceedings to enforce a maritime lien must be commenced within two
years from the damage occurring or the lien arising, subject to the High Court's
discretion to extend. `twoYearLimitDay` is the calendar date two years after
`lienArisingDay` (supplied, not computed); an extension can only move the limit
later. -/
def admMaritimeLienActionTimely (lienArisingDay commencedDay twoYearLimitDay : Nat)
    (courtExtendedLimitDay : Option Nat) : Prop :=
  lienArisingDay ≤ commencedDay ∧ commencedDay ≤ orLater twoYearLimitDay courtExtendedLimitDay

/-- Proceedings begun within the two years are in time whatever the Court does;
later proceedings depend entirely on an extension. -/
theorem adm_maritime_lien_limitation (arising commenced limit : Nat) (extended : Option Nat)
    (hStart : arising ≤ commenced) :
    (commenced ≤ limit → admMaritimeLienActionTimely arising commenced limit extended) ∧
      (limit < commenced → ¬ admMaritimeLienActionTimely arising commenced limit none) :=
  ⟨fun h => ⟨hStart, Nat.le_trans h (orLater_ge limit extended)⟩,
    fun hlt h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt h.2)⟩

def admAppealsText : StatutoryText :=
  { act := "Admiralty Jurisdiction of High Courts Ordinance, 1980 (XLII of 1980)"
    citation := "Section 7(1)–(3)"
    pdfFile := admPdf
    pdfPage := 7
    verbatim := "An appeal shall lie to a Bench of two or more Judges of a High Court from | An appeal shall be preferred within thirty days from the date of judgment or order appealed against. | An appeal to the Supreme Court from a judgment or final order of a High Court in the exercise of its Admiralty jurisdiction shall lie only if the value of the subject-matter of the dispute in appeal is not less than one lac rupees and the Supreme Court grants leave to appeal." }

/-- s. 7(1): the intra-court appeal from a single Judge lies to a Bench of two or
more Judges. -/
def admAppealBenchValid (judges : Nat) : Prop :=
  2 ≤ judges

/-- s. 7(2): the appeal must be preferred within thirty days from the date of the
judgment or order. -/
def admAppealTimely (judgmentDay appealDay : Nat) : Prop :=
  Within 30 judgmentDay appealDay

/-- s. 7(3): an appeal to the Supreme Court lies only from a **judgment or final
order** of the High Court in its Admiralty jurisdiction (`fromJudgmentOrFinalOrder`;
an interlocutory order does not qualify), and only if the value of the
subject-matter in appeal is not less than one lac (100,000) rupees *and* the
Supreme Court grants leave. -/
def admSupremeCourtAppealLies (fromJudgmentOrFinalOrder : Bool) (valueInAppealRupees : Nat)
    (leaveGranted : Bool) : Prop :=
  fromJudgmentOrFinalOrder = true ∧ 100000 ≤ valueInAppealRupees ∧ leaveGranted = true

/-- The only appeal period in the Ordinance is thirty days: day thirty is in time,
day thirty-one is not. -/
theorem adm_appeal_deadline (d : Nat) :
    admAppealTimely d (d + 30) ∧ ¬ admAppealTimely d (d + 31) :=
  ⟨within_last 30 d, within_first_late 30 d⟩

/-- Nature of the order, value and leave are cumulative: from a judgment or final
order, Rs. 100,000 with leave suffices; Rs. 99,999 fails even with leave; no
value suffices without leave; and no appeal lies under s. 7(3) from an
interlocutory order, whatever its value and even with leave. -/
theorem adm_supreme_court_appeal_gates (value : Nat) :
    admSupremeCourtAppealLies true 100000 true ∧ ¬ admSupremeCourtAppealLies true 99999 true ∧
      ¬ admSupremeCourtAppealLies true value false ∧ ¬ admSupremeCourtAppealLies false value true :=
  ⟨⟨rfl, Nat.le_refl _, rfl⟩, fun h => absurd h.2.1 (by decide),
    fun h => Bool.noConfusion h.2.2, fun h => Bool.noConfusion h.1⟩

/-- Bench strength differs across the two 1980 Ordinances: a Modaraba Tribunal
appeal needs exactly two Judges, an Admiralty appeal two *or more*. -/
theorem adm_bench_at_least_modaraba_bench (judges : Nat) :
    (modAppealBenchValid judges → admAppealBenchValid judges) ∧
      (admAppealBenchValid 3 ∧ ¬ modAppealBenchValid 3) := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have h2 : judges = 2 := h
    rw [h2]
    exact Nat.le_refl 2
  · show 2 ≤ 3
    decide
  · show ¬ 3 = 2
    decide

end Statutes.CapitalMarketsAndSecuredFinance
