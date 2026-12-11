import Statutes.Source

/-! # Civil remedies, evidentiary presumptions of time, and anti-money-laundering clocks
Five federal statutes, every number read from the official primary-source PDF in `src-data/`:

**Part I — Code of Civil Procedure, 1908 (V of 1908)**
ss. 35A, 35C (adjournment costs: not less than Rs. 5,000 per adjournment; Government exempt),
s. 46 (precept attachment: two months), s. 48 (fresh execution application: six years;
fraud-or-force saving), ss. 55, 56, 58 (civil-prison detention: one year; no detention of women for
money decrees; early release only by order of the Court), s. 60(1)(i) (salary: first Rs. 100 and
one-half of the remainder exempt; the 24-month / 12-month proviso), s. 74 (thirty days), s. 80
(two months' notice; costs; three months for the written statement), s. 82 (three months), s. 95
(Rs. 10,000 ceiling), s. 115 (ninety days / three days / six months) and s. 135A (fourteen days
before and after).

**Part II — Specific Relief Act, 1877 (I of 1877)**
s. 9 (summary possession suit: no suit against Government, no appeal, no review, title suit left
open), s. 21(g) (continuous duty longer than three years) and s. 42 (declaratory suit: six months;
appeal: ninety days).

**Part III — Qanun-e-Shahadat, 1984 (P.O. No. 10 of 1984)**
Art. 17(2) (two men, or one man and two women), Art. 79 (two attesting witnesses), Arts. 100–101
(thirty-year-old documents), Arts. 123–124 (thirty years / seven years) and Art. 128 (legitimacy:
six lunar months after marriage through two years after dissolution).

**Part IV — Anti-Money Laundering Act, 2010 (VII of 2010)**
s. 4 (one to ten years; fine up to Rs. 25 million, Rs. 100 million for a legal person), s. 6(6)
(fifteen days), s. 7(3)–(4) (seven working days; ten years), s. 7C (five years), s. 7J (ninety /
sixty days), s. 8 (180 days, extendable by up to 180 days; forty-eight hours), s. 9(1) (seven days;
thirty days' notice), s. 9A (sixty days, extendable by sixty), ss. 17–18 (ninety days) and s. 23
(sixty days, extendable by sixty).

**Part V — Defamation Ordinance, 2002 (LVI of 2002)**
s. 8 (fourteen days' notice given within two months), s. 9 (general damages: minimum Rs. 50,000;
Rs. 300,000 against the originator), s. 12 (six months), s. 14 (ninety days) and s. 15 (thirty days
to appeal; sixty days to decide).

## What the PDFs say where the text differs from the usual shorthand
* **CPC:** the detention ceiling is in s. 55(1) — one year (substituted by Ordinance X of 1980).
  Section 58 as printed carries no numeric band at all (only three early-release grounds and a
  proviso requiring an order of the Court), and s. 57 is omitted.
* **CPC s. 80:** as printed, a suit instituted without notice, or before the two months expire,
  is not barred. Sub-section (2) attaches a costs consequence and the proviso gives the Government
  not less than three months for its written statement.
* **Specific Relief Act s. 9:** the operative text of s. 9 itself has no inline time limit —
  footnote 4 on page 7 records that the words "instituted within six months from the date of the
  dispossession" were repealed by the Repealing and Amending Act, 1891 — because the six-month
  limitation period from dispossession lives in Article 3 of the First Schedule to the Limitation
  Act, 1908 (quoted verbatim below). The bar on appeal and review is unqualified.
* **AML Act:** s. 7(4) requires STR/CTR records to be kept for at least TEN years; the five-year
  period is in s. 7C (transaction and CDD records).

## Time model
Day-denominated clocks are computed on the ordinal day-line (`Nat`), treating anchor day `d` as day
0 so that `d + n` is the `n`-th day thereafter (matching exclusion of the starting day). None of the
statutes defines how long a month, a lunar month or a year is in days, so those periods are laid on
the day-line by a caller-supplied `Calendar`; every theorem about them holds for every calendar (or
for every `Calendar.Lawful` calendar where monotonicity is needed). Where a statutory period does
not expressly name its starting point, the chosen start-day assumption is stated on that predicate.
`schematicCalendar` exists only to show that the `Lawful` interface is inhabited and to run worked
examples: its month and year lengths are NOT statutory.

Every formalized rule sits beside its verbatim `StatutoryText`. All hand-written theorems are
kernel-checked with zero axioms. -/

namespace Statutes.CivilRemediesAndAML

private def cpcPdf : String :=
  "pdfs/administrator6598dabbad120033d4d42d717dcf9755-509778a12e85.pdf"

private def sraPdf : String :=
  "pdfs/administratorf257754bbb3c6863d879492bc8cd8f6e-971a491af95c.pdf"

private def qsoPdf : String :=
  "pdfs/administrator01031a2c8cddc523d08a0df0ec37d7d0-bdac3bcb804d.pdf"

private def amlPdf : String :=
  "pdfs/administrator47c7a5354061a54634a6246d2046ddcf-60018c35ea25.pdf"

private def defamPdf : String :=
  "pdfs/administrator741de22e0685408278606962079d12b2-7a3d2a08e55d.pdf"

private def limPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

/-! ## 0. Statutory periods on the ordinal day-line -/

inductive TimeUnit where
  | days
  | months
  | lunarMonths
  | years
  deriving DecidableEq, Repr

/-- A statutory period exactly as the text states it: an amount and a unit. -/
structure Period where
  amount : Nat
  unit : TimeUnit
  deriving DecidableEq, Repr

/-- `cal.expiry u n d` is the day on which a period of `n` units `u`, reckoned from day `d`,
expires. The conversion of months, lunar months and years into days is the caller's. -/
structure Calendar where
  expiry : TimeUnit → Nat → Nat → Nat

/-- The only properties of a calendar that the theorems below ever use. -/
structure Calendar.Lawful (cal : Calendar) : Prop where
  days_exact : ∀ n d, cal.expiry .days n d = d + n
  anchor_le : ∀ u n d, d ≤ cal.expiry u n d
  mono_amount : ∀ u m n d, m ≤ n → cal.expiry u m d ≤ cal.expiry u n d
  mono_anchor : ∀ u n d e, d ≤ e → cal.expiry u n d ≤ cal.expiry u n e

/-- Day `t` is "within" the period `p` reckoned from day `d` ("not exceeding", "not later than"). -/
abbrev withinPeriod (cal : Calendar) (p : Period) (d t : Nat) : Prop :=
  t ≤ cal.expiry p.unit p.amount d

/-- Day `t` falls "after the expiration of" the period `p` reckoned from day `d`. -/
abbrev afterExpiry (cal : Calendar) (p : Period) (d t : Nat) : Prop :=
  cal.expiry p.unit p.amount d < t

/-- By day `t` the period `p` reckoned from day `d` has run ("thirty years old", "not heard of for
seven years", "not earlier than the expiration of"). -/
abbrev periodRun (cal : Calendar) (p : Period) (d t : Nat) : Prop :=
  cal.expiry p.unit p.amount d ≤ t

/-- Every day is either within a period or after its expiration. -/
theorem within_or_after (cal : Calendar) (p : Period) (d t : Nat) :
    withinPeriod cal p d t ∨ afterExpiry cal p d t :=
  (Nat.lt_or_ge (cal.expiry p.unit p.amount d) t).symm

/-- No day is both within a period and after its expiration. -/
theorem within_not_after (cal : Calendar) (p : Period) (d t : Nat)
    (h : withinPeriod cal p d t) : ¬ afterExpiry cal p d t :=
  fun h2 => Nat.not_le_of_gt h2 h

/-- Once a period has expired it stays expired. -/
theorem after_expiry_persists (cal : Calendar) (p : Period) (d t u : Nat)
    (h : afterExpiry cal p d t) (htu : t ≤ u) : afterExpiry cal p d u :=
  Nat.lt_of_lt_of_le h htu

/-- On a lawful calendar a period stated in days is plain day arithmetic. -/
theorem within_days_iff (cal : Calendar) (hl : cal.Lawful) (n d t : Nat) :
    withinPeriod cal ⟨n, .days⟩ d t ↔ t ≤ d + n := by
  show t ≤ cal.expiry .days n d ↔ t ≤ d + n
  rw [hl.days_exact]

/-- On a lawful calendar, whatever is within a period is within every longer period of the
same unit. -/
theorem within_longer_period (cal : Calendar) (hl : cal.Lawful) (u : TimeUnit) (m n d t : Nat)
    (hmn : m ≤ n) (h : withinPeriod cal ⟨m, u⟩ d t) : withinPeriod cal ⟨n, u⟩ d t :=
  Nat.le_trans h (hl.mono_amount u m n d hmn)

/-- Day lengths of the schematic calendar. Only `days ↦ 1` is statutory. -/
def schematicDays : TimeUnit → Nat
  | .days => 1
  | .months => 30
  | .lunarMonths => 29
  | .years => 365

/-- A schematic calendar (30-day months, 29-day lunar months, 365-day years) used ONLY as a
witness that `Calendar.Lawful` is inhabited and for worked examples. -/
def schematicCalendar : Calendar :=
  ⟨fun u n d => d + n * schematicDays u⟩

theorem schematicCalendar_lawful : schematicCalendar.Lawful :=
  { days_exact := fun n d => congrArg (fun x => d + x) (Nat.mul_one n)
    anchor_le := fun _ _ d => Nat.le_add_right d _
    mono_amount := fun _ _ _ d h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) d
    mono_anchor := fun _ _ _ _ h => Nat.add_le_add_right h _ }

private theorem bool_absurd {b : Bool} {P : Prop} (h1 : b = true) (h2 : b = false) : P :=
  Bool.noConfusion (h1.symm.trans h2)

private theorem sub_eq_zero_of_le' : ∀ (b a : Nat), a ≤ b → a - b = 0
  | 0, a, h => Nat.eq_zero_of_le_zero h
  | _ + 1, 0, _ => Nat.zero_sub _
  | b + 1, a + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact sub_eq_zero_of_le' b a (Nat.le_of_succ_le_succ h)

private theorem add_sub_cancel_left' : ∀ (a b : Nat), a + b - a = b
  | 0, b => Nat.zero_add b
  | a + 1, b => by
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact add_sub_cancel_left' a b

private theorem add_sub_cancel_right' (a b : Nat) : a + b - b = a := by
  rw [Nat.add_comm]
  exact add_sub_cancel_left' b a

/-! ## Part I. Code of Civil Procedure, 1908 -/

/-! ### Sections 35A and 35C — adjournment costs and Government exemption -/

def cpc35AText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 35A"
    pdfFile := cpcPdf
    pdfPage := 23
    verbatim := "the Court shall, for sufficient cause and reasons to be recovered, grant such adjournment on the condition that such party or person shall pay to the other party, costs of adjournment which shall not be less than five thousand Rupees per adjournment or such higher amount as may be prescribed from time to time:" }

def cpc35AProvisosText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 35A, provisos"
    pdfFile := cpcPdf
    pdfPage := 23
    verbatim := "Provided that if the Court is satisfied that the adjournment being sought is on account of unavoidable reasons beyond the control of the party concerned, which reasons shall be recorded by the Court, the Court may grant adjournment without imposing adjournment cost: | Provided further that if the Court finds that there is a tendency of seeking repeated adjournments by any party on such grounds, the Court may not grant adjournment without imposing the adjournment costs as the Court may deem fit." }

def cpc35CText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 35C"
    pdfFile := cpcPdf
    pdfPage := 24
    verbatim := "The Government shall not be liable to costs under section 35, 35A and 35B." }

/-- s. 35A: the statutory minimum, in rupees, per adjournment. -/
def cpc35AMinCost : Nat := 5000

/-- s. 35A: the floor is Rs. 5,000 "or such higher amount as may be prescribed". -/
def cpc35AFloor (prescribedHigher : Option Nat) : Nat :=
  match prescribedHigher with
  | none => cpc35AMinCost
  | some p => max cpc35AMinCost p

/-- ss. 35A (with both provisos) and 35C. Under s. 35C, the Government is exempt from costs under
s. 35A (`cost = 0` regardless of the adjournment circumstances). For a non-Government party:
(i) under the first proviso, recorded unavoidable reasons with no tendency of repeated adjournments
permit granting the adjournment without imposing adjournment cost (`cost = 0`) — or, if costs are
imposed, at least the statutory floor, rather than an arbitrary sub-floor sum such as Re. 1;
(ii) under the second proviso, where there is a tendency of repeated adjournments on such grounds,
the Court "may not grant adjournment without imposing the adjournment costs as the Court may deem
fit" — modeled here under a discretionary-quantum interpretation as requiring positive costs
(`0 < cost`), noting that an alternative reading treats "the adjournment costs" as re-engaging the
s. 35A floor; (iii) otherwise, the main clause requires at least `cpc35AFloor prescribedHigher`. -/
abbrev cpc35AOrderValid (isGovernment unavoidable repeatedTendency : Bool)
    (prescribedHigher : Option Nat) (cost : Nat) : Prop :=
  (isGovernment = true ∧ cost = 0) ∨
  (isGovernment = false ∧ unavoidable = true ∧ repeatedTendency = false ∧
    (cost = 0 ∨ cpc35AFloor prescribedHigher ≤ cost)) ∨
  (isGovernment = false ∧ unavoidable = true ∧ repeatedTendency = true ∧ 0 < cost) ∨
  (isGovernment = false ∧ unavoidable = false ∧ cpc35AFloor prescribedHigher ≤ cost)

/-- Total costs over the first `n` adjournments, `cost i` being the costs of adjournment `i`. -/
def cpc35ATotal (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cpc35ATotal cost n + cost n

/-- **s. 35A:** whatever is prescribed, the floor is never below Rs. 5,000, and never below the
prescribed higher amount. -/
theorem cpc35A_floor_bounds (p : Nat) :
    cpc35AMinCost ≤ cpc35AFloor none ∧ cpc35AMinCost ≤ cpc35AFloor (some p) ∧
    p ≤ cpc35AFloor (some p) :=
  ⟨Nat.le_refl _, z_le_max_left _ _, z_le_max_right _ _⟩

private theorem cpc35A_min_le_floor : ∀ p : Option Nat, cpc35AMinCost ≤ cpc35AFloor p
  | none => Nat.le_refl _
  | some _ => z_le_max_left _ _

/-- **ss. 35A and 35C:** for a non-Government party, an adjournment not caused by unavoidable
reasons costs at least Rs. 5,000. -/
theorem cpc35A_ordinary_adjournment_minimum (repeatedTendency : Bool) (p : Option Nat)
    (cost : Nat) (h : cpc35AOrderValid false false repeatedTendency p cost) :
    cpc35AMinCost ≤ cost := by
  cases h with
  | inl h => exact Bool.noConfusion h.1
  | inr h =>
    cases h with
    | inl h => exact Bool.noConfusion h.2.1
    | inr h =>
      cases h with
      | inl h => exact Bool.noConfusion h.2.1
      | inr h => exact Nat.le_trans (cpc35A_min_le_floor p) h.2.2

/-- **s. 35A, first proviso:** for a non-Government party, recorded unavoidable reasons with no
tendency of repeated adjournments permit an adjournment without imposing cost (`cost = 0`), but not
an arbitrary sub-floor sum such as Re. 1. -/
theorem cpc35A_unavoidable_waiver (p : Option Nat) :
    cpc35AOrderValid false true false p 0 ∧ ¬ cpc35AOrderValid false true false p 1 := by
  refine ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩), ?_⟩
  intro h
  cases h with
  | inl h => exact Bool.noConfusion h.1
  | inr h =>
    cases h with
    | inl h =>
      cases h.2.2.2 with
      | inl h0 => exact Nat.noConfusion h0
      | inr hfl => exact absurd (Nat.le_trans (cpc35A_min_le_floor p) hfl) (by decide)
    | inr h =>
      cases h with
      | inl h => exact Bool.noConfusion h.2.2.1
      | inr h => exact Bool.noConfusion h.2.1

/-- **s. 35A, second proviso:** for a non-Government party, where there is a tendency of repeated
adjournments, a nil costs order is never valid. -/
theorem cpc35A_repeated_tendency_no_waiver (unavoidable : Bool) (p : Option Nat) :
    ¬ cpc35AOrderValid false unavoidable true p 0 := by
  intro h
  cases h with
  | inl h => exact Bool.noConfusion h.1
  | inr h =>
    cases h with
    | inl h => exact Bool.noConfusion h.2.2.1
    | inr h =>
      cases h with
      | inl h => exact Nat.lt_irrefl 0 h.2.2.2
      | inr h => exact Nat.not_succ_le_zero _ (Nat.le_trans (cpc35A_min_le_floor p) h.2.2)

/-- **s. 35C:** the Government is exempt from costs under s. 35A — a valid costs order against the
Government is necessarily nil, whatever the adjournment circumstances. -/
theorem cpc35C_government_exempt (unavoidable repeatedTendency : Bool) (p : Option Nat)
    (cost : Nat) :
    cpc35AOrderValid true unavoidable repeatedTendency p cost ↔ cost = 0 := by
  constructor
  · intro h
    cases h with
    | inl h => exact h.2
    | inr h =>
      cases h with
      | inl h => exact Bool.noConfusion h.1
      | inr h =>
        cases h with
        | inl h => exact Bool.noConfusion h.1
        | inr h => exact Bool.noConfusion h.1
  · intro h
    exact Or.inl ⟨rfl, h⟩

/-- **s. 35A is "per adjournment":** `n` adjournments each at or above the minimum cost at
least `5000 * n` rupees in total. -/
theorem cpc35A_total_floor (cost : Nat → Nat) (h : ∀ i, cpc35AMinCost ≤ cost i) :
    ∀ n, cpc35AMinCost * n ≤ cpc35ATotal cost n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (cpc35A_total_floor cost h n) (h n)

/-! ### Section 46 — attachment under a precept -/

def cpc46Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 46(2), proviso"
    pdfFile := cpcPdf
    pdfPage := 27
    verbatim := "Provided that no attachment under a precept shall continue for more than two months unless the period of attachment is extended by an order of the Court which passed the decree or unless before the determination of such attachment the decree has been transferred to the Court by which the attachment has been made and the decree-holder has applied for an order for the sale of such property." }

def cpc46PreceptAttachment : Period := ⟨2, .months⟩

/-- s. 46(2) proviso: an attachment made on `attachDay` under a precept still continues on
`today`. -/
abbrev cpc46AttachmentContinues (cal : Calendar) (attachDay today : Nat)
    (extendedByDecreeCourt transferredAndSaleApplied : Bool) : Prop :=
  withinPeriod cal cpc46PreceptAttachment attachDay today ∨
  extendedByDecreeCourt = true ∨ transferredAndSaleApplied = true

/-- **s. 46:** without an extension or a transfer-and-sale application, a precept attachment
ends with the two months. -/
theorem cpc46_lapses_after_two_months (cal : Calendar) (attachDay today : Nat)
    (h : afterExpiry cal cpc46PreceptAttachment attachDay today) :
    ¬ cpc46AttachmentContinues cal attachDay today false false := by
  intro hc
  cases hc with
  | inl hw => exact within_not_after cal _ _ _ hw h
  | inr hc =>
    cases hc with
    | inl he => exact Bool.noConfusion he
    | inr ht => exact Bool.noConfusion ht

/-- **s. 46:** either statutory exception keeps the attachment alive on every later day. -/
theorem cpc46_extension_or_transfer_preserves (cal : Calendar) (attachDay today : Nat) :
    cpc46AttachmentContinues cal attachDay today true false ∧
    cpc46AttachmentContinues cal attachDay today false true :=
  ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

/-! ### Section 48 — limit of time for execution -/

def cpc48_1Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 48(1)"
    pdfFile := cpcPdf
    pdfPage := 27
    verbatim := "Where an application to execute a decree not being a decree granting an injunction has been made, no order for the execution of the same decree shall be made upon any fresh application presented after the expiration of six years from | the date of the decree sought to be executed, or, | where the decree or any subsequent order directs any payment of money or the delivery of any property to be made at a certain date or at recurring periods, the date of the default in making the payment or delivery in respect of which the applicant seeks to execute the decree." }

def cpc48_2Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 48(2)"
    pdfFile := cpcPdf
    pdfPage := 28
    verbatim := "to preclude the Court from ordering the execution of a decree upon an application presented after the expiration of the said term of six years, where the judgment-debtor has, by fraud or force, prevented the execution of the decree at some time within six years immediately before the date of the application | to limit or otherwise affect the operation of article 183 of the First Schedule to the Limitation Act, 1908 (IX of 1908)." }

def cpc48ExecutionPeriod : Period := ⟨6, .years⟩

/-- s. 48(1)(a)/(b): the six years run from the date of the decree, or — where the decree or a
subsequent order directs payment or delivery at a certain date or at recurring periods — from the
date of the default sought to be enforced. -/
def cpc48Anchor (decreeDay : Nat) (performanceAtFixedDate : Bool) (defaultDay : Nat) : Nat :=
  match performanceAtFixedDate with
  | true => defaultDay
  | false => decreeDay

/-- A fresh application to execute a decree. `fraudOrForceDay` matters only when
`fraudOrForce = true`. -/
structure ExecutionApplication where
  injunctionDecree : Bool
  priorApplicationMade : Bool
  article183Decree : Bool
  anchorDay : Nat
  presentedDay : Nat
  fraudOrForce : Bool
  fraudOrForceDay : Nat

/-- s. 48(2)(a): the judgment-debtor by fraud or force prevented execution at some time within
six years immediately before the date of the application. -/
abbrev cpc48FraudSaving (cal : Calendar) (a : ExecutionApplication) : Prop :=
  a.fraudOrForce = true ∧ a.fraudOrForceDay ≤ a.presentedDay ∧
  withinPeriod cal cpc48ExecutionPeriod a.fraudOrForceDay a.presentedDay

/-- s. 48: no order for execution shall be made on this fresh application. -/
abbrev cpc48Barred (cal : Calendar) (a : ExecutionApplication) : Prop :=
  a.injunctionDecree = false ∧ a.priorApplicationMade = true ∧ a.article183Decree = false ∧
  afterExpiry cal cpc48ExecutionPeriod a.anchorDay a.presentedDay ∧ ¬ cpc48FraudSaving cal a

/-- **s. 48(1):** an ordinary decree, already once applied on, cannot be executed on a fresh
application presented after the six years, absent fraud or force. -/
theorem cpc48_barred_after_six_years (cal : Calendar) (a : ExecutionApplication)
    (h1 : a.injunctionDecree = false) (h2 : a.priorApplicationMade = true)
    (h3 : a.article183Decree = false)
    (h4 : afterExpiry cal cpc48ExecutionPeriod a.anchorDay a.presentedDay)
    (h5 : a.fraudOrForce = false) : cpc48Barred cal a :=
  ⟨h1, h2, h3, h4, fun hs => bool_absurd hs.1 h5⟩

/-- **s. 48(1):** a decree granting an injunction is outside the six-year bar altogether. -/
theorem cpc48_injunction_decree_never_barred (cal : Calendar) (a : ExecutionApplication)
    (h : a.injunctionDecree = true) : ¬ cpc48Barred cal a :=
  fun hb => bool_absurd h hb.1

/-- **s. 48(1):** the bar strikes only a FRESH application made after an earlier one. -/
theorem cpc48_first_application_not_barred (cal : Calendar) (a : ExecutionApplication)
    (h : a.priorApplicationMade = false) : ¬ cpc48Barred cal a :=
  fun hb => bool_absurd hb.2.1 h

/-- **s. 48(1):** an application presented within the six years is never barred by s. 48. -/
theorem cpc48_within_six_years_not_barred (cal : Calendar) (a : ExecutionApplication)
    (h : withinPeriod cal cpc48ExecutionPeriod a.anchorDay a.presentedDay) :
    ¬ cpc48Barred cal a :=
  fun hb => within_not_after cal _ _ _ h hb.2.2.2.1

/-- **s. 48(2)(a):** fraud or force within the six years immediately before the application
lifts the bar however old the decree. -/
theorem cpc48_fraud_or_force_saves (cal : Calendar) (a : ExecutionApplication)
    (h : cpc48FraudSaving cal a) : ¬ cpc48Barred cal a :=
  fun hb => hb.2.2.2.2 h

/-- **s. 48(2)(b):** the section does not limit a decree governed by Limitation Act art. 183. -/
theorem cpc48_article183_untouched (cal : Calendar) (a : ExecutionApplication)
    (h : a.article183Decree = true) : ¬ cpc48Barred cal a :=
  fun hb => bool_absurd h hb.2.2.1

/-- **s. 48 bar is permanent:** absent fraud or force, once a fresh application is barred every
later fresh application on the same decree is barred too. -/
theorem cpc48_bar_persists (cal : Calendar) (a : ExecutionApplication) (later : Nat)
    (hf : a.fraudOrForce = false) (hb : cpc48Barred cal a) (hl : a.presentedDay ≤ later) :
    cpc48Barred cal { a with presentedDay := later } :=
  ⟨hb.1, hb.2.1, hb.2.2.1, Nat.lt_of_lt_of_le hb.2.2.2.1 hl, fun hs => bool_absurd hs.1 hf⟩

/-- **s. 48(1)(b):** for a decree directing payment or delivery at a certain date or at recurring
periods the six years run from the default, so an application within six years of that default
is not barred however old the decree itself is. -/
theorem cpc48_default_restarts_six_years (cal : Calendar) (a : ExecutionApplication)
    (decreeDay defaultDay : Nat)
    (h : withinPeriod cal cpc48ExecutionPeriod defaultDay a.presentedDay) :
    ¬ cpc48Barred cal { a with anchorDay := cpc48Anchor decreeDay true defaultDay } :=
  fun hb => within_not_after cal _ _ _ h hb.2.2.2.1

/-! ### Sections 55, 56 and 58 — arrest and detention in the civil prison -/

def cpc55_1Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 55(1)"
    pdfFile := cpcPdf
    pdfPage := 29
    verbatim := "A judgment-debtor may be arrested in execution of a decree at any hour and on any day, and shall, as soon as practicable, be brought before the Court which may make an order for his detention in prison to suffer simple imprisonment for a period not exceeding one year" }

def cpc55_3Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 55(3)"
    pdfFile := cpcPdf
    pdfPage := 30
    verbatim := "A judgment-debtor detained in prison under sub-section (1) shall not, merely by reason of undergoing such imprisonment, be discharged from his liability under the decree, but he shall not be liable to be re-arrested under the decree in execution of which he was so detained in prison." }

def cpc56Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 56"
    pdfFile := cpcPdf
    pdfPage := 30
    verbatim := "Notwithstanding anything in this Part, the Court shall not order the arrest or detention in the | prison of a women in execution of a decree for the payment of money." }

def cpc58Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 58"
    pdfFile := cpcPdf
    pdfPage := 30
    verbatim := "Every person detained in prison in execution of a decree shall be released from such detention, before the expiry of the period of detention, if | the amount mentioned in the warrant for his detention is paid to the officer in charge of the prison | the decree against him is otherwise fully satisfied | the person on whose application he has been detained so requests:" }

def cpc58ProvisoText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 58, proviso"
    pdfFile := cpcPdf
    pdfPage := 31
    verbatim := "Provided that he shall not be released from such detention without the order of the Court." }

/-- s. 55(1): the only numeric ceiling on civil-prison detention printed in the Code. -/
def cpc55MaxDetention : Period := ⟨1, .years⟩

/-- s. 56: detention may be ordered unless the judgment-debtor is a woman and the decree is for
the payment of money. -/
abbrev cpc56DetentionPermitted (woman moneyDecree : Bool) : Prop :=
  ¬ (woman = true ∧ moneyDecree = true)

/-- ss. 55(1) and 56: detention ordered on `orderDay` is still lawful on `today`. Section 55(1)
does not expressly state whether the one-year ceiling runs from the detention order or actual
committal to prison; it is counted here from `orderDay`. -/
abbrev cpc55DetentionLawful (cal : Calendar) (orderDay today : Nat) (woman moneyDecree : Bool) :
    Prop :=
  cpc56DetentionPermitted woman moneyDecree ∧ withinPeriod cal cpc55MaxDetention orderDay today

/-- s. 58 clauses (a)–(c): the three grounds of release before the period expires. -/
inductive ReleaseGround where
  | amountPaid
  | decreeSatisfied
  | decreeHolderRequests
  deriving DecidableEq, Repr

/-- s. 58 with its proviso: early release needs one of the three grounds AND an order of the
Court. -/
abbrev cpc58EarlyRelease (ground : Option ReleaseGround) (courtOrder : Bool) : Prop :=
  ground.isSome = true ∧ courtOrder = true

/-- s. 55(3): detention does not discharge the decretal liability. -/
def cpc55LiabilityAfterDetention (outstanding : Nat) : Nat := outstanding

/-- s. 55(3): no re-arrest under the decree in execution of which he was detained. -/
def cpc55RearrestPermitted (alreadyDetainedUnderDecree : Bool) : Bool :=
  !alreadyDetainedUnderDecree

/-- **s. 55(1):** no detention survives the expiry of one year from the order. -/
theorem cpc55_detention_ends_with_one_year (cal : Calendar) (orderDay today : Nat)
    (woman moneyDecree : Bool) (h : afterExpiry cal cpc55MaxDetention orderDay today) :
    ¬ cpc55DetentionLawful cal orderDay today woman moneyDecree :=
  fun hd => within_not_after cal _ _ _ hd.2 h

/-- **s. 56:** a woman is never detained in execution of a money decree, not even for a day. -/
theorem cpc56_no_detention_of_woman_for_money_decree (cal : Calendar) (orderDay today : Nat) :
    ¬ cpc55DetentionLawful cal orderDay today true true :=
  fun hd => hd.1 ⟨rfl, rfl⟩

/-- **s. 56 is confined to money decrees and to women.** -/
theorem cpc56_scope :
    cpc56DetentionPermitted true false ∧ cpc56DetentionPermitted false true ∧
    cpc56DetentionPermitted false false :=
  ⟨fun h => Bool.noConfusion h.2, fun h => Bool.noConfusion h.1, fun h => Bool.noConfusion h.1⟩

/-- **s. 58 proviso:** no ground, however complete, releases the detenu without an order of the
Court; and an order without a ground is not a s. 58 release. -/
theorem cpc58_release_needs_ground_and_court_order (g : ReleaseGround) :
    ¬ cpc58EarlyRelease (some g) false ∧ ¬ cpc58EarlyRelease none true ∧
    cpc58EarlyRelease (some g) true :=
  ⟨fun h => Bool.noConfusion h.2, fun h => Bool.noConfusion h.1, ⟨rfl, rfl⟩⟩

/-- **s. 55(3):** detention neither discharges the debt nor can it be repeated under the same
decree — so one year is the ceiling for the decree as a whole. -/
theorem cpc55_no_discharge_no_rearrest (outstanding : Nat) :
    cpc55LiabilityAfterDetention outstanding = outstanding ∧
    cpc55RearrestPermitted true = false ∧ cpc55RearrestPermitted false = true :=
  ⟨rfl, rfl, rfl⟩

/-! ### Section 60(1)(i) — attachment of salary -/

def cpc60ChapeauText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 60(1), proviso (opening words)"
    pdfFile := cpcPdf
    pdfPage := 31
    verbatim := "Provided that the following particulars shall not be liable to such attachment or sale, namely:" }

def cpc60SalaryText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 60(1), proviso, clause (i)"
    pdfFile := cpcPdf
    pdfPage := 32
    verbatim := "salary to the extent of the first hundred rupees and one-half of the remainder: | Provided that where such salary is the salary of a | or local authority, and the whole or any part of the portion of such salary liable to attachment has been under attachment, whether continuously or intermittently for a total period of twenty-four months, such portion shall be exempt from attachment until the expiry of a further period of twelve months and, where such attachment has been made in execution of one and the same decree, shall be finally exempt from attachment in execution of that decree" }

/-- Half of `n`, rounded down, by structural recursion (so its lemmas are axiom-free). -/
def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

private theorem half_add_self : ∀ n, half (n + n) = n
  | 0 => rfl
  | n + 1 => by
    have h : n + 1 + (n + 1) = n + n + 2 := congrArg Nat.succ (Nat.succ_add n n)
    rw [h]
    show half (n + n) + 1 = n + 1
    rw [half_add_self n]

private theorem two_half_le : ∀ n, half n + half n ≤ n
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | n + 2 => by
    show half n + 1 + (half n + 1) ≤ n + 2
    have h : half n + 1 + (half n + 1) = half n + half n + 2 :=
      congrArg Nat.succ (Nat.succ_add (half n) (half n))
    rw [h]
    exact Nat.succ_le_succ (Nat.succ_le_succ (two_half_le n))

private theorem le_two_half_succ : ∀ n, n ≤ half n + half n + 1
  | 0 => Nat.zero_le 1
  | 1 => Nat.le_refl 1
  | n + 2 => by
    show n + 2 ≤ half n + 1 + (half n + 1) + 1
    have h : half n + 1 + (half n + 1) = half n + half n + 2 :=
      congrArg Nat.succ (Nat.succ_add (half n) (half n))
    rw [h]
    exact Nat.succ_le_succ (Nat.succ_le_succ (le_two_half_succ n))

private theorem half_le_half_succ : ∀ n, half n ≤ half (n + 1)
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | n + 2 => Nat.succ_le_succ (half_le_half_succ n)

private theorem half_mono {m n : Nat} (h : m ≤ n) : half m ≤ half n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (half_le_half_succ _)

/-- s. 60(1)(i): "the first hundred rupees". -/
def cpc60ExemptFloor : Nat := 100

/-- s. 60(1)(i): the attachable portion of a monthly salary is the other half of the remainder
above the first hundred rupees. Whole rupees; an odd rupee stays with the judgment-debtor. -/
def cpc60Attachable (salary : Nat) : Nat := half (salary - cpc60ExemptFloor)

/-- s. 60(1)(i): the exempt portion — the first hundred rupees and one-half of the remainder. -/
def cpc60Exempt (salary : Nat) : Nat := salary - cpc60Attachable salary

/-- **s. 60(1)(i):** a salary of Rs. 100 or less is wholly exempt. -/
theorem cpc60_first_hundred_wholly_exempt (salary : Nat) (h : salary ≤ cpc60ExemptFloor) :
    cpc60Attachable salary = 0 ∧ cpc60Exempt salary = salary := by
  have h0 : cpc60Attachable salary = 0 := by
    show half (salary - cpc60ExemptFloor) = 0
    rw [sub_eq_zero_of_le' _ _ h]
    rfl
  refine ⟨h0, ?_⟩
  show salary - cpc60Attachable salary = salary
  rw [h0]
  rfl

/-- **s. 60(1)(i), exact split:** on a salary of `100 + 2k` rupees exactly `k` rupees are
attachable and `100 + k` are exempt. -/
theorem cpc60_exact_split (k : Nat) :
    cpc60Attachable (cpc60ExemptFloor + (k + k)) = k ∧
    cpc60Exempt (cpc60ExemptFloor + (k + k)) = cpc60ExemptFloor + k := by
  have h0 : cpc60Attachable (cpc60ExemptFloor + (k + k)) = k := by
    show half (cpc60ExemptFloor + (k + k) - cpc60ExemptFloor) = k
    rw [add_sub_cancel_left', half_add_self]
  refine ⟨h0, ?_⟩
  show cpc60ExemptFloor + (k + k) - cpc60Attachable (cpc60ExemptFloor + (k + k)) = _
  rw [h0, ← Nat.add_assoc, add_sub_cancel_right']

/-- **s. 60(1)(i), general bound:** twice the attachable portion never exceeds the remainder
above Rs. 100, and falls short of it by at most one rupee. -/
theorem cpc60_attachable_is_half_remainder (salary : Nat) :
    cpc60Attachable salary + cpc60Attachable salary ≤ salary - cpc60ExemptFloor ∧
    salary - cpc60ExemptFloor ≤ cpc60Attachable salary + cpc60Attachable salary + 1 :=
  ⟨two_half_le _, le_two_half_succ _⟩

private theorem cpc60_attachable_le_remainder (salary : Nat) :
    cpc60Attachable salary ≤ salary - cpc60ExemptFloor :=
  Nat.le_trans (Nat.le_add_right _ _) (two_half_le _)

/-- **s. 60(1)(i):** the exempt and attachable portions partition the salary. -/
theorem cpc60_partition (salary : Nat) :
    cpc60Exempt salary + cpc60Attachable salary = salary :=
  z_sub_add_cancel (Nat.le_trans (cpc60_attachable_le_remainder salary) (Nat.sub_le _ _))

/-- **s. 60(1)(i):** whoever earns at least Rs. 100 always keeps at least the first hundred. -/
theorem cpc60_keeps_first_hundred (salary : Nat) (h : cpc60ExemptFloor ≤ salary) :
    cpc60ExemptFloor ≤ cpc60Exempt salary := by
  have h1 : cpc60Attachable salary + cpc60ExemptFloor ≤ salary := by
    have h2 := Nat.add_le_add_right (cpc60_attachable_le_remainder salary) cpc60ExemptFloor
    rw [z_sub_add_cancel h] at h2
    exact h2
  have h3 := Nat.sub_le_sub_right h1 (cpc60Attachable salary)
  rw [add_sub_cancel_left'] at h3
  exact h3

/-- **s. 60(1)(i):** a higher salary never has a smaller attachable portion. -/
theorem cpc60_attachable_monotone (s t : Nat) (h : s ≤ t) :
    cpc60Attachable s ≤ cpc60Attachable t :=
  half_mono (Nat.sub_le_sub_right h cpc60ExemptFloor)

/-- Worked figures: Rs. 100 → nothing attachable; Rs. 101 → nothing (odd rupee);
Rs. 102 → Re. 1; Rs. 500 → Rs. 200 attachable and Rs. 300 exempt. -/
theorem cpc60_worked_figures :
    cpc60Attachable 100 = 0 ∧ cpc60Attachable 101 = 0 ∧ cpc60Attachable 102 = 1 ∧
    cpc60Attachable 500 = 200 ∧ cpc60Exempt 500 = 300 := by
  decide +kernel

/-- History of attachment of the attachable portion of a salary. `monthsSinceTotalReached`
counts from the completion of the twenty-four months. `sameDecree = true` means that the
twenty-four months of attachment were all under one and the same decree `D` and the current
attachment is also sought under decree `D`. -/
structure SalaryAttachmentHistory where
  publicServant : Bool
  totalMonthsAttached : Nat
  monthsSinceTotalReached : Nat
  sameDecree : Bool

def cpc60ProvisoThresholdMonths : Nat := 24
def cpc60ProvisoReliefMonths : Nat := 12

/-- s. 60(1)(i) proviso: for a servant of the State, of a railway or of a local authority, after
a total of twenty-four months under attachment the attachable portion is exempt for a further
twelve months, and finally exempt as against the same decree (when `h.sameDecree = true`, meaning
the twenty-four months were all under decree `D` and the current attachment is also under decree
`D`). -/
abbrev cpc60ProvisoExempt (h : SalaryAttachmentHistory) : Prop :=
  h.publicServant = true ∧ cpc60ProvisoThresholdMonths ≤ h.totalMonthsAttached ∧
  (h.sameDecree = true ∨ h.monthsSinceTotalReached < cpc60ProvisoReliefMonths)

/-- The portion of the salary attachable now, proviso included. Here `h.sameDecree = true` means
that the 24 months were all under decree `D` and the current attachment is also under decree `D`
(tracking "where such attachment has been made in execution of one and the same decree, shall be
finally exempt from attachment in execution of that decree"). -/
def cpc60AttachableNow (h : SalaryAttachmentHistory) (salary : Nat) : Nat :=
  if cpc60ProvisoExempt h then 0 else cpc60Attachable salary

/-- **s. 60(1)(i) proviso, same decree:** after twenty-four months the salary is FINALLY exempt
in execution of that decree — no lapse of time revives the attachment. -/
theorem cpc60_same_decree_finally_exempt (h : SalaryAttachmentHistory) (salary : Nat)
    (hp : h.publicServant = true) (ht : cpc60ProvisoThresholdMonths ≤ h.totalMonthsAttached)
    (hs : h.sameDecree = true) (later : Nat) :
    cpc60AttachableNow { h with monthsSinceTotalReached := later } salary = 0 :=
  if_pos ⟨hp, ht, Or.inl hs⟩

/-- **s. 60(1)(i) proviso, another decree:** the relief lasts exactly twelve further months. -/
theorem cpc60_other_decree_twelve_month_relief (h : SalaryAttachmentHistory)
    (hp : h.publicServant = true) (ht : cpc60ProvisoThresholdMonths ≤ h.totalMonthsAttached)
    (hs : h.sameDecree = false) :
    cpc60ProvisoExempt h ↔ h.monthsSinceTotalReached < cpc60ProvisoReliefMonths := by
  constructor
  · intro he
    cases he.2.2 with
    | inl h1 => exact bool_absurd h1 hs
    | inr h2 => exact h2
  · intro hm
    exact ⟨hp, ht, Or.inr hm⟩

/-- **s. 60(1)(i) proviso is confined to public servants and to twenty-four months:** otherwise
the ordinary half-of-the-remainder rule applies unchanged. -/
theorem cpc60_proviso_scope (h : SalaryAttachmentHistory) (salary : Nat)
    (hn : h.publicServant = false ∨ h.totalMonthsAttached < cpc60ProvisoThresholdMonths) :
    cpc60AttachableNow h salary = cpc60Attachable salary := by
  have hne : ¬ cpc60ProvisoExempt h := by
    intro he
    cases hn with
    | inl hp => exact bool_absurd he.1 hp
    | inr hlt => exact Nat.not_le_of_gt hlt he.2.1
  exact if_neg hne

/-! ### Section 74 — resistance to execution -/

def cpc74Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 74(1)"
    pdfFile := cpcPdf
    pdfPage := 37
    verbatim := "order the judgment-debtor or such other person to undergo simple imprisonment for a term which may extend to thirty days" }

/-- s. 74(1): simple imprisonment for resisting or obstructing possession without just cause. -/
def cpc74MaxImprisonmentDays : Nat := 30

abbrev cpc74TermValid (days : Nat) : Prop := days ≤ cpc74MaxImprisonmentDays

/-- **s. 74(1):** thirty days is permitted, thirty-one is not. -/
theorem cpc74_thirty_day_ceiling : cpc74TermValid 30 ∧ ¬ cpc74TermValid 31 := by
  decide

/-! ### Section 80 — notice of suit against the Government or a public officer -/

def cpc80_1Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 80(1)"
    pdfFile := cpcPdf
    pdfPage := 39
    verbatim := "A suit may be instituted against the Government or against a Public officer, in respect of any act purporting to be done by such public officer in his official capacity, after the expiration of two months next after notice in writing has been delivered to or left at the office of," }

def cpc80_2Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 80(2) and proviso"
    pdfFile := cpcPdf
    pdfPage := 39
    verbatim := "Where any such suit is instituted without delivering or leaving such notice as aforesaid or before the expiration of the said period of two months or where the plaint does not contain a statement that such notice has been so delivered or left, the plaintiff shall not be entitled to any costs if settlement as regards the subject-matter of the suit is reached or the Government or the public officer concedes the plaintiff's claim, within the period of two months from the date of the institution of the suit : | Provided that in a suit instituted without such notice, the Court shall allow not less than three months to the Government to submit its written statement." }

def cpc80NoticePeriod : Period := ⟨2, .months⟩
def cpc80CostsWindow : Period := ⟨2, .months⟩
def cpc80WrittenStatementMinimum : Period := ⟨3, .months⟩

/-- A suit against the Government or a public officer for an official act. `noticeDay` matters
only when `noticeDelivered = true`. -/
structure GovernmentSuit where
  noticeDelivered : Bool
  noticeDay : Nat
  institutedDay : Nat
  plaintStatesNotice : Bool

/-- s. 80(1): the suit was instituted after the expiration of two months next after written
notice, and the plaint says so. -/
abbrev cpc80Compliant (cal : Calendar) (s : GovernmentSuit) : Prop :=
  s.noticeDelivered = true ∧ afterExpiry cal cpc80NoticePeriod s.noticeDay s.institutedDay ∧
  s.plaintStatesNotice = true

/-- s. 80(2): the plaintiff "shall not be entitled to any costs" — a non-compliant suit that is
settled or conceded within two months from its institution. -/
abbrev cpc80CostsDenied (cal : Calendar) (s : GovernmentSuit) (settledOrConceded : Bool)
    (resolutionDay : Nat) : Prop :=
  ¬ cpc80Compliant cal s ∧ settledOrConceded = true ∧
  withinPeriod cal cpc80CostsWindow s.institutedDay resolutionDay

/-- s. 80(2) proviso: the minimum time the Court must allow the Government for its written
statement; `none` = the proviso does not apply. -/
def cpc80WrittenStatementFloor (s : GovernmentSuit) : Option Period :=
  match s.noticeDelivered with
  | false => some cpc80WrittenStatementMinimum
  | true => none

/-- **s. 80:** a compliant plaintiff never loses costs under sub-section (2). -/
theorem cpc80_compliant_keeps_costs (cal : Calendar) (s : GovernmentSuit) (settled : Bool)
    (resolutionDay : Nat) (h : cpc80Compliant cal s) :
    ¬ cpc80CostsDenied cal s settled resolutionDay :=
  fun hd => hd.1 h

/-- **s. 80(1):** notice alone is not enough — a suit instituted while the two months are still
running is non-compliant. -/
theorem cpc80_premature_suit_not_compliant (cal : Calendar) (s : GovernmentSuit)
    (h : withinPeriod cal cpc80NoticePeriod s.noticeDay s.institutedDay) :
    ¬ cpc80Compliant cal s :=
  fun hc => within_not_after cal _ _ _ h hc.2.1

/-- **s. 80(2):** a non-compliant suit settled or conceded within two months of its institution
carries no costs. -/
theorem cpc80_early_settlement_no_costs (cal : Calendar) (s : GovernmentSuit)
    (resolutionDay : Nat) (hn : ¬ cpc80Compliant cal s)
    (hw : withinPeriod cal cpc80CostsWindow s.institutedDay resolutionDay) :
    cpc80CostsDenied cal s true resolutionDay :=
  ⟨hn, rfl, hw⟩

/-- **s. 80(2) is time-limited:** if the Government holds out beyond two months from the
institution of the suit, even a non-compliant plaintiff keeps the entitlement to costs. -/
theorem cpc80_late_settlement_keeps_costs (cal : Calendar) (s : GovernmentSuit) (settled : Bool)
    (resolutionDay : Nat)
    (h : afterExpiry cal cpc80CostsWindow s.institutedDay resolutionDay) :
    ¬ cpc80CostsDenied cal s settled resolutionDay :=
  fun hd => within_not_after cal _ _ _ hd.2.2 h

/-- **s. 80(2) proviso:** not less than three months for the written statement exactly when the
suit was instituted without notice. -/
theorem cpc80_written_statement_floor (s : GovernmentSuit) :
    (s.noticeDelivered = false → cpc80WrittenStatementFloor s = some ⟨3, .months⟩) ∧
    (s.noticeDelivered = true → cpc80WrittenStatementFloor s = none) := by
  constructor
  · intro h
    show (match s.noticeDelivered with
      | false => some cpc80WrittenStatementMinimum
      | true => none) = _
    rw [h]
    rfl
  · intro h
    show (match s.noticeDelivered with
      | false => some cpc80WrittenStatementMinimum
      | true => none) = _
    rw [h]

/-! ### Section 82 — execution of a decree against the Government -/

def cpc82Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 82(2)"
    pdfFile := cpcPdf
    pdfPage := 39
    verbatim := "Execution shall not be issued on any such decree unless it remains unsatisfied for the period of three months computed from the date of such report." }

def cpc82WaitingPeriod : Period := ⟨3, .months⟩

/-- s. 82(2): execution may issue only once the decree has remained unsatisfied for the whole
three months computed from the date of the Court's report. Boundary choice: modeled with
`afterExpiry` (strict `<`), so the expiry day `cal.expiry .months 3 reportDay` itself remains
within the protected three-month waiting period and execution may issue only on a strictly later
day (as opposed to `periodRun` `≤`, which would permit execution on the expiry day itself). -/
abbrev cpc82ExecutionMayIssue (cal : Calendar) (reportDay today : Nat) (satisfied : Bool) : Prop :=
  satisfied = false ∧ afterExpiry cal cpc82WaitingPeriod reportDay today

/-- **s. 82(2):** no execution while the three months are running, and none at any time on a
satisfied decree. -/
theorem cpc82_no_execution_within_three_months (cal : Calendar) (reportDay today : Nat)
    (satisfied : Bool) (h : withinPeriod cal cpc82WaitingPeriod reportDay today) :
    ¬ cpc82ExecutionMayIssue cal reportDay today satisfied ∧
    ¬ cpc82ExecutionMayIssue cal reportDay today true :=
  ⟨fun he => within_not_after cal _ _ _ h he.2, fun he => Bool.noConfusion he.1⟩

/-! ### Section 95 — compensation for arrest, attachment or injunction on insufficient grounds -/

def cpc95Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 95(1)"
    pdfFile := cpcPdf
    pdfPage := 44
    verbatim := "the defendant may apply to the Court and the Court may, upon such application, award against the plaintiff by its order such amount, not exceeding ten thousand rupees, as it deems a reasonable compensation to the defendant for the expense or injury caused to him : | Provided that a Court shall not award, under this section, an amount exceeding the limits of its pecuniary jurisdiction." }

/-- s. 95(1): "not exceeding ten thousand rupees". -/
def cpc95Ceiling : Nat := 10000

abbrev cpc95AwardValid (award pecuniaryLimit : Nat) : Prop :=
  award ≤ cpc95Ceiling ∧ award ≤ pecuniaryLimit

/-- The largest award a Court of the given pecuniary jurisdiction can make under s. 95. -/
def cpc95MaxAward (pecuniaryLimit : Nat) : Nat := min cpc95Ceiling pecuniaryLimit

/-- **s. 95:** an award is valid exactly when it does not exceed the lesser of Rs. 10,000 and the
Court's pecuniary jurisdiction. -/
theorem cpc95_valid_iff_le_max (award limit : Nat) :
    cpc95AwardValid award limit ↔ award ≤ cpc95MaxAward limit := by
  constructor
  · intro h
    show award ≤ min cpc95Ceiling limit
    rw [Nat.min_def]
    by_cases hc : cpc95Ceiling ≤ limit
    · rw [if_pos hc]; exact h.1
    · rw [if_neg hc]; exact h.2
  · intro h
    exact ⟨Nat.le_trans h (z_min_le_left _ _), Nat.le_trans h (z_min_le_right _ _)⟩

/-- **s. 95:** no Court, whatever its jurisdiction, can award more than Rs. 10,000. -/
theorem cpc95_never_exceeds_ten_thousand (award limit : Nat) (h : cpc95AwardValid award limit) :
    award ≤ 10000 :=
  h.1

/-! ### Section 115 — revision -/

def cpc115Text : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 115(1) and second proviso"
    pdfFile := cpcPdf
    pdfPage := 48
    verbatim := "A High Court may call for the record of any case which has been decided by any Court subordinate to that High Court and in which no appeal lies thereto | Provided further that such application shall be made within ninety days of the decision of the subordinate Court which shall provide a copy of such decision within three days thereof and the High Court shall dispose of such application within six months." }

def cpc115FilingDays : Nat := 90
def cpc115CopyDays : Nat := 3
def cpc115DisposalPeriod : Period := ⟨6, .months⟩

/-- s. 115(1): revision lies only in a case "in which no appeal lies", on a jurisdictional
ground of clauses (a)–(c). -/
abbrev cpc115RevisionCompetent (appealLies jurisdictionalGround : Bool) : Prop :=
  appealLies = false ∧ jurisdictionalGround = true

abbrev cpc115ApplicationInTime (decisionDay filedDay : Nat) : Prop :=
  filedDay ≤ decisionDay + cpc115FilingDays

abbrev cpc115CopyInTime (decisionDay copyDay : Nat) : Prop :=
  copyDay ≤ decisionDay + cpc115CopyDays

/-- s. 115(1), second proviso: the High Court disposes of the revision application within six
months. The proviso names no explicit starting point; the period is counted here from `filedDay`
(the day the application is filed). -/
abbrev cpc115DisposalInTime (cal : Calendar) (filedDay disposedDay : Nat) : Prop :=
  withinPeriod cal cpc115DisposalPeriod filedDay disposedDay

/-- **s. 115:** the ninetieth day after the decision is in time; the ninety-first is not. -/
theorem cpc115_ninety_day_boundary (d : Nat) :
    cpc115ApplicationInTime d (d + 90) ∧ ¬ cpc115ApplicationInTime d (d + 91) :=
  ⟨Nat.le_refl _, Nat.not_succ_le_self _⟩

/-- **s. 115, copy clock inside the filing clock:** if the subordinate Court supplies its copy
in time, an applicant who files within eighty-seven days of receiving it is always in time. -/
theorem cpc115_copy_leaves_eighty_seven_days (d copyDay filedDay : Nat)
    (hc : cpc115CopyInTime d copyDay) (hf : filedDay ≤ copyDay + 87) :
    cpc115ApplicationInTime d filedDay :=
  Nat.le_trans hf (Nat.add_le_add_right hc 87)

/-- **s. 115(1):** where an appeal lies there is no revision, whatever the ground. -/
theorem cpc115_no_revision_where_appeal_lies (ground : Bool) :
    ¬ cpc115RevisionCompetent true ground :=
  fun h => Bool.noConfusion h.1

/-! ### Section 135A — members of legislative bodies -/

def cpc135AText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 135A(1)"
    pdfFile := cpcPdf
    pdfPage := 53
    verbatim := "No person shall be liable to arrest or detention in prison under civil process | during the continuance of any meeting of such committee" }

def cpc135AMarginText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "Section 135A(1), closing words"
    pdfFile := cpcPdf
    pdfPage := 54
    verbatim := "and during the fourteen days before and after such meeting or sitting." }

def cpc135AMarginDays : Nat := 14

/-- s. 135A(1): a member is exempt on `day` during the meeting `[meetingStart, meetingEnd]` and
during the fourteen days before and after it. -/
abbrev cpc135AExempt (member : Bool) (meetingStart meetingEnd day : Nat) : Prop :=
  member = true ∧ meetingStart ≤ day + cpc135AMarginDays ∧ day ≤ meetingEnd + cpc135AMarginDays

/-- **s. 135A:** exemption throughout the meeting itself. -/
theorem cpc135A_during_meeting (s e d : Nat) (h1 : s ≤ d) (h2 : d ≤ e) :
    cpc135AExempt true s e d :=
  ⟨rfl, Nat.le_trans h1 (Nat.le_add_right _ _), Nat.le_trans h2 (Nat.le_add_right _ _)⟩

/-- **s. 135A, trailing margin:** the fourteenth day after the meeting is protected; the
fifteenth is not. -/
theorem cpc135A_after_boundary (s e : Nat) (h : s ≤ e) :
    cpc135AExempt true s e (e + 14) ∧ ¬ cpc135AExempt true s e (e + 15) :=
  ⟨⟨rfl, Nat.le_trans h (Nat.le_add_right e (14 + 14)), Nat.le_refl _⟩,
   fun hx => Nat.not_succ_le_self _ hx.2.2⟩

/-- **s. 135A, leading margin:** a meeting starting fourteen days from `d` already protects day
`d`; one starting fifteen days away does not yet. -/
theorem cpc135A_before_boundary (d e : Nat) (h : d ≤ e) :
    cpc135AExempt true (d + 14) e d ∧ ¬ cpc135AExempt true (d + 15) e d :=
  ⟨⟨rfl, Nat.le_refl _, Nat.le_trans h (Nat.le_add_right _ _)⟩,
   fun hx => Nat.not_succ_le_self _ hx.2.1⟩

/-- **s. 135A:** a non-member has no exemption on any day. -/
theorem cpc135A_members_only (s e d : Nat) : ¬ cpc135AExempt false s e d :=
  fun h => Bool.noConfusion h.1

/-- **CPC — every figure formalized above, exactly as printed.** -/
theorem cpc_exact_figures :
    cpc35AMinCost = 5000 ∧ cpc46PreceptAttachment = ⟨2, .months⟩ ∧
    cpc48ExecutionPeriod = ⟨6, .years⟩ ∧ cpc55MaxDetention = ⟨1, .years⟩ ∧
    cpc60ExemptFloor = 100 ∧ cpc60ProvisoThresholdMonths = 24 ∧ cpc60ProvisoReliefMonths = 12 ∧
    cpc74MaxImprisonmentDays = 30 ∧ cpc80NoticePeriod = ⟨2, .months⟩ ∧
    cpc80CostsWindow = ⟨2, .months⟩ ∧ cpc80WrittenStatementMinimum = ⟨3, .months⟩ ∧
    cpc82WaitingPeriod = ⟨3, .months⟩ ∧ cpc95Ceiling = 10000 ∧ cpc115FilingDays = 90 ∧
    cpc115CopyDays = 3 ∧ cpc115DisposalPeriod = ⟨6, .months⟩ ∧ cpc135AMarginDays = 14 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part II. Specific Relief Act, 1877 -/

/-! ### Section 9 — suit by a person dispossessed of immoveable property -/

def sra9Text : StatutoryText :=
  { act := "Specific Relief Act, 1877 (I of 1877)"
    citation := "Section 9, first paragraph"
    pdfFile := sraPdf
    pdfPage := 7
    verbatim := "If any person is dispossessed without his consent of immoveable property otherwise than in due course of law, he or any person claiming through him may, by suit | recover possession thereof, notwithstanding any other title that may be set up in such suit." }

def sra9RepealNoteText : StatutoryText :=
  { act := "Specific Relief Act, 1877 (I of 1877)"
    citation := "Section 9, official footnote 4 (words repealed in 1891)"
    pdfFile := sraPdf
    pdfPage := 7
    verbatim := "The words “instituted within six months from the date of the dispossession” rep. by the Repealing and Amending Act, 1891 (12 of 1891)" }

def limArt3Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "First Schedule, First Division, Article 3"
    pdfFile := limPdf
    pdfPage := 14
    verbatim := "Under the Specific Relief Act, 1877 (I of 1877), section 9, to recover possession of immoveable property. | Six months. | When the dispossession occurs." }

def sra9FinalityText : StatutoryText :=
  { act := "Specific Relief Act, 1877 (I of 1877)"
    citation := "Section 9, second to fourth paragraphs"
    pdfFile := sraPdf
    pdfPage := 8
    verbatim := "Nothing in this section shall bar any person from suing to establish his title to such property and to recover possession thereof. | No suit under this section shall be brought against | or any Provincial Government | No appeal shall lie from any order or decree passed in any suit instituted under this section, nor shall any review of any such order or decree be allowed." }

/-- A suit under s. 9. `defendantSetsUpTitle` is recorded only to show it is irrelevant. -/
structure PossessionSuit where
  immoveableProperty : Bool
  dispossessedWithoutConsent : Bool
  inDueCourseOfLaw : Bool
  defendantIsGovernment : Bool
  defendantSetsUpTitle : Bool

/-- s. 9: the summary possessory suit is available. -/
abbrev sra9Maintainable (s : PossessionSuit) : Prop :=
  s.immoveableProperty = true ∧ s.dispossessedWithoutConsent = true ∧
  s.inDueCourseOfLaw = false ∧ s.defendantIsGovernment = false

/-- What may follow an order or decree in a s. 9 suit. -/
inductive PostDecreeStep where
  | appeal
  | review
  | titleSuit
  deriving DecidableEq, Repr

/-- s. 9, paragraphs 2 and 4: no appeal, no review; a suit on title stays open. -/
def sra9StepAvailable : PostDecreeStep → Bool
  | .appeal => false
  | .review => false
  | .titleSuit => true

/-- The time limit in the operative text of s. 9 as printed: there is none inline (the governing
six-month limitation period is carried in Limitation Act, 1908, First Schedule, Article 3). -/
def sra9OperativeClock : Option Period := none

/-- The words repealed from s. 9 in 1891, recorded in footnote 4: "within six months". -/
def sra9RepealedClock : Period := ⟨6, .months⟩

/-- Limitation Act, 1908, First Schedule, Article 3: the six-month limitation period governing a
suit under Specific Relief Act s. 9, running from when the dispossession occurs. -/
def sra9LimitationArt3Period : Period := ⟨6, .months⟩

/-- **s. 9, "notwithstanding any other title":** whether the defendant sets up title makes no
difference to the plaintiff's right to recover possession. -/
theorem sra9_title_is_no_answer (s : PossessionSuit) (t : Bool) :
    sra9Maintainable { s with defendantSetsUpTitle := t } ↔ sra9Maintainable s :=
  Iff.rfl

/-- **s. 9:** the summary suit never lies against the Federal or a Provincial Government. -/
theorem sra9_no_suit_against_government (s : PossessionSuit)
    (h : s.defendantIsGovernment = true) : ¬ sra9Maintainable s :=
  fun hm => bool_absurd h hm.2.2.2

/-- **s. 9:** a dispossession in due course of law is outside the section. -/
theorem sra9_due_course_of_law_excluded (s : PossessionSuit)
    (h : s.inDueCourseOfLaw = true) : ¬ sra9Maintainable s :=
  fun hm => bool_absurd h hm.2.2.1

/-- **s. 9 finality:** neither appeal nor review, without exception in the text; the loser's
remedy is a suit on title. -/
theorem sra9_no_appeal_no_review :
    sra9StepAvailable .appeal = false ∧ sra9StepAvailable .review = false ∧
    sra9StepAvailable .titleSuit = true :=
  ⟨rfl, rfl, rfl⟩

/-- **s. 9 carries no inline clock of its own, because Limitation Act Art. 3 supplies it:** the
six-month words in s. 9 stand repealed, while Article 3 of the First Schedule to the Limitation
Act, 1908 prescribes six months from when the dispossession occurs. -/
theorem sra9_six_month_words_repealed :
    sra9OperativeClock = none ∧ sra9RepealedClock = ⟨6, .months⟩ ∧
    sra9LimitationArt3Period = ⟨6, .months⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- **Specific Relief Act s. 9 meets CPC s. 115:** because no appeal lies from a s. 9 decree, the
"no appeal lies" precondition of revision is always met, and revision turns on the
jurisdictional ground alone. -/
theorem sra9_decree_revisable_under_cpc115 (jurisdictionalGround : Bool) :
    cpc115RevisionCompetent (sra9StepAvailable .appeal) jurisdictionalGround ↔
      jurisdictionalGround = true :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-! ### Section 21(g) — continuous duty longer than three years -/

def sra21gText : StatutoryText :=
  { act := "Specific Relief Act, 1877 (I of 1877)"
    citation := "Section 21, clause (g)"
    pdfFile := sraPdf
    pdfPage := 14
    verbatim := "The following contracts cannot be specifically enforced: | a contract the performance of which involves the performance of a continuous duty extending over a longer period than three years from its date" }

def sra21gMaxContinuousDuty : Period := ⟨3, .years⟩

/-- s. 21(g): the contract, dated `contractDay`, involves a continuous duty running to
`dutyEndDay`, a longer period than three years from its date. -/
abbrev sra21gNotEnforceable (cal : Calendar) (contractDay dutyEndDay : Nat) : Prop :=
  afterExpiry cal sra21gMaxContinuousDuty contractDay dutyEndDay

/-- **s. 21(g):** a continuous duty of exactly three years is not caught ("longer ... than"),
and a duty that is caught stays caught if it runs longer still. -/
theorem sra21g_three_year_boundary (cal : Calendar) (contractDay : Nat) :
    ¬ sra21gNotEnforceable cal contractDay (cal.expiry .years 3 contractDay) ∧
    ∀ e f, sra21gNotEnforceable cal contractDay e → e ≤ f →
      sra21gNotEnforceable cal contractDay f :=
  ⟨Nat.lt_irrefl _, fun _ _ h hef => Nat.lt_of_lt_of_le h hef⟩

/-! ### Section 42 — declaratory decrees -/

def sra42Text : StatutoryText :=
  { act := "Specific Relief Act, 1877 (I of 1877)"
    citation := "Section 42(1) proviso and (2)"
    pdfFile := sraPdf
    pdfPage := 28
    verbatim := "Provided that no Court shall make any such declaration where the plaintiff, being able to seek further relief than a mere declaration of title, omits to do so. | Notwithstanding anything contained in any other law for the time being in force, a suit filed under sub-section (1) shall be decided by the Court within six months and the appellate court shall decide the appeal not later than ninety days, as the case may be." }

def sra42TrialPeriod : Period := ⟨6, .months⟩
def sra42AppealDecisionDays : Nat := 90

/-- s. 42(1) with its proviso. -/
abbrev sra42DeclarationPermitted (entitled ableToSeekFurtherRelief soughtFurtherRelief : Bool) :
    Prop :=
  entitled = true ∧ ¬ (ableToSeekFurtherRelief = true ∧ soughtFurtherRelief = false)

/-- s. 42(2): the suit is decided within six months. The sub-section names no explicit starting
point; the period is counted here from `filedDay` (the day the suit is filed). -/
abbrev sra42SuitDecidedInTime (cal : Calendar) (filedDay decidedDay : Nat) : Prop :=
  withinPeriod cal sra42TrialPeriod filedDay decidedDay

/-- s. 42(2): the appeal is decided not later than ninety days. The sub-section names no starting
point; the days are counted here from the day the appeal is filed. -/
abbrev sra42AppealDecidedInTime (appealFiledDay decidedDay : Nat) : Prop :=
  decidedDay ≤ appealFiledDay + sra42AppealDecisionDays

/-- **s. 42(1) proviso:** a plaintiff able to seek further relief who omits it gets no
declaration; one who cannot seek more may have a bare declaration. -/
theorem sra42_proviso (entitled : Bool) :
    ¬ sra42DeclarationPermitted entitled true false ∧
    (sra42DeclarationPermitted entitled false false ↔ entitled = true) ∧
    (sra42DeclarationPermitted entitled true true ↔ entitled = true) :=
  ⟨fun h => h.2 ⟨rfl, rfl⟩,
   ⟨fun h => h.1, fun h => ⟨h, fun hx => Bool.noConfusion hx.1⟩⟩,
   ⟨fun h => h.1, fun h => ⟨h, fun hx => Bool.noConfusion hx.2⟩⟩⟩

/-- **s. 42(2):** six months for the suit and ninety days for the appeal, with the ninety-day
boundary exact. -/
theorem sra42_clocks (a : Nat) :
    sra42TrialPeriod = ⟨6, .months⟩ ∧ sra42AppealDecidedInTime a (a + 90) ∧
    ¬ sra42AppealDecidedInTime a (a + 91) :=
  ⟨rfl, Nat.le_refl _, Nat.not_succ_le_self _⟩

/-! ## Part III. Qanun-e-Shahadat, 1984 -/

/-! ### Article 17(2) — number of witnesses and attestation -/

def qso17ChapeauText : StatutoryText :=
  { act := "Qanun-e-Shahadat, 1984 (P.O. No. 10 of 1984)"
    citation := "Article 17(2), opening words"
    pdfFile := qsoPdf
    pdfPage := 15
    verbatim := "Unless otherwise provided in any law relating to the enforcement of Hudood or any other special law," }

def qso17Text : StatutoryText :=
  { act := "Qanun-e-Shahadat, 1984 (P.O. No. 10 of 1984)"
    citation := "Article 17(2)(a) and (b)"
    pdfFile := qsoPdf
    pdfPage := 16
    verbatim := "in matters pertaining to financial or future obligations, if reduced to writing, the instrument shall be attested by two men, or one man and two women, so that one may remind the other, if necessary, and evidence shall be led accordingly | in all other matters, the Court may accept, or act on, the testimony of one man or one woman or such other evidence as the circumstances of the case may warrant." }

/-- Art. 17(2)(a): an instrument on a financial or future obligation is attested by two men, or
by one man and two women. -/
abbrev qso17AttestationSufficient (men women : Nat) : Prop :=
  2 ≤ men ∨ (1 ≤ men ∧ 2 ≤ women)

/-- Art. 17(2)(b): in all other matters the testimony of one man or one woman may be acted on. -/
abbrev qso17OtherMattersSufficient (men women : Nat) : Prop :=
  1 ≤ men ∨ 1 ≤ women

/-- Art. 17(2) applies "unless otherwise provided" in a Hudood law or any other special law. -/
abbrev qso17RuleApplies (specialLawProvidesOtherwise : Bool) : Prop :=
  specialLawProvidesOtherwise = false

/-- **Art. 17(2)(a):** the two statutory combinations suffice; one man with one woman does not. -/
theorem qso17_statutory_combinations :
    qso17AttestationSufficient 2 0 ∧ qso17AttestationSufficient 1 2 ∧
    ¬ qso17AttestationSufficient 1 1 := by
  decide

/-- **Art. 17(2)(a):** without a man among the attesters no number of women suffices. -/
theorem qso17_no_man_never_sufficient (women : Nat) : ¬ qso17AttestationSufficient 0 women := by
  intro h
  cases h with
  | inl h2 => exact Nat.not_succ_le_zero _ h2
  | inr h1 => exact Nat.not_succ_le_zero _ h1.1

/-- **Art. 17(2)(a):** every sufficient attestation has at least two attesters, and with exactly
two attesters both must be men. -/
theorem qso17_at_least_two_attesters (men women : Nat)
    (h : qso17AttestationSufficient men women) :
    2 ≤ men + women ∧ (men + women = 2 → men = 2 ∧ women = 0) := by
  cases h with
  | inl h2 =>
    refine ⟨Nat.le_trans h2 (Nat.le_add_right _ _), ?_⟩
    intro heq
    have hle : men ≤ 2 := by
      have h3 : men ≤ men + women := Nat.le_add_right _ _
      rw [heq] at h3
      exact h3
    have hm : men = 2 := Nat.le_antisymm hle h2
    refine ⟨hm, ?_⟩
    rw [hm] at heq
    exact z_add_left_cancel (a := 2) (c := 0) heq
  | inr h12 =>
    have h3 : 3 ≤ men + women := Nat.add_le_add h12.1 h12.2
    refine ⟨Nat.le_of_succ_le h3, ?_⟩
    intro heq
    rw [heq] at h3
    exact absurd h3 (by decide)

/-- **Art. 17(2)(a):** adding attesters never spoils a sufficient attestation. -/
theorem qso17_monotone (m w m' w' : Nat) (hm : m ≤ m') (hw : w ≤ w')
    (h : qso17AttestationSufficient m w) : qso17AttestationSufficient m' w' := by
  cases h with
  | inl h2 => exact Or.inl (Nat.le_trans h2 hm)
  | inr h12 => exact Or.inr ⟨Nat.le_trans h12.1 hm, Nat.le_trans h12.2 hw⟩

/-- **Art. 17(2)(a) is stricter than (b):** an attestation good for a financial obligation always
meets the one-witness standard of all other matters, but one woman, enough under (b), is
not enough under (a). -/
theorem qso17_financial_stricter_than_other (men women : Nat) :
    (qso17AttestationSufficient men women → qso17OtherMattersSufficient men women) ∧
    qso17OtherMattersSufficient 0 1 ∧ ¬ qso17AttestationSufficient 0 1 := by
  refine ⟨?_, Or.inr (Nat.le_refl 1), qso17_no_man_never_sufficient 1⟩
  intro h
  cases h with
  | inl h2 => exact Or.inl (Nat.le_of_succ_le h2)
  | inr h12 => exact Or.inl h12.1

/-! ### Article 79 — proof of execution of a document required by law to be attested -/

def qso79Text : StatutoryText :=
  { act := "Qanun-e-Shahadat, 1984 (P.O. No. 10 of 1984)"
    citation := "Article 79"
    pdfFile := qsoPdf
    pdfPage := 42
    verbatim := "If a document is required by law to be attested, it shall not be used as evidence until two attesting witnesses at least have been called for the purpose of proving its execution, if there be two attesting witnesses alive, and subject to the process of the Court and capable of given evidence: | Provided that it shall not be necessary to call an attesting witness in proof of the execution of any document, not being a will, which has been registered in accordance with the provisions of the Registration Act, 1908 (XVI of 1908), unless its execution by the person by whom it purports to have been executed is specifically denied." }

/-- Art. 79 proviso: a registered document, not being a will, whose execution is not
specifically denied. -/
abbrev qso79ProvisoApplies (isWill registered executionSpecificallyDenied : Bool) : Prop :=
  isWill = false ∧ registered = true ∧ executionSpecificallyDenied = false

/-- Art. 79: the bar on using the attested document as evidence is lifted. `available` counts
the attesting witnesses alive, subject to the process of the Court and capable of giving
evidence; the article imposes its two-witness condition only "if there be two" such witnesses
(Arts. 80–82 govern the other cases). -/
abbrev qso79BarLifted (available called : Nat) (isWill registered denied : Bool) : Prop :=
  qso79ProvisoApplies isWill registered denied ∨ available < 2 ∨ 2 ≤ called

/-- **Art. 79:** with two attesting witnesses available, a will can be used only after two of
them have been called — registration does not help a will. -/
theorem qso79_will_needs_two_witnesses (available called : Nat) (registered denied : Bool)
    (ha : 2 ≤ available) :
    qso79BarLifted available called true registered denied ↔ 2 ≤ called := by
  constructor
  · intro h
    cases h with
    | inl hp => exact Bool.noConfusion hp.1
    | inr h =>
      cases h with
      | inl hlt => exact absurd ha (Nat.not_le_of_gt hlt)
      | inr hc => exact hc
  · intro h
    exact Or.inr (Or.inr h)

/-- **Art. 79:** calling one attesting witness when two are available is never enough outside
the proviso. -/
theorem qso79_one_witness_insufficient (available : Nat) (isWill registered denied : Bool)
    (ha : 2 ≤ available) (hp : ¬ qso79ProvisoApplies isWill registered denied) :
    ¬ qso79BarLifted available 1 isWill registered denied := by
  intro h
  cases h with
  | inl h1 => exact hp h1
  | inr h =>
    cases h with
    | inl hlt => exact absurd ha (Nat.not_le_of_gt hlt)
    | inr hc => exact absurd hc (by decide)

/-- **Art. 79 proviso:** a registered non-will whose execution is not specifically denied needs
no attesting witness at all; a specific denial restores the two-witness rule. -/
theorem qso79_registered_document_proviso (available : Nat) (ha : 2 ≤ available) :
    qso79BarLifted available 0 false true false ∧
    ¬ qso79BarLifted available 0 false true true := by
  refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
  intro h
  cases h with
  | inl hp => exact Bool.noConfusion hp.2.2
  | inr h =>
    cases h with
    | inl hlt => exact absurd ha (Nat.not_le_of_gt hlt)
    | inr hc => exact Nat.not_succ_le_zero _ hc

/-- **Arts. 17(2)(a) and 79 fit together:** an instrument attested as Art. 17(2)(a) requires
always has at least two attesting witnesses; assuming those `men + women` attesters are alive,
subject to the process of the Court, capable of giving evidence, and called
(`available = called = men + women`), calling them satisfies Art. 79's two-witness quorum. -/
theorem qso17_attestation_supplies_art79_quorum (men women : Nat) (isWill registered denied : Bool)
    (h : qso17AttestationSufficient men women) :
    qso79BarLifted (men + women) (men + women) isWill registered denied :=
  Or.inr (Or.inr (qso17_at_least_two_attesters men women h).1)

/-! ### Articles 100 and 101 — documents thirty years old -/

def qso100Text : StatutoryText :=
  { act := "Qanun-e-Shahadat, 1984 (P.O. No. 10 of 1984)"
    citation := "Article 100"
    pdfFile := qsoPdf
    pdfPage := 45
    verbatim := "Where any document, purporting or proved to be thirty years old, is produced from any custody which the Court in the particular case considers proper, the Court may presume that the signature and every other part of such document, which purports to be in the handwriting of any particular person, is in that person’s handwriting, and, in the case of a document executed or attested, that it was duly executed and attested by the persons by whom it purports to be executed and attested." }

def qso101Text : StatutoryText :=
  { act := "Qanun-e-Shahadat, 1984 (P.O. No. 10 of 1984)"
    citation := "Article 101"
    pdfFile := qsoPdf
    pdfPage := 46
    verbatim := "The provisions of Article 100 shall apply to such copy of a document referred to in that Article as is certified in the manner provided in Article 87 and is not less than thirty years old" }

def qso100Age : Period := ⟨30, .years⟩

/-- Art. 100: the Court MAY presume genuineness and due execution of a document dated (or proved
to date from) `documentDay`, produced on `producedDay` from proper custody. -/
abbrev qso100MayPresume (cal : Calendar) (documentDay producedDay : Nat) (properCustody : Bool) :
    Prop :=
  periodRun cal qso100Age documentDay producedDay ∧ properCustody = true

/-- Art. 101: the same presumption for a certified copy — the COPY must be certified under
Art. 87 and must itself be not less than thirty years old. -/
abbrev qso101MayPresume (cal : Calendar) (copyDay producedDay : Nat)
    (certifiedUnderArt87 properCustody : Bool) : Prop :=
  certifiedUnderArt87 = true ∧ periodRun cal qso100Age copyDay producedDay ∧ properCustody = true

/-- **Art. 100:** a document less than thirty years old attracts no presumption, and neither
does an old document from improper custody. -/
theorem qso100_requires_age_and_custody (cal : Calendar) (documentDay producedDay : Nat)
    (custody : Bool) (h : producedDay < cal.expiry .years 30 documentDay) :
    ¬ qso100MayPresume cal documentDay producedDay custody ∧
    ¬ qso100MayPresume cal documentDay (cal.expiry .years 30 documentDay) false :=
  ⟨fun hp => Nat.not_le_of_gt h hp.1, fun hp => Bool.noConfusion hp.2⟩

/-- **Art. 100:** from its thirtieth anniversary on, a document in proper custody stays within
the article on every later day. -/
theorem qso100_once_ancient_always_ancient (cal : Calendar) (documentDay p q : Nat)
    (custody : Bool) (h : qso100MayPresume cal documentDay p custody) (hpq : p ≤ q) :
    qso100MayPresume cal documentDay (cal.expiry .years 30 documentDay) custody ∧
    qso100MayPresume cal documentDay q custody :=
  ⟨⟨Nat.le_refl _, h.2⟩, ⟨Nat.le_trans h.1 hpq, h.2⟩⟩

/-- **Art. 101:** a certified copy younger than thirty years gets no presumption, however old
the original. -/
theorem qso101_copy_itself_must_be_thirty_years_old (cal : Calendar) (copyDay producedDay : Nat)
    (certified custody : Bool) (h : producedDay < cal.expiry .years 30 copyDay) :
    ¬ qso101MayPresume cal copyDay producedDay certified custody :=
  fun hp => Nat.not_le_of_gt h hp.2.1

/-- **Art. 101 implies Art. 100's age:** a copy cannot be older than its original, so whenever a
certified copy qualifies, the original is itself thirty years old. -/
theorem qso101_copy_age_implies_original_age (cal : Calendar) (hl : cal.Lawful)
    (documentDay copyDay producedDay : Nat) (certified custody : Bool)
    (hc : documentDay ≤ copyDay)
    (h : qso101MayPresume cal copyDay producedDay certified custody) :
    qso100MayPresume cal documentDay producedDay custody :=
  ⟨Nat.le_trans (hl.mono_anchor .years 30 documentDay copyDay hc) h.2.1, h.2.2⟩

/-! ### Articles 123 and 124 — burden of proving death or life -/

def qso123Text : StatutoryText :=
  { act := "Qanun-e-Shahadat, 1984 (P.O. No. 10 of 1984)"
    citation := "Article 123"
    pdfFile := qsoPdf
    pdfPage := 54
    verbatim := "Subject to Article 124, when the question is whether a man is alive or dead, and it is shown that he was alive within thirty years, the burden of proving that he is dead is on the person who affirms it." }

def qso124Text : StatutoryText :=
  { act := "Qanun-e-Shahadat, 1984 (P.O. No. 10 of 1984)"
    citation := "Article 124"
    pdfFile := qsoPdf
    pdfPage := 54
    verbatim := "When the question is whether a man is alive or dead, and it is proved that he has not been heard of for seven years by those who would naturally have heard of him if he had been alive, the burden of proving that he is alive is shifted to the person who affirms it." }

def qso123Window : Period := ⟨30, .years⟩
def qso124Absence : Period := ⟨7, .years⟩

/-- The facts on the question "alive or dead". `aliveDay` matters only when `shownAlive = true`;
`lastHeardDay` (the day from which those who would naturally have heard of him have heard
nothing) matters only when `unheardOf = true`. -/
structure LifeFacts where
  shownAlive : Bool
  aliveDay : Nat
  unheardOf : Bool
  lastHeardDay : Nat

inductive LifeDeathBurden where
  | onPersonAffirmingDeath
  | onPersonAffirmingLife
  | notAllocatedByTheseArticles
  deriving DecidableEq, Repr

/-- Art. 124: not heard of for seven years. -/
abbrev qso124Applies (cal : Calendar) (f : LifeFacts) (today : Nat) : Prop :=
  f.unheardOf = true ∧ periodRun cal qso124Absence f.lastHeardDay today

/-- Art. 123: shown to have been alive within thirty years. -/
abbrev qso123Applies (cal : Calendar) (f : LifeFacts) (today : Nat) : Prop :=
  f.shownAlive = true ∧ f.aliveDay ≤ today ∧ withinPeriod cal qso123Window f.aliveDay today

/-- Arts. 123 and 124 together. Art. 123 is "subject to Article 124", so Art. 124 is tested
first. -/
def qsoLifeDeathBurden (cal : Calendar) (f : LifeFacts) (today : Nat) : LifeDeathBurden :=
  if qso124Applies cal f today then .onPersonAffirmingLife
  else if qso123Applies cal f today then .onPersonAffirmingDeath
  else .notAllocatedByTheseArticles

/-- **Art. 124 prevails over Art. 123:** even when the man is shown to have been alive within
thirty years, seven years' silence puts the burden on the person who affirms that he is alive. -/
theorem qso124_prevails_over_123 (cal : Calendar) (f : LifeFacts) (today : Nat)
    (_h123 : qso123Applies cal f today) (h124 : qso124Applies cal f today) :
    qsoLifeDeathBurden cal f today = .onPersonAffirmingLife :=
  if_pos h124

/-- **Art. 123:** alive within thirty years and Art. 124 not made out — the burden is on the
person who affirms death. -/
theorem qso123_burden_on_person_affirming_death (cal : Calendar) (f : LifeFacts) (today : Nat)
    (h123 : qso123Applies cal f today) (h124 : ¬ qso124Applies cal f today) :
    qsoLifeDeathBurden cal f today = .onPersonAffirmingDeath :=
  (if_neg h124).trans (if_pos h123)

/-- **Neither article engaged:** no fact of life within thirty years and no seven years'
silence leaves the burden where the general rules put it. -/
theorem qso_life_death_articles_silent (cal : Calendar) (f : LifeFacts) (today : Nat)
    (h1 : f.shownAlive = false) (h2 : f.unheardOf = false) :
    qsoLifeDeathBurden cal f today = .notAllocatedByTheseArticles :=
  (if_neg (fun h => bool_absurd h.1 h2)).trans (if_neg (fun h => bool_absurd h.1 h1))

/-- **The seven-year switch.** For a man last seen alive, and last heard of, on the same day: on
any lawful calendar the burden lies on the person affirming DEATH until the seven years have
run, and on the person affirming LIFE from that day on. The thirty-year window of Art. 123 is
never reached. -/
theorem qso_seven_year_switch (cal : Calendar) (hl : cal.Lawful) (f : LifeFacts) (today : Nat)
    (ha : f.shownAlive = true) (hu : f.unheardOf = true) (hsame : f.lastHeardDay = f.aliveDay)
    (hafter : f.aliveDay ≤ today) :
    (today < cal.expiry .years 7 f.aliveDay →
      qsoLifeDeathBurden cal f today = .onPersonAffirmingDeath) ∧
    (cal.expiry .years 7 f.aliveDay ≤ today →
      qsoLifeDeathBurden cal f today = .onPersonAffirmingLife) := by
  constructor
  · intro hlt
    have h124 : ¬ qso124Applies cal f today := by
      intro h
      have h2 : cal.expiry .years 7 f.lastHeardDay ≤ today := h.2
      rw [hsame] at h2
      exact Nat.not_le_of_gt hlt h2
    have h123 : qso123Applies cal f today :=
      ⟨ha, hafter, Nat.le_trans (Nat.le_of_lt hlt)
        (hl.mono_amount .years 7 30 f.aliveDay (by decide))⟩
    exact qso123_burden_on_person_affirming_death cal f today h123 h124
  · intro hge
    have h2 : cal.expiry .years 7 f.lastHeardDay ≤ today := by
      rw [hsame]
      exact hge
    exact if_pos ⟨hu, h2⟩

/-- **Art. 124 is permanent on the same facts:** once seven years' silence is made out it
remains made out on every later day. -/
theorem qso124_shift_persists (cal : Calendar) (f : LifeFacts) (today later : Nat)
    (h : qso124Applies cal f today) (hle : today ≤ later) :
    qsoLifeDeathBurden cal f later = .onPersonAffirmingLife :=
  if_pos ⟨h.1, Nat.le_trans h.2 hle⟩

/-! ### Article 128 — birth during marriage conclusive proof of legitimacy -/

def qso128Text : StatutoryText :=
  { act := "Qanun-e-Shahadat, 1984 (P.O. No. 10 of 1984)"
    citation := "Article 128"
    pdfFile := qsoPdf
    pdfPage := 55
    verbatim := "The fact that any person was born during the continuance of a valid marriage between his mother and any man and not earlier than the expiration of six lunar months from the date of the marriage, or within two years after its dissolution, the mother remaining unmarried, shall be conclusive proof that he is the legitimate child of that man, unless | the husband had refused, or refuses, to own the child | the child was born after the expiration of six lunar months from the date on which the woman had accepted that the period of iddat had come to an end. | Nothing contained in clause (1) shall apply to a non-Muslim if it is inconsistent with his faith." }

def qso128MinimumAfterMarriage : Period := ⟨6, .lunarMonths⟩
def qso128AfterDissolution : Period := ⟨2, .years⟩
def qso128AfterIddat : Period := ⟨6, .lunarMonths⟩

/-- The facts of a birth. `dissolutionDay` matters only when `dissolved = true`;
`iddatAcceptedEndDay` only when `iddatEndAccepted = true`. -/
structure BirthFacts where
  validMarriage : Bool
  marriageDay : Nat
  dissolved : Bool
  dissolutionDay : Nat
  birthDay : Nat
  motherRemainedUnmarried : Bool
  husbandDisowns : Bool
  iddatEndAccepted : Bool
  iddatAcceptedEndDay : Nat
  nonMuslimInconsistentWithFaith : Bool

/-- Art. 128(1), first limb: born during the continuance of the marriage and not earlier than
the expiration of six lunar months from its date. -/
abbrev qso128BornDuringMarriage (cal : Calendar) (f : BirthFacts) : Prop :=
  f.marriageDay ≤ f.birthDay ∧ (f.dissolved = false ∨ f.birthDay ≤ f.dissolutionDay) ∧
  periodRun cal qso128MinimumAfterMarriage f.marriageDay f.birthDay

/-- Art. 128(1), second limb: born within two years after the dissolution, the mother remaining
unmarried. -/
abbrev qso128BornAfterDissolution (cal : Calendar) (f : BirthFacts) : Prop :=
  f.dissolved = true ∧ f.dissolutionDay < f.birthDay ∧
  withinPeriod cal qso128AfterDissolution f.dissolutionDay f.birthDay ∧
  f.motherRemainedUnmarried = true

/-- Art. 128(1)(b): born after the expiration of six lunar months from the date on which the
woman had accepted that her iddat had come to an end. -/
abbrev qso128IddatException (cal : Calendar) (f : BirthFacts) : Prop :=
  f.iddatEndAccepted = true ∧ afterExpiry cal qso128AfterIddat f.iddatAcceptedEndDay f.birthDay

/-- Art. 128: the birth is CONCLUSIVE proof of legitimacy. -/
abbrev qso128ConclusiveProof (cal : Calendar) (f : BirthFacts) : Prop :=
  f.nonMuslimInconsistentWithFaith = false ∧ f.validMarriage = true ∧
  (qso128BornDuringMarriage cal f ∨ qso128BornAfterDissolution cal f) ∧
  f.husbandDisowns = false ∧ ¬ qso128IddatException cal f

/-- **Art. 128 — the legitimacy window is one unbroken interval.** For a valid marriage later
dissolved, with no exception in play and the mother remaining unmarried, EVERY birth day from
the expiration of six lunar months after the marriage through two years after the dissolution
is conclusive proof of legitimacy. -/
theorem qso128_legitimacy_window (cal : Calendar) (hl : cal.Lawful) (f : BirthFacts)
    (hv : f.validMarriage = true) (hn : f.nonMuslimInconsistentWithFaith = false)
    (hd : f.dissolved = true) (hu : f.motherRemainedUnmarried = true)
    (ho : f.husbandDisowns = false) (hi : f.iddatEndAccepted = false)
    (hlo : cal.expiry .lunarMonths 6 f.marriageDay ≤ f.birthDay)
    (hhi : f.birthDay ≤ cal.expiry .years 2 f.dissolutionDay) :
    qso128ConclusiveProof cal f := by
  refine ⟨hn, hv, ?_, ho, fun hx => bool_absurd hx.1 hi⟩
  cases Nat.lt_or_ge f.dissolutionDay f.birthDay with
  | inl hlt => exact Or.inr ⟨hd, hlt, hhi, hu⟩
  | inr hge =>
    exact Or.inl ⟨Nat.le_trans (hl.anchor_le .lunarMonths 6 f.marriageDay) hlo, Or.inr hge, hlo⟩

/-- **Art. 128, lower edge:** a child born during the marriage before six lunar months from its
date have expired is outside the article. -/
theorem qso128_born_too_early (cal : Calendar) (f : BirthFacts)
    (hbd : f.dissolved = false ∨ f.birthDay ≤ f.dissolutionDay)
    (h : f.birthDay < cal.expiry .lunarMonths 6 f.marriageDay) :
    ¬ qso128ConclusiveProof cal f := by
  intro hc
  cases hc.2.2.1 with
  | inl h1 => exact Nat.not_le_of_gt h h1.2.2
  | inr h2 =>
    cases hbd with
    | inl hnd => exact bool_absurd h2.1 hnd
    | inr hle => exact Nat.not_le_of_gt h2.2.1 hle

/-- **Art. 128, upper edge:** a child born after the dissolution and later than two years from
it is outside the article. -/
theorem qso128_born_too_late (cal : Calendar) (f : BirthFacts) (hd : f.dissolved = true)
    (hafter : f.dissolutionDay < f.birthDay)
    (h : afterExpiry cal qso128AfterDissolution f.dissolutionDay f.birthDay) :
    ¬ qso128ConclusiveProof cal f := by
  intro hc
  cases hc.2.2.1 with
  | inl h1 =>
    cases h1.2.1 with
    | inl hnd => exact bool_absurd hd hnd
    | inr hle => exact Nat.not_le_of_gt hafter hle
  | inr h2 => exact within_not_after cal _ _ _ h2.2.2.1 h

/-- **Art. 128, "the mother remaining unmarried":** after a dissolution, remarriage before the
birth takes the case out of the article. -/
theorem qso128_mother_remarried (cal : Calendar) (f : BirthFacts) (hd : f.dissolved = true)
    (hafter : f.dissolutionDay < f.birthDay) (hm : f.motherRemainedUnmarried = false) :
    ¬ qso128ConclusiveProof cal f := by
  intro hc
  cases hc.2.2.1 with
  | inl h1 =>
    cases h1.2.1 with
    | inl hnd => exact bool_absurd hd hnd
    | inr hle => exact Nat.not_le_of_gt hafter hle
  | inr h2 => exact bool_absurd h2.2.2.2 hm

/-- **Art. 128(1)(a), (1)(b) and (2):** the husband's refusal to own the child, a birth more than
six lunar months after the accepted end of iddat, an invalid marriage, and the non-Muslim
carve-out each defeat the conclusive proof, whatever the dates. -/
theorem qso128_exceptions (cal : Calendar) (f : BirthFacts) :
    (f.husbandDisowns = true → ¬ qso128ConclusiveProof cal f) ∧
    (qso128IddatException cal f → ¬ qso128ConclusiveProof cal f) ∧
    (f.validMarriage = false → ¬ qso128ConclusiveProof cal f) ∧
    (f.nonMuslimInconsistentWithFaith = true → ¬ qso128ConclusiveProof cal f) :=
  ⟨fun h hc => bool_absurd h hc.2.2.2.1, fun h hc => hc.2.2.2.2 h,
   fun h hc => bool_absurd hc.2.1 h, fun h hc => bool_absurd h hc.1⟩

/-- **QSO — every figure formalized above, exactly as printed.** -/
theorem qso_exact_figures :
    qso100Age = ⟨30, .years⟩ ∧ qso123Window = ⟨30, .years⟩ ∧ qso124Absence = ⟨7, .years⟩ ∧
    qso128MinimumAfterMarriage = ⟨6, .lunarMonths⟩ ∧ qso128AfterDissolution = ⟨2, .years⟩ ∧
    qso128AfterIddat = ⟨6, .lunarMonths⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part IV. Anti-Money Laundering Act, 2010 -/

/-! ### Section 4 — punishment for money laundering -/

def aml4Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 4"
    pdfFile := amlPdf
    pdfPage := 10
    verbatim := "Whoever commits the offence of money laundering shall be punished with rigorous imprisonment for a term which shall not be less than one year but may extend up to ten years and shall also be liable to fine which may extend up to twenty-five million rupees and shall also be liable to forfeiture of property involved in money laundering or property of corresponding value. | The fine under sub-section (1) may extend upto one hundred million rupees in case of a legal person. Any director, officer or employee of such legal person who is also found guilty under this section shall also be punishable as provided under sub-section (1)." }

inductive PersonKind where
  | natural
  | legal
  deriving DecidableEq, Repr

def aml4MinYears : Nat := 1
def aml4MaxYears : Nat := 10

/-- s. 4(1) and (2): the fine ceiling in rupees. -/
def aml4FineCeiling : PersonKind → Nat
  | .natural => 25000000
  | .legal => 100000000

/-- s. 4: a sentence for money laundering. Imprisonment is stated in months (twelve to the year)
so that terms between whole years can be expressed; a legal person is fined, not imprisoned.
Sub-section (1) makes rigorous imprisonment mandatory for a natural person ("shall be punished
with"), while using "shall also be liable to" identically for both fine and forfeiture; both are
therefore modeled consistently as exposure rather than mandatory components of every s. 4 sentence
(fine may be `0` up to the ceiling, and `forfeitureOrdered = false` is permitted — post-attachment
forfeiture is separately ordered by the Court under s. 9(6) once attachment becomes final under
s. 9(3A)(b)). When `forfeitureOrdered = true`, s. 4(1) confines forfeiture to property involved in
money laundering or property of corresponding value (`forfeitedPropertyQualifies = true`). -/
abbrev aml4SentenceValid (kind : PersonKind) (rigorousMonths fine : Nat)
    (forfeitureOrdered forfeitedPropertyQualifies : Bool) : Prop :=
  fine ≤ aml4FineCeiling kind ∧
  (forfeitureOrdered = true → forfeitedPropertyQualifies = true) ∧
  (kind = .natural → 12 * aml4MinYears ≤ rigorousMonths ∧ rigorousMonths ≤ 12 * aml4MaxYears) ∧
  (kind = .legal → rigorousMonths = 0)

/-- **s. 4 — the band exactly as printed:** one to ten years; Rs. 25 million; Rs. 100 million for
a legal person, four times the ceiling for a natural person. -/
theorem aml4_exact_band :
    aml4MinYears = 1 ∧ aml4MaxYears = 10 ∧ aml4FineCeiling .natural = 25000000 ∧
    aml4FineCeiling .legal = 100000000 ∧
    aml4FineCeiling .legal = 4 * aml4FineCeiling .natural :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **s. 4(1) — mandatory imprisonment band and exposure ceilings:** every valid sentence on a
natural person carries at least one year and at most ten years of rigorous imprisonment, a fine
not exceeding Rs. 25 million (exposure: `0` permitted), and — because s. 4(1) uses "shall also be
liable to" identically for fine and forfeiture — forfeiture as exposure rather than a mandatory
component of every s. 4 sentence (when ordered, confined to property involved in money laundering
or of corresponding value; mandatory post-attachment forfeiture is ordered separately under
s. 9(6)). -/
theorem aml4_natural_person_bounds (months fine : Nat)
    (forfeitureOrdered propertyQualifies : Bool)
    (h : aml4SentenceValid .natural months fine forfeitureOrdered propertyQualifies) :
    12 ≤ months ∧ months ≤ 120 ∧ fine ≤ 25000000 ∧
    (forfeitureOrdered = true → propertyQualifies = true) :=
  ⟨(h.2.2.1 rfl).1, (h.2.2.1 rfl).2, h.1, h.2.1⟩

/-- **s. 4(1):** a fine-only sentence on a natural person is never valid. -/
theorem aml4_no_fine_only_sentence (fine : Nat) (forfeitureOrdered propertyQualifies : Bool) :
    ¬ aml4SentenceValid .natural 0 fine forfeitureOrdered propertyQualifies :=
  fun h => Nat.not_succ_le_zero _ (h.2.2.1 rfl).1

/-- **s. 4:** the extremes of the band are attained — minimum imprisonment with neither fine nor
forfeiture, maximum imprisonment with maximum fine and qualifying forfeiture for a natural person,
and the Rs. 100 million maximum (with or without forfeiture) for a legal person. -/
theorem aml4_band_is_attained :
    aml4SentenceValid .natural 12 0 false false ∧
    aml4SentenceValid .natural 120 25000000 true true ∧
    aml4SentenceValid .legal 0 100000000 false false ∧
    aml4SentenceValid .legal 0 100000000 true true := by
  decide

/-- **s. 4:** one month below or above the imprisonment band, one rupee above either fine ceiling,
or ordering forfeiture of property neither involved in money laundering nor of corresponding value
is invalid. -/
theorem aml4_band_is_tight :
    ¬ aml4SentenceValid .natural 11 0 false false ∧
    ¬ aml4SentenceValid .natural 121 0 false false ∧
    ¬ aml4SentenceValid .natural 12 25000001 false false ∧
    ¬ aml4SentenceValid .legal 0 100000001 false false ∧
    ¬ aml4SentenceValid .natural 12 0 true false := by
  decide

/-- **s. 4(2):** every fine open to the Court against a natural person is also open against a
legal person. -/
theorem aml4_legal_ceiling_dominates (fine : Nat) (h : fine ≤ aml4FineCeiling .natural) :
    fine ≤ aml4FineCeiling .legal :=
  Nat.le_trans h (by decide)

/-! ### Section 6(6) — freezing by the Director General -/

def aml6_6Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 6(6)"
    pdfFile := amlPdf
    pdfPage := 13
    verbatim := "the Director General may, if there appear to be reasonable grounds to believe that a property is involved in money laundering, order freezing of such property, for a maximum period of fifteen days, in any manner that he may deem fit in the circumstances." }

def aml6FreezeMaxDays : Nat := 15

/-- s. 6(6): freezing order in force on `today`. The sub-section names no explicit starting point
for the fifteen-day maximum; it is counted here from `orderDay` (the date of the freezing order). -/
abbrev aml6FreezeInForce (orderDay today : Nat) : Prop :=
  orderDay ≤ today ∧ today ≤ orderDay + aml6FreezeMaxDays

/-- **s. 6(6):** the freeze reaches its fifteenth day and no further. -/
theorem aml6_fifteen_day_freeze (d : Nat) :
    aml6FreezeInForce d (d + 15) ∧ ¬ aml6FreezeInForce d (d + 16) :=
  ⟨⟨Nat.le_add_right _ _, Nat.le_refl _⟩, fun h => Nat.not_succ_le_self _ h.2⟩

/-! ### Section 7(3)–(4) and section 7C — reporting and record-keeping -/

def aml7_3Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 7(3)"
    pdfFile := amlPdf
    pdfPage := 15
    verbatim := "All CTRs shall, to the extent and in the manner prescribed by the FMU, be filed by the | reporting entities with the FMU immediately, but not later than seven working days, after the respective currency transaction." }

def aml7_4Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 7(4)"
    pdfFile := amlPdf
    pdfPage := 15
    verbatim := "Every reporting entity shall keep and maintain all record related to STRs and CTRs filed by it for a period of at least ten years after reporting of transaction under sub-sections (1), (2) and (3)." }

def aml7CText : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 7C"
    pdfFile := amlPdf
    pdfPage := 16
    verbatim := "Every reporting entity shall maintain a record of all transactions for a period of at least five years following the completion of the transaction and records of account files, business correspondence, documents of all records obtained through CDD and the results of any analysis undertaken for a period of at least five years following the termination of the business relationship." }

def aml7CtrWorkingDays : Nat := 7

/-- Number of working days among the `n` days following day `d` (day `d` itself excluded). The
Act does not define a working day, so the working-day calendar is the caller's. -/
def workingDaysAfter (isWorking : Nat → Bool) (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => workingDaysAfter isWorking d n + (isWorking (d + n + 1)).toNat

/-- s. 7(3): a CTR filed `elapsed` calendar days after the currency transaction of day `txnDay`
is filed not later than seven working days after it. -/
abbrev aml7CtrInTime (isWorking : Nat → Bool) (txnDay elapsed : Nat) : Prop :=
  workingDaysAfter isWorking txnDay elapsed ≤ aml7CtrWorkingDays

theorem workingDaysAfter_le (w : Nat → Bool) (d : Nat) : ∀ n, workingDaysAfter w d n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 =>
    Nat.add_le_add (workingDaysAfter_le w d n) (by cases w (d + n + 1) <;> decide)

theorem workingDaysAfter_all_working (w : Nat → Bool) (d : Nat) (h : ∀ k, w k = true) :
    ∀ n, workingDaysAfter w d n = n
  | 0 => rfl
  | n + 1 => by
    show workingDaysAfter w d n + (w (d + n + 1)).toNat = n + 1
    rw [h, workingDaysAfter_all_working w d h n]
    rfl

/-- **s. 7(3):** a CTR filed within seven CALENDAR days is in time under every working-day
calendar. -/
theorem aml7_ctr_seven_calendar_days_always_in_time (w : Nat → Bool) (txnDay elapsed : Nat)
    (h : elapsed ≤ 7) : aml7CtrInTime w txnDay elapsed :=
  Nat.le_trans (workingDaysAfter_le w txnDay elapsed) h

/-- **s. 7(3):** where every day is a working day the deadline is exactly the seventh day. -/
theorem aml7_ctr_deadline_without_holidays (w : Nat → Bool) (txnDay : Nat)
    (h : ∀ k, w k = true) : aml7CtrInTime w txnDay 7 ∧ ¬ aml7CtrInTime w txnDay 8 := by
  constructor
  · exact aml7_ctr_seven_calendar_days_always_in_time w txnDay 7 (Nat.le_refl 7)
  · intro h8
    have h9 : workingDaysAfter w txnDay 8 ≤ 7 := h8
    rw [workingDaysAfter_all_working w txnDay h 8] at h9
    exact absurd h9 (by decide)

/-- Worked example on an illustrative week of five working days followed by two rest days: a
transaction on day 0 may be reported up to calendar day 9, and day 10 is late. -/
theorem aml7_ctr_example_five_day_week :
    aml7CtrInTime (fun k => decide (k % 7 < 5)) 0 9 ∧
    ¬ aml7CtrInTime (fun k => decide (k % 7 < 5)) 0 10 := by
  decide

/-- s. 7(4): records related to STRs and CTRs — at least ten years after reporting. -/
def aml7ReportRecordRetention : Period := ⟨10, .years⟩

/-- s. 7C: transaction records — at least five years following completion. -/
def aml7CTransactionRetention : Period := ⟨5, .years⟩

/-- s. 7C: CDD and account records — at least five years following the end of the business
relationship. -/
def aml7CRelationshipRetention : Period := ⟨5, .years⟩

/-- On `today` the retention period `p` reckoned from `anchorDay` is still running, so the record
must still be kept. -/
abbrev amlMustStillRetain (cal : Calendar) (p : Period) (anchorDay today : Nat) : Prop :=
  withinPeriod cal p anchorDay today

/-- **ss. 7(4) and 7C — the retention periods exactly as printed:** ten years for STR/CTR
records, five years for transaction records and for CDD records. -/
theorem aml7_retention_periods :
    aml7ReportRecordRetention = ⟨10, .years⟩ ∧ aml7CTransactionRetention = ⟨5, .years⟩ ∧
    aml7CRelationshipRetention = ⟨5, .years⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- **s. 7(4) outlasts s. 7C:** for a reported transaction (reported on or after its completion),
whenever s. 7C still requires the transaction record, s. 7(4) still requires the report
record. -/
theorem aml7_report_records_outlast_transaction_records (cal : Calendar) (hl : cal.Lawful)
    (completionDay reportDay today : Nat) (hr : completionDay ≤ reportDay)
    (h : amlMustStillRetain cal aml7CTransactionRetention completionDay today) :
    amlMustStillRetain cal aml7ReportRecordRetention reportDay today :=
  Nat.le_trans h
    (Nat.le_trans (hl.mono_amount .years 5 10 completionDay (by decide))
      (hl.mono_anchor .years 10 completionDay reportDay hr))

/-- **s. 7C:** a CDD record of a relationship that ended on or after a transaction must be kept
at least as long as the record of that transaction. -/
theorem aml7C_relationship_records_outlast_transaction_records (cal : Calendar) (hl : cal.Lawful)
    (completionDay terminationDay today : Nat) (ht : completionDay ≤ terminationDay)
    (h : amlMustStillRetain cal aml7CTransactionRetention completionDay today) :
    amlMustStillRetain cal aml7CRelationshipRetention terminationDay today :=
  Nat.le_trans h (hl.mono_anchor .years 5 completionDay terminationDay ht)

/-! ### Section 7J — appeal to the AML/CFT regulatory authority -/

def aml7JText : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 7J"
    pdfFile := amlPdf
    pdfPage := 17
    verbatim := "may file an appeal to the concerned AML/CFT regulatory authority within ninety days. | The concerned AML/CFT regulatory authority shall decide the appeal within sixty days." }

def aml7JAppealDays : Nat := 90
def aml7JDecisionDays : Nat := 60

/-- s. 7J: appeal filed within ninety days of the grievance and decided within sixty days of
filing. The section names no starting points; these are the natural ones. -/
abbrev aml7JTimely (grievanceDay filedDay decidedDay : Nat) : Prop :=
  filedDay ≤ grievanceDay + aml7JAppealDays ∧ decidedDay ≤ filedDay + aml7JDecisionDays

/-- **s. 7J:** when both clocks are met the grievance is resolved within 150 days. -/
theorem aml7J_resolved_within_150_days (g f d : Nat) (h : aml7JTimely g f d) : d ≤ g + 150 :=
  Nat.le_trans h.2 (Nat.add_le_add_right h.1 60)

/-! ### Section 8 — provisional attachment of property -/

def aml8_1Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 8(1) and proviso"
    pdfFile := amlPdf
    pdfPage := 17
    verbatim := "by order in writing, with prior permission of the Court, provisionally attach | involved in money laundering for a period not exceeding one hundred and eighty days from the date of the order | Provided that the Court may grant further extension for a period up to one hundred and eighty days." }

def aml8_2Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 8(2)"
    pdfFile := amlPdf
    pdfPage := 17
    verbatim := "The investigating officer shall within forty-eight hours immediately after attachment under sub-section (1), forward a copy of the order," }

def aml8_3Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 8(3)"
    pdfFile := amlPdf
    pdfPage := 18
    verbatim := "Every order of attachment made under sub-section (1) shall cease to have effect after the expiry of the period specified in that sub-section or on the date of the finding made under sub-section (2) of section 9 whichever is earlier." }

def aml8AttachmentDays : Nat := 180
def aml8MaxExtensionDays : Nat := 180
def aml8ForwardHours : Nat := 48

/-- A provisional attachment under s. 8(1). `extensionDays = 0` means no extension was granted;
`findingDay` matters only when `findingMade = true`. -/
structure ProvisionalAttachment where
  orderDay : Nat
  inWriting : Bool
  courtPermission : Bool
  extensionDays : Nat
  findingMade : Bool
  findingDay : Nat

/-- s. 8(1): a written order with prior permission of the Court whose specified extension (if any)
does not exceed the proviso's one-hundred-and-eighty-day extension ceiling. -/
abbrev aml8OrderValid (a : ProvisionalAttachment) : Prop :=
  a.inWriting = true ∧ a.courtPermission = true ∧ a.extensionDays ≤ aml8MaxExtensionDays

/-- Last day of "the period specified in that sub-section", extension included. -/
def aml8LastDay (a : ProvisionalAttachment) : Nat :=
  a.orderDay + aml8AttachmentDays + a.extensionDays

/-- s. 8(1) and (3): the attachment has effect on `today`. It ceases after the period expires,
or ON the date of the s. 9(2) finding, whichever is earlier. -/
abbrev aml8InForce (a : ProvisionalAttachment) (today : Nat) : Prop :=
  aml8OrderValid a ∧ a.orderDay ≤ today ∧ today ≤ aml8LastDay a ∧
  (a.findingMade = false ∨ today < a.findingDay)

/-- s. 8(2): the order is forwarded within forty-eight hours of the attachment (hour-line). -/
abbrev aml8ForwardedInTime (attachHour forwardHour : Nat) : Prop :=
  forwardHour ≤ attachHour + aml8ForwardHours

/-- **s. 8(1) — absolute ceiling:** with the fullest extension the Court can grant, no
provisional attachment has effect beyond 360 days from the date of the order. -/
theorem aml8_absolute_ceiling_360_days (a : ProvisionalAttachment) (today : Nat)
    (h : aml8InForce a today) : today ≤ a.orderDay + 360 :=
  Nat.le_trans h.2.2.1 (Nat.add_le_add_left h.1.2.2 (a.orderDay + 180))

/-- **s. 8(1):** without an extension the attachment ends with the 180th day. -/
theorem aml8_unextended_ends_at_180_days (a : ProvisionalAttachment) (today : Nat)
    (he : a.extensionDays = 0) (h : aml8InForce a today) : today ≤ a.orderDay + 180 := by
  have h1 : today ≤ a.orderDay + aml8AttachmentDays + a.extensionDays := h.2.2.1
  rw [he] at h1
  exact h1

/-- **s. 8(1) — the ceilings are attained:** day 180 unextended, day 360 fully extended; day 181
and day 361 are outside; and the final conjunct witnesses that a 181-day extension exceeds the
proviso's 180-day statutory extension ceiling (so the combined `ProvisionalAttachment` record fails
`aml8OrderValid`, rather than implying that an excessive extension retroactively voids an otherwise
valid initial 180-day attachment order). -/
theorem aml8_ceilings_are_tight :
    aml8InForce ⟨0, true, true, 0, false, 0⟩ 180 ∧ ¬ aml8InForce ⟨0, true, true, 0, false, 0⟩ 181 ∧
    aml8InForce ⟨0, true, true, 180, false, 0⟩ 360 ∧
    ¬ aml8InForce ⟨0, true, true, 180, false, 0⟩ 361 ∧
    ¬ aml8InForce ⟨0, true, true, 181, false, 0⟩ 1 := by
  decide

/-- **s. 8(1):** an attachment without the Court's prior permission, or not in writing, never
has effect. -/
theorem aml8_needs_written_order_and_court_permission (a : ProvisionalAttachment) (today : Nat)
    (h : a.courtPermission = false ∨ a.inWriting = false) : ¬ aml8InForce a today := by
  intro hf
  cases h with
  | inl hc => exact bool_absurd hf.1.2.1 hc
  | inr hw => exact bool_absurd hf.1.1 hw

/-- **s. 8(3), "whichever is earlier":** the s. 9(2) finding ends the provisional attachment on
the very date it is made, however much of the period remains. -/
theorem aml8_finding_ends_attachment (a : ProvisionalAttachment) (today : Nat)
    (hm : a.findingMade = true) (hd : a.findingDay ≤ today) : ¬ aml8InForce a today := by
  intro hf
  cases hf.2.2.2 with
  | inl hn => exact bool_absurd hm hn
  | inr hlt => exact Nat.not_le_of_gt hlt hd

/-- **s. 8(2):** the forty-eighth hour is in time; the forty-ninth is not. -/
theorem aml8_forty_eight_hour_boundary (h : Nat) :
    aml8ForwardedInTime h (h + 48) ∧ ¬ aml8ForwardedInTime h (h + 49) :=
  ⟨Nat.le_refl _, Nat.not_succ_le_self _⟩

/-! ### Section 9(1) — show-cause notice after attachment -/

def aml9_1Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 9(1)"
    pdfFile := amlPdf
    pdfPage := 18
    verbatim := "The investigating officer shall, not later than seven days from the date of order of attachment made under sub-section (1) of section 8 or, seizure of property under section 14 or section 15, serve a notice of not less than thirty days on the person concerned." }

def aml9ServiceDays : Nat := 7
def aml9MinNoticeDays : Nat := 30

/-- s. 9(1): notice served not later than seven days from the order, giving not less than thirty
days. -/
abbrev aml9NoticeValid (orderDay serveDay noticeDays : Nat) : Prop :=
  serveDay ≤ orderDay + aml9ServiceDays ∧ aml9MinNoticeDays ≤ noticeDays

/-- **s. 9(1):** the seventh day is the last day for service; twenty-nine days' notice is bad. -/
theorem aml9_notice_boundaries (d : Nat) :
    aml9NoticeValid d (d + 7) 30 ∧ ¬ aml9NoticeValid d (d + 8) 30 ∧
    ¬ aml9NoticeValid d (d + 7) 29 :=
  ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, fun h => Nat.not_succ_le_self _ h.1,
   fun h => absurd h.2 (by decide)⟩

/-- **ss. 8 and 9 fit together:** however late a valid notice is served, its minimum thirty days
run out at least 143 days before an unextended 180-day attachment lapses. -/
theorem aml9_minimum_notice_fits_inside_attachment (orderDay serveDay noticeDays : Nat)
    (h : aml9NoticeValid orderDay serveDay noticeDays) :
    serveDay + aml9MinNoticeDays + 143 ≤ orderDay + aml8AttachmentDays :=
  Nat.add_le_add_right (Nat.add_le_add_right h.1 30) 143

/-! ### Section 9A — special investigation techniques -/

def aml9AText : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 9A(1)"
    pdfFile := amlPdf
    pdfPage := 19
    verbatim := "The investigating officer may with the permission of the Court, within sixty days of such permission, use techniques including undercover operations, intercepting communications, assessing computer system and controlled delivery | The aforementioned period of sixty days may be extended upto further period of sixty days by the Court on a request made to it in writing." }

def aml9ATechniqueDays : Nat := 60
def aml9AMaxExtensionDays : Nat := 60

/-- s. 9A(1): the techniques may be used on `today` under a permission of `permissionDay`,
extended by the Court (if at all) by `extensionDays`. -/
abbrev aml9ATechniquesAuthorised (permissionDay extensionDays today : Nat) : Prop :=
  extensionDays ≤ aml9AMaxExtensionDays ∧ permissionDay ≤ today ∧
  today ≤ permissionDay + aml9ATechniqueDays + extensionDays

/-- **s. 9A(1):** sixty days, and never more than 120 days from the permission. -/
theorem aml9A_ceilings (p ext today : Nat) (h : aml9ATechniquesAuthorised p ext today) :
    today ≤ p + 120 ∧ (ext = 0 → today ≤ p + 60) := by
  refine ⟨Nat.le_trans h.2.2 (Nat.add_le_add_left h.1 (p + 60)), ?_⟩
  intro he
  have h1 : today ≤ p + aml9ATechniqueDays + ext := h.2.2
  rw [he] at h1
  exact h1

/-! ### Sections 17 and 18 — retention of seized property and records -/

def aml17Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 17(1) and (3)"
    pdfFile := amlPdf
    pdfPage := 24
    verbatim := "such property may be retained for a period not exceeding ninety days from the time such property was seized: | On the expiry of the period specified under sub-section (1), the property shall be returned to the person from whom such property was seized unless the Court permits retention of such property beyond the said period." }

def aml18Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 18(1)"
    pdfFile := amlPdf
    pdfPage := 24
    verbatim := "he may retain such records for a period not exceeding ninety days from the time the record was seized." }

def aml17RetentionDays : Nat := 90
def aml18RetentionDays : Nat := 90

/-- s. 17(1), (3): seized property may be kept for ninety days, and beyond only if the Court
permits. -/
abbrev aml17RetentionLawful (seizedDay today : Nat) (courtPermitsBeyond : Bool) : Prop :=
  today ≤ seizedDay + aml17RetentionDays ∨ courtPermitsBeyond = true

/-- s. 18(1): seized records may be kept for ninety days. -/
abbrev aml18RetentionLawful (seizedDay today : Nat) : Prop :=
  today ≤ seizedDay + aml18RetentionDays

/-- **ss. 17 and 18:** on the ninety-first day seized property must be back unless the Court has
permitted further retention, and seized records are past their ninety days. -/
theorem aml17_18_ninety_day_retention (d : Nat) :
    aml17RetentionLawful d (d + 90) false ∧ ¬ aml17RetentionLawful d (d + 91) false ∧
    aml17RetentionLawful d (d + 91) true ∧
    aml18RetentionLawful d (d + 90) ∧ ¬ aml18RetentionLawful d (d + 91) := by
  refine ⟨Or.inl (Nat.le_refl _), ?_, Or.inr rfl, Nat.le_refl _, Nat.not_succ_le_self _⟩
  intro h
  cases h with
  | inl hle => exact Nat.not_succ_le_self _ hle
  | inr hb => exact Bool.noConfusion hb

/-! ### Section 23 — appeal to the High Court -/

def aml23Text : StatutoryText :=
  { act := "Anti-Money Laundering Act, 2010 (VII of 2010)"
    citation := "Section 23"
    pdfFile := amlPdf
    pdfPage := 27
    verbatim := "may prefer an appeal to the High Court within sixty days from the date of communication of the decision or order on any question of law or fact arising out of such decision or order: | Provided that the High Court may, if it is satisfied that the appellant was prevented by sufficient cause from filing the appeal within the said period, allow it to be submitted within a further period not exceeding sixty days." }

def aml23AppealDays : Nat := 60
def aml23FurtherDays : Nat := 60

/-- s. 23: the appeal is preferred within sixty days of communication, or — on sufficient cause
shown to the High Court — within a further period not exceeding sixty days. -/
abbrev aml23AppealInTime (communicatedDay filedDay : Nat) (sufficientCause : Bool) : Prop :=
  filedDay ≤ communicatedDay + aml23AppealDays ∨
  (sufficientCause = true ∧ filedDay ≤ communicatedDay + aml23AppealDays + aml23FurtherDays)

/-- **s. 23:** the sixtieth day needs no cause; from the sixty-first day the appeal is in time
only on sufficient cause. -/
theorem aml23_sixty_day_boundary (c : Nat) (cause : Bool) :
    aml23AppealInTime c (c + 60) cause ∧ (aml23AppealInTime c (c + 61) cause ↔ cause = true) := by
  refine ⟨Or.inl (Nat.le_refl _), ?_, ?_⟩
  · intro h
    cases h with
    | inl hle => exact absurd hle (Nat.not_succ_le_self _)
    | inr hc => exact hc.1
  · intro h
    exact Or.inr ⟨h, Nat.add_le_add_left (by decide : 61 ≤ 60 + 60) c⟩

/-- **s. 23 — absolute limit:** no cause, however sufficient, admits an appeal after the 120th
day from communication. -/
theorem aml23_absolute_limit_120_days (c f : Nat) (cause : Bool)
    (h : aml23AppealInTime c f cause) : f ≤ c + 120 := by
  cases h with
  | inl hle => exact Nat.le_trans hle (Nat.add_le_add_left (by decide : 60 ≤ 120) c)
  | inr hc => exact hc.2

/-- **AML Act — every day/hour figure formalized above, exactly as printed.** -/
theorem aml_exact_figures :
    aml6FreezeMaxDays = 15 ∧ aml7CtrWorkingDays = 7 ∧ aml7JAppealDays = 90 ∧
    aml7JDecisionDays = 60 ∧ aml8AttachmentDays = 180 ∧ aml8MaxExtensionDays = 180 ∧
    aml8ForwardHours = 48 ∧ aml9ServiceDays = 7 ∧ aml9MinNoticeDays = 30 ∧
    aml9ATechniqueDays = 60 ∧ aml9AMaxExtensionDays = 60 ∧ aml17RetentionDays = 90 ∧
    aml18RetentionDays = 90 ∧ aml23AppealDays = 60 ∧ aml23FurtherDays = 60 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part V. Defamation Ordinance, 2002 -/

/-! ### Sections 8 and 12 — notice of action and limitation -/

def defam8Text : StatutoryText :=
  { act := "Defamation Ordinance, 2002 (LVI of 2002)"
    citation := "Section 8"
    pdfFile := defamPdf
    pdfPage := 4
    verbatim := "No action lies unless the plaintiff has, within two months after the publication of the defamatory matter has come to his notice or knowledge, given to the defendant, fourteen days notice in writing of his intention to bring an action, specifying the defamatory matter complained of." }

def defam12Text : StatutoryText :=
  { act := "Defamation Ordinance, 2002 (LVI of 2002)"
    citation := "Section 12"
    pdfFile := defamPdf
    pdfPage := 5
    verbatim := "shall be taken within six months after the publication of the defamatory matter came to the notice or knowledge of the person defamed." }

def defam8NoticeWindow : Period := ⟨2, .months⟩
def defam8NoticeDays : Nat := 14
def defam12Limitation : Period := ⟨6, .months⟩

/-- A defamation claim. `knowledgeDay` is the day the publication came to the plaintiff's notice
or knowledge; `noticeDay` matters only when `noticeGiven = true`. -/
structure DefamationClaim where
  knowledgeDay : Nat
  noticeGiven : Bool
  noticeDay : Nat
  noticeInWriting : Bool
  noticeSpecifiesMatter : Bool
  suitDay : Nat

/-- s. 8: an action lies only if written notice specifying the matter was given within two
months of knowledge and the fourteen days of notice had run when the action was brought. The
Ordinance does not say "clear days", so the action may be brought on the fourteenth day after
the notice. -/
abbrev defam8ActionLies (cal : Calendar) (c : DefamationClaim) : Prop :=
  c.noticeGiven = true ∧ c.noticeInWriting = true ∧ c.noticeSpecifiesMatter = true ∧
  withinPeriod cal defam8NoticeWindow c.knowledgeDay c.noticeDay ∧
  c.noticeDay + defam8NoticeDays ≤ c.suitDay

/-- s. 12: the action is taken within six months after the publication came to the notice or
knowledge of the person defamed. -/
abbrev defam12InTime (cal : Calendar) (c : DefamationClaim) : Prop :=
  withinPeriod cal defam12Limitation c.knowledgeDay c.suitDay

/-- ss. 8 and 12 together. -/
abbrev defamActionMaintainable (cal : Calendar) (c : DefamationClaim) : Prop :=
  defam8ActionLies cal c ∧ defam12InTime cal c

/-- **s. 8:** no notice, an oral notice, or a notice that does not specify the defamatory
matter — no action lies. -/
theorem defam8_formal_notice_indispensable (cal : Calendar) (c : DefamationClaim)
    (h : c.noticeGiven = false ∨ c.noticeInWriting = false ∨ c.noticeSpecifiesMatter = false) :
    ¬ defam8ActionLies cal c := by
  intro ha
  cases h with
  | inl h1 => exact bool_absurd ha.1 h1
  | inr h =>
    cases h with
    | inl h2 => exact bool_absurd ha.2.1 h2
    | inr h3 => exact bool_absurd ha.2.2.1 h3

/-- **s. 8:** a notice given after the two months is fatal, whenever the suit is brought. -/
theorem defam8_late_notice_fatal (cal : Calendar) (c : DefamationClaim)
    (h : afterExpiry cal defam8NoticeWindow c.knowledgeDay c.noticeDay) :
    ¬ defam8ActionLies cal c :=
  fun ha => within_not_after cal _ _ _ ha.2.2.2.1 h

/-- **s. 8:** an action brought before the fourteen days of notice have run does not lie. -/
theorem defam8_premature_action (cal : Calendar) (c : DefamationClaim)
    (h : c.suitDay < c.noticeDay + 14) : ¬ defam8ActionLies cal c :=
  fun ha => Nat.not_le_of_gt h ha.2.2.2.2

/-- **s. 12:** after six months from knowledge the action is out of time, whatever the notice. -/
theorem defam12_six_month_bar (cal : Calendar) (c : DefamationClaim)
    (h : afterExpiry cal defam12Limitation c.knowledgeDay c.suitDay) :
    ¬ defamActionMaintainable cal c :=
  fun hm => within_not_after cal _ _ _ hm.2 h

/-- **ss. 8 and 12 — the plaintiff's window:** a maintainable action was noticed within two
months of knowledge, and brought not before the fourteenth day after the notice and not after
six months from knowledge. -/
theorem defam_action_window (cal : Calendar) (c : DefamationClaim)
    (h : defamActionMaintainable cal c) :
    c.noticeDay ≤ cal.expiry .months 2 c.knowledgeDay ∧ c.noticeDay + 14 ≤ c.suitDay ∧
    c.suitDay ≤ cal.expiry .months 6 c.knowledgeDay :=
  ⟨h.1.2.2.2.1, h.1.2.2.2.2, h.2⟩

/-- **ss. 8 and 12 are jointly satisfiable to the last day:** on any calendar in which two months
and fourteen days from knowledge do not overrun six months from knowledge, even a notice given
on the last day of the two months leaves a day on which the action is maintainable. -/
theorem defam_last_day_notice_still_leaves_a_suit_day (cal : Calendar) (k n : Nat)
    (hgap : cal.expiry .months 2 k + 14 ≤ cal.expiry .months 6 k)
    (hn : n ≤ cal.expiry .months 2 k) :
    defamActionMaintainable cal ⟨k, true, n, true, true, n + 14⟩ :=
  ⟨⟨rfl, rfl, rfl, hn, Nat.le_refl _⟩, Nat.le_trans (Nat.add_le_add_right hn 14) hgap⟩

/-! ### Sections 4 and 9 — presumed damage and minimum general damages -/

def defam4Text : StatutoryText :=
  { act := "Defamation Ordinance, 2002 (LVI of 2002)"
    citation := "Section 4"
    pdfFile := defamPdf
    pdfPage := 3
    verbatim := "The publication of defamatory matter is an actionable wrong without proof of special damage to the person defamed and where defamation is proved, damage shall be presumed." }

def defam9Text : StatutoryText :=
  { act := "Defamation Ordinance, 2002 (LVI of 2002)"
    citation := "Section 9 and proviso"
    pdfFile := defamPdf
    pdfPage := 4
    verbatim := "pay reasonable compensatory damages as general damages with a minimum of Rs.50,000 (Rupees fifty thousand) | and in addition thereto, any special damage incurred that is proved by the plaintiff to the satisfaction of the Court | Provided that in case of the originator the minimum compensatory damages as general damages shall be three hundred thousand rupees" }

def defam9MinGeneralDamages : Nat := 50000
def defam9MinGeneralDamagesOriginator : Nat := 300000

/-- s. 9 with its proviso: the floor on general damages, in rupees. -/
def defam9Floor (originator : Bool) : Nat :=
  match originator with
  | true => defam9MinGeneralDamagesOriginator
  | false => defam9MinGeneralDamages

/-- s. 9: because s. 9 uses permissive "the court may pass order", this predicate applies when
the Court passes an order awarding damages — general damages at or above the floor, plus special
damage only so far as proved. -/
abbrev defam9AwardValid (originator : Bool) (general special provenSpecial : Nat) : Prop :=
  defam9Floor originator ≤ general ∧ special ≤ provenSpecial

/-- **s. 9 — the minimums exactly as printed:** Rs. 50,000, and Rs. 300,000 against the
originator — six times the ordinary minimum. -/
theorem defam9_exact_minimums :
    defam9Floor false = 50000 ∧ defam9Floor true = 300000 ∧
    defam9Floor true = 6 * defam9Floor false :=
  ⟨rfl, rfl, rfl⟩

/-- **ss. 4 and 9:** with no special damage proved at all the award is still at least the floor
(damage is presumed), and the total award never falls below it. -/
theorem defam9_floor_binds_without_special_damage (originator : Bool) (general special : Nat) :
    (defam9AwardValid originator general 0 0 ↔ defam9Floor originator ≤ general) ∧
    (∀ proven, defam9AwardValid originator general special proven →
      defam9Floor originator ≤ general + special) :=
  ⟨⟨fun h => h.1, fun h => ⟨h, Nat.le_refl 0⟩⟩,
   fun _ h => Nat.le_trans h.1 (Nat.le_add_right _ _)⟩

/-- **s. 9:** one rupee below either minimum is not a valid award, and an award good against an
originator is good against anyone. -/
theorem defam9_floors_are_tight (general special proven : Nat) :
    ¬ defam9AwardValid false 49999 0 0 ∧ ¬ defam9AwardValid true 299999 0 0 ∧
    (defam9AwardValid true general special proven →
      defam9AwardValid false general special proven) :=
  ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide),
   fun h => ⟨Nat.le_trans (by decide : defam9Floor false ≤ defam9Floor true) h.1, h.2⟩⟩

/-! ### Sections 14 and 15 — trial and appeal clocks -/

def defam14Text : StatutoryText :=
  { act := "Defamation Ordinance, 2002 (LVI of 2002)"
    citation := "Section 14"
    pdfFile := defamPdf
    pdfPage := 5
    verbatim := "The Court shall decide a case under this Ordinance within a period of ninety days." }

def defam15Text : StatutoryText :=
  { act := "Defamation Ordinance, 2002 (LVI of 2002)"
    citation := "Section 15 and proviso"
    pdfFile := defamPdf
    pdfPage := 5
    verbatim := "An appeal against the final decision and decree of the Court shall lie to the High Court within thirty days and High Court shall decide the appeal within sixty days: | Provided that no appeal shall lie against an interlocutory order of the Court." }

def defam14TrialDays : Nat := 90
def defam15AppealDays : Nat := 30
def defam15AppealDecisionDays : Nat := 60

/-- s. 14: the case is decided within ninety days. The section names no starting point; the
days are counted here from the institution of the case. -/
abbrev defam14DecidedInTime (institutedDay decidedDay : Nat) : Prop :=
  decidedDay ≤ institutedDay + defam14TrialDays

/-- s. 15: an appeal lies only against the final decision and decree, within thirty days. The
section names no explicit starting point; the days are counted here from `decreeDay` (the date of
the final decision and decree). -/
abbrev defam15AppealLies (finalDecree : Bool) (decreeDay filedDay : Nat) : Prop :=
  finalDecree = true ∧ filedDay ≤ decreeDay + defam15AppealDays

/-- s. 15: the High Court decides the appeal within sixty days. The section names no explicit
starting point; the days are counted here from `filedDay` (the date the appeal is filed). -/
abbrev defam15AppealDecidedInTime (filedDay decidedDay : Nat) : Prop :=
  decidedDay ≤ filedDay + defam15AppealDecisionDays

/-- **s. 15:** the thirtieth day is in time and the thirty-first is not; no interlocutory order
is appealable on any day. -/
theorem defam15_appeal_boundary (d f : Nat) :
    defam15AppealLies true d (d + 30) ∧ ¬ defam15AppealLies true d (d + 31) ∧
    ¬ defam15AppealLies false d f :=
  ⟨⟨rfl, Nat.le_refl _⟩, fun h => Nat.not_succ_le_self _ h.2, fun h => Bool.noConfusion h.1⟩

/-- **ss. 14 and 15 — end to end:** if every clock is met, a defamation case is finally decided
on appeal within 180 days of its institution (90 + 30 + 60). -/
theorem defam_end_to_end_180_days (instituted decided appealFiled appealDecided : Nat)
    (h1 : defam14DecidedInTime instituted decided)
    (h2 : defam15AppealLies true decided appealFiled)
    (h3 : defam15AppealDecidedInTime appealFiled appealDecided) :
    appealDecided ≤ instituted + 180 :=
  Nat.le_trans h3
    (Nat.add_le_add_right (Nat.le_trans h2.2 (Nat.add_le_add_right h1 30)) 60)

/-- **Defamation Ordinance — every figure formalized above, exactly as printed.** -/
theorem defam_exact_figures :
    defam8NoticeWindow = ⟨2, .months⟩ ∧ defam8NoticeDays = 14 ∧
    defam12Limitation = ⟨6, .months⟩ ∧ defam9MinGeneralDamages = 50000 ∧
    defam9MinGeneralDamagesOriginator = 300000 ∧ defam14TrialDays = 90 ∧
    defam15AppealDays = 30 ∧ defam15AppealDecisionDays = 60 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part VI. Across the five statutes -/

def defam10Text : StatutoryText :=
  { act := "Defamation Ordinance, 2002 (LVI of 2002)"
    citation := "Section 10"
    pdfFile := defamPdf
    pdfPage := 4
    verbatim := "The Code of Civil Procedure, 1908 (Act No.V of 1908) and the Qanun-e-Shahadat, 1984 (P.O. No 10 of 1984) shall mutatis mutandis, apply to the proceedings under this Ordinance" }

/-- **Defamation Ordinance s. 10 with CPC s. 48:** the Code applies to proceedings under the
Ordinance, so a damages decree (not an injunction, not an art. 183 decree) on which execution
has once been applied for is barred on a fresh application after six years, absent fraud or
force. -/
theorem defam_damages_decree_execution_barred_after_six_years (cal : Calendar)
    (anchorDay presentedDay : Nat)
    (h : afterExpiry cal cpc48ExecutionPeriod anchorDay presentedDay) :
    cpc48Barred cal ⟨false, true, false, anchorDay, presentedDay, false, 0⟩ :=
  cpc48_barred_after_six_years cal _ rfl rfl rfl h rfl

/-- **Appeal and revision windows side by side:** Defamation s. 15 (30 days) is half of AML s. 23
(60 days), which is shorter than CPC s. 115 and AML s. 7J (90 days each); and the least a
Court may award for defamation (Rs. 50,000) is five times the most it may award under CPC
s. 95 (Rs. 10,000). -/
theorem windows_and_amounts_compared :
    aml23AppealDays = 2 * defam15AppealDays ∧ aml23AppealDays < cpc115FilingDays ∧
    cpc115FilingDays = aml7JAppealDays ∧ cpc115FilingDays = defam14TrialDays ∧
    defam9MinGeneralDamages = 5 * cpc95Ceiling :=
  ⟨rfl, by decide, rfl, rfl, rfl⟩

/-- **The `Lawful` interface is inhabited**, so no theorem above that assumes a lawful calendar
is vacuous. -/
theorem lawful_calendar_exists : ∃ cal : Calendar, cal.Lawful :=
  ⟨schematicCalendar, schematicCalendar_lawful⟩

/-- Worked example on the schematic calendar (lengths not statutory) — CPC s. 48: a fresh
application on the last day of the six years is not barred; the next day it is. -/
theorem cpc48_example :
    ¬ cpc48Barred schematicCalendar ⟨false, true, false, 0, 2190, false, 0⟩ ∧
    cpc48Barred schematicCalendar ⟨false, true, false, 0, 2191, false, 0⟩ := by
  decide

/-- Worked example on the schematic calendar (lengths not statutory) — Art. 128: marriage on day
0, dissolved on day 1000, mother unmarried, no exception. Day 174 (six lunar months) is the
first qualifying birth day and day 173 does not qualify. -/
theorem qso128_example_lower_edge :
    qso128ConclusiveProof schematicCalendar
      ⟨true, 0, true, 1000, 174, true, false, false, 0, false⟩ ∧
    ¬ qso128ConclusiveProof schematicCalendar
      ⟨true, 0, true, 1000, 173, true, false, false, 0, false⟩ := by
  decide

/-- The same marriage: day 1730 (two years after the dissolution) is the last qualifying birth
day and day 1731 does not qualify. -/
theorem qso128_example_upper_edge :
    qso128ConclusiveProof schematicCalendar
      ⟨true, 0, true, 1000, 1730, true, false, false, 0, false⟩ ∧
    ¬ qso128ConclusiveProof schematicCalendar
      ⟨true, 0, true, 1000, 1731, true, false, false, 0, false⟩ := by
  decide

/-- Worked example on the schematic calendar (lengths not statutory) — Defamation ss. 8 and 12:
knowledge on day 0; notice on day 60 and suit on day 74 is maintainable; a notice on day 61
is too late; and a suit on day 181 is out of time. -/
theorem defam_example :
    defamActionMaintainable schematicCalendar ⟨0, true, 60, true, true, 74⟩ ∧
    ¬ defamActionMaintainable schematicCalendar ⟨0, true, 61, true, true, 75⟩ ∧
    ¬ defamActionMaintainable schematicCalendar ⟨0, true, 60, true, true, 181⟩ := by
  decide

end Statutes.CivilRemediesAndAML
