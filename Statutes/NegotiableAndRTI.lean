import Statutes.Source
import Statutes.Limitation

/-! # Negotiable Instruments Act, 1881 & Right of Access to Information Act, 2017
Formalization, from the official Pakistan Code PDFs, of:

**Part I — Negotiable Instruments Act, 1881 (XXVI of 1881)**
1. Section 22 — maturity and the three days of grace (none for demand / sight / presentment)
2. Section 23 — maturity in months, with month-end clamping (all 3 official Illustrations)
3. Section 24 — maturity in days, excluding the day of the date
4. Section 25 — a maturity day falling on a public holiday moves to the *next preceding*
   business day
5. The **public-holiday inversion theorem**: NIA s. 25 moves strictly *backward* while
   Limitation Act s. 4 (`Statutes.Limitation`) moves strictly *forward* when evaluated
   on a shared holiday/court-closure predicate.

**Part II — Right of Access to Information Act, 2017 (XXXIV of 2017)**
An executable request/appeal state machine (`RTIState`, `RTIStep`, `RTIReach`) covering
ss. 12, 13(2)(b), 13(4), 14(1)–(3), 17(1) and 17(3), with universal response-time bounds
proved over every reachable trace and shown tight by executable witness traces, plus the
s. 20(1)(f) salary-linked fine cap. The appeal-stage bounds (e.g. `rti_appeal_stage_bounds`,
Commission clock `≤ 60` days) are properties of the model's clock-bounded transitions: the model
only lets each clock advance up to its statutory limit.

Every formalized rule sits beside its verbatim `StatutoryText`. All hand-written theorems are
kernel-checked with zero axioms. (Lean's auto-generated `injEq` lemmas for the structures here
are not hand-written and do depend on `propext`.) -/

namespace Statutes.NegotiableAndRTI

private def niaPdf : String :=
  "pdfs/administrator2bbb145adb573172ec68151f4e70dfb5-7a7616c004f0.pdf"

private def rtiPdf : String :=
  "pdfs/administrator3599d65bc5ecb2dd1915d04c7db91e8f-28cab27bed86.pdf"

/-! ## Part I. Negotiable Instruments Act, 1881 -/

/-! ### Gregorian calendar and the ordinal-day timeline -/

/-- Raw Gregorian calendar fields; `Date.isValid` characterizes actual dates. -/
structure Date where
  year  : Nat
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr

def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 => 31
  | 2 => if isLeapYear y then 29 else 28
  | 3 => 31
  | 4 => 30
  | 5 => 31
  | 6 => 30
  | 7 => 31
  | 8 => 31
  | 9 => 30
  | 10 => 31
  | 11 => 30
  | 12 => 31
  | _ => 0

/-- A Gregorian date in the model, starting on 1 January of year 1. -/
def Date.isValid (d : Date) : Prop :=
  1 ≤ d.year ∧ 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysInMonth d.year d.month

private theorem daysInMonth_pos (y : Nat) :
    ∀ n, n < 12 → 1 ≤ daysInMonth y (n + 1)
  | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
  | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => Nat.zero_lt_succ _
  | 1, _ => by
    change 1 ≤ (if isLeapYear y then 29 else 28)
    cases isLeapYear y <;> decide
  | n + 12, h => False.elim (Nat.not_le_of_gt h (Nat.le_add_left 12 n))

-- Prove the fixed-divisor bound directly; the library's `Nat.mod_lt` uses `propext`.
private theorem modTwelve_lt (x : Nat) : x % 12 < 12 := by
  have goBound : ∀ (fuel a : Nat) (hfuel : a < fuel),
      Nat.modCore.go 12 (by decide) fuel a hfuel < 12 := by
    intro fuel
    induction fuel with
    | zero => intro a h; exact False.elim (Nat.not_lt_zero a h)
    | succ fuel ih =>
      intro a h
      rw [Nat.modCore.go.eq_2]
      split
      · exact ih _ _
      · rename_i hle
        exact Nat.lt_of_not_ge hle
  cases x with
  | zero => decide
  | succ x =>
    change (if 12 ≤ x + 1 then Nat.modCore (x + 1) 12 else x + 1) < 12
    split
    · unfold Nat.modCore
      rw [dif_pos (show 0 < 12 by decide)]
      exact goBound _ _ _
    · rename_i hle
      exact Nat.lt_of_not_ge hle

/-- Days in all years strictly before year `y` (proleptic Gregorian, from 1 Jan of year 1). -/
def daysBeforeYear (y : Nat) : Nat :=
  let p := y - 1
  365 * p + p / 4 - p / 100 + p / 400

/-- Days in the months of year `y` strictly before month `m`. -/
def daysBeforeMonth (y : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => daysBeforeMonth y m + daysInMonth y m

/-- Ordinal day number for a valid date (1 Jan of year 1 is day `1`). The holiday rules work on this timeline,
which is the same `Nat` day-line used by `Statutes.Limitation.isSuitTimely`. -/
def toOrdinal (d : Date) : Nat :=
  daysBeforeYear d.year + daysBeforeMonth d.year d.month + d.day

private def yearSearch (n : Nat) : Nat → Nat → Nat
  | 0, y => y
  | f + 1, y => if daysBeforeYear (y + 1) < n then yearSearch n f (y + 1) else y

private def monthSearch (y r : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => if daysBeforeMonth y (m + 1) < r then m + 1 else monthSearch y r m

/-- Inverse of `toOrdinal` on positive ordinals (the year estimate is within 3 years below the true year, so a
fuel of 4 upward steps suffices). -/
def ofOrdinal (n : Nat) : Date :=
  let y := yearSearch n 4 (max 1 (n * 400 / 146097 - 1))
  let r := n - daysBeforeYear y
  let m := monthSearch y r 12
  { year := y, month := m, day := r - daysBeforeMonth y m }

/-- Calendar day `n` days after `d`. -/
def addDays (d : Date) (n : Nat) : Date :=
  ofOrdinal (toOrdinal d + n)

theorem calendar_roundtrip_samples :
    ofOrdinal (toOrdinal ⟨1878, 2, 28⟩) = ⟨1878, 2, 28⟩ ∧
    ofOrdinal (toOrdinal ⟨2024, 2, 29⟩) = ⟨2024, 2, 29⟩ ∧
    ofOrdinal (toOrdinal ⟨2025, 12, 31⟩) = ⟨2025, 12, 31⟩ ∧
    ofOrdinal (toOrdinal ⟨2000, 1, 1⟩) = ⟨2000, 1, 1⟩ ∧
    addDays ⟨1900, 2, 28⟩ 1 = ⟨1900, 3, 1⟩ ∧
    addDays ⟨2000, 2, 28⟩ 1 = ⟨2000, 2, 29⟩ := by
  decide +kernel

/-! ### Section 22 — Maturity and days of grace -/

def nia22MaturityText : StatutoryText :=
  { act := "Negotiable Instruments Act, 1881 (XXVI of 1881)"
    citation := "Section 22"
    pdfFile := niaPdf
    pdfPage := 15
    verbatim := "The maturity of a promissory note or bill of exchange is the date at which it falls due." }

def nia22GraceText : StatutoryText :=
  { act := "Negotiable Instruments Act, 1881 (XXVI of 1881)"
    citation := "Section 22 (Days of grace)"
    pdfFile := niaPdf
    pdfPage := 15
    verbatim := "Every promissory note or bill of exchange which is not expressed to be payable on demand, at sight or on presentment is at maturity on the third day after the day on which it is expressed to be payable." }

/-- Statutory days of grace under s. 22. -/
def daysOfGrace : Nat := 3

/-! ### Section 23 — Maturity of instruments payable so many months after date or sight -/

def nia23Text : StatutoryText :=
  { act := "Negotiable Instruments Act, 1881 (XXVI of 1881)"
    citation := "Section 23"
    pdfFile := niaPdf
    pdfPage := 15
    verbatim := "In calculating the date at which a promissory note or bill of exchange, made payable a stated number of months after date or after sight, or after a certain event, is at maturity, the period stated shall be held to terminate on the day of the month which corresponds with the day on which the instrument is dated, or presented for acceptance or sight, or noted for non-acceptance, or protested for non-acceptance, or the event happens, or, where the instrument is a bill of exchange made payable a stated number of months after sight and has been accepted for honour, with the day on which it was so accepted. If the month in which the period would terminate has no corresponding day, the period shall be held to terminate on the last day of such month." }

/-- Section 23: the period of `n` months from the caller-selected valid statutory anchor `a` (the date of the
instrument, presentment for acceptance or sight, noting/protest for non-acceptance, the
event, or acceptance for honour) terminates on the corresponding day of the target month,
or on the LAST day of that month when it has no corresponding day. -/
def s23MonthsAfter (a : Date) (n : Nat) : Date :=
  let total := (a.month - 1) + n
  let y := a.year + total / 12
  let m := total % 12 + 1
  { year := y, month := m,
    day := if a.day ≤ daysInMonth y m then a.day else daysInMonth y m }

/-- **s. 23 corresponding day:** when the target month has the corresponding day, the period
terminates on exactly that day. -/
theorem s23_corresponding_day (a : Date) (n : Nat)
    (h : a.day ≤ daysInMonth (s23MonthsAfter a n).year (s23MonthsAfter a n).month) :
    (s23MonthsAfter a n).day = a.day := by
  dsimp only [s23MonthsAfter] at h ⊢
  rw [if_pos h]

/-- **s. 23 month-end clamping:** when the target month has NO corresponding day, the period
terminates on the last day of that month. -/
theorem s23_clamps_to_last_day (a : Date) (n : Nat)
    (h : daysInMonth (s23MonthsAfter a n).year (s23MonthsAfter a n).month < a.day) :
    (s23MonthsAfter a n).day =
      daysInMonth (s23MonthsAfter a n).year (s23MonthsAfter a n).month := by
  dsimp only [s23MonthsAfter] at h ⊢
  rw [if_neg (Nat.not_le_of_gt h)]

/-- **s. 23 upper bounds:** the terminal day exceeds neither the last day of the target
month nor the anchor's day. Use `s23_preserves_valid_date` for full date validity. -/
theorem s23_day_valid (a : Date) (n : Nat) :
    (s23MonthsAfter a n).day ≤
      daysInMonth (s23MonthsAfter a n).year (s23MonthsAfter a n).month ∧
    (s23MonthsAfter a n).day ≤ a.day := by
  dsimp only [s23MonthsAfter]
  by_cases h : a.day ≤ daysInMonth (a.year + (a.month - 1 + n) / 12) ((a.month - 1 + n) % 12 + 1)
  · rw [if_pos h]; exact ⟨h, Nat.le_refl _⟩
  · rw [if_neg h]
    exact ⟨Nat.le_refl _, Nat.le_of_lt (Nat.lt_of_not_ge h)⟩

/-- **s. 23 preserves validity:** a valid anchor always gives a valid terminal date. -/
theorem s23_preserves_valid_date (d : Date) (n : Nat) (hd : d.isValid) :
    (s23MonthsAfter d n).isValid := by
  let total := d.month - 1 + n
  let y := d.year + total / 12
  let m := total % 12 + 1
  have hm : total % 12 < 12 := modTwelve_lt total
  refine ⟨Nat.le_trans hd.1 (Nat.le_add_right _ _), Nat.zero_lt_succ _, hm,
    ?_, (s23_day_valid d n).1⟩
  change 1 ≤ (if d.day ≤ daysInMonth y m then d.day else daysInMonth y m)
  by_cases h : d.day ≤ daysInMonth y m
  · rw [if_pos h]; exact hd.2.2.2.1
  · rw [if_neg h]; exact daysInMonth_pos y _ hm

example : ¬ (⟨2025, 1, 0⟩ : Date).isValid :=
  fun h => Nat.not_succ_le_zero 0 h.2.2.2.1

/-! ### Section 24 — Maturity of instruments payable so many days after date or sight -/

def nia24Text : StatutoryText :=
  { act := "Negotiable Instruments Act, 1881 (XXVI of 1881)"
    citation := "Section 24"
    pdfFile := niaPdf
    pdfPage := 15
    verbatim := "In calculating the date at which a promissory note or bill of exchange made payable a certain number of days after date or after sight or after a certain event is at maturity, the day of the date, or of presentment for acceptance or sight, or of protest for non-acceptance, or on which the event happens, shall be excluded." }

/-- The consecutive days `first, first+1, …` (`k` of them). -/
def countFrom (first : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => first :: countFrom (first + 1) k

/-- Section 24: the `n` counted days of the period run from the day AFTER the caller-selected
statutory anchor day (the anchor day itself is excluded). -/
def s24CountedDays (anchorOrd n : Nat) : List Nat :=
  countFrom (anchorOrd + 1) n

/-- Section 24: the period of `n` days terminates on ordinal day `anchor + n`. -/
def s24DaysAfterOrd (anchorOrd n : Nat) : Nat :=
  anchorOrd + n

theorem countFrom_length (first k : Nat) : (countFrom first k).length = k := by
  induction k generalizing first with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih (first + 1))

theorem countFrom_bounds (first k x : Nat) (hx : x ∈ countFrom first k) :
    first ≤ x ∧ x < first + k := by
  induction k generalizing first with
  | zero => cases hx
  | succ k ih =>
    cases hx with
    | head =>
      exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) _)⟩
    | tail _ htl =>
      have ⟨h1, h2⟩ := ih (first + 1) htl
      refine ⟨Nat.le_of_succ_le h1, ?_⟩
      rw [Nat.add_assoc, Nat.add_comm 1 k] at h2
      exact h2

theorem countFrom_last (first k : Nat) :
    (first + k) ∈ countFrom first (k + 1) := by
  induction k generalizing first with
  | zero => exact List.Mem.head _
  | succ k ih =>
    apply List.Mem.tail
    have h := ih (first + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 k] at h
    exact h

/-- **s. 24 exclusion theorem:** the anchor day is NEVER counted; exactly `n` days are
counted, all strictly after the anchor and none after the terminal day `anchor + n`, and
(for `n ≥ 1`) the terminal day is itself counted. -/
theorem s24_excludes_anchor_day (anchorOrd n : Nat) :
    (s24CountedDays anchorOrd n).length = n ∧
    (∀ x, x ∈ s24CountedDays anchorOrd n → anchorOrd < x ∧ x ≤ s24DaysAfterOrd anchorOrd n) ∧
    (0 < n → s24DaysAfterOrd anchorOrd n ∈ s24CountedDays anchorOrd n) := by
  refine ⟨countFrom_length _ _, ?_, ?_⟩
  · intro x hx
    have ⟨h1, h2⟩ := countFrom_bounds _ _ _ hx
    refine ⟨h1, ?_⟩
    rw [Nat.add_right_comm] at h2
    exact Nat.le_of_lt_succ h2
  · intro hn
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ k =>
      have h := countFrom_last (anchorOrd + 1) k
      dsimp only [s24DaysAfterOrd, s24CountedDays]
      rw [Nat.add_assoc, Nat.add_comm 1 k] at h
      exact h

/-! ### Section 22 pipeline: expressed payable date + 3 days of grace -/

/-- How the instrument is expressed to be payable. The caller supplies the statutory
demand, sight, or presentment classification (ss. 19, 21 and 22) and the applicable valid
anchor date for terms under ss. 23 and 24; the arithmetic does not infer these facts. -/
inductive PaymentTerm where
  | onDemand
  | atSight
  | onPresentment
  | onFixedDate (d : Date)
  | monthsAfter (anchor : Date) (n : Nat)
  | daysAfter (anchor : Date) (n : Nat)
  deriving DecidableEq, Repr

/-- Ordinal day on which the instrument is *expressed* to be payable (`none` for instruments
payable on demand, at sight or on presentment, which have no fixed date). -/
def expressedPayableOrd : PaymentTerm → Option Nat
  | .onDemand => none
  | .atSight => none
  | .onPresentment => none
  | .onFixedDate d => some (toOrdinal d)
  | .monthsAfter a n => some (toOrdinal (s23MonthsAfter a n))
  | .daysAfter a n => some (s24DaysAfterOrd (toOrdinal a) n)

/-- Section 22: maturity (ordinal day) is the THIRD day after the expressed payable day. -/
def s22MaturityOrd (t : PaymentTerm) : Option Nat :=
  match expressedPayableOrd t with
  | none => none
  | some e => some (e + daysOfGrace)

def s22MaturityDate (t : PaymentTerm) : Option Date :=
  match s22MaturityOrd t with
  | none => none
  | some m => some (ofOrdinal m)

/-- **s. 22 no grace on demand:** instruments payable on demand, at sight or on presentment
receive no days of grace and have no fixed statutory maturity date. -/
theorem s22_no_grace_on_demand :
    s22MaturityOrd .onDemand = none ∧ s22MaturityOrd .atSight = none ∧
    s22MaturityOrd .onPresentment = none := ⟨rfl, rfl, rfl⟩

/-- **s. 22 exactly three days of grace** for every instrument with an expressed date. -/
theorem s22_three_days_grace (t : PaymentTerm) (e : Nat) (h : expressedPayableOrd t = some e) :
    s22MaturityOrd t = some (e + 3) := by
  dsimp only [s22MaturityOrd]
  rw [h]
  rfl

/-- **s. 22 + s. 24:** a note payable `n` days after date matures `n + 3` days after the
date (the date itself excluded). -/
theorem s22_s24_days_after (a : Date) (n : Nat) :
    s22MaturityOrd (.daysAfter a n) = some (toOrdinal a + n + 3) := rfl

/-! ### Official Illustrations to Section 23 -/

def nia23IllustrationAText : StatutoryText :=
  { act := "Negotiable Instruments Act, 1881 (XXVI of 1881)"
    citation := "Section 23, Illustration (a)"
    pdfFile := niaPdf
    pdfPage := 15
    verbatim := "A negotiable instrument, dated 29th January 1878, is made payable at one month after date. The instrument is at maturity on the third day after the 28th February 1878." }

/-- **Official Illustration 23(a):** 29 Jan 1878 + 1 month → no 29 Feb in 1878 → period ends
28 Feb 1878 (clamped); at maturity three days later, on 3 Mar 1878. -/
theorem s23_illustration_a :
    s23MonthsAfter ⟨1878, 1, 29⟩ 1 = ⟨1878, 2, 28⟩ ∧
    s22MaturityDate (.monthsAfter ⟨1878, 1, 29⟩ 1) = some ⟨1878, 3, 3⟩ := by
  decide +kernel

def nia23IllustrationBText : StatutoryText :=
  { act := "Negotiable Instruments Act, 1881 (XXVI of 1881)"
    citation := "Section 23, Illustration (b)"
    pdfFile := niaPdf
    pdfPage := 15
    verbatim := "A negotiable instrument, dated 30th August 1878, is made payable three months after date. The instrument is at maturity on the 3rd December 1878." }

/-- **Official Illustration 23(b):** 30 Aug 1878 + 3 months → 30 Nov 1878 → 3 Dec 1878. -/
theorem s23_illustration_b :
    s23MonthsAfter ⟨1878, 8, 30⟩ 3 = ⟨1878, 11, 30⟩ ∧
    s22MaturityDate (.monthsAfter ⟨1878, 8, 30⟩ 3) = some ⟨1878, 12, 3⟩ := by
  decide +kernel

def nia23IllustrationCText : StatutoryText :=
  { act := "Negotiable Instruments Act, 1881 (XXVI of 1881)"
    citation := "Section 23, Illustration (c)"
    pdfFile := niaPdf
    pdfPage := 15
    verbatim := "A promissory note or bill of exchange, dated 31st August 1878, is made payable three months after date. The instrument is at maturity on the 3rd December 1878." }

/-- **Official Illustration 23(c):** 31 Aug 1878 + 3 months → no 31 Nov → clamped to
30 Nov 1878 → 3 Dec 1878. -/
theorem s23_illustration_c :
    s23MonthsAfter ⟨1878, 8, 31⟩ 3 = ⟨1878, 11, 30⟩ ∧
    s22MaturityDate (.monthsAfter ⟨1878, 8, 31⟩ 3) = some ⟨1878, 12, 3⟩ := by
  decide +kernel

/-- **Illustrations (b) & (c) converge:** two instruments dated on different days mature on
the same day — s. 23 month arithmetic is not injective. -/
theorem s23_illustrations_b_c_converge :
    (⟨1878, 8, 30⟩ : Date) ≠ ⟨1878, 8, 31⟩ ∧
    s22MaturityOrd (.monthsAfter ⟨1878, 8, 30⟩ 3) =
      s22MaturityOrd (.monthsAfter ⟨1878, 8, 31⟩ 3) := by
  decide +kernel

/-- **Leap-year sensitivity of s. 23:** a one-month bill dated 31 January ends its period on
29 Feb in the leap year 2024 but on 28 Feb in 2025; the century year 1900 is not leap. -/
theorem s23_leap_year_clamping :
    s23MonthsAfter ⟨2024, 1, 31⟩ 1 = ⟨2024, 2, 29⟩ ∧
    s23MonthsAfter ⟨2025, 1, 31⟩ 1 = ⟨2025, 2, 28⟩ ∧
    s23MonthsAfter ⟨1900, 1, 31⟩ 1 = ⟨1900, 2, 28⟩ ∧
    s23MonthsAfter ⟨2024, 11, 30⟩ 3 = ⟨2025, 2, 28⟩ := by
  decide +kernel

/-- **s. 24 worked example:** a note dated 1 Jan 2025 payable 60 days after date: the period
ends 2 Mar 2025 (1 Jan excluded) and the note is at maturity on 5 Mar 2025. -/
theorem s24_example_sixty_days :
    ofOrdinal (s24DaysAfterOrd (toOrdinal ⟨2025, 1, 1⟩) 60) = ⟨2025, 3, 2⟩ ∧
    s22MaturityDate (.daysAfter ⟨2025, 1, 1⟩ 60) = some ⟨2025, 3, 5⟩ := by
  decide +kernel

/-! ### Section 25 — Maturity on a public holiday -/

def nia25Text : StatutoryText :=
  { act := "Negotiable Instruments Act, 1881 (XXVI of 1881)"
    citation := "Section 25"
    pdfFile := niaPdf
    pdfPage := 15
    verbatim := "When the day on which a promissory note or bill of exchange is at maturity is a public holiday, the instrument shall be deemed to be due on the next preceding business day." }

def nia25ExplanationText : StatutoryText :=
  { act := "Negotiable Instruments Act, 1881 (XXVI of 1881)"
    citation := "Section 25, Explanation"
    pdfFile := niaPdf
    pdfPage := 16
    verbatim := "The expression “public holiday” shall mean the day or days declared by the Federal Government, by notification in the official Gazette, to be public holidays." }

/-- The latest positive business-day ordinal strictly before `d` (`none` if no such day
exists). `hol` is the Federal Government's gazetted public-holiday calendar. -/
def precedingBusinessDay (hol : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | 1 => none
  | n + 2 => match hol (n + 1) with
    | true => precedingBusinessDay hol (n + 1)
    | false => some (n + 1)

/-- Section 25: the day on which an instrument maturing on ordinal day `m` is deemed due.
Ordinal `0` is out of domain, and a holiday moves back only if an earlier positive business
day exists. -/
def s25DueDay (hol : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => match hol (n + 1) with
    | true => precedingBusinessDay hol (n + 1)
    | false => some (n + 1)

/-- NIA ss. 22–25: expressed date, three days of grace, and holiday adjustment.
The caller supplies the statutory payment classification and a valid anchor as applicable
(ss. 19, 21, 23 and 24), and the gazetted public-holiday predicate (s. 25). -/
def niaDueDate (hol : Nat → Bool) (t : PaymentTerm) : Option Date :=
  match s22MaturityOrd t with
  | none => none
  | some m => match s25DueDay hol m with
    | none => none
    | some d => some (ofOrdinal d)

theorem precedingBusinessDay_spec (hol : Nat → Bool) :
    ∀ (d r : Nat), precedingBusinessDay hol d = some r →
      1 ≤ r ∧ r < d ∧ hol r = false ∧ ∀ k, r < k → k < d → hol k = true
  | 0, _, h => by cases h
  | 1, _, h => by cases h
  | n + 2, r, h => by
    cases hn : hol (n + 1) with
    | false =>
      have h' : some (n + 1) = some r := by
        rw [precedingBusinessDay, hn] at h; exact h
      cases h'
      refine ⟨Nat.zero_lt_succ n, Nat.lt_succ_self (n + 1), hn, ?_⟩
      intro k hk1 hk2
      exact absurd (Nat.lt_of_lt_of_le hk1 (Nat.le_of_lt_succ hk2)) (Nat.lt_irrefl _)
    | true =>
      have h' : precedingBusinessDay hol (n + 1) = some r := by
        rw [precedingBusinessDay, hn] at h; exact h
      have ⟨hpos, h1, h2, h3⟩ := precedingBusinessDay_spec hol (n + 1) r h'
      refine ⟨hpos, Nat.lt_succ_of_lt h1, h2, ?_⟩
      intro k hk1 hk2
      cases Nat.lt_or_ge k (n + 1) with
      | inl hlt => exact h3 k hk1 hlt
      | inr hge =>
        have hkn : k = n + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hk2) hge
        rw [hkn]; exact hn

/-- Any due day returned by s. 25 belongs to the positive ordinal timeline. -/
theorem s25_due_day_positive (hol : Nat → Bool) (m r : Nat) (hr : s25DueDay hol m = some r) :
    1 ≤ r := by
  cases m with
  | zero => cases hr
  | succ n =>
    cases hm : hol (n + 1) with
    | false =>
      rw [s25DueDay, hm] at hr
      cases hr
      exact Nat.zero_lt_succ n
    | true =>
      rw [s25DueDay, hm] at hr
      exact (precedingBusinessDay_spec hol (n + 1) r hr).1

example :
    s25DueDay (fun _ => false) 0 = none ∧
    s25DueDay (fun d => d == 1) 1 = none ∧
    s25DueDay (fun d => d == 2) 2 = some 1 ∧
    s25DueDay (fun d => d != 0) 2 = none := by
  decide +kernel

/-- **s. 25 business-day fixed point:** a maturity day that is not a public holiday is
unchanged. -/
theorem s25_business_day_unchanged (hol : Nat → Bool) (m : Nat) (hpos : 1 ≤ m) (h : hol m = false) :
    s25DueDay hol m = some m := by
  cases m with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hpos)
  | succ n => rw [s25DueDay, h]

/-- **s. 25 moves strictly backward:** if the maturity day is a public holiday, the
instrument is due on a strictly EARLIER business day, and every day strictly between the
due day and the maturity day is a public holiday (it is the *next preceding* business day). -/
theorem s25_holiday_moves_back (hol : Nat → Bool) (m r : Nat) (hm : hol m = true)
    (hr : s25DueDay hol m = some r) :
    r < m ∧ hol r = false ∧ ∀ k, r < k → k ≤ m → hol k = true := by
  have hr' : precedingBusinessDay hol m = some r := by
    cases m with
    | zero => cases hr
    | succ n => rw [s25DueDay, hm] at hr; exact hr
  have ⟨_, h1, h2, h3⟩ := precedingBusinessDay_spec hol m r hr'
  refine ⟨h1, h2, ?_⟩
  intro k hk1 hk2
  cases Nat.eq_or_lt_of_le hk2 with
  | inl heq => rw [heq]; exact hm
  | inr hlt => exact h3 k hk1 hlt

/-! ### Limitation Act, 1908, s. 4 — the forward re-opening rule (`Statutes.Limitation`) -/

/-- Limitation Act s. 4: the first day on or after `d` on which the Court is open.
`fuel` is the number of candidate days checked, counting `d` as the first candidate
when `fuel` is positive; `none` means no open day was found in that span. -/
def s4ReopenDay (closed : Nat → Bool) (d : Nat) : (fuel : Nat) → Option Nat
  | 0 => none
  | f + 1 => match closed d with
    | true => s4ReopenDay closed (d + 1) f
    | false => some d

theorem s4ReopenDay_spec (closed : Nat → Bool) :
    ∀ (fuel d r : Nat), s4ReopenDay closed d fuel = some r →
      d ≤ r ∧ closed r = false ∧ ∀ k, d ≤ k → k < r → closed k = true := by
  intro fuel
  induction fuel with
  | zero => intro d r h; cases h
  | succ f ih =>
    intro d r h
    cases hd : closed d with
    | false =>
      have h' : some d = some r := by
        have e : s4ReopenDay closed d (f + 1) = some d := by
          dsimp only [s4ReopenDay]; rw [hd]
        rw [← e]; exact h
      cases h'
      refine ⟨Nat.le_refl d, hd, ?_⟩
      intro k hk1 hk2
      exact absurd (Nat.lt_of_le_of_lt hk1 hk2) (Nat.lt_irrefl d)
    | true =>
      have h' : s4ReopenDay closed (d + 1) f = some r := by
        have e : s4ReopenDay closed d (f + 1) = s4ReopenDay closed (d + 1) f := by
          dsimp only [s4ReopenDay]; rw [hd]
        rw [← e]; exact h
      have ⟨h1, h2, h3⟩ := ih (d + 1) r h'
      refine ⟨Nat.le_of_succ_le h1, h2, ?_⟩
      intro k hk1 hk2
      cases Nat.eq_or_lt_of_le hk1 with
      | inl heq => rw [← heq]; exact hd
      | inr hlt => exact h3 k hlt hk2

/-- **s. 4 moves strictly forward:** if the Court is closed on the expiry day, the re-opening
day is strictly LATER. -/
theorem s4_closed_moves_forward (closed : Nat → Bool) (d f r : Nat) (hd : closed d = true)
    (hr : s4ReopenDay closed d f = some r) : d < r := by
  have ⟨h1, h2, _⟩ := s4ReopenDay_spec closed f d r hr
  cases Nat.eq_or_lt_of_le h1 with
  | inl heq =>
    rw [← heq, hd] at h2
    cases h2
  | inr hlt => exact hlt

/-! ### The statutory public-holiday inversion theorem -/

/-- **Public-Holiday Inversion Theorem (NIA s. 25 vs. Limitation Act s. 4).**
The directions are compared using a shared predicate for public holidays and court closures
on the same critical day `m`. These calendars can differ in practice (for example, a bank-only
public holiday under the Zakat First Schedule, Note 3, need not close courts).
If `m` is marked and both searches return a day:
* NIA s. 25 makes the instrument due on a business day `a` strictly BEFORE `m`;
* Limitation Act s. 4 lets the suit be filed on the re-opening day `b` strictly AFTER `m`;
* hence `a + 2 ≤ b` — the two holiday rules point in opposite directions and can never agree;
* and filing on `b` is timely under `Statutes.Limitation.isSuitTimely` although `b > m`. -/
theorem public_holiday_inversion (hol : Nat → Bool) (m f a b : Nat) (pleaded : Bool)
    (hm : hol m = true)
    (ha : s25DueDay hol m = some a) (hb : s4ReopenDay hol m f = some b) :
    a < m ∧ m < b ∧ a + 2 ≤ b ∧ a ≠ b ∧
    Statutes.Limitation.isSuitTimely .ordinary m b true b pleaded = true ∧
    Statutes.Limitation.isSuitTimely .ordinary m a true b pleaded = true := by
  have ⟨h1, _, _⟩ := s25_holiday_moves_back hol m a hm ha
  have h2 := s4_closed_moves_forward hol m f b hm hb
  have h3 : a + 2 ≤ b := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h1 h2)
  refine ⟨h1, h2, h3, ?_, Statutes.Limitation.s4_court_closed_reopen_timely .ordinary m b pleaded, ?_⟩
  · intro hab
    rw [hab] at h1
    exact Nat.lt_irrefl b (Nat.lt_trans h1 h2)
  · dsimp only [Statutes.Limitation.isSuitTimely]
    rw [if_pos (Nat.le_of_lt h1)]

/-- **Inversion converse (agreement on business days):** when positive ordinal `m` is not a holiday, NIA s. 25
and Limitation s. 4 both leave the day unchanged, so they coincide exactly. -/
theorem public_holiday_rules_agree_on_business_days (hol : Nat → Bool) (m f : Nat)
    (hpos : 1 ≤ m) (hm : hol m = false) :
    s25DueDay hol m = some m ∧ s4ReopenDay hol m (f + 1) = some m := by
  refine ⟨s25_business_day_unchanged hol m hpos hm, ?_⟩
  dsimp only [s4ReopenDay]; rw [hm]

/-- **Characterization:** NIA s. 25 and Limitation s. 4 (whenever both produce a day) agree
if and only if the critical day is not a holiday. -/
theorem public_holiday_rules_agree_iff (hol : Nat → Bool) (m f a b : Nat)
    (ha : s25DueDay hol m = some a) (hb : s4ReopenDay hol m f = some b) :
    a = b ↔ hol m = false := by
  constructor
  · intro hab
    cases hm : hol m with
    | false => rfl
    | true =>
      have ⟨_, _, _, hne, _⟩ := public_holiday_inversion hol m f a b false hm ha hb
      exact absurd hab hne
  · intro hm
    have ea : some m = some a := by
      cases m with
      | zero => cases ha
      | succ n => rw [s25DueDay, hm] at ha; exact ha
    have ⟨hb1, hb2, hb3⟩ := s4ReopenDay_spec hol f m b hb
    cases ea
    cases Nat.eq_or_lt_of_le hb1 with
    | inl heq => exact heq
    | inr hlt =>
      have := hb3 m (Nat.le_refl m) hlt
      rw [hm] at this
      cases this

/-- Gazetted holiday calendar containing only Independence Day, 14 August 2025. -/
def independenceDay2025Calendar : Nat → Bool :=
  fun n => n == toOrdinal ⟨2025, 8, 14⟩

/-- **Worked inversion (Independence Day 2025):** a bill dated 11 May 2025 payable three
months after date is expressed payable on 11 Aug 2025 and at maturity on Thursday
14 Aug 2025 (s. 22). That is a public holiday, so the bill is due on Wednesday 13 Aug 2025
(s. 25) — whereas a limitation period expiring on 14 Aug 2025 runs to Friday
15 Aug 2025 (Limitation Act s. 4). -/
theorem independence_day_2025_inversion :
    s23MonthsAfter ⟨2025, 5, 11⟩ 3 = ⟨2025, 8, 11⟩ ∧
    s22MaturityDate (.monthsAfter ⟨2025, 5, 11⟩ 3) = some ⟨2025, 8, 14⟩ ∧
    niaDueDate independenceDay2025Calendar (.monthsAfter ⟨2025, 5, 11⟩ 3) =
      some ⟨2025, 8, 13⟩ ∧
    (match s4ReopenDay independenceDay2025Calendar (toOrdinal ⟨2025, 8, 14⟩) 7 with
      | none => none
      | some d => some (ofOrdinal d)) = some (⟨2025, 8, 15⟩ : Date) := by
  decide +kernel

/-! ## Part II. Right of Access to Information Act, 2017 -/

def rti12NotHeldText : StatutoryText :=
  { act := "Right of Access to Information Act, 2017 (XXXIV of 2017)"
    citation := "Section 12"
    pdfFile := rtiPdf
    pdfPage := 7
    verbatim := "Where a public body does not hold information or record, the applicant shall be informed accordingly within ten working days of the receipt of the request." }

def rti13RejectionGroundsText : StatutoryText :=
  { act := "Right of Access to Information Act, 2017 (XXXIV of 2017)"
    citation := "Section 13(2)(b)"
    pdfFile := rtiPdf
    pdfPage := 8
    verbatim := "(b) the request has been rejected— | (i) on the basis that it does not comply with the provisions of this Act and the rules made thereunder but only after requisite assistance has been offered to the applicant as mentioned in sub-section (2) of section 10; | (ii) on the basis that the information is already available in a generally accessible form | (iii) on the basis that it is incorrect, because it relates to information which is substantially the same information that has already been provided to the same applicant during last six months; or | (iv) in whole or in part, on the basis that the information is exempt subject to section 7 or section 16" }

def rti13PrincipalApprovalText : StatutoryText :=
  { act := "Right of Access to Information Act, 2017 (XXXIV of 2017)"
    citation := "Section 13(4)"
    pdfFile := rtiPdf
    pdfPage := 8
    verbatim := "Where the designated official refuses a request, he shall, before informing the applicant of such refusal, obtain written approval of the principal officer of the public body." }

def rti14ResponseText : StatutoryText :=
  { act := "Right of Access to Information Act, 2017 (XXXIV of 2017)"
    citation := "Section 14(1)"
    pdfFile := rtiPdf
    pdfPage := 8
    verbatim := "Subject to the provisions of this· Act, a public body shall be required to respond to a request as soon as possible and in any case within ten working days of receipt of the request." }

def rti14ExtensionText : StatutoryText :=
  { act := "Right of Access to Information Act, 2017 (XXXIV of 2017)"
    citation := "Section 14(2)"
    pdfFile := rtiPdf
    pdfPage := 8
    verbatim := "The period stipulated in sub-section (1) may be extended by maximum of further ten working days where it is necessary when the request requires a search through a large number of records or records located in different offices or consultation is required with third parties or other public bodies." }

def rti14LifeLibertyText : StatutoryText :=
  { act := "Right of Access to Information Act, 2017 (XXXIV of 2017)"
    citation := "Section 14(3)"
    pdfFile := rtiPdf
    pdfPage := 8
    verbatim := "Information needed to protect the life and liberty of any individual shall be provided within three working days." }

/-- Whether the request concerns information needed to protect life and liberty (s. 14(3)). -/
inductive Urgency where
  | ordinary
  | lifeOrLiberty
  deriving DecidableEq, Repr

/-- The three statutory grounds for the single s. 14(2) extension. -/
inductive ExtensionGround where
  | largeNumberOfRecords
  | recordsInDifferentOffices
  | consultationWithThirdPartiesOrPublicBodies
  deriving DecidableEq, Repr

/-- The four rejection grounds of s. 13(2)(b)(i)–(iv). -/
inductive RejectionGround where
  | nonCompliantAfterAssistance
  | alreadyGenerallyAccessible
  | substantiallySameWithinSixMonths
  | exempt
  deriving DecidableEq, Repr

inductive Decision where
  | provided
  | notHeld
  | rejected (g : RejectionGround)
  deriving DecidableEq, Repr

inductive RTIPhase where
  /-- Request received; designated official processing (s. 13). -/
  | pending
  /-- Decision communicated to the applicant. -/
  | decided (d : Decision)
  /-- Time fixed for decision passed with no decision communicated (s. 17(1)). -/
  | noDecisionInTime
  | appealPending
  | appealDecided
  /-- The s. 17(1) thirty-day appeal window expired without an appeal. -/
  | appealWindowLapsed
  /-- The timeout-triggered appeal window expired, but no decision has been received. -/
  | timeoutAppealWindowLapsed
  deriving DecidableEq, Repr

/-- RTI request state. `workingDays` counts working days since receipt while pending and
freezes at decision or timeout (s. 14); `extensionDays` is zero or the length of the single
extension. `appealWindowDays` counts days from the applicable trigger (receipt of a decision
or timeout, s. 17(1)); `commissionDays` counts days since filing the appeal (s. 17(3)). -/
structure RTIState where
  phase             : RTIPhase
  urgency           : Urgency
  workingDays       : Nat
  extensionDays     : Nat
  principalApproval : Bool
  appealWindowDays  : Nat
  commissionDays    : Nat
  deriving DecidableEq, Repr

/-- Section 14: the time fixed for responding — 10 working days (s. 14(1)), at most 10 more
once extended (s. 14(2)), and 3 working days for life-and-liberty requests (s. 14(3)).

**Modeling choice:** for a life-or-liberty request, the 3-working-day limit governs *every*
response: provision of the information, a refusal under s. 13(2)(b), and a not-held notice.
Refusals and not-held notices could instead be read as still governed by the general
10-working-day limits of ss. 12 and 14(1); the model does not adopt that reading. -/
def responseLimit (s : RTIState) : Nat :=
  match s.urgency with
  | .lifeOrLiberty => 3
  | .ordinary => 10 + s.extensionDays

def RTIState.initial (u : Urgency) : RTIState :=
  { phase := .pending, urgency := u, workingDays := 0, extensionDays := 0,
    principalApproval := false, appealWindowDays := 0, commissionDays := 0 }

/-- Phases from which the applicant may appeal under s. 17(1): a decision with which he is not
satisfied, or no decision within the time fixed. -/
def appealable : RTIPhase → Bool
  | .decided _ => true
  | .noDecisionInTime => true
  | _ => false

private def awaitingLateDecision : RTIPhase → Bool
  | .noDecisionInTime | .timeoutAppealWindowLapsed => true
  | _ => false

private def lapsedPhase : RTIPhase → RTIPhase
  | .noDecisionInTime => .timeoutAppealWindowLapsed
  | _ => .appealWindowLapsed

def rti17AppealText : StatutoryText :=
  { act := "Right of Access to Information Act, 2017 (XXXIV of 2017)"
    citation := "Section 17(1)"
    pdfFile := rtiPdf
    pdfPage := 11
    verbatim := "An applicant who is not satisfied by decision of the designated official or where no decision has been communicated to him within the time fixed for such decision, he may, within a period not exceeding thirty days after either receiving a decision or after the time-limit for such a decision has passed, prefer an appeal to the Information Commission." }

def rti17CommissionDeadlineText : StatutoryText :=
  { act := "Right of Access to Information Act, 2017 (XXXIV of 2017)"
    citation := "Section 17(3)"
    pdfFile := rtiPdf
    pdfPage := 11
    verbatim := "The Information Commission established under section 18 shall decide an appeal under sub-section (1) within a period of sixty days." }

/-- s. 17(1) appeal window (days). -/
def appealWindow : Nat := 30

/-- s. 17(3) Information Commission decision period (days). -/
def commissionPeriod : Nat := 60

/-- The statutory clocks and prior-approval gates of an RTI request (ss. 12–14 and 17).
The model assumes substantive compliance with ss. 10 and 13(1)–(3), s. 16 severability and
residual disclosure, and applicant dissatisfaction when appealing a decision under s. 17(1).
A timeout or late decision records what happened, not lawful performance by the public body. -/
inductive RTIStep : RTIState → RTIState → Prop where
  /-- A working day passes while the request is pending, within the time fixed (s. 14). -/
  | workingDayPasses (s : RTIState) (hp : s.phase = .pending)
      (hlt : s.workingDays < responseLimit s) :
      RTIStep s { s with workingDays := s.workingDays + 1 }
  /-- The single s. 14(2) extension (unavailable to s. 14(3) life-and-liberty requests). -/
  | extend (s : RTIState) (g : ExtensionGround) (extraDays : Nat) (hp : s.phase = .pending)
      (hu : s.urgency = .ordinary) (he : s.extensionDays = 0) (h10 : s.workingDays ≤ 10)
      (hr : 1 ≤ extraDays ∧ extraDays ≤ 10) :
      RTIStep s { s with extensionDays := extraDays }
  /-- The principal officer gives written approval for a refusal (s. 13(4)). -/
  | principalApproves (s : RTIState)
      (hp : s.phase = .pending ∨ awaitingLateDecision s.phase = true) :
      RTIStep s { s with principalApproval := true }
  /-- Information provided (s. 13(2)(a)). -/
  | provide (s : RTIState) (hp : s.phase = .pending) (hlim : s.workingDays ≤ responseLimit s) :
      RTIStep s { s with phase := .decided .provided }
  /-- Applicant informed that the information is not held — within ten working days (s. 12). -/
  | informNotHeld (s : RTIState) (hp : s.phase = .pending)
      (hlim : s.workingDays ≤ responseLimit s) (h10 : s.workingDays ≤ 10) :
      RTIStep s { s with phase := .decided .notHeld }
  /-- Rejection under s. 13(2)(b), only after principal-officer approval (s. 13(4)). -/
  | reject (s : RTIState) (g : RejectionGround) (hp : s.phase = .pending)
      (ha : s.principalApproval = true) (hlim : s.workingDays ≤ responseLimit s) :
      RTIStep s { s with phase := .decided (.rejected g) }
  /-- The statutory deadline passes without a decision, triggering the right to appeal
  under s. 17(1); this is not lawful performance by the public body. -/
  | timeLimitPasses (s : RTIState) (hp : s.phase = .pending)
      (hlim : s.workingDays = responseLimit s) :
      RTIStep s { s with phase := .noDecisionInTime }
  /-- A decision received after timeout, before any appeal was filed, starts a new
  receipt-triggered window under s. 17(1), even if the timeout-triggered window expired. -/
  | provideLate (s : RTIState) (hp : awaitingLateDecision s.phase = true)
      (hlim : s.workingDays = responseLimit s) :
      RTIStep s { s with phase := .decided .provided, appealWindowDays := 0 }
  /-- A late refusal likewise starts a new window and still requires prior written approval. -/
  | rejectLate (s : RTIState) (g : RejectionGround) (hp : awaitingLateDecision s.phase = true)
      (hlim : s.workingDays = responseLimit s) (ha : s.principalApproval = true) :
      RTIStep s { s with phase := .decided (.rejected g), appealWindowDays := 0 }
  /-- A day of the s. 17(1) appeal window passes. -/
  | appealDayPasses (s : RTIState) (ha : appealable s.phase = true)
      (hlt : s.appealWindowDays < appealWindow) :
      RTIStep s { s with appealWindowDays := s.appealWindowDays + 1 }
  /-- Appeal preferred to the Information Commission within the window (s. 17(1)). -/
  | fileAppeal (s : RTIState) (ha : appealable s.phase = true)
      (h30 : s.appealWindowDays ≤ appealWindow) :
      RTIStep s { s with phase := .appealPending }
  /-- The thirty-day window expires with no appeal. -/
  | appealWindowLapses (s : RTIState) (ha : appealable s.phase = true)
      (h30 : s.appealWindowDays = appealWindow) :
      RTIStep s { s with phase := lapsedPhase s.phase }
  /-- A day of the s. 17(3) sixty-day decision period passes. -/
  | commissionDayPasses (s : RTIState) (hp : s.phase = .appealPending)
      (hlt : s.commissionDays < commissionPeriod) :
      RTIStep s { s with commissionDays := s.commissionDays + 1 }
  /-- The Information Commission decides the appeal (s. 17(3)). -/
  | commissionDecides (s : RTIState) (hp : s.phase = .appealPending)
      (h60 : s.commissionDays ≤ commissionPeriod) :
      RTIStep s { s with phase := .appealDecided }

/-- States reachable from a freshly received request. -/
inductive RTIReach : RTIState → Prop where
  | init (u : Urgency) : RTIReach (RTIState.initial u)
  | step {s s' : RTIState} : RTIReach s → RTIStep s s' → RTIReach s'

/-! ### Executable transition function -/

inductive RTIEvent where
  | workingDay
  | extend (g : ExtensionGround) (extraDays : Nat)
  | approve
  | provide
  | notHeld
  | reject (g : RejectionGround)
  /-- Record a statutory timeout, not a timely response. -/
  | timeLimit
  | provideLate
  | rejectLate (g : RejectionGround)
  | appealDay
  | fileAppeal
  | lapse
  | commissionDay
  | commissionDecide
  deriving DecidableEq, Repr

def rtiNext (s : RTIState) : RTIEvent → Option RTIState
  | .workingDay =>
    if s.phase = .pending ∧ s.workingDays < responseLimit s then
      some { s with workingDays := s.workingDays + 1 } else none
  | .extend _ extraDays =>
    if s.phase = .pending ∧ s.urgency = .ordinary ∧ s.extensionDays = 0 ∧
        s.workingDays ≤ 10 ∧ 1 ≤ extraDays ∧ extraDays ≤ 10 then
      some { s with extensionDays := extraDays } else none
  | .approve =>
    if s.phase = .pending ∨ awaitingLateDecision s.phase = true then
      some { s with principalApproval := true } else none
  | .provide =>
    if s.phase = .pending ∧ s.workingDays ≤ responseLimit s then
      some { s with phase := .decided .provided } else none
  | .notHeld =>
    if s.phase = .pending ∧ s.workingDays ≤ responseLimit s ∧ s.workingDays ≤ 10 then
      some { s with phase := .decided .notHeld } else none
  | .reject g =>
    if s.phase = .pending ∧ s.principalApproval = true ∧ s.workingDays ≤ responseLimit s then
      some { s with phase := .decided (.rejected g) } else none
  | .timeLimit =>
    if s.phase = .pending ∧ s.workingDays = responseLimit s then
      some { s with phase := .noDecisionInTime } else none
  | .provideLate =>
    if awaitingLateDecision s.phase = true ∧ s.workingDays = responseLimit s then
      some { s with phase := .decided .provided, appealWindowDays := 0 } else none
  | .rejectLate g =>
    if awaitingLateDecision s.phase = true ∧ s.workingDays = responseLimit s ∧
        s.principalApproval = true then
      some { s with phase := .decided (.rejected g), appealWindowDays := 0 } else none
  | .appealDay =>
    if appealable s.phase = true ∧ s.appealWindowDays < appealWindow then
      some { s with appealWindowDays := s.appealWindowDays + 1 } else none
  | .fileAppeal =>
    if appealable s.phase = true ∧ s.appealWindowDays ≤ appealWindow then
      some { s with phase := .appealPending } else none
  | .lapse =>
    if appealable s.phase = true ∧ s.appealWindowDays = appealWindow then
      some { s with phase := lapsedPhase s.phase } else none
  | .commissionDay =>
    if s.phase = .appealPending ∧ s.commissionDays < commissionPeriod then
      some { s with commissionDays := s.commissionDays + 1 } else none
  | .commissionDecide =>
    if s.phase = .appealPending ∧ s.commissionDays ≤ commissionPeriod then
      some { s with phase := .appealDecided } else none

def runTrace : RTIState → List RTIEvent → Option RTIState
  | s, [] => some s
  | s, e :: es => match rtiNext s e with
    | none => none
    | some s' => runTrace s' es

/-- **Soundness of the executable machine:** every transition computed by `rtiNext`
is admitted by `RTIStep`. -/
theorem rtiNext_sound (s s' : RTIState) (e : RTIEvent) (h : rtiNext s e = some s') :
    RTIStep s s' := by
  -- Each event computes a successor only when its guard supplies the premises of the step.
  have checked {p : Prop} [Decidable p] (t : RTIState)
      (ht : (if p then some t else none) = some s') : p ∧ t = s' := by
    by_cases hp : p
    · rw [if_pos hp] at ht
      cases ht
      exact ⟨hp, rfl⟩
    · rw [if_neg hp] at ht
      cases ht
  cases e with
  | workingDay =>
    unfold rtiNext at h
    obtain ⟨⟨hp, hc⟩, rfl⟩ := checked _ h
    exact RTIStep.workingDayPasses _ hp hc
  | extend g extraDays =>
    unfold rtiNext at h
    obtain ⟨⟨hp, hu, he, h10, hr⟩, rfl⟩ := checked _ h
    exact RTIStep.extend _ g extraDays hp hu he h10 hr
  | approve =>
    unfold rtiNext at h
    obtain ⟨hp, rfl⟩ := checked _ h
    exact RTIStep.principalApproves _ hp
  | provide =>
    unfold rtiNext at h
    obtain ⟨⟨hp, hc⟩, rfl⟩ := checked _ h
    exact RTIStep.provide _ hp hc
  | notHeld =>
    unfold rtiNext at h
    obtain ⟨⟨hp, hc, h10⟩, rfl⟩ := checked _ h
    exact RTIStep.informNotHeld _ hp hc h10
  | reject g =>
    unfold rtiNext at h
    obtain ⟨⟨hp, ha, hc⟩, rfl⟩ := checked _ h
    exact RTIStep.reject _ g hp ha hc
  | timeLimit =>
    unfold rtiNext at h
    obtain ⟨⟨hp, hc⟩, rfl⟩ := checked _ h
    exact RTIStep.timeLimitPasses _ hp hc
  | provideLate =>
    unfold rtiNext at h
    obtain ⟨⟨hp, hc⟩, rfl⟩ := checked _ h
    exact RTIStep.provideLate _ hp hc
  | rejectLate g =>
    unfold rtiNext at h
    obtain ⟨⟨hp, hc, ha⟩, rfl⟩ := checked _ h
    exact RTIStep.rejectLate _ g hp hc ha
  | appealDay =>
    unfold rtiNext at h
    obtain ⟨⟨ha, hc⟩, rfl⟩ := checked _ h
    exact RTIStep.appealDayPasses _ ha hc
  | fileAppeal =>
    unfold rtiNext at h
    obtain ⟨⟨ha, hc⟩, rfl⟩ := checked _ h
    exact RTIStep.fileAppeal _ ha hc
  | lapse =>
    unfold rtiNext at h
    obtain ⟨⟨ha, hc⟩, rfl⟩ := checked _ h
    exact RTIStep.appealWindowLapses _ ha hc
  | commissionDay =>
    unfold rtiNext at h
    obtain ⟨⟨hp, hc⟩, rfl⟩ := checked _ h
    exact RTIStep.commissionDayPasses _ hp hc
  | commissionDecide =>
    unfold rtiNext at h
    obtain ⟨⟨hp, hc⟩, rfl⟩ := checked _ h
    exact RTIStep.commissionDecides _ hp hc

/-- **Trace soundness:** every state produced by running an executable event trace from a
reachable state is itself reachable. -/
theorem runTrace_sound : ∀ (es : List RTIEvent) (s s' : RTIState),
    RTIReach s → runTrace s es = some s' → RTIReach s'
  | [], s, s', hs, h => by
    have h' : some s = some s' := h
    cases h'; exact hs
  | e :: es, s, s', hs, h => by
    cases hn : rtiNext s e with
    | none =>
      have h' : (none : Option RTIState) = some s' := by
        rw [← h]; dsimp only [runTrace]; rw [hn]
      cases h'
    | some t =>
      have h' : runTrace t es = some s' := by
        rw [← h]; dsimp only [runTrace]; rw [hn]
      exact runTrace_sound es t s' (RTIReach.step hs (rtiNext_sound s t e hn)) h'

/-! ### Reachability invariant -/

structure RTIInv (s : RTIState) : Prop where
  clock      : s.workingDays ≤ responseLimit s
  extBound   : s.extensionDays ≤ 10
  extOrd     : 0 < s.extensionDays → s.urgency = .ordinary
  window     : s.appealWindowDays ≤ appealWindow
  commission : s.commissionDays ≤ commissionPeriod
  notHeld    : s.phase = .decided .notHeld → s.workingDays ≤ 10
  rejected   : ∀ g, s.phase = .decided (.rejected g) → s.principalApproval = true

theorem rtiInv_init (u : Urgency) : RTIInv (RTIState.initial u) :=
  { clock := Nat.zero_le _
    extBound := Nat.zero_le _
    extOrd := fun h => False.elim (Nat.lt_irrefl 0 h)
    window := Nat.zero_le _
    commission := Nat.zero_le _
    notHeld := fun h => by cases h
    rejected := fun _ h => by cases h }

theorem rtiInv_step {s s' : RTIState} (inv : RTIInv s) (st : RTIStep s s') : RTIInv s' := by
  cases st with
  | workingDayPasses hp hlt =>
    exact { clock := Nat.succ_le_of_lt hlt, extBound := inv.extBound, extOrd := inv.extOrd,
            window := inv.window,
            commission := inv.commission
            notHeld := fun h => by rw [hp] at h; cases h
            rejected := fun _ h => by rw [hp] at h; cases h }
  | extend g extraDays hp hu he h10 hr =>
    refine { clock := ?_, extBound := hr.2, extOrd := fun _ => hu, window := inv.window,
             commission := inv.commission, notHeld := inv.notHeld, rejected := inv.rejected }
    dsimp only [responseLimit]
    rw [hu]
    exact Nat.le_trans h10 (Nat.le_add_right 10 extraDays)
  | principalApproves hp =>
    exact { clock := inv.clock, extBound := inv.extBound, extOrd := inv.extOrd, window := inv.window,
            commission := inv.commission, notHeld := inv.notHeld
            rejected := fun _ _ => rfl }
  | provide hp hlim =>
    exact { clock := hlim, extBound := inv.extBound, extOrd := inv.extOrd, window := inv.window,
            commission := inv.commission
            notHeld := fun h => by cases h
            rejected := fun _ h => by cases h }
  | informNotHeld hp hlim h10 =>
    exact { clock := hlim, extBound := inv.extBound, extOrd := inv.extOrd, window := inv.window,
            commission := inv.commission
            notHeld := fun _ => h10
            rejected := fun _ h => by cases h }
  | reject g hp ha hlim =>
    exact { clock := hlim, extBound := inv.extBound, extOrd := inv.extOrd, window := inv.window,
            commission := inv.commission
            notHeld := fun h => by cases h
            rejected := fun _ _ => ha }
  | timeLimitPasses hp hlim =>
    exact { clock := inv.clock, extBound := inv.extBound, extOrd := inv.extOrd, window := inv.window,
            commission := inv.commission
            notHeld := fun h => by cases h
            rejected := fun _ h => by cases h }
  | provideLate hp hlim =>
    exact { clock := inv.clock, extBound := inv.extBound, extOrd := inv.extOrd, window := Nat.zero_le _,
            commission := inv.commission
            notHeld := fun h => by cases h
            rejected := fun _ h => by cases h }
  | rejectLate g hp hlim ha =>
    exact { clock := inv.clock, extBound := inv.extBound, extOrd := inv.extOrd, window := Nat.zero_le _,
            commission := inv.commission
            notHeld := fun h => by cases h
            rejected := fun _ _ => ha }
  | appealDayPasses ha hlt =>
    exact { clock := inv.clock, extBound := inv.extBound, extOrd := inv.extOrd,
            window := Nat.succ_le_of_lt hlt,
            commission := inv.commission, notHeld := inv.notHeld, rejected := inv.rejected }
  | fileAppeal ha h30 =>
    exact { clock := inv.clock, extBound := inv.extBound, extOrd := inv.extOrd, window := h30,
            commission := inv.commission
            notHeld := fun h => by cases h
            rejected := fun _ h => by cases h }
  | appealWindowLapses ha h30 =>
    have impossible : ∀ d, lapsedPhase s.phase ≠ .decided d := by
      intro d h
      unfold lapsedPhase at h
      split at h <;> cases h
    exact { clock := inv.clock, extBound := inv.extBound, extOrd := inv.extOrd, window := inv.window,
            commission := inv.commission
            notHeld := fun h => False.elim (impossible _ h)
            rejected := fun _ h => False.elim (impossible _ h) }
  | commissionDayPasses hp hlt =>
    exact { clock := inv.clock, extBound := inv.extBound, extOrd := inv.extOrd, window := inv.window,
            commission := Nat.succ_le_of_lt hlt
            notHeld := fun h => by rw [hp] at h; cases h
            rejected := fun _ h => by rw [hp] at h; cases h }
  | commissionDecides hp h60 =>
    exact { clock := inv.clock, extBound := inv.extBound, extOrd := inv.extOrd, window := inv.window,
            commission := h60
            notHeld := fun h => by cases h
            rejected := fun _ h => by cases h }

theorem rtiReach_inv {s : RTIState} (h : RTIReach s) : RTIInv s := by
  induction h with
  | init u => exact rtiInv_init u
  | step _ st ih => exact rtiInv_step ih st

/-! ### Universal response-time bounds over every reachable trace -/

theorem responseLimit_le_twenty (s : RTIState) (he : s.extensionDays ≤ 10) :
    responseLimit s ≤ 20 := by
  cases hu : s.urgency with
  | ordinary =>
    rw [responseLimit, hu]
    exact Nat.add_le_add_left he 10
  | lifeOrLiberty =>
    rw [responseLimit, hu]
    change 3 ≤ 20
    decide

/-- **s. 14(1)+(2) universal bound:** every reachable state records at most 20 working days
on the pending-request clock, for any allowed extension length. This is not a claim that
a decision was made within 20 working days: the clock also stops on timeout. -/
theorem rti_response_within_twenty_working_days {s : RTIState} (h : RTIReach s) :
    s.workingDays ≤ 20 :=
  let inv := rtiReach_inv h
  Nat.le_trans inv.clock (responseLimit_le_twenty s inv.extBound)

/-- **s. 14(1) without extension:** absent an extension, never more than 10 working days. -/
theorem rti_unextended_within_ten {s : RTIState} (h : RTIReach s) (he : s.extensionDays = 0) :
    s.workingDays ≤ 10 := by
  have hc := (rtiReach_inv h).clock
  cases hu : s.urgency with
  | ordinary => rw [responseLimit, hu] at hc; dsimp only at hc; rw [he] at hc; exact hc
  | lifeOrLiberty =>
    rw [responseLimit, hu] at hc
    exact Nat.le_trans hc (show 3 ≤ 10 by decide)

/-- **Beyond ten days requires the s. 14(2) extension:** any state past 10 working days is an
ordinary (non-life-and-liberty) request that has used its one extension. -/
theorem rti_beyond_ten_requires_extension {s : RTIState} (h : RTIReach s)
    (h10 : 10 < s.workingDays) : 1 ≤ s.extensionDays ∧ s.urgency = .ordinary := by
  cases Nat.eq_zero_or_pos s.extensionDays with
  | inl he => exact absurd (rti_unextended_within_ten h he) (Nat.not_le_of_gt h10)
  | inr he => exact ⟨he, (rtiReach_inv h).extOrd he⟩

/-- **s. 14(3) life-and-liberty fast track:** such a request never runs past 3 working days
and is never extended. The bound covers refusals and not-held notices as well as provision of
the information; this follows from the modeling choice documented on `responseLimit`, not
from the text of ss. 12 and 14(1), which set 10 working days. -/
theorem rti_life_liberty_within_three {s : RTIState} (h : RTIReach s)
    (hu : s.urgency = .lifeOrLiberty) : s.workingDays ≤ 3 ∧ s.extensionDays = 0 := by
  have inv := rtiReach_inv h
  have hc := inv.clock
  rw [responseLimit, hu] at hc
  refine ⟨hc, ?_⟩
  cases Nat.eq_zero_or_pos s.extensionDays with
  | inl he => exact he
  | inr he =>
    have := inv.extOrd he
    rw [hu] at this
    cases this

/-- **s. 12:** a not-held notice is always given within ten working days of receipt. -/
theorem rti_not_held_within_ten {s : RTIState} (h : RTIReach s)
    (hp : s.phase = .decided .notHeld) : s.workingDays ≤ 10 :=
  (rtiReach_inv h).notHeld hp

/-- **s. 13(4):** every reachable rejection carries the principal officer's written approval. -/
theorem rti_rejection_requires_principal_approval {s : RTIState} (h : RTIReach s)
    (g : RejectionGround) (hp : s.phase = .decided (.rejected g)) :
    s.principalApproval = true :=
  (rtiReach_inv h).rejected g hp

/-- **s. 17(1)+(3) universal appeal-stage bound:** in every reachable state the current
appeal-window clock runs at most 30 days from its trigger (including receipt of a late
decision) and the Commission clock runs at most 60 days from filing. These bounds reflect the
model's clock-bounded transitions (a clock can only advance while below its statutory limit);
they do not show that a real Commission always decides within 60 days. -/
theorem rti_appeal_stage_bounds {s : RTIState} (h : RTIReach s) :
    s.appealWindowDays ≤ 30 ∧ s.commissionDays ≤ 60 :=
  ⟨(rtiReach_inv h).window, (rtiReach_inv h).commission⟩

/-- **Clock bounds:** across every reachable trace, the pending-request clock records at most
20 working days, and the current appeal-window and Commission clocks sum to at most 90 days.
These counters are not an end-to-end elapsed-time bound when a late decision starts a new window. -/
theorem rti_end_to_end_bound {s : RTIState} (h : RTIReach s) :
    s.workingDays ≤ 20 ∧ s.appealWindowDays + s.commissionDays ≤ 90 :=
  ⟨rti_response_within_twenty_working_days h,
   Nat.add_le_add (rtiReach_inv h).window (rtiReach_inv h).commission⟩

/-! ### Tightness: executable witness traces attain every bound -/

/-- A trace attaining all three clock bounds: 10 working days, a 10-day s. 14(2) extension,
10 more working days,
no decision in time, 30 appeal-window days, appeal, 60 Commission days, decision. -/
def longestTrace : List RTIEvent :=
  List.replicate 10 .workingDay ++ [.extend .largeNumberOfRecords 10] ++
  List.replicate 10 .workingDay ++ [.timeLimit] ++ List.replicate 30 .appealDay ++
  [.fileAppeal] ++ List.replicate 60 .commissionDay ++ [.commissionDecide]

theorem longestTrace_run :
    runTrace (RTIState.initial .ordinary) longestTrace =
      some { phase := .appealDecided, urgency := .ordinary, workingDays := 20,
             extensionDays := 10, principalApproval := false, appealWindowDays := 30,
             commissionDays := 60 } := by
  decide +kernel

/-- **Exact maximum (all stages):** the bounds 20 working days / 30 days / 60 days are attained
simultaneously by a reachable state. -/
theorem rti_bounds_attained :
    ∃ s, RTIReach s ∧ s.phase = .appealDecided ∧ s.workingDays = 20 ∧
      s.appealWindowDays = 30 ∧ s.commissionDays = 60 ∧ s.extensionDays = 10 :=
  ⟨_, runTrace_sound longestTrace _ _ (RTIReach.init .ordinary) longestTrace_run,
   rfl, rfl, rfl, rfl, rfl⟩

/-- **Exact s. 14 maximum:** 20 working days is the least universal upper bound,
attained with a 10-working-day extension. -/
theorem rti_twenty_is_exact_max :
    (∀ s, RTIReach s → s.workingDays ≤ 20) ∧
    ∃ s, RTIReach s ∧ s.workingDays = 20 ∧ s.extensionDays = 10 :=
  ⟨fun _ h => rti_response_within_twenty_working_days h,
   let ⟨s, hs, _, hw, _, _, he⟩ := rti_bounds_attained; ⟨s, hs, hw, he⟩⟩

theorem lifeLibertyTrace_run :
    runTrace (RTIState.initial .lifeOrLiberty)
      (List.replicate 3 .workingDay ++ [.provide]) =
      some { phase := .decided .provided, urgency := .lifeOrLiberty, workingDays := 3,
             extensionDays := 0, principalApproval := false, appealWindowDays := 0,
             commissionDays := 0 } := by
  decide +kernel

/-- **Exact s. 14(3) maximum:** 3 working days is the least universal upper bound for
life-and-liberty requests, and the s. 14(2) extension is refused for them. -/
theorem rti_three_is_exact_life_liberty_max :
    (∀ s, RTIReach s → s.urgency = .lifeOrLiberty → s.workingDays ≤ 3) ∧
    (∃ s, RTIReach s ∧ s.urgency = .lifeOrLiberty ∧ s.phase = .decided .provided ∧
      s.workingDays = 3) ∧
    rtiNext (RTIState.initial .lifeOrLiberty) (.extend .largeNumberOfRecords 1) = none :=
  ⟨fun _ h hu => (rti_life_liberty_within_three h hu).1,
   ⟨_, runTrace_sound _ _ _ (RTIReach.init .lifeOrLiberty) lifeLibertyTrace_run,
    rfl, rfl, rfl⟩,
   rfl⟩

/-- **Single extension:** a second s. 14(2) extension is rejected by the machine, and the 11th
unextended working day cannot elapse. -/
theorem rti_single_extension_and_ten_day_wall :
    runTrace (RTIState.initial .ordinary)
      [.extend .largeNumberOfRecords 1, .extend .recordsInDifferentOffices 1] = none ∧
    runTrace (RTIState.initial .ordinary) (List.replicate 11 .workingDay) = none ∧
    runTrace (RTIState.initial .ordinary)
      (List.replicate 10 .workingDay ++ [.reject .exempt]) = none := by
  decide +kernel

/-! ### Regression witnesses for the RTI clock guards -/

private def oneDayExtensionTrace : List RTIEvent :=
  List.replicate 10 .workingDay ++ [.extend .largeNumberOfRecords 1, .workingDay]

example :
    runTrace (RTIState.initial .ordinary) (oneDayExtensionTrace ++ [.timeLimit]) =
      some { RTIState.initial .ordinary with
             phase := .noDecisionInTime, workingDays := 11, extensionDays := 1 } ∧
    runTrace (RTIState.initial .ordinary) (oneDayExtensionTrace ++ [.workingDay]) = none ∧
    runTrace (RTIState.initial .ordinary) (oneDayExtensionTrace ++ [.notHeld]) = none ∧
    rtiNext (RTIState.initial .ordinary) (.extend .largeNumberOfRecords 0) = none ∧
    rtiNext (RTIState.initial .ordinary) (.extend .largeNumberOfRecords 11) = none := by
  decide +kernel

example :
    let pending := { RTIState.initial .ordinary with workingDays := 999, principalApproval := true }
    let decided := { RTIState.initial .ordinary with phase := .decided .provided, appealWindowDays := 999 }
    let appealed := { RTIState.initial .ordinary with phase := .appealPending, commissionDays := 999 }
    rtiNext pending .provide = none ∧ rtiNext pending (.reject .exempt) = none ∧
    rtiNext pending .notHeld = none ∧ rtiNext decided .fileAppeal = none ∧
    rtiNext appealed .commissionDecide = none := by
  decide +kernel

private def timeoutTrace : List RTIEvent :=
  List.replicate 10 .workingDay ++ [.timeLimit]

example :
    runTrace (RTIState.initial .ordinary)
      (timeoutTrace ++ [.appealDay, .provideLate]) =
      some { RTIState.initial .ordinary with phase := .decided .provided, workingDays := 10 } ∧
    runTrace (RTIState.initial .ordinary) (timeoutTrace ++ [.rejectLate .exempt]) = none ∧
    runTrace (RTIState.initial .ordinary)
      (timeoutTrace ++ List.replicate 30 .appealDay ++ [.lapse, .fileAppeal]) = none := by
  decide +kernel

/-- Even after the timeout appeal window lapses, receipt of an approved late refusal
starts a new 30-day appeal window; the Commission may decide on day 60 after filing. -/
theorem rti_late_refusal_appeal_at_both_limits :
    runTrace (RTIState.initial .ordinary)
      (timeoutTrace ++ List.replicate 30 .appealDay ++ [.lapse, .approve, .rejectLate .exempt] ++
        List.replicate 30 .appealDay ++ [.fileAppeal] ++
        List.replicate 60 .commissionDay ++ [.commissionDecide]) =
      some { RTIState.initial .ordinary with
             phase := .appealDecided, workingDays := 10,
             principalApproval := true, appealWindowDays := 30, commissionDays := 60 } := by
  decide +kernel

/-! ### Section 20(1)(f) — salary-linked fine capped at one hundred days -/

def rti20FineText : StatutoryText :=
  { act := "Right of Access to Information Act, 2017 (XXXIV of 2017)"
    citation := "Section 20(1)(f)"
    pdfFile := rtiPdf
    pdfPage := 13
    verbatim := "impose on the official a fine equivalent to his salary for one day, for a maximum of one hundred days, who has acted willfully to obstruct any activity which is required to be undertaken by this Act, including preventing or delaying the disclosure of information to an applicant;" }

/-- Fine for willful obstruction under s. 20(1)(f). `awardedPenaltyDays` is the number of
salary-days the fine is computed on, capped at 100. One reading takes it as the number of days
the Information Commission imposes; another counts the days of obstruction one-for-one. The
formula `dailySalary * min days 100` is the same under both readings, so the model does not
choose between them. -/
def s20Fine (dailySalary awardedPenaltyDays : Nat) : Nat :=
  dailySalary * min awardedPenaltyDays 100

/-- **s. 20(1)(f) cap:** the fine never exceeds one hundred days' salary. -/
theorem s20_fine_capped (dailySalary awardedPenaltyDays : Nat) :
    s20Fine dailySalary awardedPenaltyDays ≤ dailySalary * 100 :=
  Nat.mul_le_mul_left dailySalary (z_min_le_right awardedPenaltyDays 100)

end Statutes.NegotiableAndRTI
