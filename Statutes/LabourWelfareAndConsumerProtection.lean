import Statutes.Source

/-! # Labour, Welfare, Consumer Protection, Hoarding, Banking Offences and Administrative Tribunals

Formalization of exact statutory clocks, tenure / age rules, composition and quorum numbers,
quotas, working-hour ceilings and penalty bands across **twelve federal statutes**, each rule
anchored to the official primary-source Pakistan Code PDF (with overlays quoted from the
Constitution, the Pakistan Penal Code and the Limitation Act, 1908 where a rule depends on
them). Where the PDF differs from a commonly cited figure, **the PDF text is formalized and the
difference is recorded**.

1. **Service Tribunals Act, 1973 (LXX of 1973)** — s. 3(3) (Chairman + `≥ 3` members; printed
   `less than two years` BS-21 anomaly), s. 3(4) (`3`-year non-extendable term; superannuation
   cap for serving members), s. 3A (Bench `≥ 2`; Chairman decides ties), s. 4(1) (`30` days from
   communication or `6` months from the Tribunal's establishment, whichever is later), proviso
   (a) (`90`-day departmental wait), provisos (b)–(c) (fitness / promotion and pre-1 July 1969
   bars), s. 4(2) (dangling reference to s. 3(7)), s. 4A (`30`-day review petition and decision),
   s. 6 (`90`-day abatement appeal), s. 7 (Limitation Act ss. 5 and 12 on appeals only).
2. **Auditor-General's (Functions, Powers and Terms and Conditions of Service) Ordinance, 2001
   (XXIII of 2001)** — s. 4 (**printed `five` years** / age `65`, whichever earlier) against
   **Constitution Art. 168(3) (`four` years** / age `65`) and Art. 168(4) (`2`-year post-office
   bar; none is printed in the Ordinance), s. 6 (leave by Presidential Gazette order), Schedule
   (gratuity of one month's basic pay per completed year; no pension formula), s. 9 Explanation
   (`≥ Rs. 5,000,000` and `≥ 50%` of expenditure), s. 14(3), s. 17 proviso.
3. **Pakistan Commissions of Inquiry Act, 2017 (printed `Act No. IX of 2017`)** — s. 3 (Chairman
   designation, extension, cesser), ss. 4(2) & 10 (five inherent / five notifiable powers), s. 5
   (PPC ss. 175, 178, 179, 180, 228 forwarded to a magistrate), s. 6 (`≥ BS-18` officer gate;
   reason-to-believe and CrPC ss. 102–103 conditions), s. 8 (High
   Court / Supreme Court contempt powers; fair-comment proviso), s. 11, s. 14(3), s. 15
   (`30`-day publication of the Final Report), s. 16 (two carve-outs). **No sentence or fine is
   printed.**
4. **Witness Protection, Security and Benefit Act, 2017 (XXI of 2017)** — s. 1(2) (areas not
   included in any Province), s. 5(1) (`5` ex-officio Board members; **no quorum, tenure or
   penalty is printed anywhere in the Act**), ss. 9–10, Schedule (strict `> Rs. 1,000,000` and
   `> Rs. 5,000,000` thresholds; child `under ... sixteen`).
5. **Bonded Labour System (Abolition) Act, 1992 (III of 1992)** — s. 2(g), s. 6(4)–(7) (`90`
   days), s. 8(2) (`≤ 3` years or `≥ Rs. 15,000` or both), ss. 11–12 (`2..5` years or
   `≥ Rs. 50,000` or both; `Rs. 50`/day out of the fine), s. 13 (`≤ 1` year or `≤ Rs. 1,000`;
   `Rs. 10`/day), s. 14 (abetment), ss. 15–17 (Vigilance Committees; cognizable and bailable),
   with the PPC s. 63 overlay on the uncapped fines.
6. **Disabled Persons (Employment and Rehabilitation) Ordinance, 1981 (XL of 1981)** — s. 2(f)
   (Government / commercial / industrial and `≥ 100` workers), s. 10(1), (3) (**`1%`** quota,
   0.5 rounds up), s. 11 (monthly Fund levy), s. 18 (Gazette exemption),
   ss. 3, 5, 7(4) (National Council `21`, Provincial Council `18`, quorum `4`; no term printed),
   s. 16(1) (`30`-day appeal), ss. 20–21 (fine `≤ Rs. 1,000` + `Rs. 10`/day; fine only).
7. **West Pakistan Maternity Benefit Ordinance, 1958** — s. 1(2) (printed: whole of Pakistan),
   s. 3 (`6` weeks' post-delivery prohibition), s. 4(1) (`6 + 6 = 12` weeks; `4`-month
   qualifying employment), s. 5 (notice, three payment modes, `48`-hour and `6`-week payment
   windows, `6`-month proof), s. 6, s. 7 (dismissal protection; `6`-month look-back; `60`-day
   appeal), ss. 8, 9, 13(3) (fines `Rs. 10` / `Rs. 500` / `Rs. 250`), ss. 10–12 (`30`-day
   appeals; `6`-month complaint).
8. **Road Transport Workers Ordinance, 1961 (XXVIII of 1961)** — s. 3 (`18` / `21`), s. 4(1)
   (`5` h stretch, `30`-minute rest, **`7` h before two rests, `8` h a day, `48` h a week** as
   printed), s. 4(2) (`24` h weekly rest), s. 4(3)–(4) (`150` overtime hours at double rate;
   `10` consecutive days), ss. 6, 6A, 6B (`14` / `7` days; `12` festival holidays; `10` casual
   days), s. 7 (Standing Orders gates `> 49` / `> 19`; **no notice period printed**), s. 11.
9. **Islamabad Consumers Protection Act, 1995 (III of 1995)** — ss. 3–4 (Council; quorum `4`;
   `2`-month meeting gap), s. 8(3) (`7`-day reply), s. 8A (summary trial; `6` months /
   `Rs. 50,000`; **`15`-day** appeal), s. 9 (`2` years / `Rs. 40,000`; `2` years / `Rs. 30,000`),
   s. 10 (**no High Court appeal period printed**).
10. **Price Control and Prevention of Profiteering and Hoarding Act, 1977 (XXIX of 1977)** —
    s. 6(2A)–(2B) (`30`-day compliant notice), s. 6A (`3` working days to appeal; `5` working
    days to decide after the hearing opportunity), s. 7(1) (imprisonment `≤ 3` years **and**
    fine `≤ Rs. 100,000`, both mandatory; repeat `≥ 1` year), s. 8, s. 10 (uncapped fine; PPC
    s. 63), s. 11, Schedule (`15 + 2 + 33 = 50` entries).
11. **COVID-19 (Prevention of Hoarding) Act, 2021 (printed `Act No. XLVI of 2021`)** — ICT
    extent, hoarding (mandatory simple imprisonment `≤ 3` years **and** a fixed fine of `50%` of
    value), auction proceeds held with profit pending the case, non-bailable offences,
    `30`-day trial / appeal / disposal, `10%` informer reward,
    fixed `Rs. 1,000,000` false-reporting fine, and the **section-numbering defect** between the
    table of contents (17 sections) and the body (duplicated ss. 3–4; numbers 5–7 used twice).
12. **Offences in Respect of Banks (Special Courts) Ordinance, 1984 (IX of 1984)** — s. 1(2),
    s. 3, s. 4 (exclusive jurisdiction; bail cancelled on transfer), s. 5(2), (6), (7) (bail bar;
    bail fixed on gravity and `≥ 1×` amount), s. 6(3)–(4) (fine `≥ 2×` the specified amount;
    compensation out of fine recovered),
    ss. 7(2), 8(2), s. 9, s. 10(2) (`30` days; Bench `≥ 2` Judges), s. 10A, First Schedule (`18`
    PPC sections), Second Schedule (modified bands; ss. 472 / 475 ceiling-becomes-floor).

Every hand-written public theorem is kernel-checked with **zero axioms** (no `sorry`, no
`axiom`, no `native_decide`, no `Classical.*`, no `simp`, no `omega`). -/

namespace Statutes.LabourWelfareAndConsumerProtection

private def staPdf : String :=
  "pdfs/administratora25489da1a9ed8c9c927a144f6511732-fd18becd1328.pdf"

private def agPdf : String :=
  "pdfs/administratord2a43e2e40d8af8e23fd95cba332137b-9ca9de5ce307.pdf"

private def coiPdf : String :=
  "pdfs/administratorf9a515a689347d4c624ce322973cec90-8f643c5a0971.pdf"

private def wpPdf : String :=
  "pdfs/administrator70d9bce8ccdec9d601713d0009848c3c-e179e16a6e24.pdf"

private def blPdf : String :=
  "pdfs/administrator193484c31f7b4b5c5cbd0aae5038201e-6948acf30493.pdf"

private def dpPdf : String :=
  "pdfs/administrator07d9e49158ba80ccd546ad885d7ec6c5-d5bc91251211.pdf"

private def mbPdf : String :=
  "pdfs/administrator7b38c0d264e392edec1db1e7d5b2275e-cb9f07078467.pdf"

private def rtPdf : String :=
  "pdfs/administrator2914cd51061df9fa5d219cb45256f7c1-e8d86c449713.pdf"

private def icpPdf : String :=
  "pdfs/administratorbc4daf1cd281f7808ceb417c316f18ea-1cc27eb523dd.pdf"

private def pcPdf : String :=
  "pdfs/administrator27d951fd230e0234282d0133cb695b0e-18c39f4f0d63.pdf"

private def covidPdf : String :=
  "pdfs/administratorc6ee2df177d214868fcac0ff490553b8-909f873104b2.pdf"

private def bankPdf : String :=
  "pdfs/administrator8a2e304c02946be56a0988c8e888cb59-eec864c25f0b.pdf"

private def ppcPdf : String :=
  "pdfs/administratord5622ea3f15bfa00b17d2cf7770a8434-2e8ffbdbe21c.pdf"

private def limitationActPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

private def constitutionPdf : String :=
  "constitution/6926e060076ed_467-4c33e1a857bd.pdf"


/-! ## 0. Shared vocabulary, clock predicates, overlays and constructive zero-axiom helpers -/

/-- How a statutory penalty clause combines imprisonment and fine, recorded verbatim. -/
inductive PenaltyMode where
  /-- Only a fine is printed; no imprisonment is authorized. -/
  | fineOnly
  /-- "imprisonment ..., or fine" (the text omits "or with both"). -/
  | orFine
  /-- "imprisonment ..., or with fine, or with both". -/
  | orBoth
  /-- "imprisonment ... and with fine" / "imprisonment ... and fine" (conjunctive "and"). -/
  | andFine
  /-- "imprisonment ... and shall also be liable to fine". -/
  | alsoLiableToFine
  deriving DecidableEq, Repr

/-- Kind of imprisonment printed by the penalty clause. -/
inductive ImprisonmentKind where
  | none
  | unspecified
  | simple
  | rigorous
  | eitherDescription
  deriving DecidableEq, Repr

/-- A statutory punishment band. Imprisonment bounds are in months; fines are in rupees.
`fineCap = none` means the clause expresses no sum to which the fine may extend (or prints no
fine at all when `hasFine = false`). -/
structure Penalty where
  minMonths        : Nat := 0
  maxMonths        : Nat := 0
  imprisonmentKind : ImprisonmentKind := .unspecified
  hasFine          : Bool := true
  fineFloor        : Nat := 0
  fineCap          : Option Nat := none
  mode             : PenaltyMode
  deriving DecidableEq, Repr

/-- Can a court lawfully impose a fine alone, without any imprisonment? -/
def Penalty.fineAloneLawful (p : Penalty) : Bool :=
  match p.mode with
  | .fineOnly | .orFine | .orBoth => true
  | .andFine | .alsoLiableToFine => false

/-- Does the penalty clause authorize any imprisonment? -/
def Penalty.hasImprisonment (p : Penalty) : Bool :=
  decide (0 < p.maxMonths)

/-- Is an imprisonment term (in months) within `[minMonths, maxMonths]`? -/
def Penalty.termWithinBand (p : Penalty) (months : Nat) : Bool :=
  decide (p.minMonths ≤ months) && decide (months ≤ p.maxMonths)

/-- Is a fine amount (in rupees) within the band expressed by the penalty clause itself? -/
def Penalty.fineWithinBand (p : Penalty) (rupees : Nat) : Bool :=
  p.hasFine && decide (p.fineFloor ≤ rupees) &&
    match p.fineCap with
    | none => true
    | some cap => decide (rupees ≤ cap)

/-- Does the clause print a fine without expressing any sum to which it may extend? -/
def Penalty.fineCeilingUnexpressed (p : Penalty) : Bool :=
  p.hasFine && p.fineCap.isNone

/-- Convert whole years to months. -/
def years (n : Nat) : Nat := 12 * n

/-- Convert whole weeks to days. -/
def weeks (n : Nat) : Nat := 7 * n

/-- An action on day `action` falls within `window` days of a trigger on day `trigger`.
Enforces the chronological lower bound `trigger ≤ action`. -/
def withinDays (window trigger action : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + window)

/-- An action in month `action` falls within `window` months of a trigger in month `trigger`.
Enforces the chronological lower bound `trigger ≤ action`. -/
def withinMonths (window trigger action : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + window)

private theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

private theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem bor_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

private theorem bnot_true {a : Bool} (h : (!a) = true) : a = false := by
  cases a
  · rfl
  · exact Bool.noConfusion h

private theorem z_le_of_add_le_add_left {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  rw [Nat.add_comm a b, Nat.add_comm a c] at h
  exact z_le_of_add_le_add_right h

private theorem z_le_min {x a b : Nat} (ha : x ≤ a) (hb : x ≤ b) : x ≤ min a b := by
  rw [Nat.min_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

private theorem z_max_le {x a b : Nat} (ha : a ≤ x) (hb : b ≤ x) : max a b ≤ x := by
  rw [Nat.max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact hb
  · rw [if_neg h]; exact ha

private theorem z_min_eq_left {a b : Nat} (h : a ≤ b) : min a b = a := by
  rw [Nat.min_def, if_pos h]

private theorem z_min_eq_right {a b : Nat} (h : b ≤ a) : min a b = b := by
  rw [Nat.min_def]
  by_cases hab : a ≤ b
  · rw [if_pos hab]; exact Nat.le_antisymm hab h
  · rw [if_neg hab]

private theorem z_two_mul (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm]
  show n * Nat.succ 1 = n + n
  rw [Nat.mul_succ, Nat.mul_one]

private theorem z_eq_of_add_self_eq {a b : Nat} (h : a + a = b + b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact Nat.noConfusion h
  | succ a ih =>
    cases b with
    | zero => exact Nat.noConfusion h
    | succ b =>
      rw [Nat.succ_add, Nat.add_succ, Nat.succ_add, Nat.add_succ] at h
      exact congrArg Nat.succ (ih (Nat.succ.inj (Nat.succ.inj h)))

theorem withinDays_bounds {window trigger action : Nat}
    (h : withinDays window trigger action = true) :
    trigger ≤ action ∧ action ≤ trigger + window :=
  ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩

theorem withinDays_of_bounds {window trigger action : Nat}
    (h1 : trigger ≤ action) (h2 : action ≤ trigger + window) :
    withinDays window trigger action = true :=
  band_intro (decide_eq_true h1) (decide_eq_true h2)

theorem withinDays_not_before_trigger (window trigger action : Nat) (h : action < trigger) :
    withinDays window trigger action = false := by
  dsimp only [withinDays]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem withinDays_last_day (window trigger : Nat) :
    withinDays window trigger (trigger + window) = true := by
  dsimp only [withinDays]
  rw [decide_eq_true (Nat.le_add_right trigger window), decide_eq_true (Nat.le_refl _)]
  rfl

theorem withinDays_day_after (window trigger : Nat) :
    withinDays window trigger (trigger + window + 1) = false := by
  dsimp only [withinDays]
  rw [decide_eq_false (Nat.not_succ_le_self (trigger + window))]
  exact Bool.and_false _

theorem withinMonths_not_before_trigger (window trigger action : Nat) (h : action < trigger) :
    withinMonths window trigger action = false := by
  dsimp only [withinMonths]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem withinMonths_last_month (window trigger : Nat) :
    withinMonths window trigger (trigger + window) = true := by
  dsimp only [withinMonths]
  rw [decide_eq_true (Nat.le_add_right trigger window), decide_eq_true (Nat.le_refl _)]
  rfl

theorem withinMonths_month_after (window trigger : Nat) :
    withinMonths window trigger (trigger + window + 1) = false := by
  dsimp only [withinMonths]
  rw [decide_eq_false (Nat.not_succ_le_self (trigger + window))]
  exact Bool.and_false _

/-! ### 0.1 Pakistan Penal Code, s. 63 overlay on fines with no expressed ceiling

Several penalty clauses formalized below print a fine with a **floor but no ceiling** (Bonded
Labour Act ss. 8(2), 11, 12), a bare `"or with fine"` (Price Control Act s. 10), or `"shall also
be liable to fine"` (Banks (Special Courts) Ordinance ss. 7(2), 8(2)). For those clauses the
amount is governed by the Pakistan Penal Code, s. 63: unlimited, but not excessive. Whether an
amount is `"excessive"` is a judicial evaluation supplied by the caller (`notExcessive`); it is
never computed here. -/

def ppcS63AmountOfFineText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (Act XLV of 1860)"
    citation := "Section 63"
    pdfFile := ppcPdf
    pdfPage := 41
    verbatim := "63. Amount of fine. Where no sum is expressed to which a fine may extend, the amount of fine to which the offender is liable is unlimited, but shall not be excessive." }

/-- A fine is lawful if it lies in the band the clause itself expresses and, where the clause
expresses no ceiling, is additionally not excessive (PPC s. 63). -/
def Penalty.fineLawful (p : Penalty) (rupees : Nat) (notExcessive : Bool) : Bool :=
  p.fineWithinBand rupees && (p.fineCap.isSome || notExcessive)

/-- **PPC s. 63:** when no ceiling is expressed, no amount whatsoever is lawful once the court's
own evaluation is that it is excessive: an unexpressed ceiling is not a licence for any sum. -/
theorem ppc63_excessive_fine_never_lawful (p : Penalty) (h : p.fineCap = none) (rupees : Nat) :
    p.fineLawful rupees false = false := by
  dsimp only [Penalty.fineLawful]
  rw [h]
  exact Bool.and_false _

/-- **PPC s. 63 does not bite where a ceiling is expressed:** the `notExcessive` evaluation is
irrelevant to a clause that prints its own maximum. -/
theorem ppc63_irrelevant_when_ceiling_expressed (p : Penalty) (cap : Nat)
    (h : p.fineCap = some cap) (rupees : Nat) (e : Bool) :
    p.fineLawful rupees e = p.fineWithinBand rupees := by
  dsimp only [Penalty.fineLawful]
  rw [h]
  exact Bool.and_true _

/-! ### 0.2 Limitation Act, 1908 overlays on appeal clocks

The Limitation Act itself is **not** formalized here. Where a statute below applies it, the
caller supplies `excludedDays` and, where s. 5 is applied, `delayCondoned`. Three points govern
what may be passed:

* **s. 12(1) is already built in — never add the trigger day to `excludedDays`.** The helpers
  test `actionDay ≤ triggerDay + limitDays`. A period of `limitDays` whose first counted day is
  `triggerDay + 1` ends on exactly `triggerDay + limitDays`, so `the day from which such period
  is to be reckoned` is excluded by the arithmetic itself. Adding `1` for it again would hand
  the appellant an extra day (`limitation_s12_trigger_day_already_excluded`).
* **`excludedDays` is only time the Act counts out of the period**: under s. 12(2)–(4), the day
  on which the judgment complained of was pronounced where that is not already the trigger
  day, and `the time requisite for obtaining a copy` of the decree, sentence, order, judgment
  or award; and time excluded under ss. 13–15 where those sections apply.
* **s. 4 is not an exclusion and is not part of `excludedDays`.** It does not lengthen the
  period; it only lets a step be taken `on the day that the Court re-opens` where the period
  `expires on a day when the Court is closed`. Closed days falling earlier in the period are
  counted like any other day. It is modelled separately by `limitationS4EffectiveLastDay`,
  applied to the last day *after* the s. 12 exclusions.

Which provisions apply:

* Service Tribunals Act, 1973, s. 7 **expressly** applies ss. 5 and 12 to appeals under it.
* **s. 29(2) has a gate.** It operates only `Where any special or local law prescribes ... a
  period of limitation different from the period prescribed therefor by the first schedule`.
  When that gate is met, s. 4, ss. 9–18 and s. 22 apply (unless expressly excluded) and **no
  other provision** does — so s. 5 condonation is available only where the special law itself
  applies it. Whether the gate is met for a given special-law clock (including whether the
  First Schedule prescribes any period for that proceeding) is a legal determination supplied
  by the caller (`limitationS29GateMet`); it is not computed here. -/

def limitationActS4Text : StatutoryText :=
  { act := "Limitation Act, 1908 (Act No. IX of 1908)"
    citation := "Section 4"
    pdfFile := limitationActPdf
    pdfPage := 4
    verbatim := "4. Where Court is closed when period expires. Where the period of limitation prescribed for any suit, appeal or application expires on a day when the Court is closed, the suit, appeal or application may be instituted, preferred or made on the day that the Court re-opens." }

def limitationActS12Text : StatutoryText :=
  { act := "Limitation Act, 1908 (Act No. IX of 1908)"
    citation := "Section 12(1)–(2)"
    pdfFile := limitationActPdf
    pdfPage := 7
    verbatim := "12. Exclusion of time in legal proceedings. (1) In computing the period of limitation prescribed for any suit, appeal or application, the day from which such period is to be reckoned shall be excluded. (2) In computing the period of limitation prescribed for an appeal, an application for leave to appeal and an application for a review of judgment, the day on which the judgment complained of was pronounced, and the time requisite for obtaining a copy of the decree, sentence or order appealed from or sought to be reviewed, shall be excluded." }

def limitationActS29Text : StatutoryText :=
  { act := "Limitation Act, 1908 (Act No. IX of 1908)"
    citation := "Section 29(2)"
    pdfFile := limitationActPdf
    pdfPage := 13
    verbatim := "(2) Where any special or local law prescribes for any suit, appeal or application a period of limitation different from the period prescribed therefor by the first schedule, the provisions of section 3 shall apply, as if such period were prescribed therefor in that schedule, and for the purpose of determining any period of limitation prescribed for any suit, appeal or application by any special or local law (a) the provisions contained in section 4, sections 9 to 18, and section 22 shall apply only in so far as, and to the extent to which, they are not expressly excluded by such special or local law; and (b) the remaining provisions of this Act shall not apply." }

/-- Limitation Act s. 29(2) gate and clause (a): ss. 4 and 12 (among ss. 9–18 and s. 22) apply
to a special-law clock only where the special or local law prescribes a period `different from
the period prescribed therefor by the first schedule`, and only so far as that law does not
expressly exclude them. Both inputs are legal determinations supplied by the caller. -/
def limitationS29GateMet (specialLawPeriodDiffersFromFirstSchedule
    expresslyExcludedBySpecialLaw : Bool) : Bool :=
  specialLawPeriodDiffersFromFirstSchedule && !expresslyExcludedBySpecialLaw

/-- Limitation Act s. 4: the last day on which the step may be taken. If the period expires on a
day when the Court is closed, the step may be taken on the day the Court re-opens
(`reopeningDay`, read only in that case); otherwise the computed last day stands. This moves the
last day only — it is **not** a count of closed days and is never added to `excludedDays`. -/
def limitationS4EffectiveLastDay (computedLastDay : Nat) (courtClosedOnLastDay : Bool)
    (reopeningDay : Nat) : Nat :=
  if courtClosedOnLastDay then max computedLastDay reopeningDay else computedLastDay

/-- A statutory clock of `limitDays` from `triggerDay`, extended by `excludedDays` counted out
under Limitation Act s. 12(2)–(4) (copy time etc., computed by the caller). No condonation.

`excludedDays` must **not** include the trigger day: `triggerDay + limitDays` already excludes
it, as s. 12(1) requires. It must **not** include s. 4 court-closure days either; s. 4 is applied
separately through `limitationS4EffectiveLastDay`. The overlay is available for a special-law
clock only where `limitationS29GateMet` holds (or the special law itself applies s. 12); pass
`0` otherwise. -/
def timelyWithExclusions (limitDays triggerDay actionDay excludedDays : Nat) : Bool :=
  decide (triggerDay ≤ actionDay) && decide (actionDay ≤ triggerDay + limitDays + excludedDays)

/-- A clock to which s. 5 of the Limitation Act is also applied: a late filing is saved only by
the forum's condonation; nothing saves a filing dated before the trigger. `excludedDays` is as
in `timelyWithExclusions` (s. 12(2)–(4) time only: neither the trigger day nor s. 4 closure
days). -/
def timelyWithCondonation (limitDays triggerDay actionDay excludedDays : Nat)
    (delayCondoned : Bool) : Bool :=
  decide (triggerDay ≤ actionDay) &&
    (decide (actionDay ≤ triggerDay + limitDays + excludedDays) || delayCondoned)

/-- **The Limitation Act overlay never shortens a statutory clock.** -/
theorem timelyWithExclusions_extends {limit trigger action : Nat} (excluded : Nat)
    (h : withinDays limit trigger action = true) :
    timelyWithExclusions limit trigger action excluded = true :=
  band_intro (band_left h)
    (decide_eq_true (Nat.le_trans (of_decide_eq_true (band_right h)) (Nat.le_add_right _ _)))

/-- With nothing excluded the overlay is exactly the raw statutory clock. -/
theorem timelyWithExclusions_zero (limit trigger action : Nat) :
    timelyWithExclusions limit trigger action 0 = withinDays limit trigger action := rfl

/-- **Limitation Act s. 12(1) is built into the helpers.** With nothing passed as excluded, a
step on day `trigger + limit` is in time and one on day `trigger + limit + 1` is not: the
trigger day is not counted. Passing `1` for the trigger day would wrongly admit the later
day. -/
theorem limitation_s12_trigger_day_already_excluded (limit trigger : Nat) :
    timelyWithExclusions limit trigger (trigger + limit) 0 = true ∧
    timelyWithExclusions limit trigger (trigger + limit + 1) 0 = false ∧
    timelyWithExclusions limit trigger (trigger + limit + 1) 1 = true :=
  ⟨withinDays_last_day limit trigger, withinDays_day_after limit trigger,
   band_intro (decide_eq_true (Nat.le_trans (Nat.le_add_right trigger limit) (Nat.le_succ _)))
     (decide_eq_true (Nat.le_refl _))⟩

/-- **Limitation Act s. 4 moves only the last day, and only when the Court is closed on it:**
with the Court open the computed last day stands whatever reopening day is supplied; with the
Court closed the step may be taken on the reopening day; s. 4 never brings the last day
forward. -/
theorem limitation_s4_reopening_rule (computedLastDay reopeningDay : Nat) (closed : Bool) :
    limitationS4EffectiveLastDay computedLastDay false reopeningDay = computedLastDay ∧
    reopeningDay ≤ limitationS4EffectiveLastDay computedLastDay true reopeningDay ∧
    computedLastDay ≤ limitationS4EffectiveLastDay computedLastDay closed reopeningDay ∧
    limitationS4EffectiveLastDay 130 true 133 = 133 ∧
    limitationS4EffectiveLastDay 130 false 133 = 130 := by
  refine ⟨rfl, z_le_max_right _ _, ?_, by decide +kernel, by decide +kernel⟩
  cases closed
  · exact Nat.le_refl _
  · exact z_le_max_left _ _

/-- **Limitation Act s. 29(2) gate:** ss. 4 and 12 reach a special-law clock only if the
special law's period differs from the First Schedule period and the special law does not
expressly exclude them. -/
theorem limitation_s29_gate :
    limitationS29GateMet true false = true ∧
    limitationS29GateMet false false = false ∧
    limitationS29GateMet true true = false := by decide +kernel

/-- Condonation never validates a step taken before the triggering order. -/
theorem timelyWithCondonation_not_before_trigger (limit trigger action excluded : Nat)
    (condoned : Bool) (h : action < trigger) :
    timelyWithCondonation limit trigger action excluded condoned = false := by
  dsimp only [timelyWithCondonation]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl


/-! ## 1. Service Tribunals Act, 1973 (Act LXX of 1973)

Verification notes against the official Pakistan Code PDF (`Updated till 3.8.2022`):
- **s. 4(1) appeal clock:** `thirty days` of communication of the order **or** `six months` of the
  establishment of the appropriate Tribunal, `whichever is later`. The six-month alternative is a
  calendar period; its last day is supplied by the caller (`tribunalWindowEndDay`).
- **s. 4(1) proviso (a):** where a departmental appeal / review / representation is provided, no
  appeal lies unless it has been preferred **and** `ninety days` have elapsed since it was
  preferred. The printed text carries no exception for an earlier departmental decision.
- **s. 7:** `sections 5 and 12 of the Limitation Act, 1908` apply to **appeals** under the Act —
  the s. 4A review petition (30 days) is not an appeal and gets no such overlay from s. 7.
- **s. 3(3) printing anomalies:** the clauses are lettered `(b)` and `(c)` with no clause `(a)`;
  and clause `(c)(ii)` literally reads `"for a period of less than two years has held a post in
  BS-21 or above"`, so on the printed text a longer-serving BS-21 officer is *not* described.
- **s. 4(2) dangling cross-reference:** it still routes lesser-penalty appeals to `"a Tribunal
  referred to in subsection (7) of that section"`, but s. 3(7) as substituted by Act IV of 2014
  deals with the acting Chairman.
- **s. 3(4):** `non-extendable term of three years`; the Act prints no retirement age for the
  Chairman or a non-serving member. -/

def staS1ApplicationText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 1(3) and Section 3(2)"
    pdfFile := staPdf
    pdfPage := 2
    verbatim := "(3) It applies to all civil servants wherever they may be. | (2) A Tribunal shall have exclusive jurisdiction in respect of matters relating to the terms and conditions of service of civil servants, including disciplinary matters." }

/-- s. 3(2): matters within the exclusive jurisdiction of a Service Tribunal. -/
def staWithinExclusiveJurisdiction (termsAndConditionsOfServiceOfCivilServant : Bool) : Bool :=
  termsAndConditionsOfServiceOfCivilServant

def staS3CompositionText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 3(3)"
    pdfFile := staPdf
    pdfPage := 3
    verbatim := "(3) A Tribunal shall consist of⎯ (b) a Chairman, being a person who has been, or is qualified to be judge of a High Court; (c) such number of members not less than three, each of whom is or has been⎯ (i) a District Judge; or (ii) a person who for a period of less than two years has held a post in BS-21 or above or equivalent under the Federal Government or a Provincial Government with adequate quasi-judicial or legal experience, preference being given to a person having background of dealing with service matters; or (iii) an Advocate qualified for appointment as Judge of a High Court." }

/-- s. 3(3)(c): minimum number of members besides the Chairman. -/
def staMinMembers : Nat := 3

/-- s. 3(3): a Tribunal consists of a Chairman and `≥ 3` members. -/
def staTribunalDulyComposed (hasChairman : Bool) (members : Nat) : Bool :=
  hasChairman && decide (staMinMembers ≤ members)

/-- Smallest lawful Tribunal: the Chairman plus three members. -/
def staMinTribunalSize : Nat := 1 + staMinMembers

/-- s. 3(3)(c): the three printed member backgrounds. -/
inductive StaMemberBackground where
  /-- (i) is or has been a District Judge. -/
  | districtJudge
  /-- (ii) held a BS-21-or-above (or equivalent) post for the stated period, with adequate
  quasi-judicial or legal experience. -/
  | seniorOfficer (monthsInBs21OrAbove : Nat) (adequateQuasiJudicialOrLegalExperience : Bool)
  /-- (iii) an Advocate qualified for appointment as Judge of a High Court. -/
  | advocateQualifiedForHighCourt
  deriving DecidableEq, Repr

/-- s. 3(3)(c) **exactly as printed in this PDF**: clause (ii) describes a person who has held a
BS-21-or-above post `"for a period of less than two years"`. -/
def staMemberEligibleAsPrinted : StaMemberBackground → Bool
  | .districtJudge => true
  | .seniorOfficer months experience =>
      decide (0 < months) && decide (months < years 2) && experience
  | .advocateQualifiedForHighCourt => true

/-- **s. 3(3) composition:** Chairman + 3 members is the minimum (`4`); two members or a
missing Chairman is not a Tribunal. -/
theorem sta_s3_composition :
    staMinTribunalSize = 4 ∧
    staTribunalDulyComposed true 3 = true ∧
    staTribunalDulyComposed true 2 = false ∧
    staTribunalDulyComposed false 5 = false := by decide +kernel

/-- **s. 3(3)(c)(ii) printing anomaly:** on the literal text an officer with 23 months in BS-21
is described while one with exactly two years, or ten years, is not. The clause as printed
inverts an experience floor into an experience ceiling. -/
theorem sta_s3_bs21_period_as_printed :
    staMemberEligibleAsPrinted (.seniorOfficer 23 true) = true ∧
    staMemberEligibleAsPrinted (.seniorOfficer 24 true) = false ∧
    staMemberEligibleAsPrinted (.seniorOfficer 120 true) = false ∧
    staMemberEligibleAsPrinted (.seniorOfficer 23 false) = false ∧
    staMemberEligibleAsPrinted (.seniorOfficer 0 true) = false := by decide +kernel

/-- On the printed text, no amount of BS-21 service of two years or more satisfies (ii). -/
theorem sta_s3_long_service_never_described (months : Nat) (experience : Bool)
    (h : years 2 ≤ months) :
    staMemberEligibleAsPrinted (.seniorOfficer months experience) = false := by
  dsimp only [staMemberEligibleAsPrinted]
  rw [decide_eq_false (Nat.not_lt_of_ge h), Bool.and_false]
  rfl

def staS3TermText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 3(4), (6) and (7)"
    pdfFile := staPdf
    pdfPage := 3
    verbatim := "(4) The Chairman and members of a Tribunal shall be appointed by the President for non-extendable term of three years on such other terms and conditions as the President may determine: Provided that where a serving District Judge or a civil servant is appointed as a member he shall hold office for a term of three years or till the date of superannuation, whichever is earlier. | (6) The Chairman or a member of a Tribunal shall not hold any other office of profit in the service of Pakistan if his remuneration is thereby increased. | the most senior of the other members of a Tribunal shall act as Chairman till the Chairman resumes his office or the regular Chairman is appointed as the case may be." }

/-- s. 3(4): non-extendable term of the Chairman and members, in months. -/
def staTermMonths : Nat := years 3

/-- s. 3(4): the term is printed as `non-extendable`. -/
def staTermExtendable : Bool := false

/-- s. 3(4) with proviso: month in which the term ends. A serving District Judge or civil
servant appointed as a **member** holds office for three years or till superannuation,
whichever is earlier; the proviso does not mention the Chairman. -/
def staTermEndMonth (startMonth : Nat) (servingJudgeOrCivilServantMember : Bool)
    (superannuationMonth : Nat) : Nat :=
  if servingJudgeOrCivilServantMember then min (startMonth + staTermMonths) superannuationMonth
  else startMonth + staTermMonths

/-- **s. 3(4):** no appointee serves beyond three years from appointment. -/
theorem sta_term_never_exceeds_three_years (startMonth : Nat) (serving : Bool)
    (superannuationMonth : Nat) :
    staTermEndMonth startMonth serving superannuationMonth ≤ startMonth + 36 := by
  cases serving
  · exact Nat.le_refl _
  · exact z_min_le_left _ _

/-- **s. 3(4) proviso:** a serving member's term never outlasts superannuation, and is cut
short exactly when superannuation falls inside the three years. -/
theorem sta_serving_member_capped_by_superannuation (startMonth superannuationMonth : Nat) :
    staTermEndMonth startMonth true superannuationMonth ≤ superannuationMonth ∧
    (superannuationMonth ≤ startMonth + 36 →
      staTermEndMonth startMonth true superannuationMonth = superannuationMonth) ∧
    (startMonth + 36 ≤ superannuationMonth →
      staTermEndMonth startMonth true superannuationMonth = startMonth + 36) :=
  ⟨z_min_le_right _ _, fun h => z_min_eq_right h, fun h => z_min_eq_left h⟩

def staS3ABenchText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 3A(1)"
    pdfFile := staPdf
    pdfPage := 3
    verbatim := "3A. Benches of the Tribunal. -(1) The powers and functions of a Tribunal may be exercised or performed by Benches consisting of not less than two members of the Tribunal, including the Chairman, constituted by the Chairman." }

def staS3ABenchDivisionText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 3A(2)(a)–(c)"
    pdfFile := staPdf
    pdfPage := 4
    verbatim := "(a) the point shall be decided according to the opinion of the majority; (b) if the members are equally divided and the Chairman of the Tribunal is not himself a member of the Bench, the case shall be referred to the Chairman and the decision of the Tribunal shall be expressed in terms of the opinion of the Chairman; and (c) if the members are equally divided and the Chairman of the Tribunal is himself a member of the Bench, the opinion of the Chairman shall prevail and the decision of the Tribunal shall be expressed in terms of the opinion of the Chairman." }

/-- s. 3A(1): minimum Bench strength. -/
def staMinBenchSize : Nat := 2

def staBenchDulyConstituted (members : Nat) (constitutedByChairman : Bool) : Bool :=
  decide (staMinBenchSize ≤ members) && constitutedByChairman

/-- s. 3A(2): outcome on a point. A majority decides; on an equal division the Chairman's
opinion governs — by prevailing if he sits on the Bench (cl. (c)), by reference to him if he
does not (cl. (b)). -/
def staBenchPointDecidedFor (votesFor votesAgainst : Nat) (chairmanOpinionFor : Bool) : Bool :=
  if votesAgainst < votesFor then true
  else if votesFor < votesAgainst then false
  else chairmanOpinionFor

/-- **s. 3A:** a two-member Bench is lawful; on a 1–1 split the Chairman's opinion decides
either way, but it never overrides a majority. -/
theorem sta_s3A_bench_rules :
    staBenchDulyConstituted 2 true = true ∧
    staBenchDulyConstituted 1 true = false ∧
    staBenchDulyConstituted 3 false = false ∧
    staBenchPointDecidedFor 1 1 true = true ∧
    staBenchPointDecidedFor 1 1 false = false ∧
    staBenchPointDecidedFor 2 1 false = true ∧
    staBenchPointDecidedFor 1 2 true = false := by decide +kernel

/-- On an equal division the result is exactly the Chairman's opinion. -/
theorem sta_s3A_tie_follows_chairman (votes : Nat) (chairmanOpinionFor : Bool) :
    staBenchPointDecidedFor votes votes chairmanOpinionFor = chairmanOpinionFor := by
  dsimp only [staBenchPointDecidedFor]
  rw [if_neg (Nat.lt_irrefl votes), if_neg (Nat.lt_irrefl votes)]

def staS4AppealClockText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 4(1)"
    pdfFile := staPdf
    pdfPage := 4
    verbatim := "4. Appeals to tribunals.-(1) Any civil servant aggrieved by any * order, whether original or appellate, made by a departmental authority in respect of any of the terms and conditions of his service may, within thirty days of the communication of such order to him, or within six months of the establishment of the appropriate Tribunal, whichever is later, prefer an appeal to the Tribunal:" }

def staS4ProvisosText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 4(1), provisos (a)–(c)"
    pdfFile := staPdf
    pdfPage := 4
    verbatim := "(a) where an appeal, review or representation to a departmental authority is provided under the Civil Servants Act, 1973 (LXXI of 1973), or any rules against any such order, no appeal shall lie to a Tribunal unless the aggrieved civil servant has preferred an appeal or application for review or representation to such departmental authority and a period of ninety days has elapsed from the date on which such appeal, application or representation was so preferred; * (b) no appeal shall lie to a Tribunal against an order or decision of a departmental authority determining the fitness or otherwise of a person to be appointed to or hold a particular post or to be promoted to a higher grader; and (c) no appeal shall lie to a Tribunal against an order or decision of a departmental authority made at any time before the 1st July, 1969." }

def staS7LimitationText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 7"
    pdfFile := staPdf
    pdfPage := 6
    verbatim := "7. Limitation. The provisions of sections 5 and 12 of the Limitation Act, 1908 (IX of 1908), shall apply to appeals under this Act." }

/-- s. 4(1): appeal clock from communication of the order (days). -/
def staAppealDays : Nat := 30

/-- s. 4(1) proviso (a): waiting period after preferring the departmental remedy (days). -/
def staDepartmentalWaitDays : Nat := 90

/-- s. 4(1): the last day for the appeal is the **later** of (i) thirty days from communication
and (ii) the end of six months from establishment of the appropriate Tribunal (a calendar
period whose last day the caller supplies). -/
def staAppealLastDay (communicatedDay tribunalWindowEndDay : Nat) : Nat :=
  max (communicatedDay + staAppealDays) tribunalWindowEndDay

/-- s. 4(1) + s. 7: the appeal is in time if filed on or after communication and no later than
the s. 4(1) last day extended by time excluded under Limitation Act s. 12, or if the Tribunal
condones the delay under Limitation Act s. 5. `excludedDays` is s. 12(2)–(4) time only: the day
of communication is already excluded by `communicatedDay + 30` (s. 12(1)) and must not be added
again. -/
def staAppealInTime (communicatedDay tribunalWindowEndDay appealDay excludedDays : Nat)
    (delayCondoned : Bool) : Bool :=
  decide (communicatedDay ≤ appealDay) &&
    (decide (appealDay ≤ staAppealLastDay communicatedDay tribunalWindowEndDay + excludedDays)
      || delayCondoned)

/-- s. 4(1) proviso (a): where a departmental appeal, review or representation is provided, it
must have been preferred and ninety days must have elapsed since it was preferred. -/
def staDepartmentalRemedyExhausted (remedyProvided remedyPreferred : Bool)
    (remedyPreferredDay appealDay : Nat) : Bool :=
  !remedyProvided ||
    (remedyPreferred && decide (remedyPreferredDay + staDepartmentalWaitDays ≤ appealDay))

/-- s. 4(1) opening words: the right of appeal belongs to (i) a civil servant (ii) aggrieved by
an order, original or appellate, (iii) made by a departmental authority (iv) in respect of any
of the terms and conditions of his service. All four are legal determinations supplied by the
caller; an appeal that fails any of them is outside s. 4 whatever its timing. -/
def staS4ThresholdMet (isCivilServant aggrievedByOrder orderByDepartmentalAuthority
    inRespectOfTermsAndConditionsOfService : Bool) : Bool :=
  isCivilServant && aggrievedByOrder && orderByDepartmentalAuthority &&
    inRespectOfTermsAndConditionsOfService

/-- s. 4(1) provisos (b) and (c): orders against which no appeal lies at all. -/
def staAppealBarred (fitnessOrPromotionDetermination orderMadeBefore1July1969 : Bool) : Bool :=
  fitnessOrPromotionDetermination || orderMadeBefore1July1969

/-- s. 4(1) with provisos (a)–(c) and s. 7: is an appeal to the Tribunal maintainable **as to
time, exhaustion and the proviso bars**? This predicate presupposes the s. 4(1) threshold — a
civil servant aggrieved by an order of a departmental authority in respect of the terms and
conditions of his service (`staS4ThresholdMet`); it does not establish it. `excludedDays` is
Limitation Act s. 12(2)–(4) time only (never the day of communication, which the clock already
excludes). -/
def staAppealMaintainable (communicatedDay tribunalWindowEndDay appealDay excludedDays : Nat)
    (delayCondoned remedyProvided remedyPreferred : Bool) (remedyPreferredDay : Nat)
    (fitnessOrPromotionDetermination orderMadeBefore1July1969 : Bool) : Bool :=
  staAppealInTime communicatedDay tribunalWindowEndDay appealDay excludedDays delayCondoned &&
    staDepartmentalRemedyExhausted remedyProvided remedyPreferred remedyPreferredDay appealDay &&
    !staAppealBarred fitnessOrPromotionDetermination orderMadeBefore1July1969

/-- **s. 4(1) boundaries (no departmental remedy provided, Tribunal long established):** day 30
is in time, day 31 is out, an appeal dated before communication is never in time, and a
Tribunal window ending later than day 30 extends the clock (`whichever is later`). -/
theorem sta_s4_appeal_clock_boundaries :
    staAppealInTime 100 0 130 0 false = true ∧
    staAppealInTime 100 0 131 0 false = false ∧
    staAppealInTime 100 0 99 0 true = false ∧
    staAppealInTime 100 200 200 0 false = true ∧
    staAppealInTime 100 200 201 0 false = false ∧
    staAppealInTime 100 0 133 3 false = true ∧
    staAppealInTime 100 0 400 0 true = true := by decide +kernel

/-- **s. 4(1) `whichever is later`:** the last day is never earlier than either limb. -/
theorem sta_s4_last_day_is_later_limb (communicatedDay tribunalWindowEndDay : Nat) :
    communicatedDay + 30 ≤ staAppealLastDay communicatedDay tribunalWindowEndDay ∧
    tribunalWindowEndDay ≤ staAppealLastDay communicatedDay tribunalWindowEndDay :=
  ⟨z_le_max_left _ _, z_le_max_right _ _⟩

/-- **s. 4(1) proviso (a) boundaries:** day 89 after the departmental appeal is premature, day
90 is mature; an un-preferred departmental remedy bars the appeal however long one waits. -/
theorem sta_s4_departmental_exhaustion_boundaries :
    staDepartmentalRemedyExhausted true true 10 99 = false ∧
    staDepartmentalRemedyExhausted true true 10 100 = true ∧
    staDepartmentalRemedyExhausted true false 10 5000 = false ∧
    staDepartmentalRemedyExhausted false false 0 0 = true := by decide +kernel

/-- **s. 4(1) provisos (b) & (c) are absolute:** no clock, exclusion, condonation or exhaustion
makes a fitness / promotion determination (or a pre-1 July 1969 order) appealable. -/
theorem sta_s4_fitness_and_pre1969_bar_absolute
    (c w a e : Nat) (condoned provided preferred : Bool) (pd : Nat) (fitness pre1969 : Bool)
    (h : staAppealBarred fitness pre1969 = true) :
    staAppealMaintainable c w a e condoned provided preferred pd fitness pre1969 = false := by
  dsimp only [staAppealMaintainable]
  rw [h]
  exact Bool.and_false _

/-- **s. 4(1) literal-text tension between the 30-day clock and the 90-day wait.** Take an
original order against which a departmental remedy is provided, and a departmental appeal
preferred on or after the day that order was communicated. Measured from *that* order, with no
later-ending Tribunal window, nothing excluded and no condonation, **no** filing day is both
within thirty days and ninety days after the departmental appeal. On the printed text a
maintainable appeal therefore has to rest on the communication of the *appellate* order, on
Limitation Act s. 12 exclusions, or on s. 5 condonation (s. 7). -/
theorem sta_s4_thirty_day_clock_cannot_survive_ninety_day_wait
    (communicatedDay tribunalWindowEndDay appealDay remedyPreferredDay : Nat)
    (hWindow : tribunalWindowEndDay ≤ communicatedDay + 30)
    (hPreferred : communicatedDay ≤ remedyPreferredDay) :
    staAppealMaintainable communicatedDay tribunalWindowEndDay appealDay 0 false
      true true remedyPreferredDay false false = false := by
  cases hm : staAppealMaintainable communicatedDay tribunalWindowEndDay appealDay 0 false
      true true remedyPreferredDay false false with
  | false => rfl
  | true =>
    dsimp only [staAppealMaintainable] at hm
    have hTime := band_left (band_left hm)
    have hWait := band_right (band_left hm)
    dsimp only [staAppealInTime] at hTime
    have hLate : appealDay ≤ staAppealLastDay communicatedDay tribunalWindowEndDay + 0 := by
      cases bor_elim (band_right hTime) with
      | inl h => exact of_decide_eq_true h
      | inr h => exact Bool.noConfusion h
    have hLast : staAppealLastDay communicatedDay tribunalWindowEndDay ≤ communicatedDay + 30 :=
      z_max_le (Nat.le_refl _) hWindow
    have hMature : remedyPreferredDay + 90 ≤ appealDay := by
      dsimp only [staDepartmentalRemedyExhausted] at hWait
      cases bor_elim hWait with
      | inl h => exact Bool.noConfusion h
      | inr h => exact of_decide_eq_true (band_right h)
    have h1 : communicatedDay + 90 ≤ communicatedDay + 30 :=
      Nat.le_trans (Nat.add_le_add_right hPreferred 90)
        (Nat.le_trans hMature (Nat.le_trans hLate hLast))
    exact absurd (z_le_of_add_le_add_left h1) (by decide)

/-- **s. 7 saves the same appeal:** the identical facts become maintainable once the Tribunal
condones the delay under Limitation Act s. 5 (here: order communicated day 0, departmental
appeal day 10, Tribunal appeal day 100). -/
theorem sta_s7_condonation_resolves_tension :
    staAppealMaintainable 0 0 100 0 false true true 10 false false = false ∧
    staAppealMaintainable 0 0 100 0 true true true 10 false false = true ∧
    staAppealMaintainable 0 0 99 0 true true true 10 false false = false := by decide +kernel

def staS4ForumText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 4(2)"
    pdfFile := staPdf
    pdfPage := 4
    verbatim := "(2) Where the appeal is against an order or decision of a departmental authority imposing a departmental punishment or penalty on a civil servant, the appeal shall be preferred- (a) in the case of a penalty of dismissal from service, removal from service, compulsory retirement or reduction to a lower post or time-scale or to a lower stage in a time­scale, to a Tribunal referred to in sub­section (3) of section 3; and (b) in any other case, to a Tribunal referred to in subsection (7) of that section." }

/-- Subject-matter of each sub-section of s. 3 **as printed in this PDF**. -/
inductive StaS3Subject where
  | establishment | exclusiveJurisdiction | composition | appointmentAndTerm
  | resignation | officeOfProfit | actingChairman
  deriving DecidableEq, Repr

def staS3SubsectionSubject : Nat → Option StaS3Subject
  | 1 => some .establishment
  | 2 => some .exclusiveJurisdiction
  | 3 => some .composition
  | 4 => some .appointmentAndTerm
  | 5 => some .resignation
  | 6 => some .officeOfProfit
  | 7 => some .actingChairman
  | _ => none

/-- s. 4(2): the sub-section of s. 3 to which the appeal is routed (major penalties: dismissal,
removal, compulsory retirement, reduction → sub-section (3); any other penalty → `(7)`). -/
def staS4ForumSubsection (majorPenalty : Bool) : Nat :=
  if majorPenalty then 3 else 7

/-- **s. 4(2) dangling cross-reference:** the major-penalty limb points at the composition
sub-section, but the `any other case` limb points at s. 3(7), which as printed provides only
for an acting Chairman and describes no Tribunal. -/
theorem sta_s4_forum_cross_reference_anomaly :
    staS3SubsectionSubject (staS4ForumSubsection true) = some .composition ∧
    staS3SubsectionSubject (staS4ForumSubsection false) = some .actingChairman ∧
    staS3SubsectionSubject (staS4ForumSubsection false) ≠ some .composition := by decide +kernel

def staS4AReviewText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 4A(1)–(2)"
    pdfFile := staPdf
    pdfPage := 5
    verbatim := "4A. Review.⎯ (1) A tribunal shall have the power to review its final order on a review petition field by an aggrieved party within thirty days of the order on the following grounds, namely: | (2) The Tribunal shall decide the review petition within thirty days." }

/-- s. 4A(1): review petition clock, from the Tribunal's final order (days). -/
def staReviewPetitionDays : Nat := 30

/-- s. 4A(2): the Tribunal `shall decide the review petition within thirty days` (the sub-section
prints no starting event for this second period). -/
def staReviewDecisionDays : Nat := 30

/-- s. 4A(1): a review petition is in time on the raw 30-day clock. Section 7 applies the
Limitation Act only to `appeals under this Act`, so no exclusion or condonation is modelled. -/
def staReviewPetitionInTime (finalOrderDay petitionDay : Nat) : Bool :=
  withinDays staReviewPetitionDays finalOrderDay petitionDay

/-- **s. 4A(1):** day 30 is in time, day 31 is not. -/
theorem sta_s4A_review_clock (finalOrderDay : Nat) :
    staReviewPetitionInTime finalOrderDay (finalOrderDay + 30) = true ∧
    staReviewPetitionInTime finalOrderDay (finalOrderDay + 31) = false :=
  ⟨withinDays_last_day 30 finalOrderDay, withinDays_day_after 30 finalOrderDay⟩

/-- **Appeal vs. review:** the same 31st-day filing is curable for an appeal (s. 7 → Limitation
Act s. 5) but not for a review petition, to which s. 7 does not extend. -/
theorem sta_appeal_condonable_review_not (day : Nat) :
    staAppealInTime day 0 (day + 31) 0 true = true ∧
    staReviewPetitionInTime day (day + 31) = false := by
  refine ⟨?_, withinDays_day_after 30 day⟩
  dsimp only [staAppealInTime]
  rw [decide_eq_true (Nat.le_add_right day 31), Bool.or_true]
  rfl

def staS6AbatementText : StatutoryText :=
  { act := "Service Tribunals Act, 1973 (Act LXX of 1973)"
    citation := "Section 6 with proviso"
    pdfFile := staPdf
    pdfPage := 5
    verbatim := "6. Abatement of suits and other proceedings. All suits, appeals or applications regarding any matter within the jurisdiction of a Tribunal pending in any court immediately before the commencement of this Act shall abate forthwith: Provided that any party to such a suit, appeal or application may, within ninety days of the establishment of the appropriate Tribunal, prefer an appeal to it in respect of any such matter which is in issue in such suit, appeal or application." }

/-- s. 6 proviso: a party to an abated suit / appeal / application may appeal to the Tribunal
within ninety days of the establishment of the appropriate Tribunal. -/
def staAbatedPartyAppealDays : Nat := 90

/-- s. 6 proviso, **raw 90-day clock only**: no Limitation Act overlay is applied here. The
appeal the proviso gives is an appeal `under this Act`, so s. 7 applies Limitation Act ss. 5
and 12 to it exactly as to a s. 4 appeal; use `staAbatedPartyAppealInTimeWithS7` for the
operative test. The proviso also presupposes that the appellant was a party to a suit, appeal
or application pending immediately before commencement that abated under s. 6, and that the
appeal is `in respect of` a matter in issue in it. -/
def staAbatedPartyAppealInTime (tribunalEstablishedDay appealDay : Nat) : Bool :=
  withinDays staAbatedPartyAppealDays tribunalEstablishedDay appealDay

/-- s. 6 proviso + s. 7: the ninety-day clock with the Limitation Act s. 12 exclusions
(`excludedDays`: s. 12(2)–(4) time only) and s. 5 condonation that s. 7 applies to `appeals
under this Act`. -/
def staAbatedPartyAppealInTimeWithS7 (tribunalEstablishedDay appealDay excludedDays : Nat)
    (delayCondoned : Bool) : Bool :=
  timelyWithCondonation staAbatedPartyAppealDays tribunalEstablishedDay appealDay excludedDays
    delayCondoned

/-- **s. 6 proviso:** the raw 90-day abatement appeal clock, and its ratio to the s. 4(1)
clock. -/
theorem sta_s6_abatement_clock (establishedDay : Nat) :
    staAbatedPartyAppealInTime establishedDay (establishedDay + 90) = true ∧
    staAbatedPartyAppealInTime establishedDay (establishedDay + 91) = false ∧
    staAbatedPartyAppealDays = 3 * staAppealDays ∧
    staAbatedPartyAppealDays = staDepartmentalWaitDays :=
  ⟨withinDays_last_day 90 establishedDay, withinDays_day_after 90 establishedDay, rfl, rfl⟩

/-- **s. 6 proviso + s. 7:** with nothing excluded and no condonation the overlay is the raw
clock; a day-91 filing fails the raw clock yet is saved by s. 5 condonation or by one day of
s. 12 copy time; nothing saves a filing dated before the Tribunal was established. -/
theorem sta_s6_abatement_clock_with_s7 (establishedDay : Nat) :
    (∀ appealDay, staAbatedPartyAppealInTimeWithS7 establishedDay appealDay 0 false =
      staAbatedPartyAppealInTime establishedDay appealDay) ∧
    staAbatedPartyAppealInTime 100 191 = false ∧
    staAbatedPartyAppealInTimeWithS7 100 191 0 true = true ∧
    staAbatedPartyAppealInTimeWithS7 100 191 1 false = true ∧
    staAbatedPartyAppealInTimeWithS7 100 192 1 false = false ∧
    staAbatedPartyAppealInTimeWithS7 100 99 5 true = false := by
  refine ⟨fun appealDay => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  dsimp only [staAbatedPartyAppealInTimeWithS7, timelyWithCondonation,
    staAbatedPartyAppealInTime, withinDays]
  rw [Bool.or_false]
  rfl

/-- **s. 4(1) threshold:** each of the four opening-word requirements is necessary. -/
theorem sta_s4_threshold_requirements :
    staS4ThresholdMet true true true true = true ∧
    staS4ThresholdMet false true true true = false ∧
    staS4ThresholdMet true false true true = false ∧
    staS4ThresholdMet true true false true = false ∧
    staS4ThresholdMet true true true false = false := by decide +kernel


/-! ## 2. Auditor-General's (Functions, Powers and Terms and Conditions of Service) Ordinance, 2001 (Ord. XXIII of 2001)

Verification notes against the official Pakistan Code PDF:
- **s. 4 prints a `fixed term of five years`** (or age `sixty-five`, `whichever is earlier`). The
  **Constitution, Article 168(3)** (as substituted by the Eighteenth Amendment, 2010) prints a
  term of **`four years`** with the same age-65 limb. The Ordinance text has not been conformed;
  both are formalized and the one-year discrepancy is proved. The Constitution prevails over
  the inconsistent Ordinance text, so the operative term is the Article 168(3) term.
- **No re-appointment bar or post-office bar is printed in the Ordinance.** The only
  post-office restriction is constitutional: Article 168(4) (two years before any `further
  appointment in the service of Pakistan`).
- **s. 6:** leave is on terms the President prescribes by Gazette order — no leave quantum is
  printed. **The Schedule** is headed `PAY, ALLOWANCES AND PENSION` but prints only pay (MP-I
  maximum), Minister-of-State benefits, and a gratuity of one month's basic pay per completed
  year of service; **no pension formula is printed**.
- **s. 9 Explanation:** `substantially financed` deeming test: loans or grants `not less than
  five million rupees` **and** `not less than fifty per cent of the total expenditure`. -/

def agS4TermText : StatutoryText :=
  { act := "Auditor-General's (Functions, Powers and Terms and Conditions of Service) Ordinance, 2001 (XXIII of 2001)"
    citation := "Section 4 with Explanation"
    pdfFile := agPdf
    pdfPage := 4
    verbatim := "4. Term of office.-The Auditor-General shall, unless he sooner resigns or is removed from office in accordance with the Constitution, hold office for a fixed term of five years from the date on which he assumes such office or he attains the age of sixty-five years whichever is earlier. Explanation.- For the purpose of this section the term of five years in respect of the Auditor-General holding office immediately before the commencement of this Ordinance shall be computed from the date on which he had assumed office." }

def constArt168TermText : StatutoryText :=
  { act := "Constitution of the Islamic Republic of Pakistan, 1973"
    citation := "Article 168(3)"
    pdfFile := constitutionPdf
    pdfPage := 109
    verbatim := "(3) The Auditor-General shall, unless he sooner resigns or is removed from office in accordance with clause (5), hold office for a term of four years from the date on which he assumes such office or attains the age of sixty-five years, whichever is earlier." }

/-- Ordinance s. 4 as printed: fixed term in years. -/
def agOrdinanceTermYears : Nat := 5

/-- Constitution, Article 168(3): term in years. -/
def agConstitutionTermYears : Nat := 4

/-- Ordinance s. 4 and Article 168(3): age limb (years). -/
def agAgeLimitYears : Nat := 65

/-- Month in which office is vacated by efflux of time: `termYears` from the month of assuming
office, or the month of attaining the age of sixty-five, **whichever is earlier**. (Earlier
resignation or removal is outside this function.) -/
def agTermEndMonth (termYears assumedMonth attainsSixtyFiveMonth : Nat) : Nat :=
  min (assumedMonth + years termYears) attainsSixtyFiveMonth

/-- Ordinance s. 4 as printed (five years / age 65). -/
def agOrdinanceTermEndMonth (assumedMonth attainsSixtyFiveMonth : Nat) : Nat :=
  agTermEndMonth agOrdinanceTermYears assumedMonth attainsSixtyFiveMonth

/-- Constitution, Article 168(3) (four years / age 65): the operative term. -/
def agConstitutionalTermEndMonth (assumedMonth attainsSixtyFiveMonth : Nat) : Nat :=
  agTermEndMonth agConstitutionTermYears assumedMonth attainsSixtyFiveMonth

/-- **`whichever is earlier`:** under either text the Auditor-General never serves past the
fixed term nor past the age of sixty-five. -/
theorem ag_term_whichever_earlier (termYears assumedMonth attainsSixtyFiveMonth : Nat) :
    agTermEndMonth termYears assumedMonth attainsSixtyFiveMonth ≤ assumedMonth + 12 * termYears ∧
    agTermEndMonth termYears assumedMonth attainsSixtyFiveMonth ≤ attainsSixtyFiveMonth :=
  ⟨z_min_le_left _ _, z_min_le_right _ _⟩

/-- **Ordinance s. 4 vs. Article 168(3):** the constitutional term never ends later than the
term printed in the Ordinance. -/
theorem ag_constitutional_term_never_longer (assumedMonth attainsSixtyFiveMonth : Nat) :
    agConstitutionalTermEndMonth assumedMonth attainsSixtyFiveMonth ≤
      agOrdinanceTermEndMonth assumedMonth attainsSixtyFiveMonth :=
  z_le_min
    (Nat.le_trans (z_min_le_left _ _) (Nat.add_le_add_left (by decide) assumedMonth))
    (z_min_le_right _ _)

/-- **The discrepancy is exactly one year whenever the age limb does not bind:** if the
appointee is still under sixty-five five years after assuming office, the Ordinance text gives
twelve more months than Article 168(3). -/
theorem ag_ordinance_overstates_term_by_twelve_months (assumedMonth attainsSixtyFiveMonth : Nat)
    (h : assumedMonth + 60 ≤ attainsSixtyFiveMonth) :
    agOrdinanceTermEndMonth assumedMonth attainsSixtyFiveMonth = assumedMonth + 60 ∧
    agConstitutionalTermEndMonth assumedMonth attainsSixtyFiveMonth = assumedMonth + 48 :=
  ⟨z_min_eq_left h,
   z_min_eq_left (Nat.le_trans (Nat.add_le_add_left (by decide) assumedMonth) h)⟩

/-- **No conflict for an appointee aged sixty-one or more:** when the sixty-fifth birthday falls
within four years of assuming office, both texts end the term on that birthday. -/
theorem ag_texts_agree_when_age_limb_binds (assumedMonth attainsSixtyFiveMonth : Nat)
    (h : attainsSixtyFiveMonth ≤ assumedMonth + 48) :
    agOrdinanceTermEndMonth assumedMonth attainsSixtyFiveMonth = attainsSixtyFiveMonth ∧
    agConstitutionalTermEndMonth assumedMonth attainsSixtyFiveMonth = attainsSixtyFiveMonth :=
  ⟨z_min_eq_right (Nat.le_trans h (Nat.add_le_add_left (by decide) assumedMonth)),
   z_min_eq_right h⟩

/-- **Concrete boundaries:** appointed at month 0 — at age 55 (65 reached in month 120) the
printed Ordinance term runs to month 60 but the constitutional term to month 48; at age 62 (65
reached in month 36) both end in month 36. -/
theorem ag_term_examples :
    agOrdinanceTermEndMonth 0 120 = 60 ∧
    agConstitutionalTermEndMonth 0 120 = 48 ∧
    agOrdinanceTermEndMonth 0 36 = 36 ∧
    agConstitutionalTermEndMonth 0 36 = 36 ∧
    agOrdinanceTermEndMonth 0 54 = 54 ∧
    agConstitutionalTermEndMonth 0 54 = 48 := by decide +kernel

def constArt168PostOfficeBarText : StatutoryText :=
  { act := "Constitution of the Islamic Republic of Pakistan, 1973"
    citation := "Article 168(4)"
    pdfFile := constitutionPdf
    pdfPage := 110
    verbatim := "(4) A person who has held office as Auditor-General shall not be eligible for further appointment in the service of Pakistan before the expiration of two years after he has ceased to hold that office." }

/-- Article 168(4): cooling-off before any further appointment in the service of Pakistan. -/
def agPostOfficeBarMonths : Nat := years 2

/-- Article 168(4): a former Auditor-General becomes eligible for further appointment in the
service of Pakistan only once two years have expired after ceasing to hold office. (The
Ordinance itself prints no re-appointment or post-office bar.) -/
def agEligibleForFurtherAppointment (ceasedMonth appointmentMonth : Nat) : Bool :=
  decide (ceasedMonth + agPostOfficeBarMonths ≤ appointmentMonth)

/-- **Article 168(4):** month 23 after ceasing is barred, month 24 is not. -/
theorem ag_post_office_bar (ceasedMonth : Nat) :
    agEligibleForFurtherAppointment ceasedMonth (ceasedMonth + 23) = false ∧
    agEligibleForFurtherAppointment ceasedMonth (ceasedMonth + 24) = true := by
  dsimp only [agEligibleForFurtherAppointment]
  refine ⟨decide_eq_false ?_, decide_eq_true (Nat.le_refl _)⟩
  intro h
  exact absurd (z_le_of_add_le_add_left h) (by decide)

def agS6LeaveText : StatutoryText :=
  { act := "Auditor-General's (Functions, Powers and Terms and Conditions of Service) Ordinance, 2001 (XXIII of 2001)"
    citation := "Section 6(1)–(2)"
    pdfFile := agPdf
    pdfPage := 4
    verbatim := "(1) The Auditor-General may be granted leave on such terms and conditions as the President may, by order published in the official Gazette, prescribe. (2) The power to grant or refuse leave to the Auditor-General, and revoke or curtail leave granted to him, shall vest in the President." }

/-- s. 6: leave may be granted, refused, revoked or curtailed only by the President, on terms
prescribed by an order published in the official Gazette (no quantum is printed). -/
def agLeaveValidlyGranted (grantedByPresident termsPrescribedByGazetteOrder : Bool) : Bool :=
  grantedByPresident && termsPrescribedByGazetteOrder

def agScheduleText : StatutoryText :=
  { act := "Auditor-General's (Functions, Powers and Terms and Conditions of Service) Ordinance, 2001 (XXIII of 2001)"
    citation := "The Schedule (see section 3)"
    pdfFile := agPdf
    pdfPage := 7
    verbatim := "PAY, ALLOWANCES AND PENSION The Auditor-General shall be- (a) paid a fixed pay package equal to maximum of MP-I scale, as amended from time to time. (b) entitled to all such benefits including entitlement pertaining to travel, as are admissible to a Minister of State; and (c) Gratuity eqaul to one month's basic pay for each completed year of service as Auditor General of Pakistan." }

/-- Schedule cl. (c): completed years of service from months served. -/
def agCompletedYears (monthsServed : Nat) : Nat := monthsServed / 12

/-- Schedule cl. (c): gratuity = one month's basic pay for each completed year of service. -/
def agGratuity (monthlyBasicPay monthsServed : Nat) : Nat :=
  monthlyBasicPay * agCompletedYears monthsServed

/-- **Schedule cl. (c):** only *completed* years count — 47 months earn three months' pay, 48
months four; a full constitutional term earns exactly four months' basic pay. -/
theorem ag_gratuity_completed_years :
    agCompletedYears 47 = 3 ∧
    agCompletedYears 48 = 4 ∧
    agCompletedYears 11 = 0 ∧
    agGratuity 100000 47 = 300000 ∧
    agGratuity 100000 (years agConstitutionTermYears) = 400000 ∧
    agGratuity 100000 (years agOrdinanceTermYears) = 500000 := by decide +kernel

/-- **Gratuity is capped by the term:** service of at most four years (Article 168(3)) can never
earn more than four months' basic pay. -/
theorem ag_gratuity_capped_by_constitutional_term (monthlyBasicPay monthsServed : Nat)
    (h : monthsServed ≤ 48) :
    agGratuity monthlyBasicPay monthsServed ≤ monthlyBasicPay * 4 :=
  Nat.mul_le_mul_left monthlyBasicPay (z_div_le_div_right 12 h)

def agS9SubstantialFinanceText : StatutoryText :=
  { act := "Auditor-General's (Functions, Powers and Terms and Conditions of Service) Ordinance, 2001 (XXIII of 2001)"
    citation := "Section 9, Explanation"
    pdfFile := agPdf
    pdfPage := 5
    verbatim := "Where the loans or grants to a body or authority from the Consolidated Fund of Federal Government or of any Province or of any District in a financial year is not less than five million rupees and the amount of such grant or loan is not less than fifty per cent of the total expenditure of that body or authority, such body or authority shall be' deemed, for the purposes of this section, to be substantially financed by such loans or grants as the case may be." }

/-- s. 9 Explanation: rupee floor for the deeming test. -/
def agSubstantialFinanceFloorRs : Nat := 5000000

/-- s. 9 Explanation: a body is **deemed** substantially financed in a financial year when its
loans or grants from a Consolidated Fund are `≥ Rs. 5,000,000` **and** `≥ 50%` of its total
expenditure. The percentage is cross-multiplied (`expenditure ≤ 2 × grants`), so no division
and no zero-denominator case arises. -/
def agDeemedSubstantiallyFinanced (loansOrGrantsRs totalExpenditureRs : Nat) : Bool :=
  decide (agSubstantialFinanceFloorRs ≤ loansOrGrantsRs) &&
    decide (totalExpenditureRs ≤ 2 * loansOrGrantsRs)

/-- **s. 9 Explanation boundaries:** both limbs are `not less than` tests; one rupee short on
either limb fails; a large grant that is under half of expenditure does not qualify. -/
theorem ag_s9_substantial_finance_boundaries :
    agDeemedSubstantiallyFinanced 5000000 10000000 = true ∧
    agDeemedSubstantiallyFinanced 4999999 5000000 = false ∧
    agDeemedSubstantiallyFinanced 5000000 10000001 = false ∧
    agDeemedSubstantiallyFinanced 900000000 2000000000 = false ∧
    agDeemedSubstantiallyFinanced 5000000 0 = true := by decide +kernel

/-- **Both limbs are necessary:** a deemed-substantially-financed body always has at least
Rs. 5,000,000 of such finance covering at least half its expenditure. -/
theorem ag_s9_both_limbs_required (grants expenditure : Nat)
    (h : agDeemedSubstantiallyFinanced grants expenditure = true) :
    5000000 ≤ grants ∧ expenditure ≤ 2 * grants :=
  ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩

def agS14HinderingText : StatutoryText :=
  { act := "Auditor-General's (Functions, Powers and Terms and Conditions of Service) Ordinance, 2001 (XXIII of 2001)"
    citation := "Section 14(3)"
    pdfFile := agPdf
    pdfPage := 6
    verbatim := "(3) Any person or authority hindering the auditorial functions of the Auditor-General regarding inspection of accounts shall be subject to disciplinary action under relevant Efficiency and Discipline Rules, applicable to such person." }

/-- Consequence the Ordinance attaches to hindering audit inspection. -/
inductive AgHinderingConsequence where
  | disciplinaryActionUnderEfficiencyAndDisciplineRules
  | criminalPenalty
  deriving DecidableEq, Repr

/-- s. 14(3): hindering the audit attracts disciplinary action only; the Ordinance prints no
fine or imprisonment anywhere. -/
def agHinderingConsequence : AgHinderingConsequence :=
  .disciplinaryActionUnderEfficiencyAndDisciplineRules

def agS17SecretServiceText : StatutoryText :=
  { act := "Auditor-General's (Functions, Powers and Terms and Conditions of Service) Ordinance, 2001 (XXIII of 2001)"
    citation := "Section 17, proviso (added by Finance Act, 2013)"
    pdfFile := agPdf
    pdfPage := 6
    verbatim := "Provided that the Auditor-General shall exempt expenditure of secret service agencies certified by the Federal Government as relating to national security from the scope of the audit." }

/-- s. 17 proviso: expenditure of a secret service agency that the Federal Government certifies
as relating to national security is mandatorily (`shall`) outside the scope of audit. -/
def agWithinAuditScope (secretServiceAgencyExpenditure certifiedNationalSecurity : Bool) : Bool :=
  !(secretServiceAgencyExpenditure && certifiedNationalSecurity)

/-- **s. 14(3) & s. 17 proviso:** the only printed sanction is disciplinary; and the exemption
needs both the agency character and the Federal Government's certificate. -/
theorem ag_sanction_and_secret_service_exemption :
    agHinderingConsequence ≠ .criminalPenalty ∧
    agWithinAuditScope true true = false ∧
    agWithinAuditScope true false = true ∧
    agWithinAuditScope false true = true := by decide +kernel


/-! ## 3. Pakistan Commissions of Inquiry Act, 2017 (printed as `ACT No. IX OF 2017`)

Verification notes against the official Pakistan Code PDF:
- The PDF prints the Act number as **`ACT No. IX OF 2017`** (27 March 2017).
- **The Act prints no imprisonment term and no fine amount at all.** Contempt is punished with
  `the same powers as that of a High Court` (Supreme Court powers where the Chairperson is a
  Judge of the Supreme Court, s. 8(1) second proviso); obstruction-type offences under PPC
  ss. 175, 178, 179, 180, 228 are *forwarded to a magistrate* (s. 5); false evidence is reached
  only through PPC s. 193 because s. 11 deems the proceeding judicial. No penalty band is
  therefore formalized for this Act.
- **s. 15:** the only numeric clock — the Final Report `shall be made public within thirty days
  of the submission`. No clock is printed for an interim report. The second proviso empowers
  the Commission only to *recommend* non-publication; the Act does not print the effect of such
  a recommendation.
- **s. 6:** entry / search by the Chairman or an officer `not below ... BS-18` specially
  authorised by the Chairman — an officer-status gate only: entry further requires that the
  Commission have reason to believe relevant books or documents may be found there (cl. (a)),
  and seizure is `subject to` CrPC ss. 102–103 so far as applicable (cl. (b)). **s. 14(3):** no
  quorum — the Commission acts notwithstanding a temporary absence or vacancy.
- **s. 5 vs. ss. 8, 10(a):** only within the s. 5 forwarding route does the Commission not
  itself try the offence; it punishes contempt itself under s. 8 and may be given all the
  powers of a criminal court by a s. 10(a) notification.
- **s. 16:** the protection of statements has two printed carve-outs — `except in accordance
  with law` and `except a prosecution for giving false evidence by such statement`.
- Drafting: the Act defines `"Chairperson"` (s. 2(b)) but ss. 3, 6 use `Chairman`. -/

def coiTitleAndExtentText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Long title block and Section 1(2)–(3)"
    pdfFile := coiPdf
    pdfPage := 3
    verbatim := "THE PAKISTAN COMMISSIONS OF INQUIRY ACT, 2017 ACT No. IX OF | It shall apply to all Commissions of Inquiry constituted by the FederalGovernment. (3) It extends to the whole of Pakistan." }

/-- Act number as printed in this PDF (`ACT No. IX OF 2017`; the quote above stops at `OF`
because the quote verifier's footnote normalizer absorbs `2017 [` before the bracketed date). -/
def coiActNumberPrinted : Nat := 9

def coiS3ChairmanText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 3(2)"
    pdfFile := coiPdf
    pdfPage := 3
    verbatim := "(2) The Federal Government shall, by Notification in the official Gazette, appoint the members of the Commission and where more than one member are so appointed, the Federal Government shall designate one of the members to be the Chairman of the Commission." }

/-- s. 3(2): a Chairman must be designated only `where more than one member` is appointed; a
single-member Commission is contemplated. -/
def coiChairmanDesignationRequired (members : Nat) : Bool :=
  decide (1 < members)

def coiS3TimeAndCesserText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 3(5)–(6)"
    pdfFile := coiPdf
    pdfPage := 4
    verbatim := "(5) The Federal Government shall specify the time period within which such inquiry shall be concluded: Provided that the Federal Government may, on the request of the Chairman of the Commission,for reasons to be recorded, extend the time so specified. (6) The Commission shall cease to exist on the conclusion of the inquiry conducted by it and submission of Final Report in respect thereof to the Federal Government." }

/-- s. 3(5) proviso: the specified time may be extended only on the Chairman's request and for
reasons to be recorded. No maximum extension is printed. -/
def coiTimeExtensionValid (requestedByChairman reasonsRecorded : Bool) : Bool :=
  requestedByChairman && reasonsRecorded

/-- s. 3(6): the Commission ceases to exist on conclusion of the inquiry **and** submission of
the Final Report to the Federal Government. -/
def coiCommissionCeased (inquiryConcluded finalReportSubmitted : Bool) : Bool :=
  inquiryConcluded && finalReportSubmitted

/-- **s. 3:** single-member Commissions need no Chairman designation; an extension needs both
the Chairman's request and recorded reasons; expiry of the specified time alone does not
dissolve the Commission. -/
theorem coi_s3_constitution_rules :
    coiChairmanDesignationRequired 1 = false ∧
    coiChairmanDesignationRequired 2 = true ∧
    coiTimeExtensionValid true false = false ∧
    coiTimeExtensionValid false true = false ∧
    coiTimeExtensionValid true true = true ∧
    coiCommissionCeased true false = false ∧
    coiCommissionCeased true true = true := by decide +kernel

def coiS4PowersText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 4(2)(a)–(e)"
    pdfFile := coiPdf
    pdfPage := 4
    verbatim := "(a) summoning and enforcing the attendance of any person and examining him on oath; (b) requiring the discovery and production of any documents; (c) receiving evidence on affidavits; (d) issuing commissions for the examination of witnesses or documents; and (e) requisitioning any public record or copy thereof from any court or office." }

def coiS10AdditionalPowersLeadText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 10 (opening words)"
    pdfFile := coiPdf
    pdfPage := 5
    verbatim := "10. Additional powers of the Commission. In case the specific nature of the inquiry so requires, the Federal Government may, by notification in the official Gazette, confer the following additional powers on the Commission for the purposes of this Act, namely:" }

def coiS10AdditionalPowersText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 10(a)–(e)"
    pdfFile := coiPdf
    pdfPage := 6
    verbatim := "(a) all the powers of a criminal court under the CrPC; (b) power to constitute special teams, consisting of officers from the executive authorities and experts in specific fields, for the purposes of assisting the Commission in conducting an inquiry. The special teams shall have such powers as may be prescribed; (c) powers to constitute an international team and seek international cooperation from foreign countries or agencies to get information, documents, evidence and record or issue letters and interrogatories in accordance with applicable international instruments; (d) powers to issue, in accordance with the provisions of Order XXVI of the Code of Civil Procedure, 1908 (Act V of 1908), a Letter Rogatory or Letter of Request to the competent judicial authority in another country seeking its assistance in examination and recording evidence of a witness residing within the jurisdiction of such authority; and (e) such other powers as are deemed necessary for conducting the inquiry." }

/-- Powers of a Commission. The first five are the civil-court powers every Commission has
under s. 4(2); the last five are the s. 10 additional powers. -/
inductive CoiPower where
  | summonAndExamineOnOath | discoveryAndProduction | evidenceOnAffidavit
  | commissionsForExamination | requisitionPublicRecord
  | criminalCourtPowers | specialTeams | internationalTeam | letterRogatory | otherNecessary
  deriving DecidableEq, Repr

/-- s. 4(2)(a)–(e): powers held by every Commission. -/
def coiInherentPowers : List CoiPower :=
  [.summonAndExamineOnOath, .discoveryAndProduction, .evidenceOnAffidavit,
   .commissionsForExamination, .requisitionPublicRecord]

/-- s. 10(a)–(e): powers that exist only if conferred by Gazette notification. -/
def coiAdditionalPowers : List CoiPower :=
  [.criminalCourtPowers, .specialTeams, .internationalTeam, .letterRogatory, .otherNecessary]

/-- s. 4(2) and s. 10: may the Commission exercise this power? -/
def coiMayExercise (power : CoiPower) (conferredByGazetteNotification : Bool) : Bool :=
  coiInherentPowers.contains power ||
    (coiAdditionalPowers.contains power && conferredByGazetteNotification)

/-- **s. 4(2) vs. s. 10:** five inherent and five notifiable powers, disjoint; criminal-court
powers are unavailable without a s. 10 notification, summoning is available without one. -/
theorem coi_power_partition :
    coiInherentPowers.length = 5 ∧
    coiAdditionalPowers.length = 5 ∧
    (coiInherentPowers.filter (fun p => coiAdditionalPowers.contains p)) = [] ∧
    coiMayExercise .criminalCourtPowers false = false ∧
    coiMayExercise .criminalCourtPowers true = true ∧
    coiMayExercise .summonAndExamineOnOath false = true := by decide +kernel

def coiS5ForwardingText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 5"
    pdfFile := coiPdf
    pdfPage := 4
    verbatim := "5. Powers to forward case to magistrate. When any offence as is described in section 175, section 178, section 179, section 180 or section 228 of the PPC is committed in the view or presence of the Commission, the Commission may, after recording the facts constituting the offence and the statement of the accused as provided for in the CrPC, forward the case to a magistrate having jurisdiction to try the same, who shall proceed to hear the complaint against the accused as if the case had been forwarded to him under section 482 of the CrPC." }

def coiS11JudicialProceedingText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Sections 11, 12 and 14(3)"
    pdfFile := coiPdf
    pdfPage := 6
    verbatim := "11. Judicial proceedings. Any proceeding before the Commission shall be deemed to be a judicial proceeding within the meaning of sections 193 and 228 of P PC. 12. Members etc., to be public servant. Every member of the Commission and every officer appointed or authorised by the Commission to exercise functions under this Act shall be deemed to be a public servant within the meaning of section 21 of PPC. | (3) The Commission shall act notwithstanding the temporary absence of any member or the existence of a vacancy among its members." }

/-- s. 5: PPC sections whose commission `in the view or presence of the Commission` may be
forwarded to a magistrate. -/
def coiS5ForwardablePpcSections : List Nat := [175, 178, 179, 180, 228]

/-- s. 11: PPC sections for whose purposes the proceeding is a `judicial proceeding`. -/
def coiS11JudicialProceedingPpcSections : List Nat := [193, 228]

/-- s. 5: the Commission may forward the case to a magistrate (after recording the facts and
the accused's statement). **Within this s. 5 route** the Commission does not itself try or
sentence the listed PPC offence: the magistrate `shall proceed to hear the complaint`. That
statement is confined to s. 5. It is not a general denial of punitive power: s. 8 gives the
Commission its own High Court (or Supreme Court) powers to punish contempt, and a s. 10(a)
Gazette notification can confer `all the powers of a criminal court under the CrPC`
(`coiMayExercise .criminalCourtPowers`). -/
def coiMayForwardToMagistrate (ppcSection : Nat) (committedInViewOrPresence factsRecorded
    accusedStatementRecorded : Bool) : Bool :=
  coiS5ForwardablePpcSections.contains ppcSection && committedInViewOrPresence &&
    factsRecorded && accusedStatementRecorded

/-- s. 14(3): the Commission may act despite a temporary absence or a vacancy — no quorum is
printed. -/
def coiMayActDespiteAbsenceOrVacancy : Bool := true

/-- **s. 5 vs. s. 11:** five forwardable sections; PPC s. 193 is a `judicial proceeding` section
under s. 11 yet is **not** in the s. 5 forwarding list, while s. 228 is in both; nothing is
forwardable unless committed in the Commission's view or presence. -/
theorem coi_s5_s11_offence_lists :
    coiS5ForwardablePpcSections.length = 5 ∧
    coiS11JudicialProceedingPpcSections.contains 193 = true ∧
    coiS5ForwardablePpcSections.contains 193 = false ∧
    coiS5ForwardablePpcSections.contains 228 = true ∧
    coiMayForwardToMagistrate 193 true true true = false ∧
    coiMayForwardToMagistrate 228 true true true = true ∧
    coiMayForwardToMagistrate 228 false true true = false := by decide +kernel

def coiS6EntrySearchText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 6 (opening words)"
    pdfFile := coiPdf
    pdfPage := 4
    verbatim := "6. Powers of entry, search etc. The Chairman or any officer, not below the rank of an officer of BS-18, specially authorised in this behalf by the Chairman,- (a) may enter any building or place where the Commission has reason to believe that" }

def coiS6EntrySeizureConditionsText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 6(a) (closing words) and Section 6(b)"
    pdfFile := coiPdf
    pdfPage := 5
    verbatim := "any books of account or other documents relating to the subject matter of the inquiry may be found | (b) may seize any such books of account or documents or take extracts or copies therefrom, subject to the provisions of section 102 and section 103 of the CrPC, in so far as they may be applicable." }

/-- s. 6: minimum Basic Scale of an officer who may be authorised to enter and seize. -/
def coiMinEntryOfficerBs : Nat := 18

/-- s. 6 opening words — **officer-status gate only**: *who* may act under s. 6 is the Chairman,
or an officer of `≥ BS-18` whom the Chairman has specially authorised. Passing this gate does
not by itself make an entry or seizure lawful: clause (a) further requires that the Commission
have reason to believe that relevant books or documents may be found at the place
(`coiEntryLawful`), and clause (b) subjects seizure, extracts and copies to CrPC ss. 102–103
so far as applicable (`coiSeizureLawful`). -/
def coiEntrySearchAuthorised (isChairman : Bool) (officerBs : Nat)
    (speciallyAuthorisedByChairman : Bool) : Bool :=
  isChairman || (decide (coiMinEntryOfficerBs ≤ officerBs) && speciallyAuthorisedByChairman)

/-- s. 6(a): entry into a building or place is lawful only if the person entering passes the
officer-status gate **and** it is a place `where the Commission has reason to believe that any
books of account or other documents relating to the subject matter of the inquiry may be
found`. The belief is the Commission's (not the officer's) and is supplied by the caller. -/
def coiEntryLawful (isChairman : Bool) (officerBs : Nat) (speciallyAuthorisedByChairman
    commissionHasReasonToBelieveRecordsPresent : Bool) : Bool :=
  coiEntrySearchAuthorised isChairman officerBs speciallyAuthorisedByChairman &&
    commissionHasReasonToBelieveRecordsPresent

/-- s. 6(b): seizing `any such` books or documents, or taking extracts or copies, is lawful only
on a lawful s. 6(a) entry and `subject to the provisions of section 102 and section 103 of the
CrPC, in so far as they may be applicable`. The CrPC is not formalized; compliance with ss.
102–103 so far as applicable is supplied by the caller. -/
def coiSeizureLawful (isChairman : Bool) (officerBs : Nat) (speciallyAuthorisedByChairman
    commissionHasReasonToBelieveRecordsPresent crpc102And103CompliedSoFarAsApplicable : Bool) :
    Bool :=
  coiEntryLawful isChairman officerBs speciallyAuthorisedByChairman
      commissionHasReasonToBelieveRecordsPresent &&
    crpc102And103CompliedSoFarAsApplicable

/-- **s. 6 officer-status gate:** BS-17 fails even with authorisation; BS-18 needs the special
authorisation; the Chairman needs neither. -/
theorem coi_s6_entry_rank_gate :
    coiEntrySearchAuthorised false 17 true = false ∧
    coiEntrySearchAuthorised false 18 true = true ∧
    coiEntrySearchAuthorised false 22 false = false ∧
    coiEntrySearchAuthorised true 0 false = true := by decide +kernel

/-- **s. 6(a)–(b): rank and authorisation are necessary, not sufficient.** Even the Chairman may
not enter a place the Commission has no reason to believe holds relevant records; and a lawful
entry does not license a seizure that disregards CrPC ss. 102–103 so far as applicable. -/
theorem coi_s6_entry_and_seizure_conditions :
    coiEntryLawful true 0 false false = false ∧
    coiEntryLawful true 0 false true = true ∧
    coiEntryLawful false 18 true false = false ∧
    coiEntryLawful false 18 true true = true ∧
    coiEntryLawful false 17 true true = false ∧
    coiSeizureLawful true 0 false true false = false ∧
    coiSeizureLawful true 0 false true true = true ∧
    coiSeizureLawful false 18 true false true = false := by decide +kernel

/-- A lawful seizure presupposes a lawful entry, which presupposes the officer-status gate. -/
theorem coi_s6_seizure_implies_entry_implies_gate (isChairman : Bool) (officerBs : Nat)
    (authorised reason crpc : Bool)
    (h : coiSeizureLawful isChairman officerBs authorised reason crpc = true) :
    coiEntryLawful isChairman officerBs authorised reason = true ∧
    coiEntrySearchAuthorised isChairman officerBs authorised = true :=
  ⟨band_left h, band_left (band_left h)⟩

def coiS8ContemptText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 8(1) with provisos and Section 8(2)"
    pdfFile := coiPdf
    pdfPage := 5
    verbatim := "(1) The Commission shall have the same powers as that of a High Court to punish any person who | Provided that fair comments made in good faith and in the public interest on the working of the Commission or on its Final Report after the completion of the enquiry shall not constitute contempt of the Commission: Provided further that if the Chairperson of the Commission is a Judge of the Supreme Court the Commission shall have the powers of Supreme Court for the purposes of this sub-section. | (2) Exercise of the powers conferred on a Commission by this section shall be regulated by rules made by the Supreme Court." }

/-- Whose contempt powers the Commission wields under s. 8(1). -/
inductive CoiContemptPowers where
  | highCourt
  | supremeCourt
  deriving DecidableEq, Repr

/-- s. 8(1) with second proviso: High Court powers, or Supreme Court powers if the Chairperson
is a Judge (including the Chief Justice) of the Supreme Court. The Act prints no sentence. -/
def coiContemptPowers (chairpersonIsSupremeCourtJudge : Bool) : CoiContemptPowers :=
  if chairpersonIsSupremeCourtJudge then .supremeCourt else .highCourt

/-- s. 8(1) first proviso: fair comment made in good faith and in the public interest on the
working of the Commission, or on its Final Report after completion of the enquiry, is not
contempt. -/
def coiFairCommentProtected (fairComment goodFaith publicInterest onWorkingOfCommission
    onFinalReportAfterCompletion : Bool) : Bool :=
  fairComment && goodFaith && publicInterest &&
    (onWorkingOfCommission || onFinalReportAfterCompletion)

/-- **s. 8:** the forum-level of the contempt power tracks the Chairperson; fair comment needs
good faith **and** public interest. -/
theorem coi_s8_contempt_rules :
    coiContemptPowers false = .highCourt ∧
    coiContemptPowers true = .supremeCourt ∧
    coiFairCommentProtected true true true true false = true ∧
    coiFairCommentProtected true true true false true = true ∧
    coiFairCommentProtected true false true true true = false ∧
    coiFairCommentProtected true true false true true = false ∧
    coiFairCommentProtected true true true false false = false := by decide +kernel

def coiS15ReportPublicText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 15 with first proviso"
    pdfFile := coiPdf
    pdfPage := 6
    verbatim := "15. Report to be public. The Final Report or an interim report of the Commission shall be made public: Provided that Final Report of the Commission shall be made public within thirty days of the submission of the report to the Federal Government:" }

def coiS15RecommendationText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 15, second proviso"
    pdfFile := coiPdf
    pdfPage := 7
    verbatim := "Provided further that the Commission may, in the public interest, recommend to the Federal Government that all or any part of the Final Report or an interim report may not be made public." }

/-- s. 15 first proviso: publication clock for the Final Report (days from submission). -/
def coiFinalReportPublicationDays : Nat := 30

def coiFinalReportPublishedInTime (submittedDay publishedDay : Nat) : Bool :=
  withinDays coiFinalReportPublicationDays submittedDay publishedDay

/-- s. 15 second proviso: the Commission may *recommend* that all or part of a report not be
made public, in the public interest. (Only a power to recommend is printed.) -/
def coiMayRecommendNonPublication (inPublicInterest : Bool) : Bool := inPublicInterest

/-- **s. 15:** day 30 after submission is in time, day 31 is late, and a report cannot be
`made public` before it is submitted. -/
theorem coi_s15_publication_clock (submittedDay : Nat) :
    coiFinalReportPublishedInTime submittedDay (submittedDay + 30) = true ∧
    coiFinalReportPublishedInTime submittedDay (submittedDay + 31) = false ∧
    (∀ d, d < submittedDay → coiFinalReportPublishedInTime submittedDay d = false) :=
  ⟨withinDays_last_day 30 submittedDay, withinDays_day_after 30 submittedDay,
   fun d h => withinDays_not_before_trigger 30 submittedDay d h⟩

def coiS16StatementsText : StatutoryText :=
  { act := "Pakistan Commissions of Inquiry Act, 2017 (Act IX of 2017)"
    citation := "Section 16"
    pdfFile := coiPdf
    pdfPage := 7
    verbatim := "16. Statements made by persons before the Commission. No statement made by a person in the course of giving evidence before the Commission shall, except in accordance with law, subject him to, or be used against him in, any civil or criminal proceeding except a prosecution for giving false evidence by such statement: Provided that the statement- (a) Is made in reply to a question which he is required by the Commission to answer; or (b) is relevant to the subject matter of inquiry." }

/-- s. 16: a statement made in evidence before the Commission is protected from subjecting its
maker to, or being used against him in, civil or criminal proceedings if it was (a) a reply to
a question he was required to answer or (b) relevant to the subject matter. The section prints
**two** carve-outs, and both defeat the protection:

* `except in accordance with law` — a use of the statement that some other applicable law
  authorises (`authorizedByOtherLaw`, a legal determination supplied by the caller); and
* `except a prosecution for giving false evidence by such statement`.

The protection is therefore not confined to the false-evidence exception. -/
def coiStatementProtected (replyToRequiredQuestion relevantToInquiry
    prosecutionForFalseEvidenceByStatement authorizedByOtherLaw : Bool) : Bool :=
  (replyToRequiredQuestion || relevantToInquiry) && !prosecutionForFalseEvidenceByStatement &&
    !authorizedByOtherLaw

/-- **s. 16:** the false-evidence exception always defeats the protection, and so does a use
`in accordance with law`; an irrelevant, volunteered statement is never protected; a required
or relevant statement is protected only when neither carve-out applies. -/
theorem coi_s16_statement_protection (a b c : Bool) :
    coiStatementProtected a b true c = false ∧
    coiStatementProtected a b c true = false ∧
    coiStatementProtected false false false false = false ∧
    coiStatementProtected true false false false = true ∧
    coiStatementProtected false true false false = true ∧
    coiStatementProtected true true false true = false := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · cases a <;> cases b <;> cases c <;> rfl
  · cases a <;> cases b <;> cases c <;> rfl


/-! ## 4. Witness Protection, Security and Benefit Act, 2017 (Act XXI of 2017)

Verification notes against the official Pakistan Code PDF:
- **s. 1(2) territorial scope:** `such areas in the Federation as are not included in any
  Province` — not the whole of Pakistan.
- **s. 5(1):** the Witness Protection Advisory Board has exactly **five** ex-officio members
  (Chairperson + 4). **The Act prints no quorum, no tenure, and no meeting rule for the Board.**
- **The Act prints no offence and no penalty whatsoever** — there is no disclosure or
  identity-leak offence in this text. Section 10 makes proceedings confidential and permits
  release only `upon written order of the department or the court of appropriate jurisdiction`,
  but attaches no sanction.
- **Schedule (serious offences):** rupee thresholds are strict (`more than` / `exceeding`):
  drugs `> Rs. 1,000,000`; financial offences `> Rs. 5,000,000`, or `> Rs. 1,000,000` where
  alleged to be by `a person, group of persons, syndicate or any enterprise` acting in
  furtherance of a common purpose or conspiracy (item 13(b): no group membership needed), or by
  a law-enforcement officer (`> Rs. 1,000,000`, or `as a member` of such a group: item 13(c)).
- Drafting: s. 4(1) says `scheduled offences` where s. 2(k) defines `serious offence`; s. 11(2)
  says `Witness Protection Board`; Schedule item 17(b) relies on a `chief witness protection
  officer`, an office the Act nowhere creates. -/

def wpS1ExtentText : StatutoryText :=
  { act := "Witness Protection, Security and Benefit Act, 2017 (Act XXI of 2017)"
    citation := "Section 1(2)"
    pdfFile := wpPdf
    pdfPage := 2
    verbatim := "extends to such areas in the Federation as are not included in any Province." }

/-- s. 1(2): the Act extends only to areas of the Federation not included in any Province. -/
def wpActExtendsTo (areaIncludedInAProvince : Bool) : Bool := !areaIncludedInAProvince

def wpS3ApplicationText : StatutoryText :=
  { act := "Witness Protection, Security and Benefit Act, 2017 (Act XXI of 2017)"
    citation := "Section 2(k) and Section 3(1)"
    pdfFile := wpPdf
    pdfPage := 3
    verbatim := "means an offence as specified in the Schedule; | (1) The provisions of this Act shall be applicable to the investigation, inquiry and trial of serious offences." }

def wpS5BoardText : StatutoryText :=
  { act := "Witness Protection, Security and Benefit Act, 2017 (Act XXI of 2017)"
    citation := "Section 5(1)"
    pdfFile := wpPdf
    pdfPage := 4
    verbatim := "5. Establishment of Witness Protection Advisory Board.__ (l) The Government shall constitute a Board to be known as the Witness Protection Advisory Board, which shall consist of__ (a) Secretary of the administrative Ministry; Chairperson (b) Secretary, Ministry of Law and Justice; Member (c) Secretary, Ministry of Finance; Member (d) Attorney-General for Pakistan; Member (e) Inspector General of Police, Islamabad Capital Territory. Member" }

/-- s. 5(1): the five ex-officio seats of the Witness Protection Advisory Board. -/
inductive WpBoardSeat where
  | secretaryAdministrativeMinistry   -- Chairperson
  | secretaryLawAndJustice
  | secretaryFinance
  | attorneyGeneral
  | inspectorGeneralPoliceIct
  deriving DecidableEq, Repr

def wpBoardSeats : List WpBoardSeat :=
  [.secretaryAdministrativeMinistry, .secretaryLawAndJustice, .secretaryFinance,
   .attorneyGeneral, .inspectorGeneralPoliceIct]

/-- s. 5(1)(a): the Secretary of the administrative Ministry is the Chairperson. -/
def wpBoardChairperson : WpBoardSeat := .secretaryAdministrativeMinistry

/-- What the Act prints about the Board's quorum, members' tenure and penalties: nothing. -/
def wpPrintedBoardQuorum : Option Nat := none
def wpPrintedBoardTenureMonths : Option Nat := none

/-- **s. 5(1):** five ex-officio members (Chairperson + four); no quorum or tenure is printed. -/
theorem wp_s5_board_composition :
    wpBoardSeats.length = 5 ∧
    wpBoardSeats.contains wpBoardChairperson = true ∧
    (wpBoardSeats.filter (fun s => decide (s ≠ wpBoardChairperson))).length = 4 ∧
    wpPrintedBoardQuorum = none ∧
    wpPrintedBoardTenureMonths = none := by decide +kernel

def wpS9TerminationText : StatutoryText :=
  { act := "Witness Protection, Security and Benefit Act, 2017 (Act XXI of 2017)"
    citation := "Sections 9 and 10"
    pdfFile := wpPdf
    pdfPage := 5
    verbatim := "Substantial breach of the memorandum of agreement shall be a ground for the termination of the protection provided under this Act: Provided that before terminating such protection, the Unit shall send notice to the person involved of the termination of the protection provided under this Act, stating therein the reason for such termination. | All proceedings involving application for admission into the Programme and the action taken thereon shall be confidential in nature. No information or documents given or submitted in support thereof shall be released except upon written order of the department or the court of appropriate jurisdiction." }

/-- s. 9: protection may be terminated for a *substantial* breach of the memorandum of
agreement, and only after the Unit has sent the protected person a notice stating the reason. -/
def wpTerminationValid (substantialBreach noticeSent reasonStated : Bool) : Bool :=
  substantialBreach && noticeSent && reasonStated

/-- s. 10: information or documents supporting an application may be released only on a written
order of the department or of the court of appropriate jurisdiction. (No sanction is printed
for an unauthorised release.) -/
def wpReleasePermitted (writtenOrderOfDepartment writtenOrderOfCourt : Bool) : Bool :=
  writtenOrderOfDepartment || writtenOrderOfCourt

/-- **ss. 9–10:** no termination without notice and reasons, and no release without a written
order. -/
theorem wp_termination_and_confidentiality :
    wpTerminationValid true true true = true ∧
    wpTerminationValid true false true = false ∧
    wpTerminationValid true true false = false ∧
    wpTerminationValid false true true = false ∧
    wpReleasePermitted false false = false ∧
    wpReleasePermitted true false = true ∧
    wpReleasePermitted false true = true := by decide +kernel

def wpScheduleDrugsText : StatutoryText :=
  { act := "Witness Protection, Security and Benefit Act, 2017 (Act XXI of 2017)"
    citation := "Schedule, items 6, 9, 10 and 13(a)"
    pdfFile := wpPdf
    pdfPage := 6
    verbatim := "6. Robbery__ (a) when there are aggravating circumstances; or (b) involving the taking of a motor vehicle. | 9. Indecent assault on a child under the age of sixteen years, involving the infliction of grievous bodily harm. | 10. Any offence related to contraband drugs and drugs trafficking if- (a) the value of the substance and question is more than one million Rupees; or (b) the offence was committed by any law enforcement officer. | 13. Any offence relating to exchange control, corruption, extortion, fraud, forgery, uttering or theft.__ (a) involving amounts of more than five million Rupees; or" }

def wpScheduleFinancialText : StatutoryText :=
  { act := "Witness Protection, Security and Benefit Act, 2017 (Act XXI of 2017)"
    citation := "Schedule, item 13(b)–(c)"
    pdfFile := wpPdf
    pdfPage := 7
    verbatim := "(b) involving amounts exceeding one million Rupees if it is alleged that the offence was committed by a person, group of persons, syndicate or any enterprise acting in the execution or furtherance of a common purpose or conspiracy; or (c) if it is alleged that the offence was committed by any law enforcement officer- (i) involving amounts exceeding one million Rupees; or (ii) as a member of a group of persons, syndicate or any enterprise acting in the execution or furtherance of a common purpose or conspiracy." }

/-- Schedule item 6: robbery is a serious offence when aggravated or when a motor vehicle is
taken. -/
def wpRobberySerious (aggravatingCircumstances takingOfMotorVehicle : Bool) : Bool :=
  aggravatingCircumstances || takingOfMotorVehicle

/-- Schedule item 9: indecent assault on a child **under sixteen** involving grievous bodily
harm. -/
def wpIndecentAssaultSerious (childAgeYears : Nat) (grievousBodilyHarm : Bool) : Bool :=
  decide (childAgeYears < 16) && grievousBodilyHarm

/-- Schedule item 10: a drugs offence is serious if the substance is worth **more than**
Rs. 1,000,000 or the offence was committed by a law-enforcement officer. -/
def wpDrugOffenceSerious (substanceValueRs : Nat) (byLawEnforcementOfficer : Bool) : Bool :=
  decide (1000000 < substanceValueRs) || byLawEnforcementOfficer

/-- Schedule item 13: exchange-control / corruption / extortion / fraud / forgery / uttering /
theft offences. Three limbs, each resting on what `is alleged`:

* (a) `> Rs. 5,000,000`, whoever the alleged offender is;
* (b) `> Rs. 1,000,000` **and** alleged to have been committed by `a person, group of persons,
  syndicate or any enterprise acting in the execution or furtherance of a common purpose or
  conspiracy` (`allegedCommonPurposeOrConspiracy`). The list opens with `a person`: a single
  individual so acting suffices and **membership of a group is not required**;
* (c) alleged to have been committed by a law-enforcement officer, and either (i)
  `> Rs. 1,000,000`, or (ii) committed by the officer **`as a member`** of a group of persons,
  syndicate or enterprise acting in the execution or furtherance of a common purpose or
  conspiracy (`officerAsMemberOfCommonPurposeGroup`). Unlike (b), limb (c)(ii) does require
  membership — an officer who furthers a conspiracy alone is not within (c)(ii).

The two flags are distinct facts and are deliberately separate parameters. -/
def wpFinancialOffenceSerious (amountRs : Nat) (allegedCommonPurposeOrConspiracy
    byLawEnforcementOfficer officerAsMemberOfCommonPurposeGroup : Bool) : Bool :=
  decide (5000000 < amountRs) ||
    (decide (1000000 < amountRs) && allegedCommonPurposeOrConspiracy) ||
    (byLawEnforcementOfficer &&
      (decide (1000000 < amountRs) || officerAsMemberOfCommonPurposeGroup))

/-- **Schedule thresholds are strict:** exactly Rs. 1,000,000 of drugs or exactly Rs. 5,000,000
of fraud does not qualify on value alone; a sixteen-year-old is not `under the age of
sixteen`. -/
theorem wp_schedule_strict_thresholds :
    wpDrugOffenceSerious 1000000 false = false ∧
    wpDrugOffenceSerious 1000001 false = true ∧
    wpDrugOffenceSerious 0 true = true ∧
    wpFinancialOffenceSerious 5000000 false false false = false ∧
    wpFinancialOffenceSerious 5000001 false false false = true ∧
    wpFinancialOffenceSerious 1000000 true false false = false ∧
    wpFinancialOffenceSerious 1000001 true false false = true ∧
    wpFinancialOffenceSerious 1000001 false true false = true ∧
    wpFinancialOffenceSerious 1 false true true = true ∧
    wpFinancialOffenceSerious 1000000 false true false = false ∧
    wpIndecentAssaultSerious 15 true = true ∧
    wpIndecentAssaultSerious 16 true = false ∧
    wpIndecentAssaultSerious 10 false = false ∧
    wpRobberySerious false false = false ∧
    wpRobberySerious false true = true := by decide +kernel

/-- **Item 13(a) is unconditional:** any amount above Rs. 5,000,000 is a serious offence
whoever the alleged offender is. -/
theorem wp_item13_above_five_million_always_serious (amountRs : Nat)
    (commonPurpose officer asMember : Bool)
    (h : 5000000 < amountRs) :
    wpFinancialOffenceSerious amountRs commonPurpose officer asMember = true := by
  dsimp only [wpFinancialOffenceSerious]
  rw [decide_eq_true h]
  rfl

/-- **Item 13 floor for a lone civilian offender:** with no common purpose or conspiracy alleged
and no law-enforcement officer, nothing at or below Rs. 5,000,000 is a serious offence under
item 13 (the membership flag is irrelevant without an officer). -/
theorem wp_item13_lone_civilian_needs_more_than_five_million (amountRs : Nat) (asMember : Bool)
    (h : amountRs ≤ 5000000) :
    wpFinancialOffenceSerious amountRs false false asMember = false := by
  dsimp only [wpFinancialOffenceSerious]
  rw [decide_eq_false (Nat.not_lt_of_ge h), Bool.and_false]
  rfl

/-- **Item 13(c)(ii):** an officer acting as a member of a common-purpose group is covered at
any amount, including zero, whether or not limb (b)'s allegation is also made. -/
theorem wp_item13_officer_in_group_any_amount (amountRs : Nat) (commonPurpose : Bool) :
    wpFinancialOffenceSerious amountRs commonPurpose true true = true := by
  dsimp only [wpFinancialOffenceSerious]
  cases decide (5000000 < amountRs) <;> cases decide (1000000 < amountRs) <;>
    cases commonPurpose <;> rfl

/-- **Item 13(b) vs. item 13(c)(ii) are different tests.** (b) reaches `a person` acting in
furtherance of a common purpose or conspiracy without any group membership, but only above
Rs. 1,000,000; (c)(ii) needs no amount but needs an officer acting `as a member` of the group.
So a lone civilian conspirator is caught at Rs. 1,000,001 with no membership; an officer who
furthers a conspiracy without being a member of a group is **not** caught at or below
Rs. 1,000,000; and the same officer acting as a member is. -/
theorem wp_item13_b_needs_no_membership_c_ii_does :
    wpFinancialOffenceSerious 1000001 true false false = true ∧
    wpFinancialOffenceSerious 1000000 true true false = false ∧
    wpFinancialOffenceSerious 1 true true false = false ∧
    wpFinancialOffenceSerious 1 false true true = true ∧
    wpFinancialOffenceSerious 1 true false true = false := by decide +kernel


/-! ## 5. Bonded Labour System (Abolition) Act, 1992 (Act III of 1992)

Verification notes against the official Pakistan Code PDF:
- **ss. 11 and 12:** imprisonment `not less than two years nor more than five years`, **or** fine
  `not less than fifty thousand rupees`, **or both**. Because the limbs are disjunctive, the
  two-year minimum binds only if imprisonment is imposed; a fine alone (`≥ Rs. 50,000`) is within
  the letter of the section. The fine has a floor and **no expressed ceiling** (PPC s. 63).
- **s. 12** adds a payment to the labourer `at the rate of not less than fifty rupees for each
  day`, but only `out of the fine, if recovered`.
- **s. 13:** up to `one year`, or fine up to `one thousand rupees`, or both; payment of `ten
  rupees for each day` out of the fine — so the Rs. 1,000 ceiling exhausts after 100 days.
- **s. 8(2):** up to `three years`, or fine `not less than fifteen thousand rupees`, or both.
- **s. 14:** abetment carries `the same punishment`, `whether or not the offence abetted is
  committed`.
- **s. 6(4)–(6), s. 13:** `ninety days` from commencement to restore property — but only
  property that is restorable: the s. 6(5) proviso (imported into s. 6(6)) saves attached
  property sold in execution before commencement. **s. 6(7):** after day 90 the prescribed
  authority fixes its own deadline `within such time as may be specified in the order`.
- **ss. 16–17:** Magistrate of the first class; summary trial permitted; every offence
  `cognizable and bailable`.
- **s. 15:** Vigilance Committees at District level — six constituencies and four functions are
  printed; **no membership number, quorum or term is printed** (`in the prescribed manner`). -/

def blS2NominalWagesText : StatutoryText :=
  { act := "Bonded Labour System (Abolition) Act, 1992 (Act III of 1992)"
    citation := "Section 2(g)"
    pdfFile := blPdf
    pdfPage := 4
    verbatim := "in relation to any labour, means a wage which is less than,- (a) the minimum wages fixed by the Government, in relation to the same or similar labour, under any law for the time being in force ; and (b) where no such minimum wage has been fixed in relation to any form of labour, the wages that are normally paid, for the same or similar labour, to the labourers working in the same locality" }

/-- s. 2(g): `nominal wages` — a wage **less than** the minimum wage fixed by Government for
the same or similar labour, or, where none is fixed, less than the wage normally paid for such
labour in the same locality. -/
def blIsNominalWage (wage : Nat) (minimumWageFixed : Option Nat) (normalLocalWage : Nat) : Bool :=
  match minimumWageFixed with
  | some minimum => decide (wage < minimum)
  | none => decide (wage < normalLocalWage)

/-- **s. 2(g):** the fixed minimum wage, where one exists, displaces the local-norm test; a
wage exactly equal to the benchmark is not `nominal`. -/
theorem bl_s2_nominal_wage_test :
    blIsNominalWage 99 (some 100) 50 = true ∧
    blIsNominalWage 100 (some 100) 500 = false ∧
    blIsNominalWage 99 none 100 = true ∧
    blIsNominalWage 100 none 100 = false := by decide +kernel

def blS4AbolitionText : StatutoryText :=
  { act := "Bonded Labour System (Abolition) Act, 1992 (Act III of 1992)"
    citation := "Section 4(1)–(2) and Section 6(4)"
    pdfFile := blPdf
    pdfPage := 5
    verbatim := "4. Abolition of bonded labour system.- (1) On the commencement of this Act, the bonded labour system shall stand abolished and every bonded labourer shall stand freed and discharged from any obligation to render any bonded labour. (2) No person shall make any advance under, or in pursuance, of, the bonded labour system or compel any person to render any bonded labour or other form of forced labour. | (4) Where, before the commencement of this Act, possession of any property belonging to a bonded labourer or a member of his family was forcibly taken by any creditor for the recovery of any bonded debt, such property shall be restored, within ninety days of such commencement, to the possession of the person from whom it was sized." }

def blS6AttachmentAndSaleText : StatutoryText :=
  { act := "Bonded Labour System (Abolition) Act, 1992 (Act III of 1992)"
    citation := "Section 6(5) with proviso, Section 6(6) and Section 6(7) (opening words)"
    pdfFile := blPdf
    pdfPage := 5
    verbatim := "Provided that, where any attached property was sold before the commencement of this Act, in execution of a decree or order for the recovery of a bonded debt such sale shall not be affected by any vision of this Act. (6) Subject to the proviso to sub-section (5), any sale, transfer or assignment of any property of a bonded labourer made in any manner whatsoever before the commencement of this Act for recovery of bonded debt shall not be deemed to have created or transferred any right, or interest in or encumbrance upon any such property and such property shall be restored, within ninety days of such commencement, to the possession of the bonded labourer. (7) If restoration of the possession of any property referred to in sub-section (4) or sub-section (5) or sub-section (6) is not made within ninety days from the commencement of this Act, the aggrieved person may, within such time as may be prescribed, apply to the prescribed authority for the restoration of the possession of such property" }

/-- s. 6(4)–(6) and s. 13: days from commencement allowed for restoring property. -/
def blRestorationDays : Nat := 90

/-- s. 6(5) proviso, imported into s. 6(6) by `Subject to the proviso to sub-section (5)`: is
the property within the duty to restore at all? Attached property `sold before the
commencement of this Act, in execution of a decree or order for the recovery of a bonded debt`
is **not** restorable — that sale `shall not be affected` by the Act (the PDF prints `any vision
of this Act`). Property forcibly taken (s. 6(4)), attached movables still in custody pending
sale (s. 6(5)), and other pre-commencement sales, transfers or assignments (s. 6(6)) are
restorable. -/
def blPropertyRestorable (attachedPropertySoldInExecutionBeforeCommencement : Bool) : Bool :=
  !attachedPropertySoldInExecutionBeforeCommencement

/-- s. 6(4)–(6): the ninety-day day-count, **for property that is restorable**
(`blPropertyRestorable`). It says nothing about property saved by the s. 6(5) proviso, to which
no restoration clock applies; and missing day 90 does not end the duty — under s. 6(7) the
prescribed authority may then order restoration within a time of its own choosing
(`blS6OrderComplied`). -/
def blPropertyRestoredInTime (commencementDay restoredDay : Nat) : Bool :=
  withinDays blRestorationDays commencementDay restoredDay

/-- s. 6(4)–(6) with the s. 6(5) proviso: has the ninety-day statutory duty been breached?
Only restorable property not restored within ninety days of commencement is in default
(`restoredDay = none`: not yet restored). -/
def blRestorationInDefault (attachedPropertySoldInExecutionBeforeCommencement : Bool)
    (commencementDay : Nat) (restoredDay : Option Nat) : Bool :=
  blPropertyRestorable attachedPropertySoldInExecutionBeforeCommencement &&
    match restoredDay with
    | some day => !blPropertyRestoredInTime commencementDay day
    | none => true

/-- s. 6(7): time within which the aggrieved person must apply to the prescribed authority —
`such time as may be prescribed`; the Act itself prints no number. -/
def blS6ApplicationDaysPrinted : Option Nat := none

/-- s. 6(7): after the ninety days are missed, the prescribed authority (having heard the
creditor) may direct restoration `within such time as may be specified in the order`. That
deadline is set by the authority, not by the Act: `daysSpecifiedInOrder` is supplied from the
order. -/
def blS6OrderComplied (orderDay daysSpecifiedInOrder restoredDay : Nat) : Bool :=
  withinDays daysSpecifiedInOrder orderDay restoredDay

/-- **s. 6(4)–(6):** restoration of restorable property on day 90 from commencement is in time;
day 91 is not. -/
theorem bl_s6_restoration_clock (commencementDay : Nat) :
    blPropertyRestoredInTime commencementDay (commencementDay + 90) = true ∧
    blPropertyRestoredInTime commencementDay (commencementDay + 91) = false :=
  ⟨withinDays_last_day 90 commencementDay, withinDays_day_after 90 commencementDay⟩

/-- **s. 6(5) proviso and s. 6(7):** attached property sold in execution before commencement is
never in default, however long it stays unrestored; restorable property is in default on day
91 or while unrestored, but not if restored by day 90; the Act prints no application period;
and a s. 6(7) order is complied with by reference to the time the order itself specifies. -/
theorem bl_s6_restorable_property_and_authority_deadline (commencementDay : Nat)
    (restoredDay : Option Nat) :
    blRestorationInDefault true commencementDay restoredDay = false ∧
    blRestorationInDefault false 0 none = true ∧
    blRestorationInDefault false 0 (some 90) = false ∧
    blRestorationInDefault false 0 (some 91) = true ∧
    blS6ApplicationDaysPrinted = none ∧
    blS6OrderComplied 200 15 215 = true ∧
    blS6OrderComplied 200 15 216 = false :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel,
   by decide +kernel⟩

def blS8PenaltyText : StatutoryText :=
  { act := "Bonded Labour System (Abolition) Act, 1992 (Act III of 1992)"
    citation := "Section 8(2)–(3)"
    pdfFile := blPdf
    pdfPage := 6
    verbatim := "(2) Whoever contravenes the provisions of sub-section (1), shall be punishable with imprisonment for a term which may extend to three years, or with fine which shall not be less than fifteen thousand rupees, or with both. (3) The court convicting any person under sub-section (2) may, in addition to the penalties which may be imposed under that sub-section, direct such person to deposit, in court, the amount accepted in contravention of the provisions of sub-section (1), within such period as may be specified in the order, for being refunded to the bonded labourer." }

/-- s. 8(2): creditor accepting payment against an extinguished bonded debt. -/
def blS8AcceptingPaymentPenalty : Penalty :=
  { maxMonths := years 3, fineFloor := 15000, fineCap := none, mode := .orBoth }

def blS11To14PenaltiesText : StatutoryText :=
  { act := "Bonded Labour System (Abolition) Act, 1992 (Act III of 1992)"
    citation := "Sections 11, 12, 13 and 14"
    pdfFile := blPdf
    pdfPage := 7
    verbatim := "11. Punishment for enforcement of bonded labour. Whoever, after the commencement of this Act compels any person to render any bonded labour shall be punishable with imprisonment for a term which shall not be less than two years nor more than five years, or with fine which shall not be less than fifty thousand rupees, or with both. 12. Punishment for extracting bonded labour under the bonded labour system. Whoever enforces, after the commencement of this Act any custom, tradition, practice, contract, agreement or other instrument, by virtue of which any person or any member of his family is required to render any service under the bonded labour system, shall be punishable with imprisonment for a term which shall not be less than two years nor more than five years or with fine which shall not be less than fifty thousand rupees, or with both ; and out of the fine, if recovered, payment shall be made to the bonded labourer at the rate of not less than fifty rupees for each day for which bonded labour was extracted from him. 13. Punishment for omission or failure to restore possession of property to, bonded labourer. Whoever, being required by this Act to restore any property to the possession of any bonded labour, omits or fails to do so, within a period of ninety days from the commencement of this Act shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to one thousand rupees, or with both ; and out of the fine, if recovered, payment shall be made to the bonded labourer at the rate of ten rupees for each day during which possession of the property was not restored to him. 14. Abetment to be an offence. Whoever abets any offence punishable under this Act shall, whether or not the offence abetted is committed, be punishable with the same punishment as is provided for the offence which has been abetted." }

/-- s. 11: compelling any person to render bonded labour. -/
def blS11EnforcementPenalty : Penalty :=
  { minMonths := years 2, maxMonths := years 5, fineFloor := 50000, fineCap := none,
    mode := .orBoth }

/-- s. 12: enforcing a custom / contract / instrument requiring bonded service. -/
def blS12ExtractionPenalty : Penalty :=
  { minMonths := years 2, maxMonths := years 5, fineFloor := 50000, fineCap := none,
    mode := .orBoth }

/-- s. 13: omitting or failing to restore property within ninety days of commencement. -/
def blS13NonRestorationPenalty : Penalty :=
  { maxMonths := years 1, fineCap := some 1000, mode := .orBoth }

/-- s. 14: abetment carries the same punishment as the offence abetted, `whether or not the
offence abetted is committed`. -/
def blS14AbetmentPenalty (offenceAbetted : Penalty) (_abettedOffenceCommitted : Bool) : Penalty :=
  offenceAbetted

/-- **ss. 11–12 band:** imprisonment, if imposed, is `24..60` months; the fine floor is
Rs. 50,000 with no ceiling expressed; ss. 11 and 12 print the identical band. -/
theorem bl_s11_s12_penalty_band :
    blS11EnforcementPenalty = blS12ExtractionPenalty ∧
    blS11EnforcementPenalty.termWithinBand 23 = false ∧
    blS11EnforcementPenalty.termWithinBand 24 = true ∧
    blS11EnforcementPenalty.termWithinBand 60 = true ∧
    blS11EnforcementPenalty.termWithinBand 61 = false ∧
    blS11EnforcementPenalty.fineWithinBand 49999 = false ∧
    blS11EnforcementPenalty.fineWithinBand 50000 = true ∧
    blS11EnforcementPenalty.fineCeilingUnexpressed = true := by decide +kernel

/-- **ss. 11–12 are disjunctive (`or with fine ..., or with both`):** a court may lawfully impose
the fine alone, so the two-year floor is a floor on imprisonment *if imposed*, not a mandatory
minimum custodial sentence. -/
theorem bl_s11_minimum_term_avoidable_by_fine_alone :
    blS11EnforcementPenalty.fineAloneLawful = true ∧
    blS12ExtractionPenalty.fineAloneLawful = true ∧
    blS11EnforcementPenalty.fineLawful 50000 true = true ∧
    blS11EnforcementPenalty.minMonths = 24 := by decide +kernel

/-- **PPC s. 63 overlay on ss. 8(2), 11, 12:** each prints a floor but no ceiling, so any fine at
or above the floor is within the Act's own words, yet none is lawful if excessive. -/
theorem bl_uncapped_fines_subject_to_ppc63 (rupees : Nat) :
    blS11EnforcementPenalty.fineLawful rupees false = false ∧
    blS12ExtractionPenalty.fineLawful rupees false = false ∧
    blS8AcceptingPaymentPenalty.fineLawful rupees false = false :=
  ⟨ppc63_excessive_fine_never_lawful _ rfl rupees,
   ppc63_excessive_fine_never_lawful _ rfl rupees,
   ppc63_excessive_fine_never_lawful _ rfl rupees⟩

/-- **s. 8(2) and s. 13 bands; s. 14 abetment:** s. 8(2) has no minimum term and a Rs. 15,000
fine floor; s. 13 is capped at twelve months / Rs. 1,000; an abettor faces exactly the
principal's band even if the abetted offence never occurs. -/
theorem bl_s8_s13_s14_bands :
    blS8AcceptingPaymentPenalty.termWithinBand 0 = true ∧
    blS8AcceptingPaymentPenalty.termWithinBand 36 = true ∧
    blS8AcceptingPaymentPenalty.termWithinBand 37 = false ∧
    blS8AcceptingPaymentPenalty.fineWithinBand 14999 = false ∧
    blS8AcceptingPaymentPenalty.fineWithinBand 15000 = true ∧
    blS13NonRestorationPenalty.termWithinBand 12 = true ∧
    blS13NonRestorationPenalty.termWithinBand 13 = false ∧
    blS13NonRestorationPenalty.fineWithinBand 1000 = true ∧
    blS13NonRestorationPenalty.fineWithinBand 1001 = false ∧
    blS14AbetmentPenalty blS11EnforcementPenalty false = blS11EnforcementPenalty ∧
    blS14AbetmentPenalty blS13NonRestorationPenalty true = blS13NonRestorationPenalty := by
  decide +kernel

/-- **Fine disparity inside the Act:** the *maximum* fine for withholding a freed labourer's
property (s. 13, Rs. 1,000) is one-fiftieth of the *minimum* fine for compelling bonded labour
(s. 11, Rs. 50,000) and one-fifteenth of the s. 8(2) minimum. -/
theorem bl_fine_disparity :
    blS13NonRestorationPenalty.fineCap = some 1000 ∧
    50 * 1000 = blS11EnforcementPenalty.fineFloor ∧
    15 * 1000 = blS8AcceptingPaymentPenalty.fineFloor := by decide +kernel

/-- s. 12: minimum daily rate payable to the labourer out of the fine (rupees per day). -/
def blS12MinDailyPaymentRs : Nat := 50

/-- s. 13: daily rate payable to the labourer out of the fine (rupees per day). -/
def blS13DailyPaymentRs : Nat := 10

/-- ss. 12–13: payment comes `out of the fine, if recovered`, so it can never exceed the fine
actually recovered: the amount secured for the labourer at the printed daily rate. -/
def blPaymentOutOfFine (dailyRateRs fineRecoveredRs days : Nat) : Nat :=
  min fineRecoveredRs (dailyRateRs * days)

/-- **ss. 12–13 payments are parasitic on the fine:** nothing is payable under these sections
when no fine is recovered (e.g. an imprisonment-only sentence), and never more than the fine. -/
theorem bl_payment_bounded_by_recovered_fine (rate fine days : Nat) :
    blPaymentOutOfFine rate 0 days = 0 ∧
    blPaymentOutOfFine rate fine days ≤ fine ∧
    blPaymentOutOfFine rate fine days ≤ rate * days :=
  ⟨z_min_eq_left (Nat.zero_le _), z_min_le_left _ _, z_min_le_right _ _⟩

/-- **Coverage of the daily rates:** the minimum s. 12 fine (Rs. 50,000) funds the Rs. 50 rate
for exactly 1,000 days; the maximum s. 13 fine (Rs. 1,000) funds the Rs. 10 rate for exactly
100 days, after which each further day of non-restoration adds nothing. -/
theorem bl_daily_payment_coverage :
    blPaymentOutOfFine blS12MinDailyPaymentRs 50000 1000 = 50000 ∧
    blPaymentOutOfFine blS12MinDailyPaymentRs 50000 1001 = 50000 ∧
    blPaymentOutOfFine blS13DailyPaymentRs 1000 100 = 1000 ∧
    blPaymentOutOfFine blS13DailyPaymentRs 1000 101 = 1000 ∧
    blPaymentOutOfFine blS13DailyPaymentRs 1000 365 = 1000 ∧
    blPaymentOutOfFine blS13DailyPaymentRs 1000 99 = 990 := by decide +kernel

def blS15VigilanceText : StatutoryText :=
  { act := "Bonded Labour System (Abolition) Act, 1992 (Act III of 1992)"
    citation := "Section 15(1)"
    pdfFile := blPdf
    pdfPage := 7
    verbatim := "(1) Vigilance Committees shall be set up at the District level in the prescribed manner, consisting, of elected representatives of the area, representatives of the District Administration, Bar associations, Press, recognized Social Services and Labour Departments of the Federal and Provincial Governments." }

def blS15FunctionsText : StatutoryText :=
  { act := "Bonded Labour System (Abolition) Act, 1992 (Act III of 1992)"
    citation := "Section 15(2), Sections 16 and 17"
    pdfFile := blPdf
    pdfPage := 8
    verbatim := "(2) The following shall be the functions of the Vigilance Committees, namely:- (a) to advise the District Administration on matters relating to the effective implementation of the law and to ensure its implementation in a proper manner ; (b) to help in the rehabilition of the freed bonded labourer ; (c) to keep an eye on the working of the law ; and (d) to provide the bonded labourers such assistance as may be necessary to achieve the objectives of the law. | (1) A Magistrate of the first class empowered in this behalf by the Provincial Government may try any offence under this Act. (2) An offence under this Act may be tried summarily. 17. Cognizance of offences. Every offence under this Act shall be cognizable and bailable." }

/-- s. 15(1): constituencies from which a District Vigilance Committee is drawn. -/
inductive BlVigilanceConstituency where
  | electedRepresentativesOfArea | districtAdministration | barAssociations | press
  | recognizedSocialServices | labourDepartmentsFederalAndProvincial
  deriving DecidableEq, Repr

def blVigilanceConstituencies : List BlVigilanceConstituency :=
  [.electedRepresentativesOfArea, .districtAdministration, .barAssociations, .press,
   .recognizedSocialServices, .labourDepartmentsFederalAndProvincial]

/-- s. 15(2)(a)–(d): number of printed functions of a Vigilance Committee. -/
def blVigilanceFunctionCount : Nat := 4

/-- s. 15(1): numbers the Act itself prints for Committee size, quorum and term: none. -/
def blVigilancePrintedSize : Option Nat := none

/-- ss. 16–17: forum and procedural character of every offence under the Act. -/
structure BlProcedure where
  firstClassMagistrateEmpoweredByProvince : Bool
  summaryTrialPermitted : Bool
  cognizable : Bool
  bailable : Bool
  deriving DecidableEq, Repr

def blProcedure : BlProcedure :=
  { firstClassMagistrateEmpoweredByProvince := true, summaryTrialPermitted := true,
    cognizable := true, bailable := true }

/-- **ss. 15–17:** six constituencies and four functions; no committee size is printed; every
offence — including the 2-to-5-year ss. 11–12 offences — is cognizable **and bailable** and may
be tried summarily. -/
theorem bl_vigilance_and_procedure :
    blVigilanceConstituencies.length = 6 ∧
    blVigilanceFunctionCount = 4 ∧
    blVigilancePrintedSize = none ∧
    blProcedure.cognizable = true ∧
    blProcedure.bailable = true ∧
    blProcedure.summaryTrialPermitted = true ∧
    blS11EnforcementPenalty.maxMonths = 60 := by decide +kernel


/-! ## 6. Disabled Persons (Employment and Rehabilitation) Ordinance, 1981 (Ord. XL of 1981)

Verification notes against the official Pakistan Code PDF:
- **s. 10(1) quota is `Not less than one percent`** of the persons employed by an establishment
  (this PDF prints **one**, not two, percent). **s. 10(3):** `the fraction of 0.5 and above shall
  count as a whole number`.
- **s. 2(f):** an `establishment` is `a Government establishment, a commercial establishment or
  an industrial establishment` in which the workers employed `at any time during a year is not
  less than one hundred` — both the kind and the head-count are required. **s. 18:** the Federal
  Government may by Gazette notification exempt any establishment or class from `all or any`
  provisions.
- **s. 11 levy:** an establishment that does not employ a disabled person as s. 10 requires pays
  into the Fund *each month* the salary or wages it would have paid.
- **s. 20 is the only penal clause and it is fine-only:** up to `one thousand rupees`, plus up to
  `ten rupees for every day` the fine stays unpaid. The offence is failing to *pay the Fund*
  under s. 11; not employing the quota is not itself made an offence. **s. 21:** trial by a
  court not inferior to a Magistrate of the first class (sub-s. (1)); cognizance only on a
  complaint in writing by or under the authority of a Council (sub-s. (2)).
- **s. 3 / s. 5 compositions:** National Council `21` members, Provincial Council `18`;
  **s. 7(4) quorum is `four`** for both. **No term of office is printed for any member**
  (including the four nominated welfare persons).
- **s. 16(1):** appeal to the National Council `within thirty days of the date of the order`
  under s. 15 (debarment). -/

def dpS2EstablishmentText : StatutoryText :=
  { act := "Disabled Persons (Employment and Rehabilitation) Ordinance, 1981 (XL of 1981)"
    citation := "Section 2(f)"
    pdfFile := dpPdf
    pdfPage := 4
    verbatim := "means a Government establishment, a commercial establishment or an industrial establishment, in which the number of workers employed at any time during a year is not less than one hundred" }

/-- s. 2(f): worker threshold for an `establishment`. -/
def dpEstablishmentThreshold : Nat := 100

/-- s. 2(f): an `establishment` is (i) `a Government establishment, a commercial establishment
or an industrial establishment` (`isGovtCommercialOrIndustrial`, a classification supplied by
the caller; s. 2(h) extends `Government establishment` to autonomous and semi-autonomous
bodies, universities, colleges, professional schools and government-controlled organizations)
(ii) in which the number of workers employed at any time during a year is not less than one
hundred (`maxWorkersAtAnyTimeInYear` is the highest number employed at any time during the
year). Head-count alone is not enough: a body of any size that is none of the three kinds is
not an `establishment`. -/
def dpIsEstablishment (isGovtCommercialOrIndustrial : Bool) (maxWorkersAtAnyTimeInYear : Nat) :
    Bool :=
  isGovtCommercialOrIndustrial && decide (dpEstablishmentThreshold ≤ maxWorkersAtAnyTimeInYear)

def dpS18ExemptionText : StatutoryText :=
  { act := "Disabled Persons (Employment and Rehabilitation) Ordinance, 1981 (XL of 1981)"
    citation := "Section 18"
    pdfFile := dpPdf
    pdfPage := 8
    verbatim := "18. Power to exempt. The Federal Government may, by notification in the official Gazette, exempt any establishment or class of establishments from the operation of all or any of the provisions of this Ordinance." }

def dpS10QuotaText : StatutoryText :=
  { act := "Disabled Persons (Employment and Rehabilitation) Ordinance, 1981 (XL of 1981)"
    citation := "Sections 10(1)–(3) and 11"
    pdfFile := dpPdf
    pdfPage := 7
    verbatim := "10. Establishments to employ disabled persons.- (1) Not less than one percent of the total number persons employed by an establishment at any time shall be disabled persons whose names have been registered with the employment Exchange of the area in which such establishment is locate and against whose names in the register maintained under section 12 an endorsement exists to the effect that they are fit to work. (2) The disabled persons employed against any post in pursuance of sub-section (1) shall be entitled to the terms and conditions which are not less favourable than those of the other persons employed by the establishment against similar posts. (3) When calculating the percentage of the posts in an establishment for the purposes of employment of disabled persons, the fraction of 0.5 and above shall count as a whole number. 11. Establishment to pay to the Fund. An establishment which does not employ a disabled person as required by section 10 shall pay in to the Funds each month the sum of money it would have paid as salary or wages to a disabled person had he been employed." }

/-- s. 10(1): quota percentage as printed. -/
def dpQuotaPercent : Nat := 1

/-- s. 10(1) + (3): number of disabled persons an establishment must employ: one percent of the
persons employed, a fraction of 0.5 and above counting as a whole number (round half up):
`⌊(n + 50) / 100⌋`. -/
def dpRequiredDisabledEmployees (totalEmployed : Nat) : Nat :=
  (totalEmployed + 50) / 100

/-- s. 2(f) + s. 10 + s. 18: the quota binds only an `establishment`, and not one exempted by
the Federal Government by Gazette notification under s. 18. An exemption may cover `all or any`
of the provisions: `gazetteExemptUnderS18` is true only if the notification covers s. 10 for
this establishment (or its class). -/
def dpQuotaObligation (isGovtCommercialOrIndustrial : Bool)
    (maxWorkersAtAnyTimeInYear totalEmployed : Nat) (gazetteExemptUnderS18 : Bool) : Nat :=
  if dpIsEstablishment isGovtCommercialOrIndustrial maxWorkersAtAnyTimeInYear &&
      !gazetteExemptUnderS18 then
    dpRequiredDisabledEmployees totalEmployed
  else 0

/-- s. 10(1): only disabled persons registered with the Employment Exchange of the area and
endorsed fit to work count toward the quota. Raw rounding arithmetic: it presupposes a
non-exempt `establishment` (see `dpQuotaObligation`). -/
def dpQuotaMet (totalEmployed registeredFitDisabledEmployed : Nat) : Bool :=
  decide (dpRequiredDisabledEmployees totalEmployed ≤ registeredFitDisabledEmployed)

/-- Unfilled quota posts. Raw rounding arithmetic for a body already known to be a non-exempt
`establishment`; the gated s. 11 levy is `dpMonthlyFundPayment`. -/
def dpShortfall (totalEmployed registeredFitDisabledEmployed : Nat) : Nat :=
  dpRequiredDisabledEmployees totalEmployed - registeredFitDisabledEmployed

/-- s. 11: monthly payment into the Fund — the salary or wages the establishment `would have
paid ... to a disabled person had he been employed`, read here per unfilled quota post (the
section speaks of `a disabled person` in the singular). s. 11 is addressed to `An
establishment which does not employ a disabled person as required by section 10`, so the levy
is gated exactly like the quota: a body that is not a s. 2(f) `establishment` (not Government,
commercial or industrial, or never reaching 100 workers in the year), or one exempted under
s. 18 (`gazetteExemptUnderS18`: the notification covers ss. 10–11), owes **nothing**. -/
def dpMonthlyFundPayment (isGovtCommercialOrIndustrial : Bool)
    (maxWorkersAtAnyTimeInYear totalEmployed registeredFitDisabledEmployed monthlyWageRs : Nat)
    (gazetteExemptUnderS18 : Bool) : Nat :=
  (dpQuotaObligation isGovtCommercialOrIndustrial maxWorkersAtAnyTimeInYear totalEmployed
      gazetteExemptUnderS18 - registeredFitDisabledEmployed) * monthlyWageRs

/-- **s. 10(1) + (3) rounding boundaries (one percent, half rounds up):** 100–149 employees → 1;
150–249 → 2; 250 → 3; 1,049 → 10; 1,050 → 11. -/
theorem dp_s10_quota_rounding_boundaries :
    dpQuotaPercent = 1 ∧
    dpRequiredDisabledEmployees 100 = 1 ∧
    dpRequiredDisabledEmployees 149 = 1 ∧
    dpRequiredDisabledEmployees 150 = 2 ∧
    dpRequiredDisabledEmployees 249 = 2 ∧
    dpRequiredDisabledEmployees 250 = 3 ∧
    dpRequiredDisabledEmployees 1049 = 10 ∧
    dpRequiredDisabledEmployees 1050 = 11 := by decide +kernel

/-- **Every establishment owes at least one post:** with `≥ 100` persons employed the rounded
one-percent quota is never zero. -/
theorem dp_s10_every_establishment_owes_at_least_one (totalEmployed : Nat)
    (h : 100 ≤ totalEmployed) : 1 ≤ dpRequiredDisabledEmployees totalEmployed :=
  Nat.le_trans (by decide : 1 ≤ (100 + 50) / 100)
    (z_div_le_div_right 100 (Nat.add_le_add_right h 50))

/-- **The quota never falls as the workforce grows.** -/
theorem dp_s10_quota_monotone {a b : Nat} (h : a ≤ b) :
    dpRequiredDisabledEmployees a ≤ dpRequiredDisabledEmployees b :=
  z_div_le_div_right 100 (Nat.add_le_add_right h 50)

/-- **s. 2(f) threshold vs. s. 10(3) rounding:** the rounding rule alone would give one post
at 50–99 persons, but such a body is not an `establishment`, so it owes none; at exactly 100
workers the obligation appears — but only for a Government, commercial or industrial
establishment, and not for one exempted under s. 18. -/
theorem dp_threshold_gates_quota :
    dpRequiredDisabledEmployees 50 = 1 ∧
    dpIsEstablishment true 99 = false ∧
    dpQuotaObligation true 99 99 false = 0 ∧
    dpIsEstablishment true 100 = true ∧
    dpQuotaObligation true 100 100 false = 1 ∧
    dpIsEstablishment false 5000 = false ∧
    dpQuotaObligation false 5000 5000 false = 0 ∧
    dpQuotaObligation true 5000 5000 true = 0 ∧
    dpQuotaObligation true 5000 5000 false = 50 := by decide +kernel

/-- The gated quota never exceeds the raw rounded one percent. -/
theorem dp_quota_obligation_le_required (kind : Bool) (maxWorkers totalEmployed : Nat)
    (exempt : Bool) :
    dpQuotaObligation kind maxWorkers totalEmployed exempt ≤
      dpRequiredDisabledEmployees totalEmployed := by
  dsimp only [dpQuotaObligation]
  cases (dpIsEstablishment kind maxWorkers && !exempt)
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- **s. 2(f) and s. 18 gate the s. 11 levy as well as the quota:** a body that is not a
Government, commercial or industrial establishment, one that never reaches 100 workers in the
year, or one exempted by Gazette notification pays nothing into the Fund, whatever its
head-count, shortfall or wage. -/
theorem dp_s11_no_levy_outside_establishment_or_when_exempt
    (kind : Bool) (maxWorkers totalEmployed employed wage : Nat) (exempt : Bool)
    (h : dpIsEstablishment kind maxWorkers = false ∨ exempt = true) :
    dpMonthlyFundPayment kind maxWorkers totalEmployed employed wage exempt = 0 := by
  have hq : dpQuotaObligation kind maxWorkers totalEmployed exempt = 0 := by
    dsimp only [dpQuotaObligation]
    cases h with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; cases dpIsEstablishment kind maxWorkers <;> rfl
  dsimp only [dpMonthlyFundPayment]
  rw [hq, Nat.zero_sub, Nat.zero_mul]

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b => rw [Nat.succ_sub_succ_eq_sub]; exact ih (Nat.le_of_succ_le_succ h)

/-- **s. 11:** an establishment that meets its quota pays nothing into the Fund. -/
theorem dp_s11_no_levy_when_quota_met (kind : Bool) (maxWorkers totalEmployed employed wage : Nat)
    (exempt : Bool) (h : dpQuotaMet totalEmployed employed = true) :
    dpMonthlyFundPayment kind maxWorkers totalEmployed employed wage exempt = 0 := by
  dsimp only [dpMonthlyFundPayment]
  rw [z_sub_eq_zero_of_le (Nat.le_trans
    (dp_quota_obligation_le_required kind maxWorkers totalEmployed exempt)
    (of_decide_eq_true h)), Nat.zero_mul]

/-- **s. 11 worked example:** a commercial establishment of 250 employees (quota 3) with one
registered, fit disabled employee leaves two posts unfilled: at Rs. 20,000 a month the levy is
Rs. 40,000 each month. The same shortfall costs nothing below the 100-worker threshold, outside
the three kinds of establishment, or under a s. 18 exemption. -/
theorem dp_s11_levy_example :
    dpShortfall 250 1 = 2 ∧
    dpMonthlyFundPayment true 250 250 1 20000 false = 40000 ∧
    dpMonthlyFundPayment true 250 250 3 20000 false = 0 ∧
    dpMonthlyFundPayment true 99 99 0 20000 false = 0 ∧
    dpMonthlyFundPayment false 250 250 1 20000 false = 0 ∧
    dpMonthlyFundPayment true 250 250 1 20000 true = 0 ∧
    dpQuotaMet 250 2 = false ∧
    dpQuotaMet 250 3 = true := by decide +kernel

def dpS3NationalCouncilText : StatutoryText :=
  { act := "Disabled Persons (Employment and Rehabilitation) Ordinance, 1981 (XL of 1981)"
    citation := "Section 3(a)–(m)"
    pdfFile := dpPdf
    pdfPage := 4
    verbatim := "(a) the Secretary, Ministry of Health and Social Welfare, who shall also be its Chairman; (b) One representative each of the three Armed Forces; (c) One representative of the Manpower Division; (d) One representative of the Labour Division; (e) One representative of the Health Division; (f) One representative of the Education Division; (g) One representative of the Communications Division; (h) One representative of the Ministry of Water and Power; (i) One representative of the Ministry of Petroleum and Natural Resources; (j) One representative of the Industries Division; (k) One representative of the Planning Division; (1) a nominee of the Administrator-General Zakat; (m) four persons to be nominated by the Federal Government from amongst the persons engaged in the welfare of disabled persons;" }

def dpS3NationalCouncilTailText : StatutoryText :=
  { act := "Disabled Persons (Employment and Rehabilitation) Ordinance, 1981 (XL of 1981)"
    citation := "Section 3(n)–(p) and Section 5(a)–(h)"
    pdfFile := dpPdf
    pdfPage := 5
    verbatim := "(n) one representative of the National Council of Social Welfare; (o) one representative of the registered trade unions, to be nominated by the Labour Division; and (p) the Deputy Secretary, Health and Social Welfare Division dealing with social welfare, who shall also be the Secretary of the National Council. | (a) the Secretary, Social Welfare Department, who shall also be its Chairman; (b) the Secretary, Labour Department; (c) one representative of the Planning and Development Department; (d) one representative of the Manpower Department; (e) one representative of the Health Department; (f) one representative of the Education Department; (g) one representative of the Communications Department; (h) one representative of the Water and Power Department" }

def dpS5ProvincialCouncilTailText : StatutoryText :=
  { act := "Disabled Persons (Employment and Rehabilitation) Ordinance, 1981 (XL of 1981)"
    citation := "Section 5(i)–(o) and Section 7(3)–(4)"
    pdfFile := dpPdf
    pdfPage := 6
    verbatim := "(i) one representative of the Chamber of Commerce; (j) Chief Administrator of Zakat; (k) one representative of the Social Welfare Council; (1) one representative of the Social Services Board; (m) one representative of the registered Trade Unions to be nominated by the Labour Department; (n) four persons nominated by the Provincial Government from amongst the persons engaged in the welfare Work of disabled persons; and (o) Director, Social Welfare Department, who shall also be the Secretary of the Provincial Council. | (3) The powers and functions of the Chairman shall, in his absence, be exercised and performed by such member of the National Council or the Provincial Council as the Chairman there of may appoint. (4) The quorum to constitute a meeting of the National Council or a Provincial Council shall be four." }

/-- s. 3(a)–(p): seats per clause of the National Council (clause (b) carries one seat for each
of the three Armed Forces; clause (m) four nominated persons). -/
def dpNationalCouncilSeatsByClause : List Nat :=
  [1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1]

/-- s. 5(a)–(o): seats per clause of a Provincial Council (clause (n) four nominated persons). -/
def dpProvincialCouncilSeatsByClause : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1]

def dpNationalCouncilSize : Nat := dpNationalCouncilSeatsByClause.foldl (· + ·) 0
def dpProvincialCouncilSize : Nat := dpProvincialCouncilSeatsByClause.foldl (· + ·) 0

/-- s. 7(4): quorum of the National Council and of every Provincial Council. -/
def dpCouncilQuorum : Nat := 4

def dpCouncilQuorumPresent (membersPresent : Nat) : Bool :=
  decide (dpCouncilQuorum ≤ membersPresent)

/-- Term of office the Ordinance prints for Council members: none. -/
def dpPrintedCouncilTermMonths : Option Nat := none

/-- **ss. 3, 5, 7(4):** sixteen clauses seat 21 National Council members; fifteen clauses seat
18 Provincial Council members; the same quorum of four applies to both — under one-fifth of
the National Council and under one-quarter of a Provincial Council. -/
theorem dp_council_compositions_and_quorum :
    dpNationalCouncilSeatsByClause.length = 16 ∧
    dpNationalCouncilSize = 21 ∧
    dpProvincialCouncilSeatsByClause.length = 15 ∧
    dpProvincialCouncilSize = 18 ∧
    dpCouncilQuorumPresent 3 = false ∧
    dpCouncilQuorumPresent 4 = true ∧
    5 * dpCouncilQuorum < dpNationalCouncilSize ∧
    4 * dpCouncilQuorum < dpProvincialCouncilSize ∧
    dpPrintedCouncilTermMonths = none := by decide +kernel

def dpS15S16AppealText : StatutoryText :=
  { act := "Disabled Persons (Employment and Rehabilitation) Ordinance, 1981 (XL of 1981)"
    citation := "Sections 15(2) and 16(1)"
    pdfFile := dpPdf
    pdfPage := 8
    verbatim := "(2) No disabled person shall be debarred under sub-section (1) unless he has been given an opportunity of being heard. | (1) Any person aggrieved by an order under section 15 may prefer an appeal to the National Council within thirty days of the date of the order." }

/-- s. 15(2): a debarment order requires a prior opportunity of being heard. -/
def dpDebarmentValid (opportunityOfBeingHeardGiven : Bool) : Bool := opportunityOfBeingHeardGiven

/-- s. 16(1): appeal clock to the National Council (days from the date of the order). -/
def dpAppealDays : Nat := 30

def dpAppealInTime (orderDay appealDay : Nat) : Bool :=
  withinDays dpAppealDays orderDay appealDay

/-- **s. 16(1):** thirty days from the date of the s. 15 order — day 30 in, day 31 out. The
National Council is not a court and the Ordinance applies no Limitation Act provision. -/
theorem dp_s16_appeal_clock (orderDay : Nat) :
    dpAppealInTime orderDay (orderDay + 30) = true ∧
    dpAppealInTime orderDay (orderDay + 31) = false ∧
    dpDebarmentValid false = false :=
  ⟨withinDays_last_day 30 orderDay, withinDays_day_after 30 orderDay, rfl⟩

def dpS20PenaltyText : StatutoryText :=
  { act := "Disabled Persons (Employment and Rehabilitation) Ordinance, 1981 (XL of 1981)"
    citation := "Sections 20 and 21"
    pdfFile := dpPdf
    pdfPage := 9
    verbatim := "20. Penalty. Any establishment which fails to pay into the Fund any sum it is required to pay under section 11 shall be punishable with fine which may extend to one thousand rupees and. in the case of non-payment of fine, with an additional fine which may extend to ten rupees for every day during which the payment of fine is not made. 21. Cognizance of offences, etc.- (1) No court inferior to that of a Magistrate of the first class shall try an offence punishable under this Ordinance. (2) No court shall take cognizance of an offence punishable under this Ordinance except upon a complaint in writing made by, or under the authority of, the National Council or the Provincial council." }

/-- s. 20: failure to pay into the Fund a sum required by s. 11 — fine only. -/
def dpS20Penalty : Penalty :=
  { imprisonmentKind := .none, fineCap := some 1000, mode := .fineOnly }

/-- s. 20: additional fine per day during which payment of the fine is not made (rupees). -/
def dpS20DailyAdditionalFineRs : Nat := 10

/-- s. 20: greatest total fine after `daysFineUnpaid` days of non-payment of the fine. -/
def dpS20MaxTotalFine (daysFineUnpaid : Nat) : Nat :=
  1000 + dpS20DailyAdditionalFineRs * daysFineUnpaid

/-- s. 20: the offence is non-payment into the Fund of a sum due under s. 11. -/
def dpS20OffenceCommitted (sumDueUnderS11Rs paidIntoFundRs : Nat) : Bool :=
  decide (paidIntoFundRs < sumDueUnderS11Rs)

/-- s. 21(2) — **cognizance**: no court may take cognizance except `upon a complaint in writing
made by, or under the authority of, the National Council or the Provincial council`. Both the
written form and the Council's (or its authorised officer's) authorship are required; an oral
complaint by the Council, or a written complaint by anyone else, does not suffice. -/
def dpCognizanceProper (complaintInWriting madeByOrUnderCouncilAuthority : Bool) : Bool :=
  complaintInWriting && madeByOrUnderCouncilAuthority

/-- s. 21(1) — **trial forum**: `No court inferior to that of a Magistrate of the first class
shall try an offence`. This limits which court may *try* the offence; it is a separate
requirement from the s. 21(2) condition for taking cognizance and is not part of it. -/
def dpTrialForumCompetent (courtNotInferiorToMagistrateFirstClass : Bool) : Bool :=
  courtNotInferiorToMagistrateFirstClass

/-- s. 21(1)–(2) together: a prosecution is properly before the court only if cognizance was
taken on a written Council complaint **and** the trying court is not inferior to a Magistrate
of the first class. -/
def dpProsecutionProper (complaintInWriting madeByOrUnderCouncilAuthority
    courtNotInferiorToMagistrateFirstClass : Bool) : Bool :=
  dpCognizanceProper complaintInWriting madeByOrUnderCouncilAuthority &&
    dpTrialForumCompetent courtNotInferiorToMagistrateFirstClass

/-- **s. 21:** cognizance needs a complaint that is both in writing and by or under the
authority of a Council; the first-class-Magistrate floor is a trial-forum rule that a proper
complaint does not cure and whose satisfaction does not cure a defective complaint. -/
theorem dp_s21_cognizance_and_trial_forum :
    dpCognizanceProper true true = true ∧
    dpCognizanceProper false true = false ∧
    dpCognizanceProper true false = false ∧
    dpTrialForumCompetent false = false ∧
    dpProsecutionProper true true true = true ∧
    dpProsecutionProper true true false = false ∧
    dpProsecutionProper false true true = false ∧
    dpProsecutionProper true false true = false := by decide +kernel

/-- **s. 20:** no imprisonment; Rs. 1,000 ceiling; the daily add-on doubles the exposure only
after 100 days of non-payment; an establishment that pays the full levy commits no offence
even though it employs no disabled person. -/
theorem dp_s20_fine_only_penalty :
    dpS20Penalty.hasImprisonment = false ∧
    dpS20Penalty.fineAloneLawful = true ∧
    dpS20Penalty.fineWithinBand 1000 = true ∧
    dpS20Penalty.fineWithinBand 1001 = false ∧
    dpS20MaxTotalFine 0 = 1000 ∧
    dpS20MaxTotalFine 100 = 2000 ∧
    dpS20OffenceCommitted 40000 40000 = false ∧
    dpS20OffenceCommitted 40000 39999 = true ∧
    dpCognizanceProper true false = false := by decide +kernel

/-- **Levy vs. fine:** a single month's Fund payment for one unfilled post at any monthly wage
above Rs. 1,000 already exceeds the entire s. 20 fine ceiling. -/
theorem dp_levy_exceeds_fine_ceiling (monthlyWageRs : Nat) (h : 1000 < monthlyWageRs) :
    dpS20Penalty.fineWithinBand (dpMonthlyFundPayment true 100 100 0 monthlyWageRs false) =
      false := by
  have hpay : dpMonthlyFundPayment true 100 100 0 monthlyWageRs false = monthlyWageRs := by
    show 1 * monthlyWageRs = monthlyWageRs
    exact Nat.one_mul _
  rw [hpay]
  dsimp only [Penalty.fineWithinBand, dpS20Penalty]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  exact Bool.and_false _


/-! ## 7. West Pakistan Maternity Benefit Ordinance, 1958 (printed as `W. P. Ordinance of 1958`)

Verification notes against the official Pakistan Code PDF:
- **Title / territorial scope:** the PDF prints `(W. P. Ordinance of 1958)` with the ordinance
  number omitted. **s. 1(2) as printed: `It extends to the whole of Pakistan`** — footnote 4
  records that `Pakistan` was substituted for `the Province of West Pakistan, except the Tribal
  Areas` by P.O. 4 of 1975. `Government` still means the Provincial Government (s. 2(e)).
- **s. 4(1):** benefit at the rate of wages last paid for the six weeks immediately preceding
  and including the day of delivery and `each day of six weeks succeeding that day` —
  `6 + 6 = 12` weeks (`84` days), confirmed by s. 5(3) (`twelve weeks`). (The PDF prints
  `proceeding` for `preceding` in both the sub-section and its proviso.)
- **s. 4(1) proviso:** employed in the employer's establishment `for a period of not less than
  four months immediately` preceding the day of delivery.
- **s. 3:** employment prohibited `during the six weeks following` delivery.
- **s. 5(3) proviso:** proof of delivery must be produced `within six months of the delivery`.
- **s. 7:** no dismissal notice during (or expiring during) the absence; a notice without
  sufficient cause `within a period of six months before delivery` does not defeat the benefit;
  `sixty days` appeal from the Inspector to the Director of Labour Welfare.
- **Penalties are fines only:** woman `ten rupees` (s. 8); employer `five hundred rupees`
  (s. 9(1)); rules `two hundred and fifty rupees` (s. 13(3)). No imprisonment is printed.
- **ss. 10–12:** `thirty days` appeals to the Director; complaint to the Inspector `within six
  months` of the offence.
- Drafting: s. 10(1) refers to `the period of appeal under sub-section (2)`; s. 5(2) still says
  `factory` although the 1994 amendment substituted `Establishment` elsewhere. -/

def mbS1ExtentText : StatutoryText :=
  { act := "West Pakistan Maternity Benefit Ordinance, 1958"
    citation := "Title, Section 1(2) and footnote 4"
    pdfFile := mbPdf
    pdfPage := 2
    verbatim := "THE WEST PAKISTAN MATERNITY BENEFIT ORDINANCE, 1958 (W. P. Ordinance of 1958) | (2) It extends to the whole of Pakistan. | (a) “child” includes a still-born child: | Subs., for the words “the Province of West Pakistan, except the Tribal Areas” by P. O. 4 of 1975." }

/-- Territorial extent printed in s. 1(2). -/
inductive MbExtent where
  | wholeOfPakistan
  | westPakistanExceptTribalAreas
  deriving DecidableEq, Repr

/-- s. 1(2) as printed in this PDF (after P.O. 4 of 1975). -/
def mbExtentAsPrinted : MbExtent := .wholeOfPakistan

/-- s. 1(2) before P.O. 4 of 1975, as recorded in footnote 4. -/
def mbExtentBefore1975 : MbExtent := .westPakistanExceptTribalAreas

def mbS2StillBornText : StatutoryText :=
  { act := "West Pakistan Maternity Benefit Ordinance, 1958"
    citation := "Section 2(1)(j) and Section 3"
    pdfFile := mbPdf
    pdfPage := 3
    verbatim := "means any child which has issued forth from its mother after the twenty-eighth week of pregnancy and which did not at any time after being completely expelled from its mother, breathe or show any other signs of life; | 3. Employment of, or work by, women in factories prohibited during certain period.-No employer shall knowingly employ a woman and no woman shall engage in employment in any Establishment during the six weeks following the date on which the is delivered of a child." }

/-- s. 2(1)(a), (j): `child` includes a still-born child, i.e. one issued forth after the
twenty-eighth week of pregnancy (`completedWeeksOfPregnancy ≥ 28`) that showed no sign of
life. A delivery counts for the Ordinance if the child is live-born or still-born so defined. -/
def mbDeliveryOfChild (showedSignsOfLife : Bool) (completedWeeksOfPregnancy : Nat) : Bool :=
  showedSignsOfLife || decide (28 ≤ completedWeeksOfPregnancy)

/-- s. 3: post-delivery weeks during which employment is prohibited. -/
def mbPostDeliveryProhibitionWeeks : Nat := 6

/-- s. 3 **time window only**: day `day` falls within the six weeks **following** the date of
delivery (`deliveryDay + 1 .. deliveryDay + 42`). Who contravenes s. 3 by employment or work on
such a day differs between the two limbs of the section: see `mbEmployerContravenesS3`
(`knowingly`) and `mbWomanContravenesS3` (unconditional). -/
def mbEmploymentProhibited (deliveryDay day : Nat) : Bool :=
  decide (deliveryDay < day) && decide (day ≤ deliveryDay + weeks mbPostDeliveryProhibitionWeeks)

/-- s. 3, employer's limb: `No employer shall **knowingly** employ a woman` during the six
weeks. The employer contravenes s. 3 only if the employment on a day within the window is
knowing (`knowingly`: a mental element found by the court and supplied by the caller); an
employer unaware of the delivery does not contravene it. -/
def mbEmployerContravenesS3 (knowingly : Bool) (deliveryDay day : Nat) : Bool :=
  knowingly && mbEmploymentProhibited deliveryDay day

/-- s. 3, woman's limb: `no woman shall engage in employment in any Establishment` during the
six weeks. This limb carries **no** `knowingly` qualifier: it is unconditional once the day
falls within the window. -/
def mbWomanContravenesS3 (deliveryDay day : Nat) : Bool :=
  mbEmploymentProhibited deliveryDay day

def mbS4BenefitText : StatutoryText :=
  { act := "West Pakistan Maternity Benefit Ordinance, 1958"
    citation := "Section 4(1) with proviso"
    pdfFile := mbPdf
    pdfPage := 3
    verbatim := "Right to and liability for payment of maternity benefit. (1) Subject to the provisions of this ordinance, every woman employed in an establishment shall be entitled to, and her employer shall be liable for, the payment of maternity benefit at the rate of her wages last paid during the period of six weeks immediately proceeding and including the days on which she deliver the child and for each day of six weeks succeeding that day: Provided that a woman shall not be entitled to maternity benefit unless she has been employed in the establishment of the employer from whom she claims maternity benefit for a period of not less than four months immediately proceeding the day on which she delivers the child;" }

/-- s. 4(1): weeks of benefit ending on (and including) the day of delivery. -/
def mbPreDeliveryBenefitWeeks : Nat := 6

/-- s. 4(1): weeks of benefit succeeding the day of delivery. -/
def mbPostDeliveryBenefitWeeks : Nat := 6

/-- s. 4(1) / s. 5(3): total benefit period in days (`12` weeks). -/
def mbBenefitDays : Nat := weeks mbPreDeliveryBenefitWeeks + weeks mbPostDeliveryBenefitWeeks

/-- s. 4(1): is `day` a day for which benefit is payable? The six weeks `immediately preceding
and including` the delivery day are days `D-41 .. D` (written without subtraction as
`D < day + 42`); the six weeks succeeding are `D+1 .. D+42`. -/
def mbBenefitPayableForDay (deliveryDay day : Nat) : Bool :=
  decide (deliveryDay < day + weeks mbPreDeliveryBenefitWeeks) &&
    decide (day ≤ deliveryDay + weeks mbPostDeliveryBenefitWeeks)

/-- s. 4(1) proviso: qualifying employment (months immediately preceding delivery). -/
def mbQualifyingMonths : Nat := 4

/-- s. 4(1) proviso: entitlement requires employment in the establishment of the employer from
whom the benefit is claimed for `≥ 4` months immediately preceding the day of delivery. -/
def mbEntitled (monthsEmployedImmediatelyPrecedingDelivery : Nat) : Bool :=
  decide (mbQualifyingMonths ≤ monthsEmployedImmediatelyPrecedingDelivery)

/-- s. 4(1): benefit amount at the daily rate of wages last paid. -/
def mbBenefitAmount (dailyWageLastPaidRs monthsEmployedImmediatelyPrecedingDelivery : Nat) : Nat :=
  if mbEntitled monthsEmployedImmediatelyPrecedingDelivery then mbBenefitDays * dailyWageLastPaidRs
  else 0

/-- **s. 4(1): `6 + 6 = 12` weeks = 84 days.** Counting day by day around a delivery on day 200,
exactly 84 days attract benefit: days 159–200 (42 days ending on the delivery day) and days
201–242. -/
theorem mb_s4_benefit_period_is_eighty_four_days :
    mbBenefitDays = 84 ∧
    mbBenefitDays = weeks 12 ∧
    ((List.range 400).filter (mbBenefitPayableForDay 200)).length = 84 ∧
    mbBenefitPayableForDay 200 158 = false ∧
    mbBenefitPayableForDay 200 159 = true ∧
    mbBenefitPayableForDay 200 200 = true ∧
    mbBenefitPayableForDay 200 242 = true ∧
    mbBenefitPayableForDay 200 243 = false := by decide +kernel

/-- **s. 3 and s. 4(1) are aligned:** every day on which employment is prohibited after
delivery is a day for which benefit is payable (no unpaid prohibited day for an entitled
woman). -/
theorem mb_prohibited_days_are_benefit_days (deliveryDay day : Nat)
    (h : mbEmploymentProhibited deliveryDay day = true) :
    mbBenefitPayableForDay deliveryDay day = true :=
  band_intro
    (decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true (band_left h)) (Nat.le_add_right _ _)))
    (band_right h)

/-- **s. 3 boundaries:** the delivery day itself is not `following` it; day 42 after is the last
prohibited day. -/
theorem mb_s3_prohibition_window (deliveryDay : Nat) :
    mbEmploymentProhibited deliveryDay deliveryDay = false ∧
    mbEmploymentProhibited deliveryDay (deliveryDay + 42) = true ∧
    mbEmploymentProhibited deliveryDay (deliveryDay + 43) = false := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mbEmploymentProhibited]
    rw [decide_eq_false (Nat.lt_irrefl deliveryDay)]
    rfl
  · exact band_intro (decide_eq_true (Nat.lt_add_of_pos_right (by decide)))
      (decide_eq_true (Nat.le_refl _))
  · have h : ¬ (deliveryDay + 43 ≤ deliveryDay + weeks mbPostDeliveryProhibitionWeeks) :=
      fun h => absurd (z_le_of_add_le_add_left h) (by decide)
    dsimp only [mbEmploymentProhibited]
    rw [decide_eq_false h]
    exact Bool.and_false _

/-- **s. 3: the employer's bar is `knowingly`, the woman's is not.** On the same day inside the
six weeks the woman who works contravenes s. 3 whatever anyone knew, while the employer
contravenes it only if the employment was knowing; outside the window neither does. An
unknowing employer is never in contravention on any day. -/
theorem mb_s3_employer_knowingly_woman_unconditional (deliveryDay day : Nat) :
    mbWomanContravenesS3 200 210 = true ∧
    mbEmployerContravenesS3 true 200 210 = true ∧
    mbEmployerContravenesS3 false 200 210 = false ∧
    mbWomanContravenesS3 200 243 = false ∧
    mbEmployerContravenesS3 true 200 243 = false ∧
    mbEmployerContravenesS3 false deliveryDay day = false ∧
    mbEmployerContravenesS3 true deliveryDay day = mbWomanContravenesS3 deliveryDay day :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, rfl, rfl⟩

/-- **s. 4(1) proviso boundary and amount:** three months' service earns nothing; four months
earns 84 days' wages; the s. 3 prohibition applies regardless (it has no service condition),
so a woman with under four months' service is barred from work for six weeks without benefit. -/
theorem mb_s4_qualifying_period :
    mbEntitled 3 = false ∧
    mbEntitled 4 = true ∧
    mbBenefitAmount 500 3 = 0 ∧
    mbBenefitAmount 500 4 = 42000 ∧
    mbEmploymentProhibited 200 210 = true ∧
    mbDeliveryOfChild false 28 = true ∧
    mbDeliveryOfChild false 27 = false ∧
    mbDeliveryOfChild true 26 = true := by decide +kernel

def mbS5NoticeText : StatutoryText :=
  { act := "West Pakistan Maternity Benefit Ordinance, 1958"
    citation := "Section 5(1)"
    pdfFile := mbPdf
    pdfPage := 3
    verbatim := "(a) who is pregnant may, give notice either orally in person or in writing in the prescribed form to the employer that she expects to be confined within six weeks next following and may therein nominate a person for the purposes of section 6: (b) who has not given the notice referred to in clause (a) and has been delivered of a child, shall within seven days, give similar notice that she has been delivered of a child." }

def mbS5PaymentText : StatutoryText :=
  { act := "West Pakistan Maternity Benefit Ordinance, 1958"
    citation := "Section 5(2)–(3) with proviso"
    pdfFile := mbPdf
    pdfPage := 4
    verbatim := "(2) When such notice is received, the employer shall permit the woman to absent herself from the factory from the date following the date of notice in the case mentioned in clause (a) of sub-section (1) and from the day of delivery in the case mentioned in clause (b) thereof, until six weeks after the day of delivery. (3) An employer shall pay maternity benefit for twelve weeks to a woman entitled thereto in any of following ways selected by the woman, namely:- (i) for six weeks before delivery within forty-eight hours of the production of a certificate signed by the medical practitioner stating that the woman is expected to be confined within six weeks of the date of the certificate, and for the remainder of the period for which she is entitled to maternity benefit within forty-eight hours of the production of the proof that she has been delivered of child: or (ii) for the period of six weeks before delivery and including the day of delivery, within forty-eight hours of the production of proof that she has been de livered of a child and, for the remainder of the said period, within six weeks of the production of such proof; or (iii) for the whole of the said period of twelve weeks, within forty-eight hours of the production of proof that she has been delivered of a child: Provided that a woman shall not be entitled to any maternity benefit or any part thereof, the payment of which is dependent upon the production of proof under this sub-section that she has been delivered of a child, unless such pro f is produced within six months of the delivery." }

/-- s. 5(1)(b): days after delivery within which a woman who gave no prior notice gives it. -/
def mbPostDeliveryNoticeDays : Nat := 7

def mbPostDeliveryNoticeInTime (deliveryDay noticeDay : Nat) : Bool :=
  withinDays mbPostDeliveryNoticeDays deliveryDay noticeDay

/-- s. 5(2): first day of permitted absence — the day following a pre-delivery notice (cl. (a)),
or the day of delivery where notice is given after delivery (cl. (b)). -/
def mbAbsenceStartDay (noticeBeforeDelivery : Bool) (noticeDay deliveryDay : Nat) : Nat :=
  if noticeBeforeDelivery then noticeDay + 1 else deliveryDay

/-- s. 5(2): last day of permitted absence: six weeks after the day of delivery. -/
def mbAbsenceEndDay (deliveryDay : Nat) : Nat := deliveryDay + weeks 6

/-- s. 5(3): what triggers an instalment. -/
inductive MbTrigger where
  | medicalCertificateOfExpectedConfinement
  | proofOfDelivery
  deriving DecidableEq, Repr

/-- One instalment of maternity benefit: weeks covered, triggering document, and hours allowed
for payment after production of that document. -/
structure MbInstalment where
  weeksCovered  : Nat
  trigger       : MbTrigger
  payWithinHours : Nat
  deriving DecidableEq, Repr

/-- s. 5(3): the three payment modes, selected by the woman. -/
inductive MbPaymentMode where
  /-- (i) six weeks on a medical certificate, remainder on proof of delivery. -/
  | certificateThenProof
  /-- (ii) six weeks within 48 hours of proof, remainder within six weeks of proof. -/
  | splitAfterProof
  /-- (iii) all twelve weeks within 48 hours of proof. -/
  | lumpSumAfterProof
  deriving DecidableEq, Repr

def mbInstalments : MbPaymentMode → List MbInstalment
  | .certificateThenProof =>
      [⟨6, .medicalCertificateOfExpectedConfinement, 48⟩, ⟨6, .proofOfDelivery, 48⟩]
  | .splitAfterProof =>
      [⟨6, .proofOfDelivery, 48⟩, ⟨6, .proofOfDelivery, 24 * weeks 6⟩]
  | .lumpSumAfterProof =>
      [⟨12, .proofOfDelivery, 48⟩]

/-- s. 5(3) proviso: months after delivery within which proof of delivery must be produced. -/
def mbProofOfDeliveryMonths : Nat := 6

/-- s. 5(3) with proviso: weeks of benefit actually payable under a mode. An instalment that
depends on proof of delivery is lost unless the proof is produced within six months of the
delivery; the certificate-based instalment of mode (i) does not depend on that proof. -/
def mbWeeksPayable (mode : MbPaymentMode) (certificateProduced proofWithinSixMonths : Bool) : Nat :=
  ((mbInstalments mode).map (fun i =>
    match i.trigger with
    | .medicalCertificateOfExpectedConfinement => if certificateProduced then i.weeksCovered else 0
    | .proofOfDelivery => if proofWithinSixMonths then i.weeksCovered else 0)).foldl (· + ·) 0

/-- **s. 5(3): every mode pays the full twelve weeks** when the documents are produced in time;
the longest payment window anywhere is six weeks (1,008 hours) after proof (mode (ii)). -/
theorem mb_s5_every_mode_pays_twelve_weeks :
    mbWeeksPayable .certificateThenProof true true = 12 ∧
    mbWeeksPayable .splitAfterProof true true = 12 ∧
    mbWeeksPayable .lumpSumAfterProof true true = 12 ∧
    (mbInstalments .splitAfterProof).map (·.payWithinHours) = [48, 1008] ∧
    (mbInstalments .certificateThenProof).map (·.payWithinHours) = [48, 48] := by
  decide +kernel

/-- **s. 5(3) proviso forfeiture:** without proof of delivery within six months, modes (ii) and
(iii) pay nothing, while mode (i) keeps the six weeks paid on the medical certificate. -/
theorem mb_s5_late_proof_forfeiture :
    mbWeeksPayable .certificateThenProof true false = 6 ∧
    mbWeeksPayable .splitAfterProof true false = 0 ∧
    mbWeeksPayable .lumpSumAfterProof true false = 0 ∧
    mbProofOfDeliveryMonths = 6 := by decide +kernel

/-- **s. 5(1)(b), s. 5(2):** post-delivery notice within seven days; absence runs to six weeks
after delivery and, on a pre-delivery notice, starts the day after the notice. -/
theorem mb_s5_notice_and_absence (deliveryDay : Nat) :
    mbPostDeliveryNoticeInTime deliveryDay (deliveryDay + 7) = true ∧
    mbPostDeliveryNoticeInTime deliveryDay (deliveryDay + 8) = false ∧
    mbAbsenceStartDay true 100 130 = 101 ∧
    mbAbsenceStartDay false 133 130 = 130 ∧
    mbAbsenceEndDay 130 = 172 :=
  ⟨withinDays_last_day 7 deliveryDay, withinDays_day_after 7 deliveryDay, rfl, rfl, rfl⟩

def mbS6DeathAfterDeliveryText : StatutoryText :=
  { act := "West Pakistan Maternity Benefit Ordinance, 1958"
    citation := "Section 6(1)"
    pdfFile := mbPdf
    pdfPage := 4
    verbatim := "(1) If a woman entitled to maternity benefit under this Ordinance dies on the day she is delivered of a child or during the period thereafter for which she is entitled to the maternity benefit, the employer's liability under sub-section (1) of section 4 shall not, by reason of her death, be discharged" }

def mbS6DeathText : StatutoryText :=
  { act := "West Pakistan Maternity Benefit Ordinance, 1958"
    citation := "Section 6(2) and Section 7"
    pdfFile := mbPdf
    pdfPage := 5
    verbatim := "(2) If a woman dies during the period for which she is entitled to maternity benefit but before she is delivered of a child, the employer shall be liable only for the period up to and incinding the day of her death, provided that any sum already paid to her in excess of such liability under clause (i) of sub-section (3) of section 5 shall not be recoverable from her legal representative; | 7. Not notice of dismissal to be given to a woman in certain cases.-(1) When a woman absents herself from work in accordance with the provisions of this Ordinance, it shall not be lawful for her employer to give her notice of dismissal during such absence or on such a day that the notice will expire during such absence. (2) (a) No notice of dismissal given without sufficient cause by an employer to a woman within a period of six months before delivery shall have the effect of depriving her of any maternity benefit to which but for such notice she may have become entitled under this Ordinance (b) If any question arises as to whether any notice of dismissal is one to which clause (a) applies, such question shall be referred to the Inspector of Factories; and an appeal from the Inspector's decision shall, within sixty days thereof, lie to the Director of Labour Welfare whose decision shall be final." }

/-- s. 6(1)–(2): days of benefit for which the employer remains liable when a woman entitled to
maternity benefit dies. The two sub-sections cover different deaths:

* **s. 6(1)** — death `on the day she is delivered of a child or during the period thereafter
  for which she is entitled to the maternity benefit` (delivery day through the six weeks
  succeeding it): the s. 4(1) liability `shall not, by reason of her death, be discharged`, so
  the full period remains payable (`diedBeforeDelivery = false`), to her nominee under s. 5(1)
  for the benefit of all her legal representatives or, absent a nomination, to all her legal
  representatives.
* **s. 6(2)** — death `during the period for which she is entitled to maternity benefit but
  before she is delivered` (`diedBeforeDelivery = true`): liability runs only from the start of
  her benefit period up to and including the day of death.

Both sub-sections presuppose a death on the delivery day or within the entitlement period; a
death outside that period is not within s. 6 and this function does not address it. -/
def mbLiableDaysOnDeath (diedBeforeDelivery : Bool) (benefitPeriodStartDay deathDay : Nat) : Nat :=
  if diedBeforeDelivery then deathDay + 1 - benefitPeriodStartDay else mbBenefitDays

/-- s. 6(2) proviso — scope of the no-recovery rule. What is made irrecoverable is a sum
`already paid to her in excess of such liability under clause (i) of sub-section (3) of
section 5`, i.e. the **certificate instalment** (six weeks paid on a medical certificate of
expected confinement) so far as it exceeds the days up to her death; and the bar is on recovery
`from her legal representative`. The Ordinance prints no rule about any other overpayment, so
for a sum not paid under s. 5(3)(i) this returns `none` (nothing is printed either way). -/
def mbExcessRecoverableFromLegalRepresentative (paidOnCertificateUnderS5_3_i : Bool) :
    Option Bool :=
  if paidOnCertificateUnderS5_3_i then some false else none

/-- s. 7(1): a dismissal notice is unlawful if given during the woman's absence under the
Ordinance, or on such a day that it will expire during that absence. -/
def mbDismissalNoticeUnlawful (absenceStartDay absenceEndDay noticeDay noticeExpiryDay : Nat) : Bool :=
  (decide (absenceStartDay ≤ noticeDay) && decide (noticeDay ≤ absenceEndDay)) ||
    (decide (absenceStartDay ≤ noticeExpiryDay) && decide (noticeExpiryDay ≤ absenceEndDay))

/-- s. 7(2)(a): look-back before delivery (months). -/
def mbDismissalProtectionMonths : Nat := 6

/-- s. 7(2)(a): a notice of dismissal given **without sufficient cause** `within a period of
six months before delivery` cannot deprive the woman of the benefit she would otherwise have
earned.

* `noticeBeforeDelivery` — the notice must actually precede the delivery (`before delivery`).
  This is a day-level fact supplied by the caller, because the month ordinals below cannot
  express it: a notice and a delivery in the **same** ordinal month satisfy `noticeMonth ≤
  deliveryMonth` whichever came first.
* `noticeMonth`, `deliveryMonth` — **ordinal calendar-month numbers** on a common scale. The
  six-month look-back is therefore tested at whole-month granularity: it holds when the
  delivery falls no later than the sixth ordinal month after the notice month. Day-of-month
  position inside the first and last months is not modelled; where the two dates are close to
  six months apart the caller must decide the calendar-date question and should not rely on
  the ordinal comparison alone. -/
def mbBenefitSurvivesDismissal (withoutSufficientCause noticeBeforeDelivery : Bool)
    (noticeMonth deliveryMonth : Nat) : Bool :=
  withoutSufficientCause && noticeBeforeDelivery &&
    withinMonths mbDismissalProtectionMonths noticeMonth deliveryMonth

/-- s. 7(2)(b): appeal clock from the Inspector of Factories to the Director of Labour Welfare
on whether a dismissal notice is one to which s. 7(2)(a) applies (days). -/
def mbDismissalQuestionAppealDays : Nat := 60

def mbDismissalQuestionAppealInTime (inspectorDecisionDay appealDay : Nat) : Bool :=
  withinDays mbDismissalQuestionAppealDays inspectorDecisionDay appealDay

/-- **s. 6:** death on the delivery day or during the entitlement period after it leaves the
whole 84 days payable; death ten days into the pre-delivery period leaves ten days; an excess
paid on the s. 5(3)(i) certificate instalment is not recoverable from her legal
representative, and the Ordinance prints no recovery rule for any other overpayment. -/
theorem mb_s6_death_rules :
    mbLiableDaysOnDeath false 0 0 = 84 ∧
    mbLiableDaysOnDeath true 100 109 = 10 ∧
    mbLiableDaysOnDeath true 100 100 = 1 ∧
    mbExcessRecoverableFromLegalRepresentative true = some false ∧
    mbExcessRecoverableFromLegalRepresentative false = none := by decide +kernel

/-- **s. 7(1):** with absence over days 100–172, a notice given on day 120 is unlawful, as is a
notice given on day 90 that expires on day 120; a notice given and expiring before the absence
(days 60–90), or given after it (day 173), is outside s. 7(1). -/
theorem mb_s7_dismissal_notice_window :
    mbDismissalNoticeUnlawful 100 172 120 150 = true ∧
    mbDismissalNoticeUnlawful 100 172 90 120 = true ∧
    mbDismissalNoticeUnlawful 100 172 60 90 = false ∧
    mbDismissalNoticeUnlawful 100 172 173 203 = false ∧
    mbDismissalNoticeUnlawful 100 172 172 202 = true := by decide +kernel

/-- **s. 7(2):** the six-month protection window is longer than the four-month qualifying
period; a causeless notice in the sixth ordinal month before delivery is covered, in the
seventh it is not; a notice for sufficient cause is never covered; a notice that does not
precede the delivery is never covered even in the same ordinal month; the appeal clock is
sixty days. -/
theorem mb_s7_dismissal_protection (decisionDay : Nat) :
    mbQualifyingMonths < mbDismissalProtectionMonths ∧
    mbBenefitSurvivesDismissal true true 10 16 = true ∧
    mbBenefitSurvivesDismissal true true 10 17 = false ∧
    mbBenefitSurvivesDismissal false true 10 12 = false ∧
    mbBenefitSurvivesDismissal true true 12 10 = false ∧
    mbBenefitSurvivesDismissal true true 10 10 = true ∧
    mbBenefitSurvivesDismissal true false 10 10 = false ∧
    mbDismissalQuestionAppealInTime decisionDay (decisionDay + 60) = true ∧
    mbDismissalQuestionAppealInTime decisionDay (decisionDay + 61) = false :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   withinDays_last_day 60 decisionDay, withinDays_day_after 60 decisionDay⟩

def mbS8S9PenaltiesText : StatutoryText :=
  { act := "West Pakistan Maternity Benefit Ordinance, 1958"
    citation := "Sections 8, 9(1) and 10(1)"
    pdfFile := mbPdf
    pdfPage := 5
    verbatim := "she shall be liable to a fine not exceeding ten rupees. | (1) If any employer contravenes any provision of this Ordinance, he shall be liable to a fine which may extend to five hundred rupees. | (1) No prosecution under this Ordinance shall be instituted except by, or with, the previous sanction of the inspector of Factories and no such prosecution shall be instituted until the expiry of the period of appeal under sub-section (2) or, if such an appeal is preferred, unless the Director of Labour Welfare by his order thereon, sanctions a prosecution." }

def mbS10AppealsText : StatutoryText :=
  { act := "West Pakistan Maternity Benefit Ordinance, 1958"
    citation := "Sections 10(2)–(3), 11 and 12"
    pdfFile := mbPdf
    pdfPage := 6
    verbatim := "who may, within thirty days of the date of the said order, appeal to the Director of Labour Welfare against such decision; | may, within thirty days of the date thereof appeal to the Director of Labour Welfare against such order; | 12. Limitation.-No Court shall take cognizance of any offence against this Ordinance or any rule made thereunder unless complaint thereof has been made to the Inspector of Factories within six months of the date on which the offence is alleged to have been committed." }

def mbS13RulesText : StatutoryText :=
  { act := "West Pakistan Maternity Benefit Ordinance, 1958"
    citation := "Section 13(3)–(4)"
    pdfFile := mbPdf
    pdfPage := 7
    verbatim := "(3) Any such rule may provide that a contravention thereof shall be punishable with fine which may extend to two hundred and fifty rupees. | if the Assembly within next subsequent seven days on which the Assembly has sat after any such rule has been laid before it, resolves that the rule shall be annulled" }

/-- s. 8: woman working for payment during permitted absence — fine only. -/
def mbS8WomanPenalty : Penalty :=
  { imprisonmentKind := .none, fineCap := some 10, mode := .fineOnly }

/-- s. 9(1): employer contravening any provision — fine only. -/
def mbS9EmployerPenalty : Penalty :=
  { imprisonmentKind := .none, fineCap := some 500, mode := .fineOnly }

/-- s. 13(3): ceiling a rule may set for its own contravention — fine only. -/
def mbS13RulePenalty : Penalty :=
  { imprisonmentKind := .none, fineCap := some 250, mode := .fineOnly }

/-- ss. 10(2), 11: appeal clock to the Director of Labour Welfare (days). -/
def mbProsecutionAppealDays : Nat := 30

def mbProsecutionAppealInTime (inspectorOrderDay appealDay : Nat) : Bool :=
  withinDays mbProsecutionAppealDays inspectorOrderDay appealDay

/-- s. 12: months from the alleged offence within which complaint must reach the Inspector. -/
def mbComplaintMonths : Nat := 6

/-- s. 12: complaint to the Inspector of Factories `within six months of the date on which the
offence is alleged to have been committed`. `offenceMonth` and `complaintMonth` are **ordinal
calendar-month numbers** on a common scale, so the test is at whole-month granularity: it holds
when the complaint falls no later than the sixth ordinal month after the offence month, and it
cannot order two dates within the same month. Day-of-month position is not modelled; near the
six-month boundary the caller must decide the calendar-date question separately. -/
def mbComplaintInTime (offenceMonth complaintMonth : Nat) : Bool :=
  withinMonths mbComplaintMonths offenceMonth complaintMonth

/-- s. 10(1)–(2): a prosecution needs the Inspector of Factories (instituting it himself or
giving his **previous** sanction), and may not be instituted until the thirty-day appeal period
has expired or, if the person complained against appeals, unless the Director of Labour
Welfare by his order on the appeal sanctions a prosecution.

Temporal prerequisites are enforced, not assumed:

* the Inspector's order (`inspectorOrderDay`: his decision to institute or to sanction) must
  not post-date the institution (`inspectorOrderDay ≤ institutionDay`) — a sanction given after
  the prosecution was instituted is not a `previous sanction`;
* where an appeal was preferred, the Director's sanctioning order must exist
  (`directorSanctions`), must follow the Inspector's order, and must itself precede or coincide
  with the institution (`directorSanctionDay ≤ institutionDay`). `directorSanctionDay` is read
  only when `appealPreferred` is true;
* where no appeal was preferred, the thirty-day appeal period must have fully expired. -/
def mbProsecutionMayBeInstituted (inspectorInstitutesOrSanctions : Bool)
    (inspectorOrderDay institutionDay : Nat) (appealPreferred directorSanctions : Bool)
    (directorSanctionDay : Nat) : Bool :=
  inspectorInstitutesOrSanctions && decide (inspectorOrderDay ≤ institutionDay) &&
    (if appealPreferred then
       directorSanctions && decide (inspectorOrderDay ≤ directorSanctionDay) &&
         decide (directorSanctionDay ≤ institutionDay)
     else decide (inspectorOrderDay + mbProsecutionAppealDays < institutionDay))

/-- **ss. 8, 9, 13(3): fine-only bands** — Rs. 10 (woman), Rs. 500 (employer), Rs. 250 (rules);
no imprisonment anywhere in the Ordinance. -/
theorem mb_penalties_fine_only :
    mbS8WomanPenalty.hasImprisonment = false ∧
    mbS9EmployerPenalty.hasImprisonment = false ∧
    mbS13RulePenalty.hasImprisonment = false ∧
    mbS8WomanPenalty.fineWithinBand 10 = true ∧
    mbS8WomanPenalty.fineWithinBand 11 = false ∧
    mbS9EmployerPenalty.fineWithinBand 500 = true ∧
    mbS9EmployerPenalty.fineWithinBand 501 = false ∧
    mbS13RulePenalty.fineWithinBand 250 = true ∧
    mbS13RulePenalty.fineWithinBand 251 = false := by decide +kernel

/-- **The employer's maximum fine is smaller than the benefit it sanctions** for every entitled
woman whose daily wage is Rs. 6 or more: `84 × 6 = 504 > 500`. -/
theorem mb_employer_fine_below_benefit (dailyWageRs months : Nat) (hw : 6 ≤ dailyWageRs)
    (hm : mbEntitled months = true) :
    mbS9EmployerPenalty.fineWithinBand (mbBenefitAmount dailyWageRs months) = false := by
  have hamt : mbBenefitAmount dailyWageRs months = mbBenefitDays * dailyWageRs := by
    dsimp only [mbBenefitAmount]
    rw [hm]
    rfl
  have hbig : 500 < mbBenefitDays * dailyWageRs :=
    Nat.lt_of_lt_of_le (by decide : 500 < mbBenefitDays * 6) (Nat.mul_le_mul_left mbBenefitDays hw)
  rw [hamt]
  dsimp only [Penalty.fineWithinBand, mbS9EmployerPenalty]
  rw [decide_eq_false (Nat.not_le_of_gt hbig)]
  exact Bool.and_false _

/-- **ss. 10–12 clocks:** thirty-day appeals to the Director; six-month complaint window (at
ordinal-month granularity); a prosecution cannot be instituted on day 30 after the Inspector's
order (appeal period still running) but can on day 31; a pending appeal blocks it until the
Director sanctions; and a Director's sanction dated after the prosecution was instituted, or
an Inspector's order dated after it, does not validate it. -/
theorem mb_prosecution_clocks (orderDay : Nat) :
    mbProsecutionAppealInTime orderDay (orderDay + 30) = true ∧
    mbProsecutionAppealInTime orderDay (orderDay + 31) = false ∧
    mbComplaintInTime 10 16 = true ∧
    mbComplaintInTime 10 17 = false ∧
    mbProsecutionMayBeInstituted true 100 130 false false 0 = false ∧
    mbProsecutionMayBeInstituted true 100 131 false false 0 = true ∧
    mbProsecutionMayBeInstituted true 100 500 true false 120 = false ∧
    mbProsecutionMayBeInstituted true 100 110 true true 110 = true ∧
    mbProsecutionMayBeInstituted true 100 110 true true 111 = false ∧
    mbProsecutionMayBeInstituted true 100 110 true true 99 = false ∧
    mbProsecutionMayBeInstituted true 100 99 true true 99 = false ∧
    mbProsecutionMayBeInstituted false 100 500 false true 0 = false :=
  ⟨withinDays_last_day 30 orderDay, withinDays_day_after 30 orderDay,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

/-- **s. 10(1) `previous sanction`:** whenever a prosecution may be instituted, the Inspector's
order is dated no later than the institution, and — if an appeal was preferred — so is the
Director's sanction. -/
theorem mb_s10_sanction_precedes_prosecution (inspector : Bool)
    (inspectorOrderDay institutionDay : Nat) (appealPreferred directorSanctions : Bool)
    (directorSanctionDay : Nat)
    (h : mbProsecutionMayBeInstituted inspector inspectorOrderDay institutionDay appealPreferred
      directorSanctions directorSanctionDay = true) :
    inspectorOrderDay ≤ institutionDay ∧
    (appealPreferred = true → directorSanctions = true ∧ directorSanctionDay ≤ institutionDay) := by
  refine ⟨of_decide_eq_true (band_right (band_left h)), fun ha => ?_⟩
  have h2 := band_right h
  rw [ha] at h2
  exact ⟨band_left (band_left h2), of_decide_eq_true (band_right h2)⟩

/-- **Territorial scope:** the text printed today extends to the whole of Pakistan, which is
not the pre-1975 extent recorded in the footnote. -/
theorem mb_territorial_extent :
    mbExtentAsPrinted = .wholeOfPakistan ∧
    mbExtentAsPrinted ≠ mbExtentBefore1975 := by decide +kernel


/-! ## 8. Road Transport Workers Ordinance, 1961 (Ord. XXVIII of 1961)

Verification notes against the official Pakistan Code PDF (as amended by Act XII of 1975):
- **s. 3:** `eighteen years` for any worker other than a driver; `twenty-one years` for a driver.
- **s. 4(1) as printed:** not more than `five hours at a time` before a rest interval of `at least
  half an hour`; not more than **`seven`** hours before `at least two such intervals`; not more
  than **`eight`** hours in a day; not more than **`forty-eight`** hours in a week. (This PDF
  prints seven / eight / forty-eight; it prints no 9-hour or 54-hour figure.)
- **s. 4(1) Explanation:** waiting `not less than 30 minutes` to be employed on a vehicle is
  deemed employment on the vehicle.
- **s. 4(2):** `at least twenty-four hours of consecutive rest in a week`. **s. 4(3) proviso:**
  overtime `≤ 150` working hours a year, paid `at twice the rate`. **s. 4(4) proviso:** never
  more than `ten consecutive days` without a 24-hour compensating rest.
- **s. 6(1):** `14 days` leave with full pay after one year; `seven days` after six months.
  **s. 6A:** `twelve` festival holidays; substitute holiday `within ten days` or, `at his
  option` (the worker's), double wages.
  **s. 6B:** `ten days` casual leave, not carried forward.
- **No termination-notice period is printed in this Ordinance.** Section 7 instead applies
  Standing Orders 10B, 10C, 12 (other than cl. (2)), 13, 14 and 15 of W.P. Ordinance VI of
  1968 `as in force for the time being`; their text (including any one-month notice) is not in
  this PDF and is not formalized. Section 7 does print the head-count gates: `more than
  forty-nine` (S.O. 10B) and `more than nineteen` (S.O. 10C and gratuity under S.O. 12),
  measured `on any day` from twelve months before the 1975 Act's commencement onwards (a
  historical peak, not the current head-count).
- **s. 11:** first offence fine `≤ Rs. 1,000`; subsequent offence imprisonment `≤ six months`
  **and** fine `≤ Rs. 1,000`; proviso (a) `ten rupees` a day (s. 8 records); proviso (b) simple
  imprisonment `≤ six months` or fine `≤ Rs. 500` or both (false entries). -/

def rtS2DefinitionsText : StatutoryText :=
  { act := "Road Transport Workers Ordinance, 1961 (XXVIII of 1961)"
    citation := "Section 1(2) and Section 2(1), (4)"
    pdfFile := rtPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. | means a period of 24 hours beginning at midnight | means the time during which the workers employed are at the disposal of the employer excluding any interval allowed for rest and meals" }

def rtS3AgeText : StatutoryText :=
  { act := "Road Transport Workers Ordinance, 1961 (XXVIII of 1961)"
    citation := "Section 2(9) and Section 3(1)–(2)"
    pdfFile := rtPdf
    pdfPage := 3
    verbatim := "means a period of seven days; | (1) No person, other than a driver, shall be employed in any road transport service unless he has attained the age of eighteen years. (2) No person shall be employed in any road transport service for the purpose of driving a vehicle unless he has attained the age of twenty-one years." }

/-- s. 3(1): minimum age for any worker other than a driver. -/
def rtMinAgeNonDriver : Nat := 18

/-- s. 3(2): minimum age for employment for the purpose of driving a vehicle. -/
def rtMinAgeDriver : Nat := 21

/-- s. 3: may a person of `ageYears` (attained) be employed in a road transport service? -/
def rtMayBeEmployed (asDriver : Bool) (ageYears : Nat) : Bool :=
  decide ((if asDriver then rtMinAgeDriver else rtMinAgeNonDriver) ≤ ageYears)

/-- **s. 3 age floors:** 17 is barred for everyone; 18–20 may work but not drive; 21 may
drive. -/
theorem rt_s3_age_floors :
    rtMayBeEmployed false 17 = false ∧
    rtMayBeEmployed false 18 = true ∧
    rtMayBeEmployed true 18 = false ∧
    rtMayBeEmployed true 20 = false ∧
    rtMayBeEmployed true 21 = true := by decide +kernel

/-- Anyone old enough to drive is old enough for every other road-transport job. -/
theorem rt_s3_driver_age_implies_worker_age (ageYears : Nat)
    (h : rtMayBeEmployed true ageYears = true) : rtMayBeEmployed false ageYears = true :=
  decide_eq_true (Nat.le_trans (by decide : rtMinAgeNonDriver ≤ rtMinAgeDriver)
    (of_decide_eq_true h))

def rtS4HoursText : StatutoryText :=
  { act := "Road Transport Workers Ordinance, 1961 (XXVIII of 1961)"
    citation := "Section 4(1) with Explanation and Section 4(2)"
    pdfFile := rtPdf
    pdfPage := 3
    verbatim := "(1) No worker shall be employed on a vehicle__ (a) for more than five hours at a time before he has had an interval for rest of at least half an hour nor for more than seven hours before he has had at least two such intervals; (b) for more than eight hours in a day; and (c) for more than forty-eight hours in a week. Explanation.__ A worker who is required to wait for not less than 30 minutes to be employed on a vehicle shall be deemed to be employed on a vehicle during the time he is so required to wait. (2) Every worker shall be entitled to have at least twenty-four hours of consecutive rest in a week." }

/-- s. 4(1)(a): longest stretch on a vehicle before a qualifying rest interval (minutes). -/
def rtMaxStretchMinutes : Nat := 5 * 60

/-- s. 4(1)(a): shortest rest interval that counts (minutes). -/
def rtMinRestIntervalMinutes : Nat := 30

/-- s. 4(1)(a): most work before the worker has had at least two such intervals (minutes). -/
def rtMaxBeforeTwoIntervalsMinutes : Nat := 7 * 60

/-- s. 4(1)(b): daily ceiling (minutes). -/
def rtMaxDailyMinutes : Nat := 8 * 60

/-- s. 4(1)(c): weekly ceiling (minutes). -/
def rtMaxWeeklyMinutes : Nat := 48 * 60

/-- s. 4(2): minimum consecutive weekly rest (hours). -/
def rtMinWeeklyRestHours : Nat := 24

/-- s. 4(1)(a)–(b): is the duty recorded for **one day** lawful? `stretches` lists, in order,
the minutes worked on a vehicle between rest intervals of at least half an hour (a shorter
break does not end a stretch). Each stretch is `≤ 5 h`; the work done before the worker has had
two such intervals (the first two stretches) is `≤ 7 h`; the day's total is `≤ 8 h`.

Scope of this check:

* It tests the stretch, two-interval and daily ceilings **within a single list**, i.e. within
  one day's / one shift's duty as the caller has segmented it. Section 2 defines a `day` as
  `a period of 24 hours beginning at midnight`, whereas the s. 4(1)(a) limits (`five hours at a
  time`, `seven hours before ... two such intervals`) attach to continuous work whatever the
  clock shows. A stretch that **spans midnight** must therefore be supplied whole in one list
  for clause (a); splitting it across two per-day lists would let a continuous stretch of up
  to ten hours pass. Conversely the clause (b) eight-hour total is a per-midnight-day figure
  and must be summed by calendar day.
* It applies the s. 4(1) text **without** any exemption. Under s. 4(3) the Government may by
  rules grant exemptions from sub-sections (1) and (2) for emergencies or unforeseeable delay
  (subject to the 150-hour annual overtime cap and double pay); a duty that fails this check
  may be lawful under such a rule, which is not modelled here. -/
def rtDayLawful (stretches : List Nat) : Bool :=
  stretches.all (fun s => decide (s ≤ rtMaxStretchMinutes)) &&
    decide ((stretches.take 2).foldl (· + ·) 0 ≤ rtMaxBeforeTwoIntervalsMinutes) &&
    decide (stretches.foldl (· + ·) 0 ≤ rtMaxDailyMinutes)

/-- s. 4(1)(c), s. 4(2): weekly ceiling and weekly rest. -/
def rtWeekLawful (minutesWorkedInWeek longestConsecutiveRestHours : Nat) : Bool :=
  decide (minutesWorkedInWeek ≤ rtMaxWeeklyMinutes) &&
    decide (rtMinWeeklyRestHours ≤ longestConsecutiveRestHours)

/-- s. 4(1) Explanation: minutes of a waiting spell deemed to be employment on a vehicle — the
whole spell if the worker is required to wait `not less than 30 minutes`, otherwise none. -/
def rtWaitingDeemedOnVehicleMinutes (waitingMinutes : Nat) : Nat :=
  if 30 ≤ waitingMinutes then waitingMinutes else 0

/-- **s. 4(1) boundaries:** five hours straight is the longest stretch; with a single rest
interval the day tops out at seven hours, so the common `4 h + break + 4 h` pattern is
unlawful; eight hours needs two half-hour intervals. -/
theorem rt_s4_daily_pattern_boundaries :
    rtDayLawful [300] = true ∧
    rtDayLawful [301] = false ∧
    rtDayLawful [300, 120] = true ∧
    rtDayLawful [300, 121] = false ∧
    rtDayLawful [240, 240] = false ∧
    rtDayLawful [240, 180, 60] = true ∧
    rtDayLawful [300, 120, 60] = true ∧
    rtDayLawful [300, 120, 61] = false ∧
    rtDayLawful [160, 160, 160] = true ∧
    rtDayLawful [120, 120, 120, 120] = true := by decide +kernel

/-- **s. 4(1)(a): one rest interval caps the day at seven hours.** Any lawful day consisting of
two stretches (a single qualifying interval) totals at most 420 minutes; a day with no interval
at most 300. -/
theorem rt_s4_single_interval_caps_day_at_seven_hours (a b : Nat)
    (h : rtDayLawful [a, b] = true) : a + b ≤ 420 := by
  have h2 : 0 + a + b ≤ rtMaxBeforeTwoIntervalsMinutes :=
    of_decide_eq_true (band_right (band_left h))
  rw [Nat.zero_add] at h2
  exact h2

theorem rt_s4_no_interval_caps_day_at_five_hours (a : Nat)
    (h : rtDayLawful [a] = true) : a ≤ 300 := by
  have h1 : (decide (a ≤ rtMaxStretchMinutes) && true) = true := band_left (band_left h)
  exact of_decide_eq_true (band_left h1)

/-- **s. 4(1)(c) & s. 4(2):** six eight-hour days exactly exhaust the 48-hour week, a seventh
exceeds it; 48 hours worked with only 23 consecutive hours of rest is still unlawful. -/
theorem rt_s4_weekly_limits :
    6 * rtMaxDailyMinutes = rtMaxWeeklyMinutes ∧
    rtWeekLawful (6 * 480) 24 = true ∧
    rtWeekLawful (7 * 480) 24 = false ∧
    rtWeekLawful (6 * 480) 23 = false ∧
    rtWeekLawful (48 * 60 + 1) 24 = false := by decide +kernel

/-- **s. 4(1) Explanation threshold:** a 29-minute wait is not deemed employment on the vehicle;
a 30-minute wait is, in full. The same 30-minute figure is the minimum qualifying rest. -/
theorem rt_s4_waiting_threshold :
    rtWaitingDeemedOnVehicleMinutes 29 = 0 ∧
    rtWaitingDeemedOnVehicleMinutes 30 = 30 ∧
    rtWaitingDeemedOnVehicleMinutes 90 = 90 ∧
    rtMinRestIntervalMinutes = 30 := by decide +kernel

def rtS4OvertimeText : StatutoryText :=
  { act := "Road Transport Workers Ordinance, 1961 (XXVIII of 1961)"
    citation := "Section 4(3) proviso and Section 4(4) proviso"
    pdfFile := rtPdf
    pdfPage := 4
    verbatim := "(a) no worker shall be employed overtime in any year in excess of one hundred and fifty working hours; and (b) the worker employed overtime shall be paid remuneration at twice the rate of his normal wages calculated by the hour. | Provided that no worker shall be caused or allowed to work for more than ten consecutive days without a compensating rest for at least twenty-four hours at one time." }

/-- s. 4(3) proviso (a): annual overtime ceiling (hours). -/
def rtMaxOvertimeHoursPerYear : Nat := 150

def rtOvertimeWithinAnnualCap (overtimeHoursInYear : Nat) : Bool :=
  decide (overtimeHoursInYear ≤ rtMaxOvertimeHoursPerYear)

/-- s. 4(3) proviso (b): overtime remuneration at twice the normal hourly wage. -/
def rtOvertimePay (normalHourlyWageRs overtimeHours : Nat) : Nat :=
  2 * normalHourlyWageRs * overtimeHours

/-- s. 4(4) proviso: longest run of consecutive working days without a 24-hour compensating
rest, even under an exemption rule. -/
def rtMaxConsecutiveDaysWithoutRest : Nat := 10

def rtConsecutiveDaysLawful (consecutiveDaysWorked : Nat) : Bool :=
  decide (consecutiveDaysWorked ≤ rtMaxConsecutiveDaysWithoutRest)

/-- **s. 4(3)–(4) exemption guard-rails:** 150 overtime hours a year is the limit, paid double;
ten consecutive days is the limit without a 24-hour rest. -/
theorem rt_s4_overtime_and_consecutive_days :
    rtOvertimeWithinAnnualCap 150 = true ∧
    rtOvertimeWithinAnnualCap 151 = false ∧
    rtOvertimePay 100 10 = 2000 ∧
    rtOvertimePay 100 150 = 30000 ∧
    rtConsecutiveDaysLawful 10 = true ∧
    rtConsecutiveDaysLawful 11 = false := by decide +kernel

/-- Overtime pay is exactly double the ordinary pay for the same hours. -/
theorem rt_s4_overtime_is_double (wage hours : Nat) :
    rtOvertimePay wage hours = 2 * (wage * hours) :=
  z_mul_assoc 2 wage hours

def rtS6LeaveText : StatutoryText :=
  { act := "Road Transport Workers Ordinance, 1961 (XXVIII of 1961)"
    citation := "Section 6(1) and Section 6A(1) (opening words)"
    pdfFile := rtPdf
    pdfPage := 4
    verbatim := "(1) In addition to the period of daily and weekly rest, every worker, who has been in continuous employment for a period of one year, shall be entitled to not less than 14 days’ leave with full pay or, if he has been continuously employed for a period of six months, he shall be entitled to not less than seven days’ leave with full pay. | (1) Every worker shall be entitled to festival holidays with full wages for twelve days in a year" }

def rtS6AHolidaysText : StatutoryText :=
  { act := "Road Transport Workers Ordinance, 1961 (XXVIII of 1961)"
    citation := "Sections 6A(2), 6B and 7 (second proviso)"
    pdfFile := rtPdf
    pdfPage := 5
    verbatim := "(2) A worker may be required to work on any festival holiday but a substitute holiday shall be allowed to him within ten days of the festival holiday, or, at his option, he shall be paid wages in respect of such work at double the ordinary rate of wages payable to him. 6B. Casual Leave.- Every worker shall be entitled in a year to ten days casual leave on full wages: Provided that casual leave admissible under this section shall not be accumulated and carried forward to the succeeding year. | (a) in the case of Standing Order 10B, more than forty-nine: or (b) in the case of Standing Orders 10C, and 12, more than nineteen" }

/-- s. 6(1): minimum leave with full pay — 14 days after one year's continuous employment, 7
days after six months, none printed below six months. -/
def rtMinLeaveDays (continuousMonths : Nat) : Nat :=
  if 12 ≤ continuousMonths then 14 else if 6 ≤ continuousMonths then 7 else 0

/-- s. 6A(1): festival holidays with full wages per year. -/
def rtFestivalHolidays : Nat := 12

/-- s. 6B: casual leave on full wages per year (not accumulated or carried forward). -/
def rtCasualLeaveDays : Nat := 10

/-- s. 6B proviso: casual leave carried forward to the succeeding year. -/
def rtCasualLeaveCarriedForward (_unusedDays : Nat) : Nat := 0

/-- s. 6A(2): work on a festival holiday. The default is `a substitute holiday ... within ten
days of the festival holiday`; double wages replace it only **`at his option`** — the
worker's (`workerElectedDoubleWages`). The employer cannot choose to pay double wages instead
of allowing the substitute holiday, and cannot impose a substitute holiday on a worker who has
opted for double wages:

* worker opted for double wages → compensated only if double wages were paid;
* worker did not so opt → compensated only by a substitute holiday within ten days, whether
  or not double wages were also paid. -/
def rtFestivalWorkCompensated (substituteHolidayAfterDays : Option Nat)
    (workerElectedDoubleWages paidDoubleWages : Bool) : Bool :=
  if workerElectedDoubleWages then paidDoubleWages
  else
    match substituteHolidayAfterDays with
    | some d => decide (d ≤ 10)
    | none => false

/-- s. 7 second proviso: head-count gates for the applied Standing Orders. The proviso does not
look at today's head-count. It asks whether `the workers and the other persons employed` were
more than the figure `on any day within the twelve months immediately preceding the
commencement of the` 1975 Amendment Act, `or on the day of commencement of the said Act or on
any day thereafter`. `maxWorkersOnAnyQualifyingDay` is therefore the **historical peak**: the
greatest number of workers and other persons employed on any single day in that whole period
(from twelve months before commencement onwards). A service that once reached 50 (or 20)
remains within the gate after its head-count falls. -/
def rtStandingOrder10BApplies (maxWorkersOnAnyQualifyingDay : Nat) : Bool :=
  decide (49 < maxWorkersOnAnyQualifyingDay)
def rtStandingOrder10CAndGratuityApply (maxWorkersOnAnyQualifyingDay : Nat) : Bool :=
  decide (19 < maxWorkersOnAnyQualifyingDay)

/-- **s. 6, 6A, 6B entitlements:** 0 / 7 / 14 days' leave at 5 / 6 / 12 months; a worker with a
year's service has `14 + 12 + 10 = 36` paid days a year besides weekly rest; casual leave never
carries forward. -/
theorem rt_leave_entitlements :
    rtMinLeaveDays 5 = 0 ∧
    rtMinLeaveDays 6 = 7 ∧
    rtMinLeaveDays 11 = 7 ∧
    rtMinLeaveDays 12 = 14 ∧
    rtMinLeaveDays 12 + rtFestivalHolidays + rtCasualLeaveDays = 36 ∧
    rtCasualLeaveCarriedForward 10 = 0 := by decide +kernel

/-- **s. 6A(2) and s. 7 gates:** a substitute holiday on day 10 suffices, on day 11 it does not;
double wages compensate only where the **worker** opted for them — an employer who pays double
wages unasked and gives no timely substitute holiday has not complied, and a worker who opted
for double wages is not compensated by a substitute holiday; S.O. 10B needs a peak of 50
persons, S.O. 10C / gratuity a peak of 20. -/
theorem rt_festival_work_and_standing_order_gates :
    rtFestivalWorkCompensated (some 10) false false = true ∧
    rtFestivalWorkCompensated (some 11) false false = false ∧
    rtFestivalWorkCompensated (some 11) true true = true ∧
    rtFestivalWorkCompensated (some 11) false true = false ∧
    rtFestivalWorkCompensated none false true = false ∧
    rtFestivalWorkCompensated (some 5) true false = false ∧
    rtFestivalWorkCompensated none true true = true ∧
    rtFestivalWorkCompensated none false false = false ∧
    rtStandingOrder10BApplies 49 = false ∧
    rtStandingOrder10BApplies 50 = true ∧
    rtStandingOrder10CAndGratuityApply 19 = false ∧
    rtStandingOrder10CAndGratuityApply 20 = true := by decide +kernel

/-- **s. 6A(2): double wages without a substitute holiday are never the employer's unilateral
choice.** If the worker has not opted for double wages, payment of double wages is irrelevant:
compensation depends on the substitute holiday alone. -/
theorem rt_s6A_double_wages_only_at_worker_option (substitute : Option Nat) (paid : Bool) :
    rtFestivalWorkCompensated substitute false paid =
      rtFestivalWorkCompensated substitute false false ∧
    rtFestivalWorkCompensated none false paid = false ∧
    rtFestivalWorkCompensated substitute true paid = paid :=
  ⟨rfl, rfl, rfl⟩

def rtS11PenaltiesText : StatutoryText :=
  { act := "Road Transport Workers Ordinance, 1961 (XXVIII of 1961)"
    citation := "Section 11 with provisos (a)–(b)"
    pdfFile := rtPdf
    pdfPage := 6
    verbatim := "11. Penalties.-Whoever contravenes any of the provisions of this Ordinance, or any of the rules made thereunder, shall be punishable__ (a) for the first offence, with fine not exceeding one thousand rupees; and (b) for every subsequent offence, with imprisonment which may extencd to six months and fine not exceeding one thousand rupees. Provided that__ (a) in the case of any contravention of the provisions of section 8, the employer shall be liable, on conviction, to a fine not exceeding ten rupees for every day on which the contravention occurs or continues, and (b) if any employer, with intent to deceive, makes or causes or allows to be made, in any record, register, notice or other document as provided under section 8 an entry which is to his knowledge false in any material particular, or wilfully omits or causes or allows to be omitted from any such record, register, notice or document an entry required to be made therein, shall be liable on conviction to simple imprisonment for a term not exceeding six months or to a fine not exceeding five hundred rupees or both." }

/-- s. 11(a): first offence — fine only. -/
def rtS11FirstOffencePenalty : Penalty :=
  { imprisonmentKind := .none, fineCap := some 1000, mode := .fineOnly }

/-- s. 11(b): every subsequent offence — imprisonment up to six months **and** fine. -/
def rtS11SubsequentOffencePenalty : Penalty :=
  { maxMonths := 6, fineCap := some 1000, mode := .andFine }

/-- s. 11 proviso (a): fine per day for a contravention of s. 8 (records) that occurs or
continues (rupees). -/
def rtS11RecordsDailyFineRs : Nat := 10

/-- s. 11 proviso (b): false or wilfully omitted entries with intent to deceive. -/
def rtS11FalseEntryPenalty : Penalty :=
  { maxMonths := 6, imprisonmentKind := .simple, fineCap := some 500, mode := .orBoth }

/-- s. 11: penalty for the `n`-th conviction (`n ≥ 1`). -/
def rtS11Penalty (convictionNumber : Nat) : Penalty :=
  if convictionNumber ≤ 1 then rtS11FirstOffencePenalty else rtS11SubsequentOffencePenalty

/-- **s. 11 bands:** no imprisonment for a first offence; a subsequent offence carries
imprisonment (up to six months) that cannot be replaced by a fine alone, yet its fine ceiling
is the same Rs. 1,000; deliberate falsification of records carries a *lower* fine ceiling
(Rs. 500) than an ordinary first offence. -/
theorem rt_s11_penalty_bands :
    (rtS11Penalty 1).hasImprisonment = false ∧
    (rtS11Penalty 1).fineWithinBand 1000 = true ∧
    (rtS11Penalty 1).fineWithinBand 1001 = false ∧
    (rtS11Penalty 2).hasImprisonment = true ∧
    (rtS11Penalty 2).fineAloneLawful = false ∧
    (rtS11Penalty 2).termWithinBand 6 = true ∧
    (rtS11Penalty 2).termWithinBand 7 = false ∧
    (rtS11Penalty 2).fineCap = (rtS11Penalty 1).fineCap ∧
    rtS11FalseEntryPenalty.fineAloneLawful = true ∧
    rtS11FalseEntryPenalty.imprisonmentKind = .simple ∧
    rtS11FalseEntryPenalty.fineWithinBand 500 = true ∧
    rtS11FalseEntryPenalty.fineWithinBand 501 = false ∧
    rtS11RecordsDailyFineRs * 100 = 1000 := by decide +kernel


/-! ## 9. Islamabad Consumers Protection Act, 1995 (Act III of 1995)

Verification notes against the official Pakistan Code PDF:
- **s. 1(2):** extends to the Islamabad Capital Territory. **s. 2(a):** the `Authority` is the
  Court of Sessions, Islamabad.
- **s. 3(2) Council:** Chairman + an unspecified number of Members of Parliament representing
  ICT + twelve other enumerated members (three consumer-association representatives count
  three). **No term of office is printed.** **s. 4:** not more than `two months` between
  meetings; quorum `four members`.
- **Clocks actually printed:** respondent's reply `within a period of seven days` (s. 8(3));
  appeal from a Special Magistrate to the Authority `within fifteen days` (s. 8A(3)). **No
  limitation period is printed for filing a complaint**, and **s. 10 prints no period** for the
  appeal to the High Court — it applies the Code of Criminal Procedure, 1898 `mutatis mutandis`.
  (This PDF prints no thirty-day clock anywhere in the Act.)
- **Penalty bands:** s. 9(1) `two years` or `forty thousand rupees` or both; s. 9(2) `two years`
  or `thirty thousand rupees` or both; s. 8A(2) summary on-the-spot `six months` or `fifty
  thousand rupees` or both.
- Drafting: s. 8A(1) cites the Code as `(Act VI of 1898)` while s. 10 cites `(V of 1898)`;
  s. 8A(1) proviso disapplies `sub-section (2) of section 265`, whereas the parallel provisions
  of the Price Control Act, 1977 (s. 11) and the COVID-19 (Prevention of Hoarding) Act, 2021
  disapply `sub-section (2) of section 262`; s. 2(b) defines `"complaint"` by listing persons. -/

def icpS1ExtentText : StatutoryText :=
  { act := "Islamabad Consumers Protection Act, 1995 (Act III of 1995)"
    citation := "Section 1(2) and Section 2(a)"
    pdfFile := icpPdf
    pdfPage := 2
    verbatim := "(2) It extends to the Islamabad Capital Territory. | means the Court of Sessions, Islamabad;" }

/-- s. 1(2): the Act extends only to the Islamabad Capital Territory. -/
def icpActExtendsTo (inIslamabadCapitalTerritory : Bool) : Bool := inIslamabadCapitalTerritory

def icpS3CouncilText : StatutoryText :=
  { act := "Islamabad Consumers Protection Act, 1995 (Act III of 1995)"
    citation := "Section 3(2)(i)–(viii)"
    pdfFile := icpPdf
    pdfPage := 4
    verbatim := "(2) The Council shall consist of the following:- (i) The Chairman, to be appointed by the Federal Government from amongst prominent social workers permanently residing at Islamabad. Chairman (ii) Members of Parliament representing Islamabad Capital Territory; Member (iii) Chief Commissioner, Islamabad Capital Territory, Islamabad; Member (iv) Chairman, Capital Development Authority; Member (v) three representatives of the Consumers Associations in Islamabad; Member (vi) a representative of the Ministry of Interior who shall not be below the rank of Joint Secretary; Member (vii) a representative of the shopkeepers, vendors or manufacturers as recommended by the Chamber of Commerce and Industries, Islamabad; Member (viii) a representative of the Finance Division who shall not be below the rank of Joint Secretary;" }

def icpS3CouncilTailText : StatutoryText :=
  { act := "Islamabad Consumers Protection Act, 1995 (Act III of 1995)"
    citation := "Section 3(2)(ix)–(xii), Section 3(3) and Section 4"
    pdfFile := icpPdf
    pdfPage := 5
    verbatim := "(ix) a representative of the Ministry of Health who shall not be below the rank of Joint Secretary; Member (x) a representative of Ministry of Food, Agriculture and Livestock who shall not be below the rank of Joint Secretary; Member (xi) a representative of the Ministry of Industries and production who shall not be below the rank of Joint Secretary; Member (xii) a lady social worker permanently residing at Islamabad to be appointed by the Federal Government. | (3) The existence of a vacancy in, or defect in the constitution of, the Council shall not invalidate any act or proceedings of the Council. | Provided that not more than a period of two months shall intervene between the two meetings of the Council. | (3) The quorum of the meeting of the Council shall be four members." }

/-- s. 3(2): seats per clause (i)–(xii) **other than** clause (ii) (Members of Parliament
representing ICT, whose number the Act does not fix). Clause (v) carries three seats. -/
def icpCouncilFixedSeatsByClause : List Nat := [1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1]

/-- s. 3(2): Council size given the number of ICT Members of Parliament. -/
def icpCouncilSize (ictMembersOfParliament : Nat) : Nat :=
  icpCouncilFixedSeatsByClause.foldl (· + ·) 0 + ictMembersOfParliament

/-- s. 4(3): quorum. -/
def icpCouncilQuorum : Nat := 4

def icpCouncilQuorumPresent (membersPresent : Nat) : Bool :=
  decide (icpCouncilQuorum ≤ membersPresent)

/-- s. 4(1) proviso: longest gap between two Council meetings (months). -/
def icpMaxMonthsBetweenMeetings : Nat := 2

/-- s. 4(1) proviso: `not more than a period of two months shall intervene between the two
meetings of the Council`. `previousMeetingMonth` and `nextMeetingMonth` are **ordinal
calendar-month numbers** on a common scale, so the gap is tested at whole-month granularity: it
holds when the next meeting falls no later than the second ordinal month after the previous
one. Day-of-month position is not modelled (meetings on the 1st of month 10 and the 31st of
month 12 pass although more than two calendar months apart); near the boundary the caller must
decide the calendar-date question separately. -/
def icpMeetingGapLawful (previousMeetingMonth nextMeetingMonth : Nat) : Bool :=
  withinMonths icpMaxMonthsBetweenMeetings previousMeetingMonth nextMeetingMonth

/-- Term of office the Act prints for the Chairman or members: none. -/
def icpPrintedCouncilTermMonths : Option Nat := none

/-- **ss. 3–4:** thirteen fixed seats plus the ICT parliamentarians; quorum four (under a third
of even the fixed seats); meetings at most two months apart; no term printed. -/
theorem icp_council_composition_and_meetings :
    icpCouncilSize 0 = 13 ∧
    icpCouncilSize 3 = 16 ∧
    icpCouncilQuorumPresent 3 = false ∧
    icpCouncilQuorumPresent 4 = true ∧
    3 * icpCouncilQuorum < icpCouncilSize 0 ∧
    icpMeetingGapLawful 10 12 = true ∧
    icpMeetingGapLawful 10 13 = false ∧
    icpPrintedCouncilTermMonths = none := by decide +kernel

def icpS8ProcedureText : StatutoryText :=
  { act := "Islamabad Consumers Protection Act, 1995 (Act III of 1995)"
    citation := "Section 8(3) and Section 8A(1)–(2)"
    pdfFile := icpPdf
    pdfPage := 6
    verbatim := "it shall cause the notice of the complaint to be served on the respondent who shall be required to give his reply within a period of seven days. | it shall be tried by a special Magistrate appointed under section 14A of the Code of Criminal Procedure, 1898, (Act VI of 1898) in a summary manner as provided in sections 262 to 265 of the said Code: Provided that sub-section (2) of section 265, shall not apply. | punish the defaulter within imprisonment which may extend to six months or fine which may extend to fifty thousand rupees or with both." }

def icpS8AAppealAndS9Text : StatutoryText :=
  { act := "Islamabad Consumers Protection Act, 1995 (Act III of 1995)"
    citation := "Sections 8A(3), 9(1)–(2) and 10"
    pdfFile := icpPdf
    pdfPage := 7
    verbatim := "(3) Any person aggrieved by the order of special Magistrate may, within fifteen days prefer an appeal to the Authority. | shall be punished with imprisonment which may extend to two years, or with fine which may extend to forty thousand rupees, or with both. | he shall be punished with imprisonment which may extend to two years, or with fine which may extend to thirty thousand rupees, or with both. | 10. Appeal. An appeal against the order of Authority shall lie to the High Court and the provisions of the Code of Criminal Procedure, 1898 (V of 1898) in respect of appeals to the High Court shall, mutatis mutandis, apply." }

/-- s. 8(3): days for the respondent's reply to a complaint notice. -/
def icpReplyDays : Nat := 7

def icpReplyInTime (noticeServedDay replyDay : Nat) : Bool :=
  withinDays icpReplyDays noticeServedDay replyDay

/-- s. 8A(3): days to appeal from a Special Magistrate's order to the Authority (the Court of
Sessions, Islamabad). The sub-section prints `within fifteen days` without naming the starting
event; it is measured here from the order. -/
def icpSummaryAppealDays : Nat := 15

/-- s. 8A(3), with the Limitation Act exclusions supplied by the caller (the appeal is to a
court; no condonation provision is applied by the Act). `excludedDays` is s. 12(2)–(4) copy
time only, available where the s. 29(2) gate is met (`limitationS29GateMet`); it must not
include the day of the order (already excluded by `orderDay + 15`) or s. 4 closure days. -/
def icpSummaryAppealInTime (orderDay appealDay excludedDays : Nat) : Bool :=
  timelyWithExclusions icpSummaryAppealDays orderDay appealDay excludedDays

/-- s. 10: period the Act itself prints for the appeal from the Authority to the High Court:
none (the Code of Criminal Procedure applies `mutatis mutandis`). -/
def icpPrintedHighCourtAppealDays : Option Nat := none

/-- s. 8A(2): on-the-spot summary punishment by a Special Magistrate. -/
def icpS8ASummaryPenalty : Penalty :=
  { maxMonths := 6, fineCap := some 50000, mode := .orBoth }

/-- s. 9(1): infringement of a consumer right protected under s. 5. -/
def icpS9InfringementPenalty : Penalty :=
  { maxMonths := years 2, fineCap := some 40000, mode := .orBoth }

/-- s. 9(2): advertisement in contravention of s. 7. -/
def icpS9AdvertisementPenalty : Penalty :=
  { maxMonths := years 2, fineCap := some 30000, mode := .orBoth }

/-- **ss. 8(3), 8A(3), 10 clocks:** seven-day reply; fifteen-day appeal to the Authority (day 15
in, day 16 out on the raw clock); no High Court appeal period printed in the Act. -/
theorem icp_clocks (day : Nat) :
    icpReplyInTime day (day + 7) = true ∧
    icpReplyInTime day (day + 8) = false ∧
    icpSummaryAppealInTime day (day + 15) 0 = true ∧
    icpSummaryAppealInTime day (day + 16) 0 = false ∧
    icpPrintedHighCourtAppealDays = none :=
  ⟨withinDays_last_day 7 day, withinDays_day_after 7 day,
   withinDays_last_day 15 day, withinDays_day_after 15 day, rfl⟩

/-- **ss. 8A(2), 9 penalty bands:** all three are `or ... or with both` (fine alone lawful). -/
theorem icp_penalty_bands :
    icpS9InfringementPenalty.termWithinBand 24 = true ∧
    icpS9InfringementPenalty.termWithinBand 25 = false ∧
    icpS9InfringementPenalty.fineWithinBand 40000 = true ∧
    icpS9InfringementPenalty.fineWithinBand 40001 = false ∧
    icpS9AdvertisementPenalty.termWithinBand 24 = true ∧
    icpS9AdvertisementPenalty.fineWithinBand 30000 = true ∧
    icpS9AdvertisementPenalty.fineWithinBand 30001 = false ∧
    icpS8ASummaryPenalty.termWithinBand 6 = true ∧
    icpS8ASummaryPenalty.termWithinBand 7 = false ∧
    icpS8ASummaryPenalty.fineWithinBand 50000 = true ∧
    icpS8ASummaryPenalty.fineWithinBand 50001 = false ∧
    icpS9InfringementPenalty.fineAloneLawful = true ∧
    icpS8ASummaryPenalty.fineAloneLawful = true := by decide +kernel

/-- **Summary fine exceeds the Sessions Court's fine:** the Special Magistrate trying an
infringement on the spot under s. 8A(2) (inserted 2012) may fine up to Rs. 50,000 — more than
the Rs. 40,000 the Authority may impose under s. 9(1) and the Rs. 30,000 under s. 9(2) —
although his imprisonment ceiling is a quarter of theirs. -/
theorem icp_summary_fine_exceeds_authority_fine :
    icpS9InfringementPenalty.fineWithinBand 50000 = false ∧
    icpS8ASummaryPenalty.fineWithinBand 50000 = true ∧
    4 * icpS8ASummaryPenalty.maxMonths = icpS9InfringementPenalty.maxMonths ∧
    icpS9AdvertisementPenalty.fineCap = some 30000 := by decide +kernel

/-- Section of the Code of Criminal Procedure whose sub-section (2) each summary-trial proviso
disapplies, as printed: this Act says `265`; the Price Control Act, 1977 and the COVID-19
(Prevention of Hoarding) Act, 2021 say `262`. -/
def icpS8ADisappliedCrpcSection : Nat := 265

/-- s. 8A(1) / s. 10: Act number of the Code of Criminal Procedure, 1898 as cited by each. -/
def icpS8ACrpcActNumberCited : Nat := 6
def icpS10CrpcActNumberCited : Nat := 5

/-- **Drafting inconsistency inside the Act:** s. 8A cites the Code as Act `VI` of 1898, s. 10
as `V` of 1898. -/
theorem icp_crpc_citation_inconsistency :
    icpS8ACrpcActNumberCited ≠ icpS10CrpcActNumberCited := by decide +kernel


/-! ## 10. Price Control and Prevention of Profiteering and Hoarding Act, 1977 (Act XXIX of 1977)

Verification notes against the official Pakistan Code PDF (`Date: 13-09-2024`):
- **s. 7(1):** imprisonment up to `three years` **and** fine up to `one lac rupees` (conjunctive
  `and with fine`: both limbs are mandatory — neither a fine alone nor imprisonment alone is
  within the section). Proviso: on a repeat conviction the term `shall not be less than one
  year`.
- **s. 10 (false statements):** up to `three years`, `or with fine, or with both` — no fine
  ceiling expressed (PPC s. 63).
- **s. 6(2A)–(2B):** thirty days' notice to the Controller-General before raising an unfixed
  price — a notice in writing by registered post acknowledgement due, specifying the proposed
  amount and reasons and accompanied by the latest annual audited accounts; an objection
  communicated within the period blocks the rise indefinitely.
- **s. 6A (inserted 2023):** appeal `within three working days` to a three-secretary appellate
  committee; decision `within five working days after providing the appellant an opportunity of
  being heard` (the interval between filing and that opportunity is not printed).
- **s. 11:** summary trial by a Special Magistrate under CrPC ss. 262–265 with s. 262(2)
  disapplied; on-the-spot trial permitted. **No appeal clock from a conviction is printed in
  this Act.**
- **Schedule (S.R.O. 1065(I)/2021):** Part I `15`, Part II `2`, Part III `33` — `50` entries.
- Drafting: s. 13(2) cites the Evidence Act, 1872 as `(L of 1872)`. -/

def pcS6NoticeText : StatutoryText :=
  { act := "Price Control and Prevention of Profiteering and Hoarding Act, 1977 (Act XXIX of 1977)"
    citation := "Section 6(2) and Section 6(2A)"
    pdfFile := pcPdf
    pdfPage := 4
    verbatim := "(2) No person shall sell or re-sell any essential commodity at a price higher than the maximum price so fixed. | (2A) Every dealer, importer or producer of an essential commodity the maximum price of which is not for the time being fixed by a notification issued under sub-section (1) shall, if so required by the Controller-General by an order in writing or by a notified order, inform the Controller-General by notice in writing forwarded to him by registered post acknowledgement due of his intention to raise the price of the essential commodity and shall not raise the price. (a) before the expiration of thirty days from the day on which the notice is received by the Controller-General; or (b) at any time thereafter, if, within the said period, the Controller-General communicates to him an objection to the price being raised." }

def pcS6NoticeContentsText : StatutoryText :=
  { act := "Price Control and Prevention of Profiteering and Hoarding Act, 1977 (Act XXIX of 1977)"
    citation := "Section 6(2B)"
    pdfFile := pcPdf
    pdfPage := 4
    verbatim := "(2B) A notice under sub-section (2A) shall specify the amount by which the price of the essential commodity is proposed to be raised and the reasons therefore and be accompanied by the latest annual audited accounts of the dealer, importer or producer." }

/-- s. 6(2): a sale above the notified maximum price is prohibited. -/
def pcSalePriceLawful (maximumPriceFixed : Option Nat) (salePrice : Nat) : Bool :=
  match maximumPriceFixed with
  | some maximum => decide (salePrice ≤ maximum)
  | none => true

/-- s. 6(2A): notice period before raising an unfixed price (days from receipt of the notice by
the Controller-General). -/
def pcPriceRiseNoticeDays : Nat := 30

/-- s. 6(2A)–(2B): is the notice of intention to raise the price a statutorily compliant one?
Sub-section (2A) requires a `notice in writing forwarded ... by registered post acknowledgement
due`; sub-section (2B) requires that it `specify the amount by which the price ... is proposed
to be raised and the reasons therefore and be accompanied by the latest annual audited
accounts`. All five elements are required. -/
def pcPriceRiseNoticeCompliant (inWriting byRegisteredPostAcknowledgementDue
    specifiesProposedAmount specifiesReasons accompaniedByLatestAnnualAuditedAccounts : Bool) :
    Bool :=
  inWriting && byRegisteredPostAcknowledgementDue && specifiesProposedAmount &&
    specifiesReasons && accompaniedByLatestAnnualAuditedAccounts

/-- s. 6(2A): where the Controller-General has required notice, the price may not be raised (a)
before the expiration of thirty days from the day the notice is received, nor (b) at any time
thereafter if an objection was communicated within that period.

`compliantNoticeReceived` — the thirty days run from the Controller-General's receipt of `the
notice`, i.e. a notice under sub-section (2A) meeting sub-section (2B)
(`pcPriceRiseNoticeCompliant`: in writing, by registered post acknowledgement due, specifying
the proposed amount and the reasons, accompanied by the latest annual audited accounts).
Without receipt of such a notice no clock has started and the price may not be raised;
`noticeReceivedDay` is the day that compliant notice was received. -/
def pcMayRaisePrice (compliantNoticeReceived : Bool) (noticeReceivedDay raiseDay : Nat)
    (objectionCommunicatedWithinPeriod : Bool) : Bool :=
  compliantNoticeReceived && decide (noticeReceivedDay + pcPriceRiseNoticeDays < raiseDay) &&
    !objectionCommunicatedWithinPeriod

/-- **s. 6(2A)–(2B):** day 30 after receipt is too early, day 31 is permitted — unless an
objection was communicated in time, which bars the rise on every later day; and with no
statutorily compliant notice received the rise is barred on every day. A notice missing any one
of the five (2A)–(2B) elements is not compliant. -/
theorem pc_s6_price_rise_notice (receivedDay : Nat) :
    pcMayRaisePrice true receivedDay (receivedDay + 30) false = false ∧
    pcMayRaisePrice true receivedDay (receivedDay + 31) false = true ∧
    (∀ raiseDay, pcMayRaisePrice true receivedDay raiseDay true = false) ∧
    (∀ raiseDay objection, pcMayRaisePrice false receivedDay raiseDay objection = false) ∧
    pcPriceRiseNoticeCompliant true true true true true = true ∧
    pcPriceRiseNoticeCompliant false true true true true = false ∧
    pcPriceRiseNoticeCompliant true false true true true = false ∧
    pcPriceRiseNoticeCompliant true true false true true = false ∧
    pcPriceRiseNoticeCompliant true true true false true = false ∧
    pcPriceRiseNoticeCompliant true true true true false = false ∧
    pcSalePriceLawful (some 100) 100 = true ∧
    pcSalePriceLawful (some 100) 101 = false := by
  refine ⟨?_, ?_, ?_, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have h : ¬ (receivedDay + pcPriceRiseNoticeDays < receivedDay + 30) := Nat.lt_irrefl _
    dsimp only [pcMayRaisePrice]
    rw [decide_eq_false h]
    rfl
  · have h : receivedDay + pcPriceRiseNoticeDays < receivedDay + 31 :=
      Nat.lt_succ_self (receivedDay + 30)
    dsimp only [pcMayRaisePrice]
    rw [decide_eq_true h]
    rfl
  · intro raiseDay
    dsimp only [pcMayRaisePrice]
    exact Bool.and_false _

def pcS6AAppealText : StatutoryText :=
  { act := "Price Control and Prevention of Profiteering and Hoarding Act, 1977 (Act XXIX of 1977)"
    citation := "Section 6A(1)"
    pdfFile := pcPdf
    pdfPage := 4
    verbatim := "6A.Appeal.-(1) Any producer, dealer or importer, if aggrieved by an order of a Controller General, may prefer an appeal within three working days of the order to an appellate committee comprising of federal secretary of the division to which business of industries stands allocated and two federal secretaries nominated by the Cabinet Division in case of the Federal Government and an appellate committee comprising of three provincial secretaries including secretary of the department to which business of industries stands allocated, constituted by chief secretary of the province concerned in case of a province or district thereof, as the case maybe." }

def pcS6ADecisionAndS7Text : StatutoryText :=
  { act := "Price Control and Prevention of Profiteering and Hoarding Act, 1977 (Act XXIX of 1977)"
    citation := "Section 6A(2), Section 7(1)–(2) and Section 8"
    pdfFile := pcPdf
    pdfPage := 5
    verbatim := "(2) An appeal under sub-section (l) shall be decided by the concerned appellate committee within five working days after providing the appellant an opportunity of being heard. 7. Penalties.-(1) Any person who contravenes any order made under section 3 or a notification issued, or order made, under section 6 shall be punishable with imprisonment for a term which may extend to three years and with fine which may extend to one lac rupees:, Provided that, if a person convicted for an offence punishable under this sub-section is again convicted for such offence, the term of imprisonment awarded to him shall not be less than one year. (2) If the order made under section 3 so provides, any Court trying any contravention of such order may direct that any property in respect of which the Court is satisfied that the order has been contravened shall be forfeited to the Federal Government. 8. Attempts and abetments. Any person who attempts to contravene, or abets a contravention of, any order made under section 3 shall be deemed to have contravened the order: Provided that a person who buys an essential commodity for his personal consumption or use and not for sale shall not be deemed to have abetted the contravention of an order controlling the price at which the essential commodity may be sold." }

/-- s. 6A(1): appeal clock, counted in **working days** from the Controller-General's order. -/
def pcAppealWorkingDays : Nat := 3

/-- s. 6A(2): the appellate committee decides within five working days. -/
def pcAppealDecisionWorkingDays : Nat := 5

/-- s. 6A(1): size of either appellate committee (three federal, or three provincial,
secretaries). -/
def pcAppellateCommitteeSize : Nat := 3

/-- s. 6A(1): the appeal is in time if preferred within three working days of the order. Both
arguments are indices in the caller's working-day calendar (holidays are not counted). -/
def pcAppealInTime (orderWorkingDay appealWorkingDay : Nat) : Bool :=
  withinDays pcAppealWorkingDays orderWorkingDay appealWorkingDay

/-- s. 6A(2): the committee's decision is in time if made within five working days `after
providing the appellant an opportunity of being heard`. The five days are measured from the
hearing opportunity (`hearingOpportunityWorkingDay`), **not** from the filing of the appeal:
the sub-section prints no limit on the interval between filing and that opportunity. Both
arguments are working-day indices. -/
def pcAppealDecisionInTime (hearingOpportunityWorkingDay decisionWorkingDay : Nat) : Bool :=
  withinDays pcAppealDecisionWorkingDays hearingOpportunityWorkingDay decisionWorkingDay

/-- s. 6A(2): working days the Act prints for the interval between the filing of the appeal and
the opportunity of being heard: none. -/
def pcAppealFilingToHearingWorkingDaysPrinted : Option Nat := none

/-- **s. 6A:** the third working day is in time for the appeal, the fourth is not; the decision
is in time on the fifth working day after the hearing opportunity and late on the sixth.
`3 + 5 = 8` is only the **sum of the two printed windows** (three working days to file; five
working days to decide after the opportunity of being heard). It is **not** an end-to-end
ceiling on the appellate cycle: the interval between filing and the hearing opportunity is not
printed, so an appeal filed on working day 3 and heard on working day 20 is decided in time on
working day 25. -/
theorem pc_s6A_appeal_clock (orderWorkingDay : Nat) :
    pcAppealInTime orderWorkingDay (orderWorkingDay + 3) = true ∧
    pcAppealInTime orderWorkingDay (orderWorkingDay + 4) = false ∧
    pcAppealDecisionInTime orderWorkingDay (orderWorkingDay + 5) = true ∧
    pcAppealDecisionInTime orderWorkingDay (orderWorkingDay + 6) = false ∧
    pcAppealWorkingDays + pcAppealDecisionWorkingDays = 8 ∧
    pcAppealFilingToHearingWorkingDaysPrinted = none ∧
    pcAppealDecisionInTime 20 25 = true ∧
    pcAppellateCommitteeSize = 3 :=
  ⟨withinDays_last_day 3 orderWorkingDay, withinDays_day_after 3 orderWorkingDay,
   withinDays_last_day 5 orderWorkingDay, withinDays_day_after 5 orderWorkingDay,
   rfl, rfl, by decide +kernel, rfl⟩

/-- s. 7(1): contravention of a s. 3 order or a s. 6 notification / order. -/
def pcS7Penalty : Penalty :=
  { maxMonths := years 3, fineCap := some 100000, mode := .andFine }

/-- s. 7(1) proviso: minimum term on a repeat conviction for the same offence (months). -/
def pcS7RepeatMinMonths : Nat := years 1

/-- s. 7(1) with proviso: is a sentence of `prisonMonths` imprisonment and `fineRs` fine within
the section? The section is conjunctive — `imprisonment for a term which may extend to three
years **and** with fine which may extend to one lac rupees` — so a lawful sentence carries
**both** limbs:

* some imprisonment, up to three years: `0 < prisonMonths ≤ 36`; on a repeat conviction the
  proviso raises the floor to one year: `12 ≤ prisonMonths ≤ 36`;
* some fine, up to Rs. 100,000: `0 < fineRs ≤ 100000`.

Neither a fine with no imprisonment nor imprisonment with no fine is within s. 7(1).

Granularity: terms are counted in **whole months**, so `0 < prisonMonths` stands for `some
imprisonment was awarded`. The section prints no minimum for a first conviction, and a real
term shorter than one month (days or weeks) is lawful but cannot be represented at this
granularity; the caller should record such a term as `1` and not as `0`. -/
def pcS7SentenceLawful (repeatConviction : Bool) (prisonMonths fineRs : Nat) : Bool :=
  decide ((if repeatConviction then pcS7RepeatMinMonths else 1) ≤ prisonMonths) &&
    pcS7Penalty.termWithinBand prisonMonths &&
    decide (0 < fineRs) && pcS7Penalty.fineWithinBand fineRs

/-- s. 7(2): forfeiture is available only if the s. 3 order itself so provides and the court is
satisfied the order was contravened in respect of the property. -/
def pcForfeitureAvailable (orderProvidesForForfeiture courtSatisfiedOfContravention : Bool) : Bool :=
  orderProvidesForForfeiture && courtSatisfiedOfContravention

/-- s. 8: an attempt or abetment is deemed a contravention, except that a buyer for personal
consumption or use (not for sale) is not an abettor of a breach of a price-control order. -/
def pcDeemedContravention (attemptOrAbetment buyerForPersonalConsumptionOfPriceOrder : Bool) : Bool :=
  attemptOrAbetment && !buyerForPersonalConsumptionOfPriceOrder

/-- **s. 7(1) band:** `1..36` months **and** `Rs. 1..100,000`, both limbs mandatory. A fine
alone is not within the section (zero months fails even with the maximum fine); imprisonment
alone is not within it either (a zero fine fails for a first and for a repeat conviction); a
repeat offender cannot receive less than twelve months. -/
theorem pc_s7_penalty_band :
    pcS7Penalty.fineAloneLawful = false ∧
    pcS7SentenceLawful false 36 100000 = true ∧
    pcS7SentenceLawful false 37 100000 = false ∧
    pcS7SentenceLawful false 36 100001 = false ∧
    pcS7SentenceLawful false 1 1 = true ∧
    pcS7SentenceLawful false 0 100000 = false ∧
    pcS7SentenceLawful false 1 0 = false ∧
    pcS7SentenceLawful true 12 0 = false ∧
    pcS7SentenceLawful true 11 100000 = false ∧
    pcS7SentenceLawful true 12 100000 = true ∧
    pcS7SentenceLawful true 36 100000 = true ∧
    pcForfeitureAvailable false true = false ∧
    pcDeemedContravention true true = false ∧
    pcDeemedContravention true false = true := by decide +kernel

/-- **s. 7(1) is conjunctive for every offender:** any sentence within the section carries a
positive term of imprisonment not exceeding 36 months **and** a positive fine not exceeding
Rs. 100,000. -/
theorem pc_s7_sentence_needs_imprisonment_and_fine (repeatConviction : Bool)
    (prisonMonths fineRs : Nat)
    (h : pcS7SentenceLawful repeatConviction prisonMonths fineRs = true) :
    0 < prisonMonths ∧ prisonMonths ≤ 36 ∧ 0 < fineRs ∧ fineRs ≤ 100000 := by
  have hFloor : (if repeatConviction then pcS7RepeatMinMonths else 1) ≤ prisonMonths :=
    of_decide_eq_true (band_left (band_left (band_left h)))
  have hPos : 0 < prisonMonths := by
    cases repeatConviction
    · exact hFloor
    · exact Nat.lt_of_lt_of_le (by decide : 0 < pcS7RepeatMinMonths) hFloor
  exact ⟨hPos, of_decide_eq_true (band_right (band_right (band_left (band_left h)))),
    of_decide_eq_true (band_right (band_left h)),
    of_decide_eq_true (band_right (band_right h))⟩

/-- **s. 7(1) proviso narrows the band for repeat offenders to `12..36` months.** -/
theorem pc_s7_repeat_band (months fineRs : Nat)
    (h : pcS7SentenceLawful true months fineRs = true) : 12 ≤ months ∧ months ≤ 36 :=
  ⟨of_decide_eq_true (band_left (band_left (band_left h))),
   of_decide_eq_true (band_right (band_right (band_left (band_left h))))⟩

def pcS10FalseStatementText : StatutoryText :=
  { act := "Price Control and Prevention of Profiteering and Hoarding Act, 1977 (Act XXIX of 1977)"
    citation := "Section 10 (penalty) and Section 11(1) with proviso"
    pdfFile := pcPdf
    pdfPage := 5
    verbatim := "he shall be punishable with imprisonment for a term which may extend to three years, or with fine, or with both. | 11. Power to try offences summarily.-(1) Offences punishable under this Act shall be tried by a Special Magistrate appointed under section 14A of the Code of Criminal Procedure, 1898, in a summary manner as provided in sections 262 to 265 of the said Code. Provided that sub-section (2) of section 262 shall not apply." }

def pcS11OnTheSpotText : StatutoryText :=
  { act := "Price Control and Prevention of Profiteering and Hoarding Act, 1977 (Act XXIX of 1977)"
    citation := "Section 11(2) and Section 13(1)"
    pdfFile := pcPdf
    pdfPage := 6
    verbatim := "(2) If a Special Magistrate has reason to believe that any offence punishable under this Act has been committed by any person, he may enter the place or premises where the offence has been committed and try the offence on the spot. | (1) No order made by any authority other than a Court in exercise of any power conferred by or under this Act shall be called in question in any Court." }

/-- s. 10: false statements — up to three years, or with fine (no sum expressed), or with both. -/
def pcS10FalseStatementPenalty : Penalty :=
  { maxMonths := years 3, fineCap := none, mode := .orBoth }

/-- s. 11(1) proviso: section of the Code of Criminal Procedure whose sub-section (2) is
disapplied for summary trials under this Act. -/
def pcS11DisappliedCrpcSection : Nat := 262

/-- Appeal period this Act prints against a conviction by the Special Magistrate: none. -/
def pcPrintedConvictionAppealDays : Option Nat := none

/-- **s. 7(1) vs. s. 10:** both carry the same three-year ceiling, but contravening an order
carries a *capped, mandatory* fine while lying about it carries an *optional, uncapped* fine
(bounded only by PPC s. 63); no conviction-appeal clock is printed. -/
theorem pc_s10_false_statement_vs_s7 (rupees : Nat) :
    pcS10FalseStatementPenalty.maxMonths = pcS7Penalty.maxMonths ∧
    pcS10FalseStatementPenalty.fineAloneLawful = true ∧
    pcS10FalseStatementPenalty.fineCeilingUnexpressed = true ∧
    pcS7Penalty.fineCeilingUnexpressed = false ∧
    pcS10FalseStatementPenalty.fineLawful rupees false = false ∧
    pcS10FalseStatementPenalty.fineLawful 100001 true = true ∧
    pcS7Penalty.fineLawful 100001 true = false ∧
    pcPrintedConvictionAppealDays = none :=
  ⟨rfl, rfl, rfl, rfl, ppc63_excessive_fine_never_lawful _ rfl rupees,
   by decide +kernel, by decide +kernel, rfl⟩

def pcScheduleHeadText : StatutoryText :=
  { act := "Price Control and Prevention of Profiteering and Hoarding Act, 1977 (Act XXIX of 1977)"
    citation := "Schedule, Part I (items 1–8)"
    pdfFile := pcPdf
    pdfPage := 6
    verbatim := "SCHEDULE (See Section 2 and section 12) PART-I 1. Edible oils, hydrogenated or otherwise; 2. Processed meat; 3. Tea; 4. Powdered milk; 5. Milk food for infants; 6. Aerated water; 7. Fruit juices and squashes; 8. Chemical fertilizers all sorts;" }

def pcSchedulePartsText : StatutoryText :=
  { act := "Price Control and Prevention of Profiteering and Hoarding Act, 1977 (Act XXIX of 1977)"
    citation := "Schedule, Part I (items 9–15), Part II and Part III (items 1–15)"
    pdfFile := pcPdf
    pdfPage := 7
    verbatim := "9. Cement; 10. Caustic soda; 11. Soda ash; 12. Bicycles, motor cycles, trucks, tractors, cars, light commercial vehicle (LCV), heavy commercial vehicle (HCV), sports utility vehicle (SUV), buses and trailors; 13. Face masks, oxygen cylinder, hand sanitizers; 14. Iron and steel; and 15. Tyres (all types). PART-II 1. White sugar; and 2. Wheat PART-III 1. Milk; | 15. Matches 40 and 50 sticks;" }

def pcScheduleTailText : StatutoryText :=
  { act := "Price Control and Prevention of Profiteering and Hoarding Act, 1977 (Act XXIX of 1977)"
    citation := "Schedule, Part III (items 16–33)"
    pdfFile := pcPdf
    pdfPage := 8
    verbatim := "16. Coal; | 33. Live poultry and poultry meat." }

/-- Schedule: number of entries in Parts I, II and III. -/
def pcSchedulePartSizes : List Nat := [15, 2, 33]

/-- **Schedule:** fifty essential-commodity entries in three Parts (15 + 2 + 33). -/
theorem pc_schedule_entry_count :
    pcSchedulePartSizes.foldl (· + ·) 0 = 50 ∧ pcSchedulePartSizes.length = 3 := by
  decide +kernel


/-! ## 11. COVID-19 (Prevention of Hoarding) Act, 2021 (printed as `ACT NO. XLVI OF 2021`)

Verification notes against the official Pakistan Code PDF (`Updated till 11.04.2023`):
- The PDF prints the Act number as **`ACT NO. XLVI OF 2021`** (3 December 2021).
- **s. 1(2):** extends to the Islamabad Capital Territory only.
- **Hoarding offence:** `simple imprisonment up to three years` **and** a fine `equivalent to fifty
  percent of the value of the scheduled articles involved` — a *fixed* fine, not a ceiling; the
  limbs are conjunctive and the imprisonment must be simple.
- **Auction proceeds (body s. 7(2)):** deposited in a profit-bearing National Bank of Pakistan
  account and held there while the case is pending; `the deposited amount alongwith the
  profit` goes to the accused on acquittal and to the exchequer on conviction.
- **False reporting offence:** `simple imprisonment upto three years and fine equivalent to one
  million Rupees` — again fixed.
- **Clocks:** trial `concluded within thirty days`; appeal to a District and Sessions Judge of
  ICT `within thirty days of the said order`; appeal `disposed of within thirty days`; rules
  `within six months of the commencement`.
- **Informer reward:** `ten percent of the amount released to the government exchequer`.
- **Section-numbering defect in the body of this PDF.** The table of contents lists **17**
  sections. The body prints sections 3 and 4, then **repeats them verbatim as `5.` and `6.`**,
  numbers the next ten sections `7.`–`16.`, and then numbers the last three **`5.`, `6.`, `7.`**
  again. Every section from `Power to auction` to `Action in aid of an officer` therefore
  carries a body number two higher than its contents number, while internal cross-references
  (`section 3`, `section 4`, `The Special Magistrate under section 8`, `details under section
  11`) follow the *contents* numbering. Thus the informer reward is `10.` in the contents and
  `12.` in the body; the appeal is `9.` in the contents and `11.` in the body. Citations below
  give both.
- Drafting: s. 2(d) defines `maximum quantity` as `the quantity of an item that is currently
  available for sale`; the search clause disapplies the Code of Criminal Procedure to search
  and seizure. -/

def covidContentsText : StatutoryText :=
  { act := "COVID-19 (Prevention of Hoarding) Act, 2021 (Act XLVI of 2021)"
    citation := "Table of contents (17 sections)"
    pdfFile := covidPdf
    pdfPage := 1
    verbatim := "1. Short title, extent, application and commencement. 2. Definitions. 3. Offence of hoarding 4. Power to search for and seizure of scheduled article. 5. Power to auction seized Scheduled articles. 6. Cognizance of offence and arrest without warrant 7. Offences by corporations etc. 8. Power to try offences summarily 9. Appeal 10. Reward for informers 11. Information and declarations 12. Offences in respect of false reporting and failure to disclose information 13. Protection of action taken under the Act 14. Action in aid of an officer 15. Power to make rules 16. Act to override other laws 17. Power to amend Schedule" }

def covidTitleAndExtentText : StatutoryText :=
  { act := "COVID-19 (Prevention of Hoarding) Act, 2021 (Act XLVI of 2021)"
    citation := "Title block and Section 1(2)"
    pdfFile := covidPdf
    pdfPage := 2
    verbatim := "THE COVID-19 (PREVENTION OF HOARDING) ACT, 2021 ACT NO. XLVI OF | (2) It extends to the Islamabad Capital Territory." }

/-- Act number as printed in this PDF (`XLVI`). -/
def covidActNumberPrinted : Nat := 46

/-- s. 1(2): the Act extends only to the Islamabad Capital Territory. -/
def covidActExtendsTo (inIslamabadCapitalTerritory : Bool) : Bool := inIslamabadCapitalTerritory

/-- The seventeen section headings, in order. -/
inductive CovidSection where
  | shortTitle | definitions | offenceOfHoarding | searchAndSeizure | auction | cognizance
  | corporations | summaryTrial | appeal | informerReward | informationAndDeclarations
  | falseReporting | protection | actionInAid | rules | overrideOtherLaws | amendSchedule
  deriving DecidableEq, Repr

def covidSectionsInOrder : List CovidSection :=
  [.shortTitle, .definitions, .offenceOfHoarding, .searchAndSeizure, .auction, .cognizance,
   .corporations, .summaryTrial, .appeal, .informerReward, .informationAndDeclarations,
   .falseReporting, .protection, .actionInAid, .rules, .overrideOtherLaws, .amendSchedule]

/-- Section number in the table of contents (page 1). -/
def covidContentsNumber : CovidSection → Nat
  | .shortTitle => 1 | .definitions => 2 | .offenceOfHoarding => 3 | .searchAndSeizure => 4
  | .auction => 5 | .cognizance => 6 | .corporations => 7 | .summaryTrial => 8 | .appeal => 9
  | .informerReward => 10 | .informationAndDeclarations => 11 | .falseReporting => 12
  | .protection => 13 | .actionInAid => 14 | .rules => 15 | .overrideOtherLaws => 16
  | .amendSchedule => 17

/-- Section number printed against the heading in the **body** of this PDF (for the two
duplicated sections, the first printing). -/
def covidBodyNumber : CovidSection → Nat
  | .shortTitle => 1 | .definitions => 2 | .offenceOfHoarding => 3 | .searchAndSeizure => 4
  | .auction => 7 | .cognizance => 8 | .corporations => 9 | .summaryTrial => 10 | .appeal => 11
  | .informerReward => 12 | .informationAndDeclarations => 13 | .falseReporting => 14
  | .protection => 15 | .actionInAid => 16 | .rules => 5 | .overrideOtherLaws => 6
  | .amendSchedule => 7

/-- Every numbered heading in the body, in printed order (pages 2–6), including the verbatim
repetition of the hoarding and search sections as `5.` and `6.`. -/
def covidBodyHeadingNumbers : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 5, 6, 7]

def covidDuplicateSectionsText : StatutoryText :=
  { act := "COVID-19 (Prevention of Hoarding) Act, 2021 (Act XLVI of 2021)"
    citation := "Body: sections printed as 3 and 4, repeated as 5 and 6 (contents ss. 3–4)"
    pdfFile := covidPdf
    pdfPage := 3
    verbatim := "3. Offence of hoarding.-(1) Any dealer who is found to hoard any scheduled article shall be guilty of an offence punishable with simple imprisonment up to three years and fine equivalent to fifty percent of the value ofthe scheduled articles involved in the case. (2) The value of scheduled articles for purposes of sub-section (1) shallbe determined in the manner as may be prescribed. 4. Power to search for and seizure of scheduled article. | 5. Offence of hoarding.-(1) Any dealer who is found to hoard any scheduled article shall be guilty of an offence punishable with simple imprisonment up to three years and fine equivalent to fifty percent of the value ofthe scheduled articles involved in the case. (2) The value of scheduled articles for purposes of sub-section (1) shallbe determined in the manner as may be prescribed. 6. Power to search for and seizure of scheduled article." }

def covidTailNumberingText : StatutoryText :=
  { act := "COVID-19 (Prevention of Hoarding) Act, 2021 (Act XLVI of 2021)"
    citation := "Body: sections printed as 15, 16, then 5, 6, 7 (contents ss. 13–17)"
    pdfFile := covidPdf
    pdfPage := 6
    verbatim := "15. Protection of action taken under the Act. | 16. Action in aid of an officer. | 5. Power to make rules.-Within six months of the commencement of this Act, the Government may, bynotification in the official Gazette, makerulesto carryoutthepurposeofthis Act. 6. Act to override other laws. | 7. Power to amend Schedule." }

/-- **Numbering defect:** the contents list 17 sections but the body prints 19 numbered
headings, with the numbers 5, 6 and 7 each used twice. -/
theorem covid_body_numbering_defect :
    covidSectionsInOrder.length = 17 ∧
    covidSectionsInOrder.map covidContentsNumber = List.range' 1 17 ∧
    covidBodyHeadingNumbers.length = 19 ∧
    (covidBodyHeadingNumbers.filter (· == 5)).length = 2 ∧
    (covidBodyHeadingNumbers.filter (· == 6)).length = 2 ∧
    (covidBodyHeadingNumbers.filter (· == 7)).length = 2 ∧
    covidBodyNumber .auction = covidBodyNumber .amendSchedule := by decide +kernel

/-- **Body number = contents number + 2** for each of the ten sections from the auction power
to action in aid; the last three sections are numbered ten *lower* than in the contents. -/
theorem covid_body_offset_from_contents :
    ([CovidSection.auction, .cognizance, .corporations, .summaryTrial, .appeal, .informerReward,
      .informationAndDeclarations, .falseReporting, .protection, .actionInAid].all
        (fun s => covidBodyNumber s == covidContentsNumber s + 2)) = true ∧
    ([CovidSection.rules, .overrideOtherLaws, .amendSchedule].all
        (fun s => covidBodyNumber s + 10 == covidContentsNumber s)) = true ∧
    covidContentsNumber .informerReward = 10 ∧ covidBodyNumber .informerReward = 12 ∧
    covidContentsNumber .appeal = 9 ∧ covidBodyNumber .appeal = 11 := by decide +kernel

def covidOffenceText : StatutoryText :=
  { act := "COVID-19 (Prevention of Hoarding) Act, 2021 (Act XLVI of 2021)"
    citation := "Section 2(c)–(e) and Section 3(1)"
    pdfFile := covidPdf
    pdfPage := 3
    verbatim := "accumulation of scheduled articles without offering such articles for sale, despite there being a demand by consumers. | means the quantity of an item that is currently available for sale; | means the deputy commissioner of the Islamabad Capital Territory and such other officer as may be authorized by him in this behalf; | (1) Any dealer who is found to hoard any scheduled article shall be guilty of an offence punishable with simple imprisonment up to three years and fine equivalent to fifty percent of the value ofthe scheduled articles involved in the case." }

/-- s. 2(c): hoarding. Where a maximum quantity is prescribed: stocking in excess of it.
Where none is prescribed: stocking or accumulating without offering for sale despite consumer
demand. -/
def covidIsHoarding (prescribedMaximumQuantity : Option Nat) (stockHeld : Nat)
    (offeredForSale consumerDemand : Bool) : Bool :=
  match prescribedMaximumQuantity with
  | some maximum => decide (maximum < stockHeld)
  | none => decide (0 < stockHeld) && !offeredForSale && consumerDemand

/-- Hoarding offence: maximum simple imprisonment (months). -/
def covidHoardingMaxMonths : Nat := years 3

/-- Hoarding offence: the fine is `equivalent to fifty percent of the value` — a fixed amount.
Returned in **paisa** (`value in rupees × 50`), so no rounding is ever needed. -/
def covidHoardingFinePaisa (valueOfArticlesRs : Nat) : Nat := 50 * valueOfArticlesRs

/-- Is a sentence for hoarding within the section? The section is conjunctive and prints the
kind of imprisonment: `simple imprisonment up to three years **and** fine equivalent to fifty
percent of the value`. A lawful sentence therefore carries **both** limbs:

* a positive term (`0 < prisonMonths ≤ 36`) of **simple** imprisonment
  (`isSimpleImprisonment`) — a sentence with no imprisonment, or one of rigorous imprisonment,
  is outside the section; and
* a fine of exactly half the value of the scheduled articles involved (`finePaisa` in paisa).

Granularity: terms are counted in whole months, so `0 < prisonMonths` stands for `some
imprisonment was awarded`; a real term shorter than one month is recorded as `1`, not `0`. -/
def covidHoardingSentenceLawful (valueOfArticlesRs prisonMonths : Nat)
    (isSimpleImprisonment : Bool) (finePaisa : Nat) : Bool :=
  decide (0 < prisonMonths) && decide (prisonMonths ≤ covidHoardingMaxMonths) &&
    isSimpleImprisonment && decide (finePaisa = covidHoardingFinePaisa valueOfArticlesRs)

/-- **s. 2(c) hoarding test:** stock exactly at the prescribed maximum is not hoarding; one unit
over is; without a prescribed maximum, unsold stock is hoarding only if demand exists and it is
not offered for sale. -/
theorem covid_hoarding_definition :
    covidIsHoarding (some 100) 100 false true = false ∧
    covidIsHoarding (some 100) 101 true false = true ∧
    covidIsHoarding none 500 false true = true ∧
    covidIsHoarding none 500 true true = false ∧
    covidIsHoarding none 500 false false = false ∧
    covidIsHoarding none 0 false true = false := by decide +kernel

/-- **Hoarding penalty:** the fine is a fixed half of the value — Rs. 500,000 on Rs. 1,000,000
of goods — and neither a larger nor a smaller fine is within the section; imprisonment is
mandatory, must be simple, and tops out at 36 months: the exact fine with no imprisonment, or
with rigorous imprisonment, is not a lawful sentence. -/
theorem covid_hoarding_penalty :
    covidHoardingFinePaisa 1000000 = 100 * 500000 ∧
    covidHoardingSentenceLawful 1000000 36 true (100 * 500000) = true ∧
    covidHoardingSentenceLawful 1000000 37 true (100 * 500000) = false ∧
    covidHoardingSentenceLawful 1000000 12 true (100 * 500001) = false ∧
    covidHoardingSentenceLawful 1000000 12 true (100 * 499999) = false ∧
    covidHoardingSentenceLawful 1000000 1 true (100 * 500000) = true ∧
    covidHoardingSentenceLawful 1000000 0 true (100 * 500000) = false ∧
    covidHoardingSentenceLawful 1000000 12 false (100 * 500000) = false := by decide +kernel

/-- **The hoarding sentence is conjunctive and the imprisonment is simple:** every sentence
within the section carries a positive term of simple imprisonment not exceeding 36 months
**and** the exact fifty-percent fine. -/
theorem covid_hoarding_sentence_needs_simple_imprisonment_and_fine
    (valueRs prisonMonths : Nat) (isSimple : Bool) (finePaisa : Nat)
    (h : covidHoardingSentenceLawful valueRs prisonMonths isSimple finePaisa = true) :
    0 < prisonMonths ∧ prisonMonths ≤ 36 ∧ isSimple = true ∧
    finePaisa = covidHoardingFinePaisa valueRs :=
  ⟨of_decide_eq_true (band_left (band_left (band_left h))),
   of_decide_eq_true (band_right (band_left (band_left h))),
   band_right (band_left h),
   of_decide_eq_true (band_right h)⟩

/-- **The fine is exactly half the value:** twice the fine equals the value (both in paisa). -/
theorem covid_fine_is_exactly_half_value (valueRs : Nat) :
    2 * covidHoardingFinePaisa valueRs = 100 * valueRs := by
  show 2 * (50 * valueRs) = 100 * valueRs
  rw [← z_mul_assoc 2 50 valueRs]

/-- **The fine determines the value:** two consignments attracting the same fine have the same
value (the court has no discretion over the amount). -/
theorem covid_fine_injective (v1 v2 : Nat)
    (h : covidHoardingFinePaisa v1 = covidHoardingFinePaisa v2) : v1 = v2 := by
  have h2 : 50 * v1 ≤ 50 * v2 := Nat.le_of_eq h
  have h3 : 50 * v2 ≤ 50 * v1 := Nat.le_of_eq h.symm
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left h2 (by decide))
    (Nat.le_of_mul_le_mul_left h3 (by decide))

def covidAuctionAndCognizanceText : StatutoryText :=
  { act := "COVID-19 (Prevention of Hoarding) Act, 2021 (Act XLVI of 2021)"
    citation := "Body ss. 7(2), 8(1)–(2) and 10(1) (contents ss. 5, 6 and 8)"
    pdfFile := covidPdf
    pdfPage := 4
    verbatim := "(a) the accused person whose scheduled articles are auctioned is acquitted of an offence under section 3, the deposited amount alongwith the profit shall be releasedto the said accused; or (b) the accused person whose scheduled articles are auctioned is convicted of an offence under section 3, the deposited amount alongwith the profit shall be released into the government exchequer. | all offences punishable under this Act shall be cognizable and non-bailable. | (2) The Special Magistrate under section 8 shall take cognizance of an offence under this Act, upon written information by the officer. | in a summary manner as provided in sections 262 to 265 of the said Code:" }

def covidAuctionDepositText : StatutoryText :=
  { act := "COVID-19 (Prevention of Hoarding) Act, 2021 (Act XLVI of 2021)"
    citation := "Body s. 7(2) (contents s. 5(2)), opening words"
    pdfFile := covidPdf
    pdfPage := 4
    verbatim := "(2) The proceeds collected under sub-section (1) shall be deposited in aprofit bearing bank account in the National Bank of Pakistan, and if" }

/-- State of the prosecution for the hoarding offence (contents s. 3) of the accused whose
scheduled articles were auctioned. -/
inductive CovidCaseOutcome where
  /-- No acquittal or conviction yet. -/
  | pending
  /-- Acquitted of an offence under (contents) s. 3. -/
  | acquitted
  /-- Convicted of an offence under (contents) s. 3. -/
  | convictedOfS3
  deriving DecidableEq, Repr

/-- Who receives the auction proceeds (with profit) held in the profit-bearing account. -/
inductive CovidProceedsDestination where
  | accused
  | governmentExchequer
  deriving DecidableEq, Repr

/-- Body s. 7(2) (contents s. 5(2)): to whom the deposit **with its profit** is released.

* `pending` → `none`: nothing is released to anyone. The proceeds stay deposited in the
  profit-bearing account in the National Bank of Pakistan until the case is decided; in
  particular they do **not** go back to the accused merely because he has not been convicted.
* `acquitted` → released to the accused.
* `convictedOfS3` → released into the government exchequer. -/
def covidProceedsReleasedTo : CovidCaseOutcome → Option CovidProceedsDestination
  | .pending => none
  | .acquitted => some .accused
  | .convictedOfS3 => some .governmentExchequer

/-- Body s. 7(2): are the proceeds still held in the profit-bearing NBP account? -/
def covidProceedsHeldInNbpAccount (outcome : CovidCaseOutcome) : Bool :=
  (covidProceedsReleasedTo outcome).isNone

/-- Body s. 7(2): amount released on acquittal or conviction — `the deposited amount alongwith
the profit` (in paisa): the auction proceeds plus whatever profit accrued on the account. The
rate and amount of profit are not printed; they are supplied by the caller. -/
def covidAmountReleasedPaisa (depositedPaisa accruedProfitPaisa : Nat) : Nat :=
  depositedPaisa + accruedProfitPaisa

/-- Body s. 8(1) (contents s. 6): offences are cognizable and non-bailable. -/
def covidOffencesCognizable : Bool := true
def covidOffencesBailable : Bool := false

/-- Cross-references printed in the body, resolved under each numbering. Returns the section a
printed number denotes under the contents numbering. -/
def covidResolveByContents (n : Nat) : Option CovidSection :=
  covidSectionsInOrder.find? (fun s => covidContentsNumber s == n)

/-- **Cross-references follow the contents numbering, not the body numbering.** `The Special
Magistrate under section 8` (printed inside the body's own `8.`) denotes the summary-trial
section only under the contents numbering — under the body numbering it would point at the
cognizance section itself; and `details under section 11` in the false-reporting section
denotes `Information and declarations` only under the contents numbering — the body's `11.` is
the appeal section. -/
theorem covid_cross_references_follow_contents :
    covidResolveByContents 8 = some .summaryTrial ∧
    covidBodyNumber .cognizance = 8 ∧
    covidBodyNumber .summaryTrial = 10 ∧
    covidResolveByContents 11 = some .informationAndDeclarations ∧
    covidBodyNumber .appeal = 11 ∧
    covidBodyNumber .informationAndDeclarations = 13 ∧
    covidResolveByContents 3 = some .offenceOfHoarding ∧
    covidResolveByContents 4 = some .searchAndSeizure := by decide +kernel

def covidClocksAndRewardText : StatutoryText :=
  { act := "COVID-19 (Prevention of Hoarding) Act, 2021 (Act XLVI of 2021)"
    citation := "Body ss. 10(3), 11(1)–(2), 12 and 14 (contents ss. 8, 9, 10 and 12)"
    pdfFile := covidPdf
    pdfPage := 5
    verbatim := "(3) The trial under this Act shall be concluded within thirty days. | may file an appeal before a District and Sessions Judge of the Islamabad Capital Territory within thirty days of the said order. (2) An appeal under sub-section (1) shall be disposed of within thirty days. | shall be entitled to an award equivalent to ten percent of the amount released to the government exchequer, in the manner as may be prescribed. | who fails to provide information or gives fake or false information with regard to any of the items or details under section 11" }

def covidFalseReportingPenaltyText : StatutoryText :=
  { act := "COVID-19 (Prevention of Hoarding) Act, 2021 (Act XLVI of 2021)"
    citation := "Body s. 14 (contents s. 12), penalty words; body s. `5` (contents s. 15)"
    pdfFile := covidPdf
    pdfPage := 6
    verbatim := "punishable with simple imprisonment upto three years and fine equivalent to one million Rupees. | Within six months of the commencement of this Act, the Government may" }

/-- Body s. 10(3) (contents s. 8(3)): the trial shall be concluded within thirty days (the
sub-section names no starting event). -/
def covidTrialDays : Nat := 30

/-- Body s. 11(1) (contents s. 9(1)): appeal clock from the order of conviction and sentence. -/
def covidAppealDays : Nat := 30

/-- Body s. 11(2) (contents s. 9(2)): the appeal shall be disposed of within thirty days. -/
def covidAppealDisposalDays : Nat := 30

/-- Appeal to the District and Sessions Judge, ICT: thirty days from the order, extended by any
time excluded under the Limitation Act, 1908 (`excludedDays`: s. 12(2)–(4) copy time only — not
the day of the order, which `orderDay + 30` already excludes, and not s. 4 closure days) where
the s. 29(2) gate is met (`limitationS29GateMet`, supplied by the caller); pass `0` otherwise.
The Act applies no condonation provision. -/
def covidAppealInTime (orderDay appealDay excludedDays : Nat) : Bool :=
  timelyWithExclusions covidAppealDays orderDay appealDay excludedDays

/-- Informer reward: `ten percent of the amount released to the government exchequer`, payable
only where the information results in a conviction **and** a release of funds.
`amountReleasedToExchequerRs` is the whole amount released — the deposited auction proceeds
**together with the accrued profit** (body s. 7(2)(b)), not the proceeds alone. In paisa. -/
def covidInformerRewardPaisa (resultedInConviction : Bool) (amountReleasedToExchequerRs : Nat) :
    Nat :=
  if resultedInConviction then 10 * amountReleasedToExchequerRs else 0

/-- False-reporting offence: simple imprisonment up to three years and a fixed fine. -/
def covidFalseReportingMaxMonths : Nat := years 3
def covidFalseReportingFineRs : Nat := 1000000

/-- Months from commencement within which the rule-making clause is framed. -/
def covidRuleMakingMonths : Nat := 6

/-- **Thirty-day clocks:** day 30 from the conviction order is in time, day 31 is not. `90` is
only the **sum of the three printed constants** (trial, appeal filing, appellate disposal). It
is not a ceiling on the whole process: the trial clock names no starting event (body s.
10(3)); the appeal clock starts at the order of conviction and sentence, not at the end of the
trial clock; the disposal clock names no starting event (body s. 11(2)); and the appeal clock
itself may be extended by Limitation Act exclusions where they apply — a day-31 appeal is in
time with one day of copy time excluded. -/
theorem covid_thirty_day_clocks (orderDay : Nat) :
    covidAppealInTime orderDay (orderDay + 30) 0 = true ∧
    covidAppealInTime orderDay (orderDay + 31) 0 = false ∧
    covidAppealInTime orderDay (orderDay + 31) 1 = true ∧
    covidTrialDays + covidAppealDays + covidAppealDisposalDays = 90 :=
  ⟨withinDays_last_day 30 orderDay, withinDays_day_after 30 orderDay,
   (limitation_s12_trigger_day_already_excluded 30 orderDay).2.2, rfl⟩

/-- **Informer reward is ten percent of what reaches the exchequer:** Rs. 100,000 on a
Rs. 1,000,000 release; nothing on an acquittal (the deposit goes back to the accused) and
nothing where nothing is released. While the case is pending the deposit is released to no
one: it stays in the profit-bearing National Bank of Pakistan account. -/
theorem covid_informer_reward :
    covidInformerRewardPaisa true 1000000 = 100 * 100000 ∧
    covidInformerRewardPaisa false 1000000 = 0 ∧
    covidInformerRewardPaisa true 0 = 0 ∧
    covidProceedsReleasedTo .convictedOfS3 = some .governmentExchequer ∧
    covidProceedsReleasedTo .acquitted = some .accused ∧
    covidProceedsReleasedTo .pending = none ∧
    covidProceedsHeldInNbpAccount .pending = true ∧
    covidProceedsHeldInNbpAccount .acquitted = false ∧
    covidProceedsHeldInNbpAccount .convictedOfS3 = false := by decide +kernel

/-- **Pending is not acquittal:** the proceeds are released to the accused in exactly one case,
acquittal; an undecided case never returns them. -/
theorem covid_proceeds_to_accused_only_on_acquittal (outcome : CovidCaseOutcome) :
    covidProceedsReleasedTo outcome = some .accused ↔ outcome = .acquitted := by
  cases outcome
  · exact ⟨fun h => Option.noConfusion h, fun h => CovidCaseOutcome.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => CovidProceedsDestination.noConfusion (Option.some.inj h),
      fun h => CovidCaseOutcome.noConfusion h⟩

/-- **Reward never exceeds the release:** ten times the reward is exactly the amount released
on conviction, so the exchequer keeps ninety percent. -/
theorem covid_reward_is_one_tenth (amountRs : Nat) :
    10 * covidInformerRewardPaisa true amountRs = 100 * amountRs := by
  show 10 * (10 * amountRs) = 100 * amountRs
  rw [← z_mul_assoc 10 10 amountRs]

/-- **Total monetary exposure of a convicted hoarder** whose seized stock is auctioned for its
assessed value: the exchequer receives the whole proceeds **together with the profit accrued**
on the National Bank of Pakistan account (body s. 7(2)(b)), and a further fifty percent of the
value is payable as fine. In paisa the exposure is `principal + accrued profit + 50% fine` =
`150% of the value + accrued profit`. It is **not** an exhaustive 150%: whenever profit has
accrued the exposure is strictly greater. The informer's reward is one-tenth of the amount
released (proceeds plus profit), not of the fine. -/
theorem covid_convicted_hoarder_exposure (valueRs accruedProfitPaisa : Nat) :
    covidAmountReleasedPaisa (100 * valueRs) accruedProfitPaisa + covidHoardingFinePaisa valueRs =
      150 * valueRs + accruedProfitPaisa ∧
    (0 < accruedProfitPaisa →
      150 * valueRs <
        covidAmountReleasedPaisa (100 * valueRs) accruedProfitPaisa +
          covidHoardingFinePaisa valueRs) := by
  have hEq : covidAmountReleasedPaisa (100 * valueRs) accruedProfitPaisa +
      covidHoardingFinePaisa valueRs = 150 * valueRs + accruedProfitPaisa := by
    show 100 * valueRs + accruedProfitPaisa + 50 * valueRs = 150 * valueRs + accruedProfitPaisa
    rw [Nat.add_assoc, Nat.add_comm accruedProfitPaisa (50 * valueRs), ← Nat.add_assoc,
      ← z_add_mul 100 50 valueRs]
  refine ⟨hEq, fun hPos => ?_⟩
  rw [hEq]
  exact Nat.lt_add_of_pos_right hPos

/-- **Hoarding fine vs. false-reporting fine:** the fixed Rs. 1,000,000 fine for false reporting
exceeds the hoarding fine whenever the hoarded goods are worth less than Rs. 2,000,000; both
offences share the three-year ceiling and both are non-bailable. -/
theorem covid_false_reporting_vs_hoarding :
    covidFalseReportingMaxMonths = covidHoardingMaxMonths ∧
    covidHoardingFinePaisa 1999999 < 100 * covidFalseReportingFineRs ∧
    covidHoardingFinePaisa 2000000 = 100 * covidFalseReportingFineRs ∧
    covidOffencesBailable = false ∧
    covidRuleMakingMonths = 6 := by decide +kernel

def covidScheduleText : StatutoryText :=
  { act := "COVID-19 (Prevention of Hoarding) Act, 2021 (Act XLVI of 2021)"
    citation := "Schedule (first and last rows)"
    pdfFile := covidPdf
    pdfPage := 7
    verbatim := "SCHEDULE (see section 2) | 1 Tea 17 Spices and Vegetables | 16 Gur 32 Isopropyl Alcohol" }

/-- Schedule: number of scheduled articles (two columns of sixteen rows). -/
def covidScheduledArticleCount : Nat := 32

theorem covid_schedule_count : covidScheduledArticleCount = 2 * 16 := rfl


/-! ## 12. Offences in Respect of Banks (Special Courts) Ordinance, 1984 (Ord. IX of 1984)

Verification notes against the official Pakistan Code PDF:
- **s. 1(2):** whole of Pakistan, `and also applies to the business of a bank transacted outside
  Pakistan`.
- **s. 4(1):** scheduled offences `triable exclusively by a Special Court`.
- **s. 5(6) bail restriction:** no bail (by the Special Court `or by any other court`) if there
  appear reasonable grounds for believing the accused guilty of a scheduled offence, and never
  without notice to the prosecution. **s. 5(7):** bail is `fixed having regard to the gravity of
  the charge` (mandatory in every case) and `shall not be less than [*] the said amount` — the
  multiplier that stood before `the said amount` was omitted by Act XVI of 1997 (footnote), so
  the numeric floor as printed is `1×` the amount charged.
- **s. 6(3):** a fine `shall not be less than twice the said amount` found by the Court.
  **s. 6(4):** the Court `shall order the whole or any part of the fine recovered` to be applied
  in compensating the bank.
- **s. 5(2):** no adjournment unless `necessary in the interests of justice` — **no numeric trial
  or adjournment clock is printed** in this Ordinance.
- **s. 10(2):** appeal to the High Court `within thirty days of the passing of the sentence`,
  heard by `a Bench of not less than two Judges`. **s. 10A (2016):** special leave to appeal
  from an acquittal on an application made `with in the thirty days`.
- **ss. 7(2), 8(2):** rigorous imprisonment up to `three years` and `shall also be liable to
  fine` (no sum expressed — PPC s. 63).
- **Second Schedule:** for PPC ss. 409, 467, 468, 473 and 477A the substitution inserts a floor
  and keeps the Code's ceiling; for **ss. 472 and 475** the words `may extend to` become `shall
  not be less than` with **no `nor more than`**, so the Code's ceiling becomes a floor; s. 471
  gets a self-contained `one year .. three years` band.
- s. 12 gives the Ordinance overriding effect over the Code and `any other law`. -/

def bankS1ExtentText : StatutoryText :=
  { act := "Offences in Respect of Banks (Special Courts) Ordinance, 1984 (IX of 1984)"
    citation := "Section 1(2)"
    pdfFile := bankPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan and also applies to the business of a bank transacted outside Pakistan." }

/-- s. 1(2): the Ordinance reaches conduct in Pakistan and the business of a bank transacted
outside Pakistan. -/
def bankOrdinanceApplies (inPakistan businessOfBankTransactedAbroad : Bool) : Bool :=
  inPakistan || businessOfBankTransactedAbroad

def bankS3JudgeText : StatutoryText :=
  { act := "Offences in Respect of Banks (Special Courts) Ordinance, 1984 (IX of 1984)"
    citation := "Section 3(2)–(3)"
    pdfFile := bankPdf
    pdfPage := 3
    verbatim := "(2) A Judge of a Special Court shall be appointed by the Federal Government after consultation with the chief Justice of the High court of the Province in which the Special Court is established and no person shall be appointed a Judge of a Special Court unless he has been a Judge of High Court or is, or has been, a Sessions Judge. (3) A Judge of a Special Court, not being a Sessions Judge, shall be appointed for a term of three years from the date on which he enters upon his office." }

/-- s. 3(2): a Judge of a Special Court must have been a Judge of a High Court, or be or have
been a Sessions Judge, and is appointed after consultation with the Chief Justice of the High
Court of the Province. -/
def bankJudgeAppointmentValid (hasBeenHighCourtJudge isOrHasBeenSessionsJudge
    chiefJusticeConsulted : Bool) : Bool :=
  (hasBeenHighCourtJudge || isOrHasBeenSessionsJudge) && chiefJusticeConsulted

/-- s. 3(3): term, in months, of a Judge `not being a Sessions Judge`; no term is printed for a
Judge who is a serving Sessions Judge. -/
def bankJudgeTermMonths (isServingSessionsJudge : Bool) : Option Nat :=
  if isServingSessionsJudge then none else some (years 3)

/-- **s. 3:** qualification and consultation are both required; the three-year term applies only
to a Judge who is not a Sessions Judge. -/
theorem bank_s3_judge_rules :
    bankJudgeAppointmentValid false false true = false ∧
    bankJudgeAppointmentValid true false false = false ∧
    bankJudgeAppointmentValid true false true = true ∧
    bankJudgeAppointmentValid false true true = true ∧
    bankJudgeTermMonths false = some 36 ∧
    bankJudgeTermMonths true = none := by decide +kernel

def bankS4ExclusiveText : StatutoryText :=
  { act := "Offences in Respect of Banks (Special Courts) Ordinance, 1984 (IX of 1984)"
    citation := "Sections 4(1), 4(7) and 5(2)"
    pdfFile := bankPdf
    pdfPage := 4
    verbatim := "4. Scheduled offence to be tried by Special Court. (1) Notwithstanding anything contained in the Code, the scheduled offences shall be triable exclusively by a Special Court. | (7) In cases transferred to a Special Court by virtue of sub-section (3) or sub-section (4), any bail granted to an accused person by the court which tried the case before the transfer shall stand cancelled. | (2) A Special Court shall not adjourn any trial for any purpose unless such adjournment is, in its opinion, necessary in the interests of justice." }

def bankFirstScheduleText : StatutoryText :=
  { act := "Offences in Respect of Banks (Special Courts) Ordinance, 1984 (IX of 1984)"
    citation := "First Schedule"
    pdfFile := bankPdf
    pdfPage := 7
    verbatim := "FIRST SCHEDULE See Section 2 (d) (a) Any offence punishable under any of the following sections of the Pakistan Penal Code (Act XLV of 1860), namely: sections 201, 204, 217, 218, 380, 403, 406, 408, 409 419, 420, 467, 468, 471, 472, 473, 475 and 477A; (aa) Any offence punishable under section 27 of the Regional Development Finance Corporation Ordinance, 1985 (XXXII of 1985) (b) Any offence punishable under this Ordinance; * (bb) Offences punishable under Section 5 of the Prevention of Corruption Act, 1947 (II of 1947); and (c) Any attempt or conspiracy to commit, or any abetment of, any of the aforesaid offences." }

/-- Pakistan Penal Code sections named in the Schedules. -/
inductive BankPpcSection where
  | s201 | s204 | s217 | s218 | s380 | s403 | s406 | s408 | s409 | s419 | s420
  | s467 | s468 | s471 | s472 | s473 | s475 | s477A
  deriving DecidableEq, Repr

/-- First Schedule, clause (a): the eighteen PPC sections. -/
def bankFirstSchedulePpcSections : List BankPpcSection :=
  [.s201, .s204, .s217, .s218, .s380, .s403, .s406, .s408, .s409, .s419, .s420,
   .s467, .s468, .s471, .s472, .s473, .s475, .s477A]

/-- s. 2(d) + s. 4(1): a First-Schedule offence is a `scheduled offence` — and so triable
exclusively by a Special Court — only if alleged to have been committed in respect of, or in
connection with the business of, a bank. -/
def bankTriableExclusivelyBySpecialCourt (inFirstSchedule inRespectOfBankBusiness : Bool) : Bool :=
  inFirstSchedule && inRespectOfBankBusiness

/-- s. 4(7): bail granted by the former court stands cancelled when the case is transferred. -/
def bankBailSurvivesTransfer : Bool := false

/-- s. 5(2): an adjournment is permissible only if, in the Special Court's opinion, it is
necessary in the interests of justice. No maximum number or length is printed. -/
def bankAdjournmentPermissible (necessaryInInterestsOfJustice : Bool) : Bool :=
  necessaryInInterestsOfJustice

/-- **First Schedule & s. 4:** eighteen PPC sections; a scheduled section unconnected with a
bank's business is outside the Special Court's exclusive jurisdiction; prior bail does not
survive a transfer. -/
theorem bank_jurisdiction_rules :
    bankFirstSchedulePpcSections.length = 18 ∧
    bankTriableExclusivelyBySpecialCourt true false = false ∧
    bankTriableExclusivelyBySpecialCourt false true = false ∧
    bankTriableExclusivelyBySpecialCourt true true = true ∧
    bankBailSurvivesTransfer = false ∧
    bankAdjournmentPermissible false = false := by decide +kernel

def bankS5BailText : StatutoryText :=
  { act := "Offences in Respect of Banks (Special Courts) Ordinance, 1984 (IX of 1984)"
    citation := "Sections 5(6)–(7), 6(3)–(4) and 7(2)"
    pdfFile := bankPdf
    pdfPage := 5
    verbatim := "(6) An accused person shall not be released on bail by a Special Court, or by any other court, if there appear reasonable grounds for believing that he has been guilty of a scheduled offence; nor shall an accused person be so released unless the prosecution has been given notice to show cause why he should not be so released. (7) Where an accused person is released on bail, the amount of bail shall be fixed having regard to the gravity of the charge against such person and, where the charge specifies any amount in respect of which the offence is alleged to have been committed, shall not be less than * the said amount. | (3) Where a Special Court passes a sentence of fine, whether in addition to any other punishment or not, the amount of such fine shall be fixed by it having regard to the gravity of the offence for which the accused person is convicted and, where the Special Court finds the offence to have been committed in respect of a specified amount, shall not be less than twice the said amount. (4) Where a Special Court passes a sentence of fine, the Court shall order the whole or any part of the fine recovered to be applied in the payment to the bank in respect of which the offence was committed of compensation for the loss caused to it by the offence. | (2) Any person who transfers, or creates a charge on, any property in contravention of sub-section (1) shall be punishable with rigorous imprisonment for a term which may extend to three years and shall also be liable to fine." }

/-- s. 5(6): bail may not be granted (by any court) if there appear reasonable grounds for
believing the accused guilty of a scheduled offence, nor unless the prosecution has been given
notice to show cause. -/
def bankBailPermissible (reasonableGroundsForBelievingGuilty prosecutionGivenNotice : Bool) : Bool :=
  !reasonableGroundsForBelievingGuilty && prosecutionGivenNotice

/-- s. 5(7) as printed (multiplier omitted in 1997) — **numeric floor only**: where the charge
specifies an amount, bail `shall not be less than ... the said amount`. This is one of two
independent requirements in the sub-section and does not by itself show that a bail amount is
lawful: the amount must in **every** case `be fixed having regard to the gravity of the charge`.
That gravity assessment is a mandatory judicial evaluation, not computed here; it is the only
constraint where the charge specifies no amount (the `none` case below returns `true` because
no numeric floor exists, not because any sum is lawful), and it may require more than the floor
where an amount is specified. See `bankBailAmountLawful`. -/
def bankBailMeetsNumericFloor (chargedAmountRs : Option Nat) (bailRs : Nat) : Bool :=
  match chargedAmountRs with
  | some amount => decide (amount ≤ bailRs)
  | none => true

/-- s. 5(7), both limbs: the bail amount is lawful only if the court fixed it having regard to
the gravity of the charge (`fixedHavingRegardToGravity`, supplied by the caller) **and** it
meets the numeric floor where the charge specifies an amount. -/
def bankBailAmountLawful (chargedAmountRs : Option Nat) (bailRs : Nat)
    (fixedHavingRegardToGravity : Bool) : Bool :=
  fixedHavingRegardToGravity && bankBailMeetsNumericFloor chargedAmountRs bailRs

/-- s. 6(3): multiplier of the amount found by the Court below which a fine may not fall. -/
def bankFineFloorMultiplier : Nat := 2

/-- s. 6(3): minimum fine where the Court finds the offence committed in respect of a specified
amount. -/
def bankMinFine (amountFoundRs : Nat) : Nat := bankFineFloorMultiplier * amountFoundRs

/-- s. 6(3): does a fine meet the statutory floor? The floor arises only where the Court
*passes a sentence of fine* and finds a specified amount. -/
def bankFineMeetsFloor (amountFoundRs : Option Nat) (fineRs : Nat) : Bool :=
  match amountFoundRs with
  | some amount => decide (bankMinFine amount ≤ fineRs)
  | none => true

/-- s. 6(4): compensation to the bank is ordered out of `the whole or any part of the fine
recovered`, so it can never exceed the fine actually recovered. -/
def bankCompensationWithinFine (fineRecoveredRs compensationRs : Nat) : Bool :=
  decide (compensationRs ≤ fineRecoveredRs)

/-- **s. 5(6):** bail is impossible once reasonable grounds of guilt appear, whatever else is
shown, and impossible without notice to the prosecution. -/
theorem bank_s5_bail_restriction (notice : Bool) :
    bankBailPermissible true notice = false ∧
    bankBailPermissible false false = false ∧
    bankBailPermissible false true = true :=
  ⟨rfl, rfl, rfl⟩

/-- **s. 5(7) & s. 6(3) boundaries:** on Rs. 1,000,000, bail of Rs. 999,999 is below the numeric
floor and Rs. 1,000,000 meets it; meeting the floor is not enough without the mandatory
gravity assessment, which is also the sole (and still mandatory) test where no amount is
specified; a fine of Rs. 1,999,999 is too low and Rs. 2,000,000 suffices; a fine merely equal
to the amount (simple restitution) is below the floor. -/
theorem bank_bail_and_fine_floors :
    bankBailMeetsNumericFloor (some 1000000) 999999 = false ∧
    bankBailMeetsNumericFloor (some 1000000) 1000000 = true ∧
    bankBailMeetsNumericFloor none 0 = true ∧
    bankBailAmountLawful (some 1000000) 1000000 true = true ∧
    bankBailAmountLawful (some 1000000) 1000000 false = false ∧
    bankBailAmountLawful none 0 false = false ∧
    bankBailAmountLawful none 0 true = true ∧
    bankFineMeetsFloor (some 1000000) 1999999 = false ∧
    bankFineMeetsFloor (some 1000000) 2000000 = true ∧
    bankFineMeetsFloor (some 1000000) 1000000 = false ∧
    bankFineMeetsFloor none 0 = true := by decide +kernel

/-- **The fine floor is exactly twice the bail floor:** any fine meeting s. 6(3) would also
satisfy the s. 5(7) numeric bail floor for the same amount, and the minimum fine is `amount +
amount`. -/
theorem bank_fine_floor_is_twice_bail_floor (amountRs fineRs : Nat)
    (h : bankFineMeetsFloor (some amountRs) fineRs = true) :
    bankBailMeetsNumericFloor (some amountRs) fineRs = true ∧
    bankMinFine amountRs = amountRs + amountRs := by
  have h2 : 2 * amountRs ≤ fineRs := of_decide_eq_true h
  have h3 : 2 * amountRs = amountRs + amountRs := z_two_mul amountRs
  refine ⟨decide_eq_true ?_, h3⟩
  rw [h3] at h2
  exact Nat.le_trans (Nat.le_add_right amountRs amountRs) h2

/-- **s. 6(3)–(4): the minimum fine is twice the *specified* amount — not a guarantee of full
restitution.** If the minimum fine is recovered in full, compensation equal to the whole
amount the Court found the offence to have been `committed in respect of` is within the fine
recovered, and an equal sum remains; no compensation order can exceed what is recovered.

That is all this proves. s. 6(4) compensates `the loss caused to [the bank] by the offence`,
which is a different quantity from the specified amount: where the bank's actual loss exceeds
twice the specified amount, the minimum fine — even fully recovered — does not cover the loss
(`bank_minimum_fine_may_not_cover_actual_loss`). And the order reaches only `the fine
recovered`, which may be less than the fine imposed. -/
theorem bank_compensation_within_minimum_fine (amountRs : Nat) :
    bankCompensationWithinFine (bankMinFine amountRs) amountRs = true ∧
    bankMinFine amountRs - amountRs = amountRs ∧
    bankCompensationWithinFine 0 (amountRs + 1) = false := by
  have h3 : bankMinFine amountRs = amountRs + amountRs := z_two_mul amountRs
  refine ⟨decide_eq_true ?_, ?_, decide_eq_false (Nat.not_succ_le_zero amountRs)⟩
  · rw [h3]; exact Nat.le_add_right amountRs amountRs
  · rw [h3]
    exact z_add_left_cancel (Nat.add_comm amountRs (amountRs + amountRs - amountRs) ▸
      z_sub_add_cancel (Nat.le_add_right amountRs amountRs))

/-- s. 6(4): does the fine recovered cover the bank's actual loss caused by the offence
(`actualLossRs`, found by the Court; distinct from the amount specified for s. 6(3))? -/
def bankLossCoveredByFineRecovered (fineRecoveredRs actualLossRs : Nat) : Bool :=
  decide (actualLossRs ≤ fineRecoveredRs)

/-- **s. 6(3)–(4): the minimum fine does not guarantee full restitution.** Whenever the bank's
actual loss exceeds twice the specified amount, the minimum fine — even recovered in full —
falls short of the loss; e.g. a specified amount of Rs. 1,000,000 yields a minimum fine of
Rs. 2,000,000, which does not cover a loss of Rs. 2,000,001. And a fine imposed but only partly
recovered covers correspondingly less. -/
theorem bank_minimum_fine_may_not_cover_actual_loss (amountRs actualLossRs : Nat)
    (h : bankMinFine amountRs < actualLossRs) :
    bankLossCoveredByFineRecovered (bankMinFine amountRs) actualLossRs = false ∧
    bankLossCoveredByFineRecovered (bankMinFine 1000000) 2000000 = true ∧
    bankLossCoveredByFineRecovered (bankMinFine 1000000) 2000001 = false ∧
    bankLossCoveredByFineRecovered 500000 1000000 = false :=
  ⟨decide_eq_false (Nat.not_le_of_gt h), by decide +kernel, by decide +kernel,
   by decide +kernel⟩

def bankS8AndAppealText : StatutoryText :=
  { act := "Offences in Respect of Banks (Special Courts) Ordinance, 1984 (IX of 1984)"
    citation := "Sections 8(2), 10(2), 10A and 12"
    pdfFile := bankPdf
    pdfPage := 6
    verbatim := "(2) Whoever contravenes the provisions of sub-section (1) shall be punishable with rigorous imprisonment for a term which may extend to three years, and shall also be liable to fine. | (2) An appeal under sub-section (1) shall be preferred to the High Court within thirty days of the passing of the sentence and shall be heard and decided by a Bench of not less than two Judges of the High Court. | 10A. Appeal in case of Acquittal. If an order of acquittal is passed by the Special Court in any case, the High Court may, on an application made with in the thirty days by an aggrieved party in this behalf, grant special leave to appeal from the order of acquittal, whereupon the aggrieved party may present such an appeal to the High Court. | 12. Ordinance to override other laws. The provisions of this Ordinance shall have effect notwithstanding anything contained in the Code or in any other law for the time being in force." }

/-- s. 7(2): transferring or charging property without the Special Court's permission. -/
def bankS7TransferPenalty : Penalty :=
  { maxMonths := years 3, imprisonmentKind := .rigorous, fineCap := none, mode := .alsoLiableToFine }

/-- s. 8(2): leaving Pakistan, or employing the accused, without permission. -/
def bankS8DepartureOrEmploymentPenalty : Penalty :=
  { maxMonths := years 3, imprisonmentKind := .rigorous, fineCap := none, mode := .alsoLiableToFine }

/-- **ss. 7(2), 8(2):** identical bands — rigorous imprisonment up to 36 months, with a fine
that cannot stand alone and has no expressed ceiling (so PPC s. 63 governs its amount). -/
theorem bank_s7_s8_penalties (rupees : Nat) :
    bankS7TransferPenalty = bankS8DepartureOrEmploymentPenalty ∧
    bankS7TransferPenalty.termWithinBand 36 = true ∧
    bankS7TransferPenalty.termWithinBand 37 = false ∧
    bankS7TransferPenalty.fineAloneLawful = false ∧
    bankS7TransferPenalty.imprisonmentKind = .rigorous ∧
    bankS7TransferPenalty.fineCeilingUnexpressed = true ∧
    bankS7TransferPenalty.fineLawful rupees false = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, ppc63_excessive_fine_never_lawful _ rfl rupees⟩

/-- s. 10(2): appeal clock from the passing of the sentence (days). -/
def bankAppealDays : Nat := 30

/-- s. 10(2): minimum strength of the High Court Bench hearing the appeal. -/
def bankMinAppealBenchJudges : Nat := 2

/-- s. 10A: days for an aggrieved party's application for special leave to appeal from an
acquittal (printed as `with in the thirty days`; the section names no starting event and it is
measured here from the order of acquittal). -/
def bankAcquittalLeaveDays : Nat := 30

/-- s. 10(2): the appeal is in time if preferred within thirty days of the passing of the
sentence. `excludedDays` is time excluded under Limitation Act s. 12(2)–(4) (copy time) so far
as s. 29(2) applies it to this special-law period (`limitationS29GateMet`); it must not
include the day the sentence was passed (already excluded by `sentenceDay + 30`) or s. 4
closure days (`limitationS4EffectiveLastDay`). Pass `0` for the bare text of s. 10(2) (the
Ordinance applies no condonation provision, and s. 12 gives it overriding effect). -/
def bankAppealInTime (sentenceDay appealDay excludedDays : Nat) : Bool :=
  timelyWithExclusions bankAppealDays sentenceDay appealDay excludedDays

/-- s. 10(2): the appeal must be heard and decided by a Bench of at least two Judges. -/
def bankAppealBenchValid (judges : Nat) : Bool := decide (bankMinAppealBenchJudges ≤ judges)

/-- s. 10A, **raw statutory clock only**: application for special leave against an acquittal
made within thirty days of the order of acquittal, with no Limitation Act overlay. Whether
the day-30 boundary moves in a given case is a separate Limitation Act analysis that this
predicate does not perform: s. 29(2) (if its different-period gate is met for this application)
brings in s. 12 — exclusion of the time requisite for obtaining a copy of the order, for `an
application for leave to appeal` — and s. 4 (Court closed on the last day), while s. 5
condonation is not applied by the Ordinance. For the s. 12 overlay use
`bankAcquittalLeaveApplicationInTimeWithExclusions`. -/
def bankAcquittalLeaveApplicationInTime (acquittalDay applicationDay : Nat) : Bool :=
  withinDays bankAcquittalLeaveDays acquittalDay applicationDay

/-- s. 10A with the Limitation Act s. 12(2) overlay (available only where the s. 29(2) gate is
met; `excludedDays` is copy time only, as in `timelyWithExclusions`). No condonation. -/
def bankAcquittalLeaveApplicationInTimeWithExclusions (acquittalDay applicationDay
    excludedDays : Nat) : Bool :=
  timelyWithExclusions bankAcquittalLeaveDays acquittalDay applicationDay excludedDays

/-- **s. 10(2) & s. 10A clocks and Bench:** day 30 in, day 31 out, for both the convict's appeal
and the raw acquittal leave clock; with nothing excluded the s. 10A overlay is the raw clock,
and one day of excluded copy time admits a day-31 application; a single Judge cannot hear the
appeal. -/
theorem bank_appeal_clock_and_bench (day : Nat) :
    bankAppealInTime day (day + 30) 0 = true ∧
    bankAppealInTime day (day + 31) 0 = false ∧
    bankAcquittalLeaveApplicationInTime day (day + 30) = true ∧
    bankAcquittalLeaveApplicationInTime day (day + 31) = false ∧
    (∀ applicationDay, bankAcquittalLeaveApplicationInTimeWithExclusions day applicationDay 0 =
      bankAcquittalLeaveApplicationInTime day applicationDay) ∧
    bankAcquittalLeaveApplicationInTimeWithExclusions day (day + 31) 1 = true ∧
    bankAppealBenchValid 1 = false ∧
    bankAppealBenchValid 2 = true :=
  ⟨withinDays_last_day 30 day, withinDays_day_after 30 day,
   withinDays_last_day 30 day, withinDays_day_after 30 day, fun _ => rfl,
   (limitation_s12_trigger_day_already_excluded 30 day).2.2, rfl, rfl⟩

/-- An appeal filed before the sentence is passed is never in time, whatever is excluded. -/
theorem bank_appeal_not_before_sentence (sentenceDay appealDay excluded : Nat)
    (h : appealDay < sentenceDay) : bankAppealInTime sentenceDay appealDay excluded = false := by
  dsimp only [bankAppealInTime, timelyWithExclusions]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

def bankSecondScheduleText : StatutoryText :=
  { act := "Offences in Respect of Banks (Special Courts) Ordinance, 1984 (IX of 1984)"
    citation := "Second Schedule (see section 6(2))"
    pdfFile := bankPdf
    pdfPage := 8
    verbatim := "1. 409 For the words “may extend to” the words “shall not be less than seven years nor more than” shall be substituted. 2. 467 For the words “may extend to” the words “shall not be less than seven years nor more than” shall be substituted. 3. 468 For the words “may extend to” the words “shall not be less than four years nor more than” shall be substituted. 4. 471 For the words “in the same manner as if he had forged such document” the words and comma “with imprisonment of either description for a term which shall not be less than one year nor more than three years, and shall also be liable to fine” shall be substituted. 5. 472 For the words “may extend to” the words “shall not be less than” shall be substituted. 6. 473 For the words “may extend to” the words “shall not be less than four years nor more than” shall be substituted. 7. 475 For the words “may extend to” the words “shall not be less than” shall be substituted. 8. 477A For the words “may extend to” the words “shall not be less than five years nor more than” shall be substituted." }

def ppcS409Text : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (Act XLV of 1860)"
    citation := "Section 409 (punishment words)"
    pdfFile := ppcPdf
    pdfPage := 145
    verbatim := "or with imprisonment of either description for a term which may extend to ten years, and shall also be liable to fine. Of the Receiving of Stolen Property" }

def ppcS468To473Text : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (Act XLV of 1860)"
    citation := "Sections 468, 471, 472 and 473 (punishment words)"
    pdfFile := ppcPdf
    pdfPage := 165
    verbatim := "468. Forgery for purpose of cheating. Whoever commits forgery, intending that the document forged shall be used for the purpose of cheating, shall be punished with imprisonment of either description for a term which may extend to seven years, and shall also be liable to fine. | 471. Using as genuine a forged document. Whoever fraudulently or dishonestly uses as genuine any document which he knows or has reason to believe to be a forged document, shall be punished in the same manner as if he had forged such document. | or with imprisonment of either description for a term which may extend to seven years, and shall also be liable to fine. 473. Making or possessing counterfeit seal, etc., with intent to commit forgery punishable otherwise. Whoever makes or counterfeits any seal, plate or other instrument for making an impression, intending that the same shall be used for the purpose of committing any forgery which would be punishable under any section of this chapter other than section 467, or, with such intent, has in his possession any such seal, plate or other instrument, knowing the same to be counterfeit, shall be punished with imprisonment of either description for a term which may extend to seven years, and shall also be liable to fine." }

def ppcS477AText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (Act XLV of 1860)"
    citation := "Section 477A (punishment words)"
    pdfFile := ppcPdf
    pdfPage := 166
    verbatim := "shall be punished with imprisonment of either description for a term which may extend to seven years, or with fine, or with both. Explanation." }

/-- The three shapes of modification the Second Schedule makes to the Code's sentencing words. -/
inductive BankModification where
  /-- `may extend to` → `shall not be less than N years nor more than`: a floor is inserted and
  the Code's own ceiling is kept. -/
  | floorKeepingCeiling (floorYears : Nat)
  /-- `may extend to` → `shall not be less than`: the Code's ceiling becomes the floor and no
  determinate ceiling remains. -/
  | ceilingBecomesFloor
  /-- A self-contained band replaces the Code's words (s. 471). -/
  | fixedBand (minYears maxYears : Nat)
  deriving DecidableEq, Repr

/-- Second Schedule, entries 1–8. Sections not listed are unmodified (`none`). -/
def bankSecondSchedule : BankPpcSection → Option BankModification
  | .s409 => some (.floorKeepingCeiling 7)
  | .s467 => some (.floorKeepingCeiling 7)
  | .s468 => some (.floorKeepingCeiling 4)
  | .s471 => some (.fixedBand 1 3)
  | .s472 => some .ceilingBecomesFloor
  | .s473 => some (.floorKeepingCeiling 4)
  | .s475 => some .ceilingBecomesFloor
  | .s477A => some (.floorKeepingCeiling 5)
  | _ => none

/-- A band of determinate imprisonment in years; `maxYears = none` means no determinate ceiling
is left by the modified words. -/
structure BankTermBand where
  minYears : Nat
  maxYears : Option Nat
  deriving DecidableEq, Repr

/-- s. 6(2): the modified band, given the number of years printed after `may extend to` in the
Code section (`ppcMaxYears`, supplied from the Code). -/
def bankModifiedBand (modification : BankModification) (ppcMaxYears : Nat) : BankTermBand :=
  match modification with
  | .floorKeepingCeiling floorYears => ⟨floorYears, some ppcMaxYears⟩
  | .ceilingBecomesFloor => ⟨ppcMaxYears, none⟩
  | .fixedBand minYears maxYears => ⟨minYears, some maxYears⟩

def BankTermBand.admits (band : BankTermBand) (termYears : Nat) : Bool :=
  decide (band.minYears ≤ termYears) &&
    match band.maxYears with
    | none => true
    | some maximum => decide (termYears ≤ maximum)

/-- Years printed after `may extend to` in the Code sections quoted above (PPC ss. 409, 468,
472, 473, 477A). -/
def ppcS409MaxYears : Nat := 10
def ppcS468MaxYears : Nat := 7
def ppcS472MaxYears : Nat := 7
def ppcS473MaxYears : Nat := 7
def ppcS477AMaxYears : Nat := 7

/-- **Second Schedule coverage:** eight of the eighteen First-Schedule PPC sections are
modified, and every modified section is itself a First-Schedule section. -/
theorem bank_second_schedule_coverage :
    (bankFirstSchedulePpcSections.filter (fun s => (bankSecondSchedule s).isSome)).length = 8 ∧
    (bankFirstSchedulePpcSections.filter (fun s => (bankSecondSchedule s).isNone)).length = 10 ∧
    bankSecondSchedule .s420 = none ∧
    bankSecondSchedule .s406 = none := by decide +kernel

/-- **Modified bands for bank offences (determinate terms):** s. 409 `7..10` years; s. 468 and
s. 473 `4..7`; s. 477A `5..7`; s. 471 `1..3`. -/
theorem bank_second_schedule_bands :
    bankModifiedBand (.floorKeepingCeiling 7) ppcS409MaxYears = ⟨7, some 10⟩ ∧
    (bankModifiedBand (.floorKeepingCeiling 7) ppcS409MaxYears).admits 6 = false ∧
    (bankModifiedBand (.floorKeepingCeiling 7) ppcS409MaxYears).admits 7 = true ∧
    (bankModifiedBand (.floorKeepingCeiling 7) ppcS409MaxYears).admits 10 = true ∧
    (bankModifiedBand (.floorKeepingCeiling 7) ppcS409MaxYears).admits 11 = false ∧
    bankModifiedBand (.floorKeepingCeiling 4) ppcS468MaxYears = ⟨4, some 7⟩ ∧
    bankModifiedBand (.floorKeepingCeiling 4) ppcS473MaxYears = ⟨4, some 7⟩ ∧
    bankModifiedBand (.floorKeepingCeiling 5) ppcS477AMaxYears = ⟨5, some 7⟩ ∧
    bankModifiedBand (.fixedBand 1 3) 0 = ⟨1, some 3⟩ ∧
    (bankModifiedBand (.fixedBand 1 3) 0).admits 0 = false ∧
    (bankModifiedBand (.fixedBand 1 3) 0).admits 3 = true ∧
    (bankModifiedBand (.fixedBand 1 3) 0).admits 4 = false := by decide +kernel

/-- **Second Schedule entries 5 and 7 (ss. 472, 475): the ceiling becomes the floor.** Whatever
number of years the Code prints after `may extend to`, the substituted words admit a
determinate term exactly when it is *at least* that number — every term the unmodified Code
allowed short of its maximum is now excluded, and no determinate maximum remains. -/
theorem bank_s472_s475_ceiling_becomes_floor (ppcMaxYears termYears : Nat) :
    bankSecondSchedule .s472 = some .ceilingBecomesFloor ∧
    bankSecondSchedule .s475 = some .ceilingBecomesFloor ∧
    (bankModifiedBand .ceilingBecomesFloor ppcMaxYears).admits termYears =
      decide (ppcMaxYears ≤ termYears) ∧
    (bankModifiedBand .ceilingBecomesFloor ppcMaxYears).maxYears = none :=
  ⟨rfl, rfl, Bool.and_true _, rfl⟩

/-- **s. 472 vs. s. 473 after modification:** for the seven-year maxima the Code prints for
both, the s. 473 band is `4..7` while the s. 472 band starts at seven and has no determinate
top: six years is lawful under s. 473 but not s. 472, and eight years the reverse. -/
theorem bank_s472_vs_s473 :
    (bankModifiedBand .ceilingBecomesFloor ppcS472MaxYears).admits 6 = false ∧
    (bankModifiedBand .ceilingBecomesFloor ppcS472MaxYears).admits 7 = true ∧
    (bankModifiedBand .ceilingBecomesFloor ppcS472MaxYears).admits 8 = true ∧
    (bankModifiedBand (.floorKeepingCeiling 4) ppcS473MaxYears).admits 6 = true ∧
    (bankModifiedBand (.floorKeepingCeiling 4) ppcS473MaxYears).admits 8 = false := by
  decide +kernel

/-- **s. 471 decoupled from the forgery it uses:** the Code punishes the user of a forged
document `in the same manner as if he had forged` it; the Second Schedule replaces that with a
flat `1..3` years, so in a bank case the user's *maximum* (3) is below the forger's *minimum*
under modified s. 468 (4) and modified s. 467 (7). -/
theorem bank_s471_user_below_forger_minimum (ppcMax467 : Nat) :
    (bankModifiedBand (.fixedBand 1 3) 0).maxYears = some 3 ∧
    3 < (bankModifiedBand (.floorKeepingCeiling 4) ppcS468MaxYears).minYears ∧
    3 < (bankModifiedBand (.floorKeepingCeiling 7) ppcMax467).minYears :=
  ⟨rfl, (by decide : (3 : Nat) < 4), (by decide : (3 : Nat) < 7)⟩

/-- How the Code's own sentencing clause for s. 477A joins imprisonment and fine (quoted
above): `or with fine, or with both`. The Second Schedule changes only the words `may extend
to`. -/
def bankS477AModeAfterModification : PenaltyMode := .orBoth

/-- **s. 477A: the five-year floor binds only if imprisonment is imposed.** The substitution
leaves `or with fine, or with both` untouched, so a fine alone remains within the modified
section — but that fine is then caught by the s. 6(3) floor of twice the amount found. -/
theorem bank_s477A_floor_avoidable_but_fine_doubled :
    (bankModifiedBand (.floorKeepingCeiling 5) ppcS477AMaxYears).minYears = 5 ∧
    (({ mode := bankS477AModeAfterModification } : Penalty).fineAloneLawful) = true ∧
    bankFineMeetsFloor (some 500000) 999999 = false ∧
    bankFineMeetsFloor (some 500000) 1000000 = true := by decide +kernel

def bankS9PresumptionText : StatutoryText :=
  { act := "Offences in Respect of Banks (Special Courts) Ordinance, 1984 (IX of 1984)"
    citation := "Section 9"
    pdfFile := bankPdf
    pdfPage := 6
    verbatim := "9. Burden of proof. In any trial under this Ordinance, the fact that the accused person, or any of his relatives or any other person on his behalf, is in possession, for which the accused person cannot satisfactorily account, of pecuniary resources or property disproportionate to his known sources of income may be proved and on such proof the Special Court shall presume, unless the contrary is proved, that the accused person is guilty of a scheduled offence; and his conviction therefor shall not be invalid by reason only that it is based solely on such presumption." }

/-- s. 9: the Special Court `shall presume` guilt of a scheduled offence, unless the contrary is
proved, once it is proved that the accused (or a relative or other person on his behalf)
possesses pecuniary resources or property disproportionate to his known sources of income for
which he cannot satisfactorily account. -/
def bankGuiltPresumed (disproportionateAssetsProved satisfactorilyAccountedFor
    contraryProved : Bool) : Bool :=
  disproportionateAssetsProved && !satisfactorilyAccountedFor && !contraryProved

/-- **s. 9:** the presumption is rebuttable both by a satisfactory account and by proof of the
contrary, and never arises without proof of disproportionate assets. -/
theorem bank_s9_presumption :
    bankGuiltPresumed true false false = true ∧
    bankGuiltPresumed true true false = false ∧
    bankGuiltPresumed true false true = false ∧
    bankGuiltPresumed false false false = false := by decide +kernel


end Statutes.LabourWelfareAndConsumerProtection
