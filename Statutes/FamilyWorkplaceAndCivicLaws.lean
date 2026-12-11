import Statutes.Source

/-! # Family Courts, Workplace-Harassment Protection, Telegraph, Cantonments Pure Food, Civil Registration, Hotels, Surveying & Mapping, Estate Administration, Cantonment House-Accommodation, and Sacked-Employee Re-instatement Statutes

Exact, zero-axiom formalization of statutory court disposal and appeal clocks, workplace-harassment
inquiry / Ombudsperson timelines and penalties, telegraph / food / hotel / mapping penalty ceilings,
registration and requisition clocks, estate-administration thresholds, and employee re-instatement
rules across ten federal statutes, verified directly against the official primary-source PDFs in
`src-data/pdfs/`. Six further enactments that operate on these ten are quoted where they bite: the
Abolition of the Punishment of Whipping Act, 1996 (on the whipping limb of the Pure Food Act), the
Federal Ombudsmen Institutional Reforms Act, 2013 (on the Federal Ombudsperson under the Harassment
Act), the Limitation Act, 1908 (ss. 4 and 12, applied by s. 34A of the House-Accommodation Act), the
General Clauses Act, 1897 (s. 25) with the Pakistan Penal Code (s. 63) (on fines with no stated
amount), and the Dissolution of Muslim Marriages Act, 1939 (s. 5, on dower). The ten statutes are:

1. **Family Courts Act, 1964 (W.P. Act XXXV of 1964, PDF updated till 17.1.2025)** — appearance date
   ≤ 30 days and suit notice ≤ 3 days from presentation of the plaint (s. 8), ex-parte set-aside within
   30 days of *service of the notice* of the decree, itself dispatched ≤ 3 days after the decree
   (s. 9(6)–(8)), khula proviso (s. 10(4): decree forthwith, Haq Mehr *received* restored in full),
   3-day witness-summons request (s. 11(2)), post-trial reconciliation ≤ 15 days (s. 12(1)), 6-month
   disposal with High Court direction thereafter (s. 12A), decretal payment time ≤ 30 days (s. 13(3)),
   appellate forum split and appeal bars (s. 14: dissolution except DMMA s. 2(viii)(d); dower or dowry
   ≤ Rs. 30,000; maintenance ≤ Rs. 1,000 per month; interim orders), 4-month appellate disposal,
   summary fines (Rs. 1,000 witness; Rs. 2,000 contempt), interim maintenance by the 14th of each
   month (s. 17A), flat Rs. 15 court fee (s. 19), > 30-day vacancy transfer (s. 25-A(2a)) and 30-day
   stay-application sunset (s. 25-B).
2. **Protection against Harassment of Women at the Workplace Act, 2010 (IV of 2010, as amended by
   Act V of 2022)** — 3-member Inquiry Committee (≥ 1 woman, a senior-management member, a senior
   employee representative, designated Chairperson; 30-day constitution), 3-day charge communication,
   7-day written defence, 30-day findings, one-week Competent Authority decision, 4 minor + 6 major
   penalties, 30-day appeal and 30-day appellate decision (s. 6), Ombudsperson route (3-day show
   cause, 5-day defence, 90-day decision), 30-day representation decided within 90 days (s. 9), and
   employer liability (Code displayed within 6 months; fine Rs. 25,000 – Rs. 100,000, s. 11). For
   the Federal Ombudsperson the Federal Ombudsmen Institutional Reforms Act, 2013 is recorded side
   by side: 60-day disposal of complaints (s. 9(5)), 30-day review decided in 45 days (s. 13),
   30-day representation to the President decided in 90 days (s. 14), the additional eligibility of
   s. 21 and the priority clause of s. 24. This file does not decide which period controls where
   the two Acts differ.
3. **Telegraph Act, 1885 (XIII of 1885)** — rule-fine ceilings (Rs. 1,000 + Rs. 200 per day; exactly
   one-fourth for servants, s. 7(3)), removal-tender rule (smaller of removal expense and half the
   compensation, s. 17), one-month notice and ≤ one-month abstention order (s. 19A), and the Part IV
   penalty table (ss. 20–30, 32) including the 1–7 year rigorous-imprisonment minimums of ss. 25B
   and 25C.
4. **Cantonments Pure Food Act, 1966 (XVI of 1966)** — 1-year licence (s. 11(2)), 2-witness
   perishable destruction, 7-day seizure complaint with default forfeiture (s. 16), 3-part sample
   division (s. 20), three-tier conjunctive penalty ladder (s. 23(1): ≤ 6 months & Rs. 100–2,000;
   3 months–2 years & Rs. 500–10,000; 3–5 years & Rs. 5,000–100,000; every tier as printed also
   says "and also with whipping", a limb that is **not available**: s. 3 of the Abolition of the
   Punishment of Whipping Act, 1996 abolished every sentence of whipping not provided for as hadd),
   1-year conviction-notice display (s. 23(5)), 7-day warranty notice (s. 29(3)) and ≥ Rs. 30
   analysis expenses (s. 31).
5. **Births, Deaths and Marriages Registration Act, 1886 (VI of 1886)** — voluntary registration,
   Registrar's duty to register forthwith on a notice given within the *prescribed* time and mode
   (s. 19), 5 classes of birth informants and 5 classes of death informants (ss. 20–21), signing rule
   (s. 22), false-information penalty (≤ 3 years, or fine, or both, s. 27), marginal-only correction
   (s. 28) and the 1 April 1891 cut-off for old registers (s. 32).
6. **Pakistan Hotels and Restaurants Act, 1976 (LXXXI of 1976)** — ≥ 10 lettable bedrooms, 2-month
   registration clock from the latest trigger (s. 5), 5-class star system, 1-year licence renewable a
   year at a time (s. 7), 1-month transfer report (s. 9), fair-rate rules (s. 10), 48-hour reservation
   notice (s. 14), 6-month excess-charge recovery (s. 15), 100-yard trade prohibition (s. 16),
   ≤ 10% apprentices (s. 20), first-aid staffing (2 / 4 employees, s. 21), administrative penalty
   ceilings (s. 22) and the 30-day three-rung appeal ladder (s. 25).
7. **Surveying and Mapping Act, 2014 (printed in the PDF as "ACT No. I OF 2014", as amended by Act
   XXXI of 2020)** — engineering-map scale (≥ 1:10,000), 50% deposit-work share, registration and its
   two exemptions (s. 11), foreign-collaboration approval (s. 13), 10-metre survey-mark radius
   (s. 18), National Naming Authority (≤ 10 members, s. 19), administrative penalty ≤ Rs. 50,000 and
   the six court-tried penalty bands of s. 20(d): imprisonment **and** fine in sub-clauses (i)–(v),
   imprisonment or fine or both in sub-clause (vi).
8. **Administrator General's Act, 1913 (III of 1913)** — mandatory administration above Rs. 10,000
   after one month (s. 9), summary certificate up to Rs. 10,000 (s. 31), 3-month creditor route
   (s. 32), 6-month / 1-month revocation clocks (ss. 18, 20), 1-month rejected-claim clock and
   limitation exclusion (s. 26), certificate non-surrender penalty (s. 36), annual audit (s. 44),
   12-year unclaimed-asset transfer (s. 52) and principal-only late claims (s. 53).
9. **Cantonments (House-Accommodation) Act, 1923 (VI of 1923)** — 3-clear-day inspection notice
   (s. 6), lease of *not less than* five years (s. 7), 3-year institutional-use exemption (s. 10),
   21-day / 30-day possession clocks (s. 11), registered-lease liability (1 year or unexpired term,
   whichever is shorter; 6 months for year-to-year leases; 15-day application, s. 14), 30-day rent and
   repairs references to the District Judge (ss. 15, 16, 19), 10-day appeal to the Officer Commanding
   the District (s. 30), 30-day appeal to the High Court (s. 29) computed under the Limitation Act,
   1908 (s. 34A; ss. 4 and 12 of that Act are quoted), and Rs. 50 fines (ss. 18, 36(4)).
10. **Sacked Employees (Re-instatement) Act, 2010 (XXII of 2010)** — appointment window 1 November
    1993 – 30 November 1996 and sacking window 1 November 1996 – 12 October 1999 (both inclusive),
    90-day application (s. 3), one-scale-higher re-instatement for regular / temporary posts versus
    same scale for contract posts (s. 4), deemed re-instatement on the first working day after
    fifteen days (s. 4(g)–(h)), superannuated
    employees (s. 5), 90-day joining and 45-day option (ss. 8–9), 5-member Review Board with one
    officer from each of four named bodies and a retired Judge as Chairman (s. 12),
    90-day petition and 90-day decision with deemed re-instatement on default except misappropriation
    cases (s. 13), and 36 months' compensation in a lump sum or in three sequential 12-month
    installments (7 / 180 / 360 days, s. 16).

### Notable Primary-Source Findings & Statutory Anomalies Verified Directly in the PDFs
* **Family Courts Act, 1964:** Section 14 of the Act as printed fixes **no period for filing an
  appeal**; the only appellate clock in the Act is the 4-month *disposal* period of s. 14(4). The
  khula proviso to s. 10(4) in this PDF directs restoration of "the Haq Mehr received by the wife"
  without any 50% / 25% fraction. The s. 25-B proviso does not state the day from which its 30 days
  run.
* **Harassment Act, 2010:** Section 4(4)(ii)(e) ("Fine") carries **no rupee ceiling**; the only
  monetary band in the Act is the employer's s. 11(3) fine (Rs. 25,000 – Rs. 100,000). The
  Competent Authority's clock is expressed as "one week". Section 6(3) gives the Appellate Authority
  30 days to decide, while s. 8(6) (added in 2022) gives the Ombudsperson 90 days to decide "a case
  or appeal". The accused has 7 days to answer the Inquiry Committee but 5 days to answer the
  Ombudsperson. After Act V of 2022 a "complainant" is "any person". For the Federal Ombudsperson
  the Federal Ombudsmen Institutional Reforms Act, 2013 states a sixty-day disposal period for a
  complaint (s. 9(5)) beside the ninety days of s. 8(6), adds a review (s. 13) and a representation
  to the President (s. 14) beside the s. 9 representation, and makes a woman with ten years'
  relevant experience eligible (s. 21); its s. 24 gives it priority over the "relevant
  legislation", while s. 8(6) was enacted later. Both sets of periods are recorded and neither is
  selected as controlling.
* **Telegraph Act, 1885:** Disputes with local authorities go to an officer appointed by the Federal
  Government with a final appeal to that Government (s. 15), and compensation disputes go to the
  District Judge (s. 16); the Act contains no arbitration mechanism. Section 25B (theft) makes the
  fine mandatory ("and also with fine") while s. 25C (tampering) makes it optional ("with or without
  fine"); both carry a one-year minimum. Section 29 as printed begins "any person transmits" (the
  word "If" is missing).
* **Cantonments Pure Food Act, 1966:** Every tier of s. 23(1) is conjunctive: rigorous imprisonment
  **and** fine. Each tier as printed adds "and also with whipping" without specifying the number of
  stripes; that limb is historical text only. Section 3 of the Abolition of the Punishment of
  Whipping Act, 1996 abolished the sentence of whipping under any law except where it is provided
  for as hadd, and remitted sentences of whipping not yet executed, so whipping is neither required
  nor available under s. 23(1) today. Analysis by the Public Analyst has no numeric clock ("as soon
  as possible", s. 21(1)).
* **Births, Deaths and Marriages Registration Act, 1886:** The Act fixes **no numeric clock** for
  giving notice of a birth or death (left to rules, ss. 19, 36(2)(c)) and no rupee ceiling for the
  s. 27 fine. The heading of s. 32 still reads "within one year" although its body fixes the date
  "before the first day of April 1891". Section 20 as printed omits "may" ("persons give notice"). An
  editorial footnote printed in the PDF records the Act's repeal to the extent of the Islamabad
  Capital Territory.
* **Hotels and Restaurants Act, 1976:** The Advisory Committee has **no statutory size, composition
  or term** ("as many members as the Federal Government may determine", s. 4). Section 22 creates
  administrative sanctions imposed by the Controller: money penalties payable to the Controller,
  a refund of the excess to the guest or customer (s. 22(4)), suspension of the operation of a
  restaurant (s. 22(5)), and forfeiture of licence and cancellation of registration (s. 22(7)).
  The Act authorizes no imprisonment.
  Section 25 is printed without a sub-section number "(1)" although sub-section (2) refers to it.
* **Surveying and Mapping Act, 2014:** The PDF header prints "(ACT No. I OF 2014)". The Act fixes no
  numeric registration or data-correction clock (ss. 11, 14 delegate to rules or to the notice). The
  exemptions in s. 11(3) do not repeat the map-publication words inserted in s. 11(1) in 2020.
  Section 20(d)(i)–(v) join imprisonment and fine with "and"; s. 20(d)(vi) (added 2020) uses "or … or
  both" with a fine *of* (not "up to") five million rupees. Damage to a survey mark is addressed twice
  with different ceilings (s. 20(d)(ii): 3 months and Rs. 100,000; s. 20(d)(iv): 1 month and
  Rs. 50,000). Section 20(b) contemplates a police case although s. 21(2) makes all offences
  non-cognizable.
* **Administrator General's Act, 1913:** Both the s. 9 mandatory-administration threshold and the
  s. 31 certificate ceiling are printed as **ten thousand rupees** (substituted figures). The s. 18
  proviso prints "proved in the Division" where neighbouring sections use "Province".
* **Cantonments (House-Accommodation) Act, 1923:** Five years is a **minimum** lease period (s. 7(1)(a):
  "shall not be less than five years"); the Act states no maximum. References on rent and repairs go
  to the Court of the District Judge (Chapter IV as printed); the printed text contains no
  arbitration committee, and its section numbers run from 21 directly to 29. The s. 30 appeal period
  is **ten days**.
* **Sacked Employees (Re-instatement) Act, 2010:** The two eligibility windows overlap throughout
  November 1996. Section 13(4) refers to a petition "filed under section 11" although petitions are
  preferred under s. 13(1). Sub-sections (2) and (3) of s. 1 are printed without numbers. The maximum
  penalty under s. 18 is *removal* from service. This file formalizes the enacted text exactly as
  printed in the Pakistan Code PDF and makes no claim about the Act's later judicial treatment or
  present operation.

Each formalized rule follows the verbatim `StatutoryText` it rests on, checked against the official
PDF with `--strict-order`; a few definitions that record a reading or a modelling convention say so
in their docstrings. Quotes follow the verifier's normalization (editorial footnote markers and
brackets removed, dashes rendered as `-`). All hand-written public theorems are kernel-checked with
zero axioms (`#print axioms` reports `does not depend on any axioms`).

### Granularity of Clocks and Dates
* **Day clocks** use day numbers on a common timeline and decide exact day boundaries.
* **Month and year clocks** (Family Courts Act ss. 3, 12A, 14(4); Telegraph Act s. 19A; Pure Food
  Act ss. 11(2), 13(4), 23(5); Hotels Act ss. 5, 7, 9, 15, 19; Administrator General's Act ss. 9,
  18, 20, 26, 40, 52; House-Accommodation Act s. 18) use an index of *completed* months (or years)
  on a common timeline. An index says in which month an event falls, not on which day of it, so
  these clocks decide a period only to the nearest whole month: they do not decide a case that turns
  on the exact calendar-day anniversary (for example, an act on the 20th of the sixth month after an
  event on the 10th).
* **Calendar dates** (`CalDate`) are checked for Gregorian validity wherever a statutory window or
  cut-off is applied, so an impossible date such as 31 February is never inside a window.
* **Punishment bands** record the numbers and connectives printed in the punishing provision.
  `sentenceValid` is that numerical check only; `sentenceOperative` adds the description of
  imprisonment the provision names and the rule of s. 63 of the Pakistan Penal Code (applied by
  s. 25 of the General Clauses Act, 1897) that a fine with no stated amount "shall not be
  excessive". -/

namespace Statutes.FamilyWorkplaceAndCivicLaws

private def famCourtPdf : String :=
  "pdfs/administratorf08eaec19066a65a1b82cb4ad49feb4d-99f293755b5d.pdf"

private def harassPdf : String :=
  "pdfs/administratorc22e81f4add9ea3dc023086953ca2b4f-cb85ac7f65eb.pdf"

private def telegraphPdf : String :=
  "pdfs/administratorac6862547a10cdfd7dc5f630b8f32fc3-7c5ad3b6a4d2.pdf"

private def pureFoodPdf : String :=
  "pdfs/administratorf8a8c1661a39d36d076bbd98704a845b-4dad29a05613.pdf"

private def bdmPdf : String :=
  "pdfs/administratored2b3183cde5884ddf1fdb05f475ab79-40e8f7ad6462.pdf"

private def hotelsPdf : String :=
  "pdfs/administrator7e8503f55fcb6200206e3b84213fad48-2657e0a14ab5.pdf"

private def surveyPdf : String :=
  "pdfs/administratorfcf78ffe9d6d8bf4a32a275bff4433e7-f9c9fb471597.pdf"

private def admGenPdf : String :=
  "pdfs/administrator3772954c177afad4f21b0257142ed337-5637f2507f15.pdf"

private def houseAccPdf : String :=
  "pdfs/administratore177c1bbaa6f138ba8fb1100bd6872f1-14e379479280.pdf"

private def sackedPdf : String :=
  "pdfs/administratorf8380dc41c6c77830effe6df94532b3a-b9f276470b2a.pdf"

/-- Abolition of the Punishment of Whipping Act, 1996 (VII of 1996). -/
private def whippingPdf : String :=
  "pdfs/administratorb0f20899a54bf55feeef52b006436462-ac8e0f064b9e.pdf"

/-- Federal Ombudsmen Institutional Reforms Act, 2013 (XIV of 2013). -/
private def fedOmbudsPdf : String :=
  "pdfs/administrator16c9a44f416f5f1994dd678707b8d0c3-c615be04e03d.pdf"

/-- Limitation Act, 1908 (IX of 1908). -/
private def limitationPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

/-- General Clauses Act, 1897 (X of 1897). -/
private def generalClausesPdf : String :=
  "pdfs/administratore8a332cad1093952d0ecb86288b38c75-ded5b433181b.pdf"

/-- Pakistan Penal Code, 1860 (XLV of 1860). -/
private def penalCodePdf : String :=
  "pdfs/administratord5622ea3f15bfa00b17d2cf7770a8434-2e8ffbdbe21c.pdf"

/-- Dissolution of Muslim Marriages Act, 1939 (VIII of 1939). -/
private def dmmaPdf : String :=
  "pdfs/administratorfb32d6015ae887e6d6b85018961842ea-a94942a7fd76.pdf"

/-! ## 0. Shared Constructive Zero-Axiom Helpers & Common Types -/

/-- Chronological clock: `action` falls on or after `trigger` and within `limit` units of it. The
lower bound `trigger ≤ action` rules out acts that precede the event that starts the clock. -/
@[reducible] def withinClock (limit trigger action : Nat) : Prop :=
  trigger ≤ action ∧ action ≤ trigger + limit

/-- A clock is monotone in its limit. -/
theorem withinClock_mono {l1 l2 t a : Nat} (hl : l1 ≤ l2) (h : withinClock l1 t a) :
    withinClock l2 t a :=
  ⟨h.1, Nat.le_trans h.2 (Nat.add_le_add_left hl t)⟩

/-- Sequential clocks add: `l1` from `t` to `m`, then `l2` from `m` to `a`, is `l1 + l2` from `t`. -/
theorem withinClock_trans {l1 l2 t m a : Nat}
    (h1 : withinClock l1 t m) (h2 : withinClock l2 m a) :
    withinClock (l1 + l2) t a := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_⟩
  rw [← Nat.add_assoc]
  exact Nat.le_trans h2.2 (Nat.add_le_add_right h1.2 l2)

/-- An act after the limit is never within the clock. -/
theorem withinClock_not_late {l t a : Nat} (h : t + l < a) : ¬ withinClock l t a :=
  fun hw => Nat.lt_irrefl a (Nat.lt_of_le_of_lt hw.2 h)

/-- An act before the trigger is never within the clock. -/
theorem withinClock_not_early {l t a : Nat} (h : a < t) : ¬ withinClock l t a :=
  fun hw => Nat.lt_irrefl a (Nat.lt_of_lt_of_le h hw.1)

/-- Constructive zero-axiom helper: `a ≤ b → c ≤ d → a + c ≤ b + d`. -/
theorem z_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

/-- Whether an act was done within its clock, given the day it was done (`none` = never done). An
act done after the period has run is not an act done within it, so it returns `false` exactly like
an act never done. Provisions that attach a consequence to *not* acting within a period use this
test, so that a late act cannot undo the consequence. -/
def doneWithinClock (limit trigger : Nat) : Option Nat → Bool
  | none     => false
  | some act => decide (withinClock limit trigger act)

/-- An act done within the clock is recorded as done within it. -/
theorem doneWithinClock_of_within {l t a : Nat} (h : withinClock l t a) :
    doneWithinClock l t (some a) = true :=
  decide_eq_true h

/-- An act done after the limit is not done within the clock. -/
theorem doneWithinClock_late {l t a : Nat} (h : t + l < a) :
    doneWithinClock l t (some a) = false :=
  decide_eq_false (withinClock_not_late h)

/-- Calendar date `(year, month, day)` for statutory windows and cut-off dates. -/
structure CalDate where
  year  : Nat
  month : Nat
  day   : Nat
  deriving Repr, DecidableEq

/-- Gregorian leap year: divisible by 4, and not by 100 unless also by 400. -/
def isLeapYear (year : Nat) : Bool :=
  (year % 4 == 0 && year % 100 != 0) || year % 400 == 0

/-- Number of days in a Gregorian month; `0` for a month number outside 1–12. -/
def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11              => 30
  | 2                           => if isLeapYear year then 29 else 28
  | _                           => 0

/-- A real Gregorian calendar date: month 1–12 and a day that exists in that month of that year.
Every statutory window and cut-off below requires this, so impossible dates are never in time. -/
def CalDate.isValid (d : CalDate) : Bool :=
  decide (1 ≤ d.month) && decide (d.month ≤ 12) && decide (1 ≤ d.day) &&
    decide (d.day ≤ daysInMonth d.year d.month)

/-- Order-preserving numeric key `yyyymmdd` of a calendar date. The key orders dates correctly only
for valid dates (months ≤ 12, days ≤ 31), which is why windows also require `CalDate.isValid`. -/
def CalDate.key (d : CalDate) : Nat := d.year * 10000 + d.month * 100 + d.day

/-- `a` falls on or before `b`. -/
@[reducible] def CalDate.onOrBefore (a b : CalDate) : Prop := a.key ≤ b.key

/-- `a` falls strictly before `b`. -/
@[reducible] def CalDate.before (a b : CalDate) : Prop := a.key < b.key

/-- `d` is a real calendar date lying in the closed window `[lo, hi]` ("both days inclusive"). -/
@[reducible] def CalDate.inWindow (lo hi d : CalDate) : Prop :=
  d.isValid = true ∧ lo.onOrBefore d ∧ d.onOrBefore hi

/-- Gregorian validity: 28 February 1994 exists and 31 February 1994 does not; 29 February exists
in 1996 and 2000 but not in 1900 or 1994; months 0 and 13 and day 0 do not exist; 31 April does
not exist. -/
theorem caldate_validity_examples :
    (CalDate.mk 1994 2 28).isValid = true ∧ (CalDate.mk 1994 2 31).isValid = false ∧
    (CalDate.mk 1996 2 29).isValid = true ∧ (CalDate.mk 2000 2 29).isValid = true ∧
    (CalDate.mk 1900 2 29).isValid = false ∧ (CalDate.mk 1994 2 29).isValid = false ∧
    (CalDate.mk 1995 0 10).isValid = false ∧ (CalDate.mk 1995 13 1).isValid = false ∧
    (CalDate.mk 1995 6 0).isValid = false ∧ (CalDate.mk 1995 4 31).isValid = false ∧
    (CalDate.mk 1995 12 31).isValid = true := by
  decide +kernel

/-- A date inside a window is a real calendar date. -/
theorem inWindow_valid {lo hi d : CalDate} (h : CalDate.inWindow lo hi d) : d.isValid = true :=
  h.1

/-- Whether a fine respects an optional rupee ceiling (`none` = the text states no ceiling). -/
def underCap : Option Nat → Nat → Bool
  | none, _ => true
  | some c, f => decide (f ≤ c)

/-- A fine that respects a stated ceiling is at most that ceiling. -/
theorem underCap_some {c f : Nat} (h : underCap (some c) f = true) : f ≤ c :=
  of_decide_eq_true h

/-- A statutory punishment band: the numbers and connectives printed in the punishing provision.
Imprisonment is measured in whole months and fines in rupees. `maxPrison = 0` marks a fine-only
provision; `maxFine = none` marks a fine with no stated amount (which is not a licence for any
amount: see `uncappedFineLawful`); the `Mandatory` flags record conjunctive wording ("and with
fine"). The band does not record the description of imprisonment (rigorous or simple); provisions
that name one are listed alongside their bands and enforced by `sentenceOperative`. -/
structure PenaltyBand where
  minPrison       : Nat
  maxPrison       : Nat
  minFine         : Nat
  maxFine         : Option Nat
  prisonMandatory : Bool
  fineMandatory   : Bool
  deriving Repr, DecidableEq

/-- **Numerical band check only.** A sentence of `prison` months and `fine` rupees is within the
band: ceilings and floors are respected, mandatory limbs are actually imposed, and some punishment
is imposed. This is a check against the figures and connectives printed in the provision. It does
not test the description of imprisonment or whether an uncapped fine is excessive; those two
conditions are added by `sentenceOperative`. Because terms are counted in whole months, a term
shorter than one month is not representable, and a mandatory imprisonment limb is satisfied only by
at least one whole month. -/
@[reducible] def sentenceValid (b : PenaltyBand) (prison fine : Nat) : Prop :=
  prison ≤ b.maxPrison ∧
  (0 < prison → b.minPrison ≤ prison) ∧
  (b.prisonMandatory = true → 0 < prison) ∧
  underCap b.maxFine fine = true ∧
  (0 < fine → b.minFine ≤ fine) ∧
  (b.fineMandatory = true → 0 < fine) ∧
  (0 < prison ∨ 0 < fine)

/-- Fine-only band with a rupee ceiling. -/
def bandFineOnly (capRs : Nat) : PenaltyBand :=
  ⟨0, 0, 0, some capRs, false, true⟩

/-- "Imprisonment which may extend to …, or with fine, or with both" band. `fineCapRs = none`
records a fine with no stated amount, which is unlimited in figure but "shall not be excessive"
(`uncappedFineLawful`); the band does not test that. -/
def bandPrisonOrFineOrBoth (maxPrisonMonths : Nat) (fineCapRs : Option Nat) : PenaltyBand :=
  ⟨0, maxPrisonMonths, 0, fineCapRs, false, false⟩

/-- No valid sentence exceeds the band's imprisonment ceiling. -/
theorem sentence_prison_le_max {b : PenaltyBand} {p f : Nat} (h : sentenceValid b p f) :
    p ≤ b.maxPrison := h.1

/-- No valid sentence exceeds a stated fine ceiling. -/
theorem sentence_fine_le_cap {b : PenaltyBand} {c p f : Nat} (hc : b.maxFine = some c)
    (h : sentenceValid b p f) : f ≤ c := by
  have h4 : underCap b.maxFine f = true := h.2.2.2.1
  rw [hc] at h4
  exact underCap_some h4

/-- Under a fine-only band, a valid sentence carries no imprisonment and a positive fine. -/
theorem sentence_fine_only {b : PenaltyBand} {p f : Nat} (h0 : b.maxPrison = 0)
    (h : sentenceValid b p f) : p = 0 ∧ 0 < f := by
  have hp : p ≤ 0 := by
    have h1 : p ≤ b.maxPrison := h.1
    rw [h0] at h1
    exact h1
  have hp0 : p = 0 := Nat.le_antisymm hp (Nat.zero_le p)
  refine ⟨hp0, ?_⟩
  cases h.2.2.2.2.2.2 with
  | inl hpos => rw [hp0] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | inr hf => exact hf

/-- Under a conjunctive band, every valid sentence imposes both imprisonment and fine. -/
theorem sentence_conjunctive {b : PenaltyBand} {p f : Nat} (hp : b.prisonMandatory = true)
    (hf : b.fineMandatory = true) (h : sentenceValid b p f) : 0 < p ∧ 0 < f :=
  ⟨h.2.2.1 hp, h.2.2.2.2.2.1 hf⟩

/-- A valid sentence with imprisonment respects the band's mandatory minimum term. -/
theorem sentence_min_prison {b : PenaltyBand} {p f : Nat} (hp : b.prisonMandatory = true)
    (h : sentenceValid b p f) : b.minPrison ≤ p :=
  h.2.1 (h.2.2.1 hp)

def generalClausesFinesText : StatutoryText :=
  { act := "General Clauses Act, 1897"
    citation := "Section 25"
    pdfFile := generalClausesPdf
    pdfPage := 22
    verbatim := "25. Recovery of fines. Sections 63 to 70 of the Pakistan Penal Code and the | provisions of the Code of Criminal Procedure for the time being in force in relation to the issue and the execution of warrants for the levy of fines shall apply to all fines imposed under any Act Regulation, rule or bye-law unless the Act, Regulation, rule or bye-law contains an express provision to the contrary." }

def penalCodeFineAmountText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 63"
    pdfFile := penalCodePdf
    pdfPage := 41
    verbatim := "63. Amount of fine. Where no sum is expressed to which a fine may extend, the amount of fine to which the offender is liable is unlimited, but shall not be excessive." }

/-- Section 63 of the Pakistan Penal Code, applied to fines under every Act by s. 25 of the General
Clauses Act, 1897 unless the Act expressly provides otherwise: where the provision expresses no
sum, the fine is unlimited in amount "but shall not be excessive". No express provision to the
contrary appears in any punishing section quoted in this file. Whether a particular amount is
excessive is a judicial assessment, so it enters as the input `fineNotExcessive`; a fine with a
stated ceiling is governed by that ceiling and is not tested here. -/
def uncappedFineLawful (maxFine : Option Nat) (fineNotExcessive : Bool) : Bool :=
  match maxFine with
  | some _ => true
  | none   => fineNotExcessive

/-- Description of a sentence of imprisonment. -/
inductive PrisonKind where
  | rigorous
  | simple
  deriving Repr, DecidableEq

/-- Whether the description of imprisonment imposed matches what the provision names. `none` means
the provision says only "imprisonment" and names no description. -/
def prisonKindAllowed (namedByProvision : Option PrisonKind) (imposed : PrisonKind) : Bool :=
  match namedByProvision with
  | none   => true
  | some k => decide (imposed = k)

/-- **Numerical band plus two operative conditions.** The sentence is within the band
(`sentenceValid`); any imprisonment imposed is of the description the provision names; and any fine
imposed under a provision that states no amount is not excessive (s. 63 of the Pakistan Penal Code
read with s. 25 of the General Clauses Act, 1897). This is still not a complete statement of
sentencing law: jurisdictional limits on the trial court and the general provisions on default
imprisonment are outside this file. -/
@[reducible] def sentenceOperative (b : PenaltyBand) (kindNamedByProvision : Option PrisonKind)
    (prison fine : Nat) (kindImposed : PrisonKind) (fineNotExcessive : Bool) : Prop :=
  sentenceValid b prison fine ∧
  (0 < prison → prisonKindAllowed kindNamedByProvision kindImposed = true) ∧
  (0 < fine → uncappedFineLawful b.maxFine fineNotExcessive = true)

/-- An operative sentence is always within the numerical band. -/
theorem sentenceOperative_valid {b : PenaltyBand} {k : Option PrisonKind} {p f : Nat}
    {kind : PrisonKind} {ne : Bool} (h : sentenceOperative b k p f kind ne) : sentenceValid b p f :=
  h.1

/-- Under a provision that states no fine amount, an operative sentence that carries a fine carries
one that is not excessive. -/
theorem sentenceOperative_uncapped_fine {b : PenaltyBand} {k : Option PrisonKind} {p f : Nat}
    {kind : PrisonKind} {ne : Bool} (hb : b.maxFine = none) (hf : 0 < f)
    (h : sentenceOperative b k p f kind ne) : ne = true := by
  have h3 : uncappedFineLawful b.maxFine ne = true := h.2.2 hf
  rw [hb] at h3
  exact h3

/-- Under a provision that names a description of imprisonment, an operative sentence of
imprisonment is of that description. -/
theorem sentenceOperative_kind {b : PenaltyBand} {k kind : PrisonKind} {p f : Nat} {ne : Bool}
    (hp : 0 < p) (h : sentenceOperative b (some k) p f kind ne) : kind = k :=
  of_decide_eq_true (h.2.1 hp)

/-- The uncapped-fine rule: a stated ceiling is not re-tested, an unstated one admits only a fine
that is not excessive; a named description of imprisonment excludes the other description. -/
theorem general_sentencing_rules :
    uncappedFineLawful (some 1000) false = true ∧ uncappedFineLawful none false = false ∧
    uncappedFineLawful none true = true ∧
    prisonKindAllowed none .simple = true ∧ prisonKindAllowed none .rigorous = true ∧
    prisonKindAllowed (some .rigorous) .rigorous = true ∧
    prisonKindAllowed (some .rigorous) .simple = false := by
  decide +kernel

/-! ## 1. Family Courts Act, 1964 (W.P. Act XXXV of 1964)

Day-counted clocks use day numbers on a common timeline; the six-month and four-month disposal
periods use completed-month indices, because the Act states them in months, and so decide those
periods only to the nearest whole month (see "Granularity of Clocks and Dates" above).

Every rule in this Part presupposes a proceeding to which the Act applies: see
`fcActAppliesToProceeding` (s. 1(3)–(4)). -/

def fcApplicationText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 1(3)-(4)"
    pdfFile := famCourtPdf
    pdfPage := 3
    verbatim := "(3) It shall come into force in such area or areas and on such date or dates as Government may, by notification in the official Gazette, specify in this behalf. (4) Nothing in this Act shall apply to any suit, or any application under the Guardians and Wards Act, 1890, pending for trial or hearing in any Court immediately before the coming into force of this Act, and all such suits and applications shall be heard and disposed of as if this Act were not in force." }

/-- Section 1(3)–(4): the Act governs a proceeding only where it has been brought into force in the
area by notification, and it does not apply to a suit, or an application under the Guardians and
Wards Act, 1890, that was pending for trial or hearing immediately before it came into force there;
such a proceeding is disposed of as if the Act were not in force. (Section 1(5), not modelled,
lets a pending proceeding that was dismissed solely because it was triable by a Family Court be
revived on petition from the stage it had reached.) -/
def fcActAppliesToProceeding (inForceInAreaByNotification
    pendingImmediatelyBeforeCommencement : Bool) : Bool :=
  inForceInAreaByNotification && !pendingImmediatelyBeforeCommencement

/-- The Act's clocks do not reach a proceeding pending when the Act came into force, nor one in an
area where it has not been notified. -/
theorem fc_act_application :
    fcActAppliesToProceeding true false = true ∧ fcActAppliesToProceeding true true = false ∧
    fcActAppliesToProceeding false false = false := by
  decide +kernel

def fcWomanJudgeText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 3(1), proviso"
    pdfFile := famCourtPdf
    pdfPage := 4
    verbatim := "Provided that at least one Family Court in each District, shall be presided over by a woman Judge to be appointed within a period of six months or within such period as the Federal Government may, on the request of Provincial Government, extend:" }

/-- Period, in months, within which a woman Judge is to be appointed for at least one Family Court
in each District, unless the Federal Government extends it on a Provincial request (s. 3(1),
proviso). The proviso does not name the event from which the six months run. -/
def fcWomanJudgeAppointmentMonths : Nat := 6

/-- A District satisfies the proviso when at least one of its Family Courts is presided over by a
woman Judge. -/
abbrev fcDistrictHasWomanJudgeCourt (courtsPresidedByWoman : Nat) : Prop :=
  1 ≤ courtsPresidedByWoman

def fcIntimationText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 8(1)(a), (c)"
    pdfFile := famCourtPdf
    pdfPage := 5
    verbatim := "When a plaint is presented to a Family Court | of not more than thirty days for the appearance of the defendant; | shall, within three days of the presentation of the plaint, send to each defendant, by registered post, acknowledgment due or by courier service or by both, a notice of the suit" }

/-- Appearance date fixed on presentation of the plaint: not more than thirty days (s. 8(1)(a)).
The clause does not name its starting point; it is measured here from the presentation of the plaint,
the event with which the sub-section opens. -/
abbrev fcAppearanceDateValid (presentationDay appearanceDay : Nat) : Prop :=
  withinClock 30 presentationDay appearanceDay

/-- Notice of the suit sent to each defendant within three days of presentation (s. 8(1)(c)). -/
abbrev fcSuitNoticeTimely (presentationDay sendDay : Nat) : Prop :=
  withinClock 3 presentationDay sendDay

/-- Section 8(1) boundaries: day 30 is a valid appearance date and day 31 is not; the notice may go
out on day 3 but not day 4; neither act can precede presentation of the plaint. -/
theorem fc_intimation_clocks :
    fcAppearanceDateValid 100 130 ∧ ¬ fcAppearanceDateValid 100 131 ∧
    ¬ fcAppearanceDateValid 100 99 ∧
    fcSuitNoticeTimely 100 103 ∧ ¬ fcSuitNoticeTimely 100 104 ∧ ¬ fcSuitNoticeTimely 100 99 := by
  decide +kernel

def fcExParteText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 9(6)-(8)"
    pdfFile := famCourtPdf
    pdfPage := 7
    verbatim := "(6) In any case in which a decree is passed ex-parte against a defendant under this Act, he may apply within thirty days of the service of notice under sub-section (7) of the passing of the decree to the Family Court by which the decree was passed for an order to set it aside | (7) The notice of passing of the ex-parte decree referred to in sub-section (6) shall be sent to the defendant by the Family Court together with a certified copy of the decree within three days of the passing of the decree | (8) Service of notice and its accompaniment in the manner provided in sub-section (7) shall be deemed to be due service of the notice and decree on the defendant." }

/-- Notice of an ex-parte decree, with a certified copy, sent within three days of the decree
(s. 9(7)). -/
abbrev fcDecreeNoticeTimely (decreeDay sendDay : Nat) : Prop :=
  withinClock 3 decreeDay sendDay

/-- Application to set aside an ex-parte decree: within thirty days of *service of the notice* of the
decree (s. 9(6)). The notice is a notice "of the passing of the decree", so its service cannot
precede the decree (`decreeDay ≤ noticeServiceDay`). The application cannot precede the decree
either, but nothing in the text bars an application made after the decree and before the notice is
served, so the lower bound is the decree day and the upper bound runs from service. -/
abbrev fcSetAsideTimely (decreeDay noticeServiceDay applicationDay : Nat) : Prop :=
  decreeDay ≤ noticeServiceDay ∧ decreeDay ≤ applicationDay ∧
  applicationDay ≤ noticeServiceDay + 30

/-- The set-aside clock runs from service of the notice, not from the decree: with service on day 20
after the decree, an application on day 50 is in time although more than thirty days have passed
since the decree, and day 51 is late. A "service" dated before the decree is not service of the
notice of that decree and supports no application. -/
theorem fc_set_aside_runs_from_service :
    fcDecreeNoticeTimely 0 3 ∧ ¬ fcDecreeNoticeTimely 0 4 ∧
    fcSetAsideTimely 0 20 50 ∧ ¬ fcSetAsideTimely 0 20 51 ∧
    fcSetAsideTimely 0 20 10 ∧
    ¬ fcSetAsideTimely 10 5 20 := by
  decide +kernel

/-- If the notice is served within `k` days of the decree, a timely set-aside application is made no
later than `k + 30` days after the decree. -/
theorem fc_set_aside_outer_bound {d s a k : Nat} (hs : s ≤ d + k) (h : fcSetAsideTimely d s a) :
    a ≤ d + k + 30 :=
  Nat.le_trans h.2.2 (Nat.add_le_add_right hs 30)

def fcCounterclaimText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 9(1b)"
    pdfFile := famCourtPdf
    pdfPage := 6
    verbatim := "(1b) A defendant wife may, in the written statement to a suit for restitution of conjugal rights, make a claim for dissolution of marriage including khula which shall be deemed as a plaint and no separate suit shall lie for it: Provided that the proviso to sub-section (4) of Section 10 shall apply where the decree for dissolution of marriage is to be passed on the ground of khula." }

/-- A defendant wife's claim for dissolution (including khula) made in her written statement to a
suit for restitution of conjugal rights is deemed a plaint, and no separate suit lies for it
(s. 9(1b)). -/
def fcWifeCounterclaimDeemedPlaint : Bool := true

/-- The proviso to s. 10(4) is applied by s. 9(1b) "where the decree for dissolution of marriage is
to be passed on the ground of khula". -/
def fcSection10ProvisoAppliesToCounterclaim (decreeOnGroundOfKhula : Bool) : Bool :=
  decreeOnGroundOfKhula

def fcKhulaText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 10(3)-(4), proviso"
    pdfFile := famCourtPdf
    pdfPage := 7
    verbatim := "(3) At the pre-trial, the Court shall ascertain the points at issue between the parties and attempt to effect a compromise or reconciliation between the parties, if this be possible. | Provided that notwithstanding any decision or judgement of any court or tribunal, the Family Court in a suit for dissolution of marriage, if reconciliation fails, shall pass decree for dissolution of marriage forthwith and shall also restore to the husband the Haq Mehr received by the wife in consideration of marriage at the time of marriage." }

/-- Section 10(4), proviso: in a suit for dissolution of marriage the Court passes the decree
forthwith once reconciliation fails. -/
def fcDissolutionDecreeForthwith (reconciliationFailed : Bool) : Bool := reconciliationFailed

def dmmaDowerSavingText : StatutoryText :=
  { act := "Dissolution of Muslim Marriages Act, 1939"
    citation := "Section 5"
    pdfFile := dmmaPdf
    pdfPage := 4
    verbatim := "5. Rights to dower not to be affected. Nothing contained in this Act shall affect any right which a married woman may have under Muslim law to her dower or any part thereof on the dissolution of her marriage." }

/-- Amount restored to the husband under the proviso to s. 10(4): "the Haq Mehr received by the wife
in consideration of marriage at the time of marriage".

The proviso as printed speaks of "a suit for dissolution of marriage" and does not itself use the
word khula; s. 9(1b) of the same Act describes it as applying "where the decree for dissolution of
marriage is to be passed on the ground of khula". Restoration is therefore modelled only where the
decree is one of khula passed under the proviso (`isKhulaUnderSec10_4Proviso`). Where the marriage
is dissolved on a ground of s. 2 of the Dissolution of Muslim Marriages Act, 1939 (a fault-based
dissolution), s. 5 of that Act leaves the wife's right to her dower unaffected, and nothing is
restored under this proviso.

Within the khula case the printed text states no fraction, so the amount restored is the whole
amount received; dower that was not received is not part of it. -/
def fcDowerRestoredToHusband (isKhulaUnderSec10_4Proviso : Bool)
    (dowerReceivedAtMarriageRs : Nat) : Nat :=
  if isKhulaUnderSec10_4Proviso then dowerReceivedAtMarriageRs else 0

/-- In a khula decree under the proviso exactly what was received is restored: nothing where nothing
was received, and the full Rs. 100,000 (not a half or a quarter of it) where Rs. 100,000 was
received. Outside that case nothing is restored under the proviso, whatever was received. -/
theorem fc_dissolution_proviso_restores_dower_received (r : Nat) :
    fcDowerRestoredToHusband true r = r ∧
    fcDowerRestoredToHusband false r = 0 ∧
    fcDowerRestoredToHusband true 0 = 0 ∧
    fcDowerRestoredToHusband true 100000 ≠ 50000 ∧ fcDowerRestoredToHusband true 100000 ≠ 25000 ∧
    fcDowerRestoredToHusband false 100000 = 0 ∧
    fcDissolutionDecreeForthwith true = true ∧ fcDissolutionDecreeForthwith false = false :=
  ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

def fcWitnessSummonsText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 11(2)"
    pdfFile := famCourtPdf
    pdfPage := 8
    verbatim := "(2) The Court shall not issue any summons for the appearance of any witness unless, within three days of the framing of issues, any party intimates the Court that it desires a witness to be summoned through the Court and the Court is satisfied that it is not possible or practicable for such party to produce the witness." }

/-- A party's intimation that it wants a witness summoned through the Court: within three days of
the framing of issues (s. 11(2)). -/
abbrev fcWitnessIntimationTimely (issuesFramedDay intimationDay : Nat) : Prop :=
  withinClock 3 issuesFramedDay intimationDay

/-- Section 11(2) is a gate on summonses issued *at a party's request*: the Court issues one only on
a timely intimation and when satisfied that the party cannot itself practicably produce the witness.
It is not the source of the Court's power to summon, which is s. 15(1), and it is subject to the
provisos to that sub-section (see `fcMayRequirePersonalAppearance`). -/
def fcCourtMayIssueWitnessSummons (intimationTimely productionImpracticable : Bool) : Bool :=
  intimationTimely && productionImpracticable

def fcSummonsPowerText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 15(1), proviso (a)"
    pdfFile := famCourtPdf
    pdfPage := 9
    verbatim := "15. Power of Family Court to summon witnesses.- (1) A Family Court may issue summons to any person to appear and give evidence, or to produce or cause the production of any document: Provided that - (a) no person who is exempt from personal appearance in a Court under sub-section (1) of section 133 of the Code of Civil Procedure, 1908, shall be required to appear in person;" }

/-- Section 15(1), proviso (a): a person exempt from personal appearance in a Court under s. 133(1)
of the Code of Civil Procedure, 1908 cannot be required to appear in person, even on a summons that
satisfies s. 11(2). Proviso (b), not modelled, lets the Court refuse to summon or to enforce a
summons where attendance would involve unreasonable delay, expense or inconvenience. -/
def fcMayRequirePersonalAppearance (exemptUnderCpcSection133_1 : Bool) : Bool :=
  !exemptUnderCpcSection133_1

def fcReconciliationText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 12"
    pdfFile := famCourtPdf
    pdfPage := 8
    verbatim := "12. Conclusion of trial.- (1) After the close of evidence of both sides, the Family Court shall make another effort to effect a compromise or reconciliation between the parties within a period not exceeding fifteen days. (2) If such compromise or reconciliation is not possible, the Family Court shall announce its judgement and give a decree." }

/-- Second reconciliation effort after the close of evidence: within a period not exceeding fifteen
days (s. 12(1)). -/
abbrev fcPostTrialReconciliationTimely (evidenceClosedDay effortDay : Nat) : Prop :=
  withinClock 15 evidenceClosedDay effortDay

def fcDecreePaymentText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 13(3)"
    pdfFile := famCourtPdf
    pdfPage := 8
    verbatim := "(3) Where a decree relates to the payment of money and the decretal amount is not paid within time specified by the Court not exceeding thirty days, the same shall, if the Court so directs be recovered as arrears of land revenue, and on recovery shall be paid to the decree-holder." }

/-- Time the Court may specify for payment of a money decree: not exceeding thirty days
(s. 13(3)). -/
abbrev fcDecreePaymentTimeValid (daysAllowed : Nat) : Prop := daysAllowed ≤ 30

/-- An unpaid decretal amount is recoverable as arrears of land revenue only if the Court so
directs (s. 13(3)). -/
def fcRecoverableAsLandRevenue (paidWithinSpecifiedTime courtDirects : Bool) : Bool :=
  !paidWithinSpecifiedTime && courtDirects

/-- Trial-stage clocks: three days for the witness intimation (s. 11(2)), fifteen days for the
second reconciliation effort (s. 12(1)), and at most thirty days to pay a money decree (s. 13(3)). -/
theorem fc_trial_stage_clocks :
    fcWitnessIntimationTimely 10 13 ∧ ¬ fcWitnessIntimationTimely 10 14 ∧
    fcCourtMayIssueWitnessSummons true false = false ∧
    fcCourtMayIssueWitnessSummons false true = false ∧
    fcMayRequirePersonalAppearance true = false ∧ fcMayRequirePersonalAppearance false = true ∧
    fcPostTrialReconciliationTimely 40 55 ∧ ¬ fcPostTrialReconciliationTimely 40 56 ∧
    fcDecreePaymentTimeValid 30 ∧ ¬ fcDecreePaymentTimeValid 31 ∧
    fcRecoverableAsLandRevenue false true = true ∧
    fcRecoverableAsLandRevenue false false = false := by
  decide +kernel

def fcDisposalText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 12A"
    pdfFile := famCourtPdf
    pdfPage := 8
    verbatim := "12A. Cases to be disposed of within a specified period.- A Family Court shall dispose of a case, including a suit for dissolution of marriage, within a period of six months from the date of institution: Provided that where a case is not disposed of within six months either party shall have a right to make an application to the High court for necessary direction as the High Court may deem fit." }

/-- Statutory disposal period for a Family Court case, in months from institution (s. 12A). -/
def fcDisposalMonths : Nat := 6

/-- The case is disposed of within six months of the date of institution (s. 12A). The arguments
are completed-month indices, so the test places the disposal in or before the sixth month after the
month of institution; it does not decide a disposal that falls in the sixth month but after the
calendar-day anniversary of the institution. -/
abbrev fcDisposedWithinPeriod (institutionMonth disposalMonth : Nat) : Prop :=
  withinClock fcDisposalMonths institutionMonth disposalMonth

/-- Section 12A, proviso: once six months have passed without disposal, either party may apply to
the High Court for a direction. The proviso gives a right to apply; it does not end the case. -/
abbrev fcHighCourtApplicationOpen (institutionMonth currentMonth : Nat) (stillPending : Bool) : Prop :=
  stillPending = true ∧ institutionMonth + fcDisposalMonths < currentMonth

/-- While the six-month period is still running, no application to the High Court lies under the
proviso to s. 12A. -/
theorem fc_no_high_court_application_within_six_months {i m : Nat} (pending : Bool)
    (h : m ≤ i + fcDisposalMonths) : ¬ fcHighCourtApplicationOpen i m pending :=
  fun hopen => Nat.lt_irrefl m (Nat.lt_of_le_of_lt h hopen.2)

/-- Six-month disposal boundaries: disposal in month 6 is within the period and month 7 is not; the
right to apply to the High Court opens in month 7 for a case still pending, and never for a case
already disposed of. -/
theorem fc_six_month_disposal_boundaries :
    fcDisposalMonths = 6 ∧
    fcDisposedWithinPeriod 0 6 ∧ ¬ fcDisposedWithinPeriod 0 7 ∧
    fcHighCourtApplicationOpen 0 7 true ∧ ¬ fcHighCourtApplicationOpen 0 6 true ∧
    ¬ fcHighCourtApplicationOpen 0 7 false := by
  decide +kernel

def fcAppealForumText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 14(1)"
    pdfFile := famCourtPdf
    pdfPage := 9
    verbatim := "14. Appeals.-(1) Notwithstanding anything provided in any other law for the time being in force, a decision given or a decree passed by a Family Court shall be appealable- (a) to the High Court, where the Family Court is presided over by a District Judge, an Additional District Judge or a person notified by Government to be of the rank and status of a District Judge or an Additional District Judge; and (b) to the District Court, in any other case." }

/-- Rank of the officer presiding over the Family Court that passed the decision (s. 14(1)). -/
inductive FcPresidingOfficer where
  | districtJudge
  | additionalDistrictJudge
  | notifiedDistrictJudgeRank
  | other
  deriving Repr, DecidableEq

/-- Appellate forum under s. 14(1). -/
inductive FcAppellateForum where
  | highCourt
  | districtCourt
  deriving Repr, DecidableEq

/-- Section 14(1): appeal to the High Court where the Family Court is presided over by a District
Judge, an Additional District Judge or a person notified to be of that rank; to the District Court
in any other case. -/
def fcAppellateForum : FcPresidingOfficer → FcAppellateForum
  | .districtJudge             => .highCourt
  | .additionalDistrictJudge   => .highCourt
  | .notifiedDistrictJudgeRank => .highCourt
  | .other                     => .districtCourt

/-- The District Court is the appellate forum exactly when the presiding officer is none of the
three ranks named in s. 14(1)(a). -/
theorem fc_appellate_forum_split (p : FcPresidingOfficer) :
    fcAppellateForum p = .districtCourt ↔ p = .other := by
  cases p <;> decide +kernel

def fcAppealBarText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 14(2)-(4)"
    pdfFile := famCourtPdf
    pdfPage := 9
    verbatim := "(2) No appeal shall lie from a decree passed by Family Court- (a) for dissolution of marriage, except in the case of dissolution for reasons specified in clause (d) of item (viii) of section 2 of the Dissolution of Muslim Marriages Act, 1939; (b) for dower or dowry not exceeding rupees thirty thousand; (c) for maintenance of rupees one thousand or less per month. (3) No appeal or revision shall lie against an interim order passed by a Family Court. (4) The appellate Court referred to in sub-section (1) shall dispose of the appeal within a period of four months." }

/-- Kind of decree or order of a Family Court, with the facts that decide whether an appeal lies
(s. 14(2)–(3)). -/
inductive FcDecision where
  /-- Decree for dissolution; the flag records whether it rests on the reasons in clause (d) of item
  (viii) of s. 2 of the Dissolution of Muslim Marriages Act, 1939. -/
  | dissolution (onDmmaS2viiiClauseD : Bool)
  | dowerOrDowry (amountRs : Nat)
  | maintenance (rupeesPerMonth : Nat)
  | interimOrder
  | otherDecree
  deriving Repr, DecidableEq

/-- Dower or dowry decrees "not exceeding" this amount are not appealable (s. 14(2)(b)). -/
def fcDowerAppealBarRs : Nat := 30000

/-- Maintenance decrees of this monthly amount "or less" are not appealable (s. 14(2)(c)). -/
def fcMaintenanceAppealBarRs : Nat := 1000

/-- Whether an appeal lies under s. 14. Dissolution decrees are appealable only in the excepted
case; dower or dowry only above Rs. 30,000; maintenance only above Rs. 1,000 per month; interim
orders never (s. 14(3), which also bars revision). -/
def fcAppealLies : FcDecision → Bool
  | .dissolution excepted => excepted
  | .dowerOrDowry amount  => decide (fcDowerAppealBarRs < amount)
  | .maintenance monthly  => decide (fcMaintenanceAppealBarRs < monthly)
  | .interimOrder         => false
  | .otherDecree          => true

/-- A dower or dowry decree is appealable exactly when it exceeds Rs. 30,000. -/
theorem fc_dower_appeal_iff (a : Nat) : fcAppealLies (.dowerOrDowry a) = true ↔ 30000 < a :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- A maintenance decree is appealable exactly when it exceeds Rs. 1,000 per month. -/
theorem fc_maintenance_appeal_iff (m : Nat) : fcAppealLies (.maintenance m) = true ↔ 1000 < m :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- Boundary cases of the appeal bars: Rs. 30,000 of dower and Rs. 1,000 of monthly maintenance are
not appealable, one rupee more is; a dissolution decree is appealable only in the excepted case; an
interim order is never appealable. -/
theorem fc_appeal_bar_boundaries :
    fcAppealLies (.dowerOrDowry 30000) = false ∧ fcAppealLies (.dowerOrDowry 30001) = true ∧
    fcAppealLies (.maintenance 1000) = false ∧ fcAppealLies (.maintenance 1001) = true ∧
    fcAppealLies (.dissolution false) = false ∧ fcAppealLies (.dissolution true) = true ∧
    fcAppealLies .interimOrder = false ∧ fcAppealLies .otherDecree = true := by
  decide +kernel

/-- Period for *filing* an appeal stated in s. 14 of the Act as printed: none. The Act fixes only
the period within which the appellate Court is to dispose of the appeal. -/
def fcAppealFilingPeriodStatedInAct : Option Nat := none

/-- Appellate disposal period in months (s. 14(4)). The sub-section does not name its starting
point; it is measured here from the filing of the appeal. -/
def fcAppealDisposalMonths : Nat := 4

/-- The appeal is disposed of within four months (s. 14(4)); completed-month indices, with the same
whole-month granularity as `fcDisposedWithinPeriod`. -/
abbrev fcAppealDisposedWithinPeriod (filingMonth disposalMonth : Nat) : Prop :=
  withinClock fcAppealDisposalMonths filingMonth disposalMonth

/-- Trial and appeal together: a case disposed of in time at both levels ends within ten months of
institution plus whatever interval separates the trial decision from the filing of the appeal. -/
theorem fc_trial_and_appeal_ten_months {inst dec filed disp gap : Nat}
    (h1 : fcDisposedWithinPeriod inst dec) (hgap : filed ≤ dec + gap)
    (h2 : fcAppealDisposedWithinPeriod filed disp) :
    disp ≤ inst + 6 + gap + 4 := by
  have a : dec ≤ inst + 6 := h1.2
  have b : filed ≤ inst + 6 + gap := Nat.le_trans hgap (Nat.add_le_add_right a gap)
  exact Nat.le_trans h2.2 (Nat.add_le_add_right b 4)

/-- Section 14 states no filing period, and the appellate disposal period (4 months) is shorter than
the trial disposal period (6 months). -/
theorem fc_appeal_clock_facts :
    fcAppealFilingPeriodStatedInAct = none ∧
    fcAppealDisposalMonths = 4 ∧ fcAppealDisposalMonths < fcDisposalMonths ∧
    fcAppealDisposedWithinPeriod 10 14 ∧ ¬ fcAppealDisposedWithinPeriod 10 15 := by
  decide +kernel

def fcWitnessFineText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 15(2)"
    pdfFile := famCourtPdf
    pdfPage := 9
    verbatim := "(2) If any person to whom a Family Court has issued summons to appear and give evidence or to cause the production of any document before it, wilfully disobeys such summons, the Family Court may take cognizance of such disobedience, and after giving such opportunity to explain, sentence him to a fine not exceeding one thousand rupees." }

/-- Fine for wilful disobedience of a summons: not exceeding one thousand rupees (s. 15(2)). -/
def fcWitnessDisobedienceBand : PenaltyBand := bandFineOnly 1000

def fcContemptText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 16"
    pdfFile := famCourtPdf
    pdfPage := 10
    verbatim := "16. Contempt of Family Courts.- A person shall be guilty of contempt of the Family Court if he without lawful excuse | and the Family Court may forthwith try such person for such contempt and sentence him to a fine not exceeding rupees two thousand." }

/-- Fine for contempt of the Family Court: not exceeding two thousand rupees (s. 16). -/
def fcContemptBand : PenaltyBand := bandFineOnly 2000

/-- Both summary powers of the Family Court are fine-only: no imprisonment can be imposed, the
contempt ceiling is twice the witness ceiling, and each ceiling is exact. -/
theorem fc_summary_fines (p f : Nat) :
    (sentenceValid fcWitnessDisobedienceBand p f → p = 0 ∧ f ≤ 1000) ∧
    (sentenceValid fcContemptBand p f → p = 0 ∧ f ≤ 2000) ∧
    sentenceValid fcWitnessDisobedienceBand 0 1000 ∧
    ¬ sentenceValid fcWitnessDisobedienceBand 0 1001 ∧
    sentenceValid fcContemptBand 0 2000 ∧ ¬ sentenceValid fcContemptBand 0 2001 :=
  ⟨fun h => ⟨(sentence_fine_only rfl h).1, sentence_fine_le_cap rfl h⟩,
   fun h => ⟨(sentence_fine_only rfl h).1, sentence_fine_le_cap rfl h⟩,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def fcInterimMaintenanceText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 17A"
    pdfFile := famCourtPdf
    pdfPage := 10
    verbatim := "17A. Interim order for maintenance.- At any stage of proceedings in a suit for maintenance, the Family Court may pass an interim order for maintenance, whereunder the payment shall be made by the fourteenth of each month, failing which the Court may strike off the defence of the defendant and decree the suit." }

/-- Last day of each month for payment under an interim maintenance order (s. 17A). -/
def fcInterimMaintenanceDueDay : Nat := 14

/-- Payment "by the fourteenth of each month": a payment made on day `d` of the month is in time
when `d` is a day of the month no later than the 14th. -/
abbrev fcInterimMaintenancePaidInTime (dayOfMonth : Nat) : Prop :=
  1 ≤ dayOfMonth ∧ dayOfMonth ≤ fcInterimMaintenanceDueDay

/-- On default the Court *may* strike off the defence and decree the suit (s. 17A); the power is
discretionary and arises only on default. -/
def fcMayStrikeOffDefence (paidInTime : Bool) : Bool := !paidInTime

def fcCourtFeeText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 19"
    pdfFile := famCourtPdf
    pdfPage := 10
    verbatim := "19. Court fee.- Notwithstanding anything contained in the Court Fees Act, 1870 (VII of 1870), the Court fee to be paid on any plaint or memorandum of appeal shall be rupees fifteen for any kind of suit or appeal under this Act." }

/-- Court fee on any plaint or memorandum of appeal under the Act, whatever the kind or value of the
suit or appeal (s. 19). -/
def fcCourtFeeRs (_claimValueRs : Nat) : Nat := 15

/-- Interim maintenance is due by the 14th (the 15th is a default), and the court fee is a flat
Rs. 15 that does not vary with the value of the claim. -/
theorem fc_interim_maintenance_and_court_fee (v w : Nat) :
    fcInterimMaintenancePaidInTime 14 ∧ ¬ fcInterimMaintenancePaidInTime 15 ∧
    fcInterimMaintenancePaidInTime 1 ∧ ¬ fcInterimMaintenancePaidInTime 0 ∧
    fcMayStrikeOffDefence false = true ∧ fcMayStrikeOffDefence true = false ∧
    fcCourtFeeRs v = fcCourtFeeRs w ∧ fcCourtFeeRs v = 15 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl⟩

def fcTransferText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 25-A(2a)"
    pdfFile := famCourtPdf
    pdfPage := 11
    verbatim := "(2a) Where a Family Court remains vacant or the presiding officer remains on leave or absent for any reason, except due to vacations, for more than thirty days, a District Court may, either on the application of any party or of its own accord, by order in writing, transfer any suit or proceeding from such Family Court to another Family Court in a District or to itself and dispose it of as a Family Court." }

/-- Section 25-A(2a): the District Court may transfer a case where the Family Court has been vacant,
or its presiding officer on leave or absent, for more than thirty days otherwise than because of
vacations. -/
abbrev fcVacancyTransferAvailable (daysVacantOrAbsent : Nat) (dueToVacations : Bool) : Prop :=
  dueToVacations = false ∧ 30 < daysVacantOrAbsent

def fcStayText : StatutoryText :=
  { act := "Family Courts Act, 1964"
    citation := "Section 25-B"
    pdfFile := famCourtPdf
    pdfPage := 12
    verbatim := "25-B. Stay of proceedings by the High Court and District Courts. Any suit, appeal or proceeding under this Act, may be stayed- (a) by the District Court, if the suit or proceeding is pending before a Family Court within its jurisdiction; and (b) by the High Court, in the case of any suit, appeal or proceeding: Provided that the stay application shall be finally decided by the District Court or the High Court, as the case may be, within thirty days failing which the interim stay order shall cease to be operative." }

/-- Section 25-B, proviso: an interim stay order ceases to be operative if the stay application is
not finally decided within thirty days. The proviso does not say from which day the thirty days
run, so the starting day is a parameter here. `finalDecisionDay` is the day the application was
finally decided (`none` while it is undecided); a decision given after the thirty days is not a
decision "within thirty days" and does not prevent, or reverse, the lapse. -/
abbrev fcInterimStayCeased (clockStartDay today : Nat) (finalDecisionDay : Option Nat) : Prop :=
  doneWithinClock 30 clockStartDay finalDecisionDay = false ∧ clockStartDay + 30 < today

/-- Transfer and stay boundaries: thirty days of vacancy is not enough and thirty-one is, unless the
absence is due to vacations; an undecided stay lapses on day 31, not day 30; an application decided
within the thirty days never triggers the sunset; and a decision given on day 40 does not revive a
stay that lapsed on day 31. -/
theorem fc_transfer_and_stay_boundaries :
    ¬ fcVacancyTransferAvailable 30 false ∧ fcVacancyTransferAvailable 31 false ∧
    ¬ fcVacancyTransferAvailable 90 true ∧
    ¬ fcInterimStayCeased 0 30 none ∧ fcInterimStayCeased 0 31 none ∧
    ¬ fcInterimStayCeased 0 365 (some 30) ∧
    fcInterimStayCeased 0 40 (some 40) ∧ fcInterimStayCeased 0 365 (some 31) := by
  decide +kernel

/-! ## 2. Protection against Harassment of Women at the Workplace Act, 2010 (IV of 2010) -/

def hwComplainantText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 2(e)"
    pdfFile := harassPdf
    pdfPage := 2
    verbatim := "means any person who has made a complaint to the Ombudsperson or to the Inquiry Committee on being aggrieved by an act of harassment and shall include a former employee who has been removed or dismissed from service or has resigned, and a parent or guardian where the complainant is a minor" }

/-- Section 2(e), as substituted in 2022: a complainant is "any person" who has made a complaint on
being aggrieved by an act of harassment. The definition carries no condition of sex or of current
employment, so neither appears as a parameter. It "shall include … a parent or guardian where the
complainant is a minor": a parent or guardian who complains for a harassed minor is a complainant
although the harassment was suffered by the minor, which is the third argument. -/
def hwIsComplainant (madeComplaint aggrievedByHarassment
    parentOrGuardianComplainingForAggrievedMinor : Bool) : Bool :=
  madeComplaint && (aggrievedByHarassment || parentOrGuardianComplainingForAggrievedMinor)

/-- Persons the definition expressly includes: a former employee who was removed, dismissed or has
resigned, and the parent or guardian of a minor complainant (s. 2(e)). -/
inductive HwIncludedComplainant where
  | formerEmployeeRemovedDismissedOrResigned
  | parentOrGuardianOfMinor
  deriving Repr, DecidableEq

/-- A person personally aggrieved who complains is a complainant; so is a parent or guardian who
complains for an aggrieved minor; nobody is a complainant without having made a complaint, and a
stranger who is neither aggrieved nor the parent or guardian of an aggrieved minor is not one. -/
theorem hw_complainant_definition :
    hwIsComplainant true true false = true ∧ hwIsComplainant true false true = true ∧
    hwIsComplainant false true true = false ∧ hwIsComplainant true false false = false := by
  decide +kernel

def hwCommitteeText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 3(1)-(2)"
    pdfFile := harassPdf
    pdfPage := 4
    verbatim := "3. Inquiry Committee.-(1) Each organization shall constitute an Inquiry Committee within thirty days of the enactment of this Act to enquire into complaints under this Act. (2) The Committee shall consist of three members of whom at least one member shall be a woman. One member shall be from senior management and one shall be a senior representative of the employees or a senior employee where there is no CBA." }

/-- Days from enactment within which each organization constitutes its Inquiry Committee (s. 3(1))
and, where none exists, designates a competent authority (s. 3(4)). -/
def hwCommitteeConstitutionDays : Nat := 30

/-- Composition of an Inquiry Committee (s. 3(2)). `women` and `seniorManagement` count members with
that attribute (a member may have more than one). `employeeSeatHolders` counts the members who sit as
"a senior representative of the employees or a senior employee where there is no CBA";
`employeeSeatHeldBySeniorEmployeeOnly` records that the seat is filled by a senior employee who is
not a senior representative of the employees, which the text allows only where there is no
Collective Bargaining Agent (`cbaExists = false`). `coOptedFromOutside` counts members brought in
from outside the organization, and `unableToDesignateThreeFromWithin` records the condition on
which alone the text permits co-option. -/
structure HwCommittee where
  members                               : Nat
  women                                 : Nat
  seniorManagement                      : Nat
  employeeSeatHolders                   : Nat
  employeeSeatHeldBySeniorEmployeeOnly  : Bool
  cbaExists                             : Bool
  coOptedFromOutside                    : Nat
  unableToDesignateThreeFromWithin      : Bool
  chairpersonDesignatedFromAmongMembers : Bool
  deriving Repr, DecidableEq

/-- Section 3(2): exactly three members, at least one of them a woman, one from senior management,
one a senior representative of the employees (or a senior employee, but only where there is no
CBA), with a Chairperson designated from among the members. The management and employee seats are
read as minimums of one each. Members may be co-opted from outside only "if the organization is
unable to designate three members from within"; an organization that can find three members within
may not co-opt. -/
abbrev hwCommitteeValid (c : HwCommittee) : Prop :=
  c.members = 3 ∧
  1 ≤ c.women ∧ c.women ≤ c.members ∧
  1 ≤ c.seniorManagement ∧ 1 ≤ c.employeeSeatHolders ∧
  c.seniorManagement + c.employeeSeatHolders ≤ c.members ∧
  (c.employeeSeatHeldBySeniorEmployeeOnly = true → c.cbaExists = false) ∧
  c.coOptedFromOutside ≤ c.members ∧
  (0 < c.coOptedFromOutside → c.unableToDesignateThreeFromWithin = true) ∧
  c.chairpersonDesignatedFromAmongMembers = true

/-- Every valid committee has three members, a woman, a management member and a holder of the
employee seat, and therefore at most one member who is neither. -/
theorem hw_committee_core (c : HwCommittee) (h : hwCommitteeValid c) :
    c.members = 3 ∧ 1 ≤ c.women ∧ 2 ≤ c.seniorManagement + c.employeeSeatHolders ∧
    c.seniorManagement + c.employeeSeatHolders ≤ 3 := by
  refine ⟨h.1, h.2.1, z_add_le_add h.2.2.2.1 h.2.2.2.2.1, ?_⟩
  have h6 : c.seniorManagement + c.employeeSeatHolders ≤ c.members := h.2.2.2.2.2.1
  rw [h.1] at h6
  exact h6

/-- Co-option is conditional: a valid committee with any outside member belongs to an organization
that was unable to designate three members from within. -/
theorem hw_committee_cooption_only_when_unable (c : HwCommittee) (h : hwCommitteeValid c)
    (hco : 0 < c.coOptedFromOutside) : c.unableToDesignateThreeFromWithin = true :=
  h.2.2.2.2.2.2.2.2.1 hco

/-- Where a CBA exists, the employee seat of a valid committee is held by a senior representative
of the employees, not merely by a senior employee. -/
theorem hw_committee_employee_seat_with_cba (c : HwCommittee) (h : hwCommitteeValid c)
    (hcba : c.cbaExists = true) : c.employeeSeatHeldBySeniorEmployeeOnly = false := by
  cases hs : c.employeeSeatHeldBySeniorEmployeeOnly with
  | false => rfl
  | true =>
    have hno : c.cbaExists = false := h.2.2.2.2.2.2.1 hs
    rw [hcba] at hno
    exact absurd hno (by decide +kernel)

/-- Composition examples. Valid: an all-internal committee; a three-woman committee; a committee
with a co-opted outsider where three members could not be found within; a senior employee in the
employee seat where there is no CBA. Invalid: no woman; two or four members; no management member;
a Chairperson not designated from among the members; an outsider co-opted although three members
could be designated from within; a mere senior employee in the employee seat although a CBA
exists. -/
theorem hw_committee_examples :
    hwCommitteeValid ⟨3, 1, 1, 1, false, true, 0, false, true⟩ ∧
    hwCommitteeValid ⟨3, 3, 1, 2, false, true, 0, false, true⟩ ∧
    hwCommitteeValid ⟨3, 1, 1, 1, false, true, 1, true, true⟩ ∧
    hwCommitteeValid ⟨3, 1, 1, 1, true, false, 0, false, true⟩ ∧
    ¬ hwCommitteeValid ⟨3, 0, 1, 1, false, true, 0, false, true⟩ ∧
    ¬ hwCommitteeValid ⟨2, 1, 1, 1, false, true, 0, false, true⟩ ∧
    ¬ hwCommitteeValid ⟨4, 1, 1, 1, false, true, 0, false, true⟩ ∧
    ¬ hwCommitteeValid ⟨3, 1, 0, 2, false, true, 0, false, true⟩ ∧
    ¬ hwCommitteeValid ⟨3, 1, 1, 1, false, true, 0, false, false⟩ ∧
    ¬ hwCommitteeValid ⟨3, 1, 1, 1, false, true, 1, false, true⟩ ∧
    ¬ hwCommitteeValid ⟨3, 1, 1, 1, true, true, 0, false, true⟩ ∧
    hwCommitteeConstitutionDays = 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def hwCoOptText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 3(2)-(4)"
    pdfFile := harassPdf
    pdfPage := 5
    verbatim := "One or more members can be co-opted from outside the organization if the organization is unable to designate three members from within as described above. A Chairperson shall be designated from amongst them. (3) In case a complaint is made against one of the members of the Inquiry Committee that member should be replaced by another for that particular case. Such member may be from within or outside the organization. (4) In case where no competent authority is designated the organization shall within thirty days of the enactment of this Act designate a competent authority." }

/-- Section 3(3): a member against whom the complaint is made is replaced for that particular case,
so may not sit on it. The replacement may come from inside or outside the organization. -/
def hwMemberMaySitOnCase (complaintIsAgainstMember : Bool) : Bool := !complaintIsAgainstMember

def hwProcedureText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 4(1)(a)-(b)"
    pdfFile := harassPdf
    pdfPage := 5
    verbatim := "4. Procedure for holding inquiry.-(1) The Inquiry Committee, within three days of receipt of a written complaint, shall- (a) communicate to the accused the charges and statement of allegations leveled against him, the formal written receipt of which will be given; (b) require the accused within seven days from the day the charge is communicated to him to submit a written defense and on his failure to do so without reasonable cause, the Committee shall proceed ex-parte;" }

/-- Charges and statement of allegations communicated to the accused within three days of receipt of
the written complaint (s. 4(1)(a)). -/
abbrev hwChargeCommunicatedInTime (complaintReceivedDay communicatedDay : Nat) : Prop :=
  withinClock 3 complaintReceivedDay communicatedDay

/-- Written defence within seven days from the day the charge is communicated (s. 4(1)(b)). -/
abbrev hwDefenceInTime (chargeCommunicatedDay defenceDay : Nat) : Prop :=
  withinClock 7 chargeCommunicatedDay defenceDay

/-- The Committee proceeds ex parte when no defence is submitted in time and the failure is without
reasonable cause (s. 4(1)(b)). -/
def hwCommitteeProceedsExParte (defenceSubmittedInTime reasonableCause : Bool) : Bool :=
  !defenceSubmittedInTime && !reasonableCause

/-- Inquiry-opening clocks: day 3 for the charge and day 7 for the defence are in time, the next day
is not, and an accused with reasonable cause is not proceeded against ex parte. From receipt of the
complaint the defence is due within ten days at the latest. -/
theorem hw_inquiry_opening_clocks {c m d : Nat}
    (h1 : hwChargeCommunicatedInTime c m) (h2 : hwDefenceInTime m d) :
    withinClock 10 c d ∧
    hwChargeCommunicatedInTime 0 3 ∧ ¬ hwChargeCommunicatedInTime 0 4 ∧
    hwDefenceInTime 3 10 ∧ ¬ hwDefenceInTime 3 11 ∧
    hwCommitteeProceedsExParte false false = true ∧
    hwCommitteeProceedsExParte false true = false ∧
    hwCommitteeProceedsExParte true false = false :=
  ⟨withinClock_trans h1 h2, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, rfl, rfl, rfl⟩

def hwPenaltiesText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 4(4)-(5)"
    pdfFile := harassPdf
    pdfPage := 6
    verbatim := "(4) The Inquiry Committee shall submit its findings and recommendations to the Competent Authority within thirty days of the initiation of inquiry. If the Inquiry Committee finds the accused to be guilty it shall recommend to the Competent Authority for imposing one or more of the following penalties, as applicable: (i) Minor penalties: (a) censure; (b) withholding, for a specific period, promotion or increment; (c) stoppage, for a specific period, at an efficiency bar in the time-scale, otherwise than for unfitness to cross such bar; and (d) recovery of the compensation payable to the complainant from pay or any other source of the accused; (ii) Major penalties: (a) reduction to a lower post or time-scale, or to a lower stage in a time-scale; (b) compulsory retirement; (c) removal from service; (d) dismissal from service; | (da) suspension or cancellation of a professional license; and (e) Fine. A part of the fine can be used as compensation for the complainant. In case of the owner, the fine shall be payable to the complainant. | (5) The Competent Authority shall impose the penalty recommended by the Inquiry Committee under subsection (4) within one week of the receipt of the recommendations of the Inquiry Committee." }

/-- Findings and recommendations reach the Competent Authority within thirty days of the initiation
of the inquiry (s. 4(4)). -/
abbrev hwFindingsInTime (inquiryInitiatedDay submittedDay : Nat) : Prop :=
  withinClock 30 inquiryInitiatedDay submittedDay

/-- The Competent Authority imposes the recommended penalty within one week of receiving the
recommendations (s. 4(5)); one week is counted as seven days. -/
abbrev hwCompetentAuthorityInTime (recommendationsReceivedDay decisionDay : Nat) : Prop :=
  withinClock 7 recommendationsReceivedDay decisionDay

/-- From initiation of the inquiry to the Competent Authority's decision is at most thirty-seven
days when the recommendations are received on the day they are submitted. -/
theorem hw_inquiry_to_decision_37_days {i s d : Nat}
    (h1 : hwFindingsInTime i s) (h2 : hwCompetentAuthorityInTime s d) :
    withinClock 37 i d :=
  withinClock_trans h1 h2

/-- The ten penalties listed in s. 4(4): four minor and six major. -/
inductive HwPenalty where
  | censure
  | withholdingPromotionOrIncrement
  | stoppageAtEfficiencyBar
  | recoveryOfCompensationFromAccused
  | reductionToLowerPostOrTimeScale
  | compulsoryRetirement
  | removalFromService
  | dismissalFromService
  | suspensionOrCancellationOfProfessionalLicense
  | fine
  deriving Repr, DecidableEq

/-- Classification of each penalty as major (s. 4(4)(ii)) or minor (s. 4(4)(i)). -/
def hwIsMajorPenalty : HwPenalty → Bool
  | .censure                                       => false
  | .withholdingPromotionOrIncrement               => false
  | .stoppageAtEfficiencyBar                       => false
  | .recoveryOfCompensationFromAccused             => false
  | .reductionToLowerPostOrTimeScale               => true
  | .compulsoryRetirement                          => true
  | .removalFromService                            => true
  | .dismissalFromService                          => true
  | .suspensionOrCancellationOfProfessionalLicense => true
  | .fine                                          => true

/-- Every penalty of s. 4(4), in statutory order. -/
def hwAllPenalties : List HwPenalty :=
  [.censure, .withholdingPromotionOrIncrement, .stoppageAtEfficiencyBar,
   .recoveryOfCompensationFromAccused, .reductionToLowerPostOrTimeScale, .compulsoryRetirement,
   .removalFromService, .dismissalFromService, .suspensionOrCancellationOfProfessionalLicense,
   .fine]

/-- Section 4(4) lists the penalties to be recommended "as applicable" (words inserted in 2022): a
penalty that cannot attach to the accused is not available. Suspension or cancellation of a
professional license applies only to an accused who holds one. Two minor penalties are framed for
service in a time-scale and are imposed "for a specific period" (see
`hwPenaltyNeedsSpecificPeriod`); stoppage at an efficiency bar is, in addition, a penalty only
"otherwise than for unfitness to cross such bar". -/
def hwPenaltyApplicable (p : HwPenalty) (accusedHoldsProfessionalLicense : Bool) : Bool :=
  match p with
  | .suspensionOrCancellationOfProfessionalLicense => accusedHoldsProfessionalLicense
  | _                                              => true

/-- Penalties the text imposes "for a specific period": withholding of promotion or increment
(s. 4(4)(i)(b)) and stoppage at an efficiency bar (s. 4(4)(i)(c)). An order imposing either must
state its period. -/
def hwPenaltyNeedsSpecificPeriod : HwPenalty → Bool
  | .withholdingPromotionOrIncrement => true
  | .stoppageAtEfficiencyBar         => true
  | _                                => false

/-- A recommendation on a finding of guilt consists of "one or more" of the listed penalties, "as
applicable" (s. 4(4)): it is not empty, and every penalty in it can attach to the accused. -/
abbrev hwRecommendationValid (recommended : List HwPenalty)
    (accusedHoldsProfessionalLicense : Bool) : Prop :=
  recommended ≠ [] ∧
  recommended.all (fun p => hwPenaltyApplicable p accusedHoldsProfessionalLicense) = true

/-- Rupee ceiling on the major penalty "Fine" stated in s. 4(4)(ii)(e): none. -/
def hwFineCeilingRs : Option Nat := none

/-- Section 4(4)(ii)(e): part of a fine can be used as compensation for the complainant, and where
the accused is the owner the fine is payable to the complainant. -/
abbrev hwFineAllocationValid (accusedIsOwner : Bool) (fineRs toComplainantRs : Nat) : Prop :=
  toComplainantRs ≤ fineRs ∧ (accusedIsOwner = true → toComplainantRs = fineRs)

/-- Penalty structure: ten penalties, four minor and six major; fine and licence action are major;
an empty recommendation is not a recommendation; licence action can be recommended only against an
accused who holds a professional license; two minor penalties need a specific period; the fine has
no stated ceiling; and an owner's fine goes wholly to the complainant. -/
theorem hw_penalty_structure :
    hwAllPenalties.length = 10 ∧
    (hwAllPenalties.filter (fun p => !hwIsMajorPenalty p)).length = 4 ∧
    (hwAllPenalties.filter hwIsMajorPenalty).length = 6 ∧
    hwIsMajorPenalty .fine = true ∧
    hwIsMajorPenalty .suspensionOrCancellationOfProfessionalLicense = true ∧
    hwIsMajorPenalty .recoveryOfCompensationFromAccused = false ∧
    ¬ hwRecommendationValid [] true ∧ hwRecommendationValid [.censure, .fine] false ∧
    hwRecommendationValid [.suspensionOrCancellationOfProfessionalLicense] true ∧
    ¬ hwRecommendationValid [.suspensionOrCancellationOfProfessionalLicense] false ∧
    ¬ hwRecommendationValid [.censure, .suspensionOrCancellationOfProfessionalLicense] false ∧
    (hwAllPenalties.filter hwPenaltyNeedsSpecificPeriod).length = 2 ∧
    hwFineCeilingRs = none ∧
    hwFineAllocationValid true 50000 50000 ∧ ¬ hwFineAllocationValid true 50000 20000 ∧
    hwFineAllocationValid false 50000 20000 ∧ ¬ hwFineAllocationValid false 50000 60000 := by
  decide +kernel

/-- `hwAllPenalties` omits no penalty. -/
theorem hw_all_penalties_complete (p : HwPenalty) : hwAllPenalties.contains p = true := by
  cases p <;> decide +kernel

def hwAppealText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 6(1)-(4)"
    pdfFile := harassPdf
    pdfPage := 7
    verbatim := "6. Appeal against minor and major penalties.-(1) Any party aggrieved by decision of the Competent Authority on whom minor or major penalty is imposed may within thirty days of written communication of decision prefer an appeal to an Ombudsperson established under section 7. (2) A complainant aggrieved by the decision of the Competent Authority may also prefer appeal within thirty days of the decision to the Ombudsperson. (3) The Appellate Authority may, on consideration of the appeal and any other relevant material, confirm, set aside, vary or modify the decision within thirty days in respect of which such appeal is made. It shall communicate the decision to both the parties and the employer. (4) Until such a time that the Ombudsperson is appointed the District Court shall have the jurisdiction to hear appeals against the decisions of Competent Authority and the provisions of subsections (1) to (3) shall mutatis mutandis apply." }

/-- Who is appealing the Competent Authority's decision (s. 6(1)–(2)). -/
inductive HwAppellant where
  | partyOnWhomPenaltyImposed
  | complainant
  deriving Repr, DecidableEq

/-- The event from which each appellant's thirty days run: for the penalized party, the written
communication of the decision (s. 6(1)); for the complainant, the decision itself (s. 6(2)). -/
def hwAppealTriggerDay (a : HwAppellant) (decisionDay writtenCommunicationDay : Nat) : Nat :=
  match a with
  | .partyOnWhomPenaltyImposed => writtenCommunicationDay
  | .complainant               => decisionDay

/-- An appeal is in time when preferred within thirty days of the appellant's trigger (s. 6). -/
abbrev hwAppealInTime (a : HwAppellant) (decisionDay writtenCommunicationDay appealDay : Nat) : Prop :=
  withinClock 30 (hwAppealTriggerDay a decisionDay writtenCommunicationDay) appealDay

/-- Forum for the appeal: the Ombudsperson, or the District Court until an Ombudsperson is appointed
(s. 6(1), (4)). -/
inductive HwAppealForum where
  | ombudsperson
  | districtCourt
  deriving Repr, DecidableEq

/-- Section 6(4)–(5): the District Court hears appeals only until the Ombudsperson is appointed. -/
def hwAppealForum (ombudspersonAppointed : Bool) : HwAppealForum :=
  if ombudspersonAppointed then .ombudsperson else .districtCourt

/-- The Appellate Authority may confirm, set aside, vary or modify the decision "within thirty
days" (s. 6(3)); the period is measured here from the day the appeal is preferred. -/
abbrev hwAppellateDecisionInTime (appealDay decisionDay : Nat) : Prop :=
  withinClock 30 appealDay decisionDay

/-- The two appeal clocks have different triggers: where the decision of day 0 is communicated in
writing on day 5, the penalized party may appeal up to day 35 but the complainant only up to day 30.
The forum is the District Court only while no Ombudsperson has been appointed. -/
theorem hw_appeal_clocks :
    hwAppealInTime .partyOnWhomPenaltyImposed 0 5 35 ∧
    ¬ hwAppealInTime .partyOnWhomPenaltyImposed 0 5 36 ∧
    hwAppealInTime .complainant 0 5 30 ∧ ¬ hwAppealInTime .complainant 0 5 31 ∧
    hwAppealForum true = .ombudsperson ∧ hwAppealForum false = .districtCourt ∧
    hwAppellateDecisionInTime 30 60 ∧ ¬ hwAppellateDecisionInTime 30 61 := by
  decide +kernel

def hwOmbudsQualText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 7(1)-(2)"
    pdfFile := harassPdf
    pdfPage := 7
    verbatim := "(1) The respective Governments shall appoint an Ombudsperson at the Federal and Provincial levels. (2) A person shall be qualified to be appointed as an Ombudsperson who has been a judge of High Court or qualified to be appointed as a judge of High Court." }

/-- Level at which an Ombudsperson is appointed (s. 7(1)). -/
inductive HwOmbudspersonLevel where
  | federal
  | provincial
  deriving Repr, DecidableEq

def foRelevantLegislationText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013"
    citation := "Section 2(b)-(c)"
    pdfFile := fedOmbudsPdf
    pdfPage := 3
    verbatim := "means an Ombudsman appointed under the relevant legislation and includes the Ombudsman appointed under section 21. | means, the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983 (P.O. No.l of 1983), the Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000 (XXXV of 2000), the Insurance Ordinance, 2000 (Ordinance No. XXXIX of 2000), the Banking Companies Ordinance, 1962 (LVII of 1962), and the Protection against Harassment of Women at the Workplace Act, 2010 (IV of 2010)." }

def foDisposalText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013"
    citation := "Section 9(5)"
    pdfFile := fedOmbudsPdf
    pdfPage := 4
    verbatim := "(5) The Ombudsman shall dispose of the complaint within a period of sixty days." }

def foReviewRepresentationText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013"
    citation := "Sections 13(1)-(2), 14(1)-(2), (5)"
    pdfFile := fedOmbudsPdf
    pdfPage := 5
    verbatim := "13. Review.-(1) The Ombudsman shall have the power to review any findings, recommendations, order or decision on a review petition made by an aggrieved party within thirty days of the findings, recommendations, order or decision. (2) The Ombudsman shall decide the review petition within forty five days. | 14. Representation.-(1) Any person or party aggrieved by a decision, order, findings or recommendations of an Ombudsman may file representation to the President within thirty days of the decision, order, findings or recommendations. (2) The operation of the impugned order, decision, findings or recommendation shall remain suspended for period of sixty days, if the representation is made as per sub-section (1). | (5) The representation shall be decided within ninety days." }

def foEligibilityPriorityText : StatutoryText :=
  { act := "Federal Ombudsmen Institutional Reforms Act, 2013"
    citation := "Sections 21, 24"
    pdfFile := fedOmbudsPdf
    pdfPage := 6
    verbatim := "21. Miscellaneous.-A woman, with an experience of atleast ten years in the matters relating to protection of women against harassment shall also be eligible to be appointed by the President as Ombudsman under the Protection against Harassment of Women at the Workplace Act, 2010 (IV of 2010). | 24. Overriding effect.-(1) The Provisions of this Act shall have effect notwithstanding anything contained in any other law for the time being in force. (2) In case there is a conflict between the provisions of this Act and the relevant legislation, the provisions of this Act to the extent of inconsistency, shall prevail." }

/-- Whether the Federal Ombudsmen Institutional Reforms Act, 2013 is applied to an Ombudsperson of
the given level. That Act names the Harassment Act among its "relevant legislation" (s. 2(c)) and
covers "an Ombudsman appointed under the relevant legislation" (s. 2(b)). Its title, preamble and
s. 21 (appointment "by the President") concern the *Federal* Ombudsmen, so it is applied here to the
Federal Ombudsperson only. That scoping is a reading recorded by this file. -/
def foActApplies : HwOmbudspersonLevel → Bool
  | .federal    => true
  | .provincial => false

/-- Years of experience "in the matters relating to protection of women against harassment" that
make a woman eligible under s. 21 of the 2013 Act. -/
def foWomanExperienceYears : Nat := 10

/-- Eligibility for appointment as Ombudsperson.

* Either level (Harassment Act s. 7(2)): a person who has been, or is qualified to be appointed as,
  a judge of a High Court.
* Federal Ombudsperson only (2013 Act s. 21): a woman with at least ten years' experience in
  matters relating to protection of women against harassment "shall also be eligible to be appointed
  by the President", whether or not she meets the High Court qualification. -/
def hwOmbudspersonQualified (level : HwOmbudspersonLevel)
    (hasBeenHighCourtJudge qualifiedToBeHighCourtJudge isWoman : Bool)
    (yearsOfHarassmentProtectionExperience : Nat) : Bool :=
  hasBeenHighCourtJudge || qualifiedToBeHighCourtJudge ||
    (foActApplies level && isWoman &&
      decide (foWomanExperienceYears ≤ yearsOfHarassmentProtectionExperience))

/-- Eligibility differs by level: the High Court qualification suffices everywhere; a woman with
ten years' relevant experience and no High Court qualification is eligible federally but not
provincially; nine years are not enough; and the experience route is open to women only. -/
theorem hw_ombudsperson_eligibility (level : HwOmbudspersonLevel) (w : Bool) (y : Nat) :
    hwOmbudspersonQualified level true false w y = true ∧
    hwOmbudspersonQualified level false true w y = true ∧
    hwOmbudspersonQualified .federal false false true 10 = true ∧
    hwOmbudspersonQualified .provincial false false true 10 = false ∧
    hwOmbudspersonQualified .provincial false false true 40 = false ∧
    hwOmbudspersonQualified .federal false false true 9 = false ∧
    hwOmbudspersonQualified .federal false false false 30 = false ∧
    hwOmbudspersonQualified level false false false y = false := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  cases level <;> rfl

def hwOmbudsInquiryText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 8(1)-(2), (6)"
    pdfFile := harassPdf
    pdfPage := 8
    verbatim := "(1) Any complainant shall have the option to prefer a complaint either to the Ombudsperson or the Inquiry Committee. (2) The Ombudsperson shall within 3 days of receiving a complaint issue a written show cause notice to the accused. The accused, after the receipt of written notice, shall submit written defense to the Ombudsperson within five days and his failure to do so without reasonable cause the Ombudsperson may precede ex-parte. | (6) The Ombudsperson shall decide a case or appeal, as the case may be, within a period of ninety days." }

/-- Where a complaint may be lodged at the complainant's option (s. 8(1)). -/
inductive HwComplaintForum where
  | ombudsperson
  | inquiryCommittee
  deriving Repr, DecidableEq

/-- Days the accused has to submit a written defence, by forum: seven days before the Inquiry
Committee (s. 4(1)(b)) and five days before the Ombudsperson (s. 8(2)). -/
def hwDefenceDays : HwComplaintForum → Nat
  | .inquiryCommittee => 7
  | .ombudsperson     => 5

/-- The Ombudsperson issues a written show-cause notice within 3 days of receiving the complaint
(s. 8(2)). -/
abbrev hwShowCauseInTime (complaintReceivedDay noticeDay : Nat) : Prop :=
  withinClock 3 complaintReceivedDay noticeDay

/-- Written defence to the Ombudsperson within five days after receipt of the notice (s. 8(2)). -/
abbrev hwOmbudspersonDefenceInTime (noticeReceivedDay defenceDay : Nat) : Prop :=
  withinClock (hwDefenceDays .ombudsperson) noticeReceivedDay defenceDay

/-- Days within which the Ombudsperson decides "a case or appeal" under s. 8(6) of the Harassment
Act (inserted in 2022). The sub-section does not name its starting point. For the Federal
Ombudsperson a different period is stated by the 2013 Act: see `foComplaintDisposalDays` and
`hwComplaintDecisionDaysStated`. -/
def hwOmbudspersonDecisionDays : Nat := 90

/-- The Ombudsperson's decision falls within the ninety days of s. 8(6) of the Harassment Act,
measured from the day the case or appeal came before the Ombudsperson. -/
abbrev hwOmbudspersonDecisionInTime (receivedDay decisionDay : Nat) : Prop :=
  withinClock hwOmbudspersonDecisionDays receivedDay decisionDay

/-- Days within which an Ombudsman to whom the 2013 Act applies "shall dispose of the complaint"
(s. 9(5) of that Act). -/
def foComplaintDisposalDays : Nat := 60

/-- A complaint is disposed of within the sixty days of s. 9(5) of the 2013 Act, measured from the
day the complaint was received. -/
abbrev foComplaintDisposedInTime (receivedDay decisionDay : Nat) : Prop :=
  withinClock foComplaintDisposalDays receivedDay decisionDay

/-- The two provisions that state a period for an Ombudsperson's decision on a complaint. -/
inductive HwDecisionPeriodSource where
  /-- Harassment Act s. 8(6), inserted by Act V of 2022: "a case or appeal … within a period of
  ninety days". -/
  | harassmentActSection8_6
  /-- Federal Ombudsmen Institutional Reforms Act, 2013 s. 9(5): "dispose of the complaint within a
  period of sixty days". -/
  | federalOmbudsmenActSection9_5
  deriving Repr, DecidableEq

/-- The period each provision states for a complaint before an Ombudsperson of the given level
(`none` where the provision is not applied to that level). A Federal complaint has two stated
periods. -/
def hwComplaintDecisionDaysStated (level : HwOmbudspersonLevel) :
    HwDecisionPeriodSource → Option Nat
  | .harassmentActSection8_6       => some hwOmbudspersonDecisionDays
  | .federalOmbudsmenActSection9_5 =>
      if foActApplies level then some foComplaintDisposalDays else none

/-- Which of the two periods this file treats as controlling for a Federal complaint: neither.
Section 24(2) of the 2013 Act says its provisions prevail over the relevant legislation "to the
extent of inconsistency"; s. 8(6) of the Harassment Act was inserted later, in 2022, and is the
more specific provision. Which of those two considerations governs is a question of statutory
interpretation that this file leaves open. Both clocks are stated; a decision that keeps the
shorter one keeps both (`hw_federal_complaint_clocks`). -/
def hwFederalComplaintPeriodResolvedHere : Option Nat := none

/-- The Ombudsperson route gives the accused two days fewer to answer than the Inquiry Committee
route, and the Harassment Act states two different decision periods for an appeal: thirty days in
s. 6(3) and ninety days in s. 8(6). -/
theorem hw_ombudsperson_route :
    hwDefenceDays .ombudsperson + 2 = hwDefenceDays .inquiryCommittee ∧
    hwShowCauseInTime 0 3 ∧ ¬ hwShowCauseInTime 0 4 ∧
    hwOmbudspersonDefenceInTime 3 8 ∧ ¬ hwOmbudspersonDefenceInTime 3 9 ∧
    hwOmbudspersonDecisionInTime 0 90 ∧ ¬ hwOmbudspersonDecisionInTime 0 91 ∧
    ¬ hwAppellateDecisionInTime 0 60 ∧ hwOmbudspersonDecisionInTime 0 60 := by
  decide +kernel

/-- **Two stated clocks for a Federal complaint.** Sixty days under s. 9(5) of the 2013 Act and
ninety under s. 8(6) of the Harassment Act; only the latter is stated for a Provincial
Ombudsperson. A decision on day 75 keeps s. 8(6) and misses s. 9(5). This file selects neither as
controlling. -/
theorem hw_federal_complaint_clocks :
    hwComplaintDecisionDaysStated .federal .harassmentActSection8_6 = some 90 ∧
    hwComplaintDecisionDaysStated .federal .federalOmbudsmenActSection9_5 = some 60 ∧
    hwComplaintDecisionDaysStated .provincial .harassmentActSection8_6 = some 90 ∧
    hwComplaintDecisionDaysStated .provincial .federalOmbudsmenActSection9_5 = none ∧
    foComplaintDisposedInTime 0 60 ∧ ¬ foComplaintDisposedInTime 0 61 ∧
    hwOmbudspersonDecisionInTime 0 75 ∧ ¬ foComplaintDisposedInTime 0 75 ∧
    hwFederalComplaintPeriodResolvedHere = none := by
  decide +kernel

/-- A decision that keeps the sixty days of the 2013 Act also keeps the ninety days of the
Harassment Act, so it is in time on either reading. -/
theorem hw_sixty_day_decision_keeps_both {r d : Nat} (h : foComplaintDisposedInTime r d) :
    hwOmbudspersonDecisionInTime r d :=
  withinClock_mono (by decide +kernel) h

def hwRepresentationText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 9"
    pdfFile := harassPdf
    pdfPage := 8
    verbatim := "9. Representation to President or Governor.-Any person aggrieved by a decision of Ombudsperson under subsection (5) of section 8, may, within thirty days of decision, make a representation to the President or Governor as the case may be, who may pass such order thereon as he may deem fit the President or the Governor, as the case may be, shall decide such representation within ninety days." }

/-- Representation to the President or Governor within thirty days of the Ombudsperson's decision
(Harassment Act s. 9). Section 9 is confined to "a decision of Ombudsperson under subsection (5) of
section 8"; see `hwRemedyStated`. -/
abbrev hwRepresentationInTime (ombudspersonDecisionDay representationDay : Nat) : Prop :=
  withinClock 30 ombudspersonDecisionDay representationDay

/-- The President or Governor decides the representation within ninety days (s. 9, as amended in
2022); the period is measured here from the day the representation is made. -/
abbrev hwRepresentationDecidedInTime (representationDay decisionDay : Nat) : Prop :=
  withinClock 90 representationDay decisionDay

/-- A matter taken directly to the Ombudsperson and then by representation to the President or
Governor under s. 9 is finally decided within 210 days when every stage keeps to the periods of the
Harassment Act itself (ninety, thirty and ninety days). -/
theorem hw_ombudsperson_to_final_decision_210_days {c o r f : Nat}
    (h1 : hwOmbudspersonDecisionInTime c o) (h2 : hwRepresentationInTime o r)
    (h3 : hwRepresentationDecidedInTime r f) :
    withinClock 210 c f :=
  withinClock_trans (withinClock_trans h1 h2) h3

/-- Remedies stated against an Ombudsperson's decision. -/
inductive HwPostDecisionRemedy where
  /-- Harassment Act s. 9: representation to the President or Governor against "a decision of
  Ombudsperson under subsection (5) of section 8". -/
  | representationUnderHarassmentActSection9
  /-- 2013 Act s. 13: review petition to the Ombudsman. -/
  | reviewUnderFederalOmbudsmenActSection13
  /-- 2013 Act s. 14: representation to the President. -/
  | representationUnderFederalOmbudsmenActSection14
  deriving Repr, DecidableEq

/-- Whether the text states the remedy for a decision of an Ombudsperson of the given level. The
s. 9 representation lies only against a decision recorded under s. 8(5); the review and
representation of the 2013 Act are stated for an Ombudsman to whom that Act applies, against any
"findings, recommendations, order or decision". For a Federal decision under s. 8(5) all three are
stated; this file does not decide whether s. 14 of the 2013 Act displaces s. 9 of the Harassment
Act or runs alongside it. -/
def hwRemedyStated (level : HwOmbudspersonLevel) (decisionUnderSection8_5 : Bool) :
    HwPostDecisionRemedy → Bool
  | .representationUnderHarassmentActSection9        => decisionUnderSection8_5
  | .reviewUnderFederalOmbudsmenActSection13         => foActApplies level
  | .representationUnderFederalOmbudsmenActSection14 => foActApplies level

/-- Days for invoking each remedy, from the decision: thirty in every case (Harassment Act s. 9;
2013 Act ss. 13(1), 14(1)). -/
def hwRemedyFilingDays : HwPostDecisionRemedy → Nat
  | .representationUnderHarassmentActSection9        => 30
  | .reviewUnderFederalOmbudsmenActSection13         => 30
  | .representationUnderFederalOmbudsmenActSection14 => 30

/-- Days for deciding each remedy: ninety for a representation (Harassment Act s. 9; 2013 Act
s. 14(5)) and forty-five for a review (2013 Act s. 13(2)). -/
def hwRemedyDecisionDays : HwPostDecisionRemedy → Nat
  | .representationUnderHarassmentActSection9        => 90
  | .reviewUnderFederalOmbudsmenActSection13         => 45
  | .representationUnderFederalOmbudsmenActSection14 => 90

/-- The remedy is invoked within its period, measured from the Ombudsperson's decision. -/
abbrev hwRemedyInvokedInTime (r : HwPostDecisionRemedy) (decisionDay filingDay : Nat) : Prop :=
  withinClock (hwRemedyFilingDays r) decisionDay filingDay

/-- The remedy is decided within its period, measured here from the day it was invoked. -/
abbrev hwRemedyDecidedInTime (r : HwPostDecisionRemedy) (filingDay decidedDay : Nat) : Prop :=
  withinClock (hwRemedyDecisionDays r) filingDay decidedDay

/-- Days for which the impugned order remains suspended when a representation is made to the
President in time under s. 14 of the 2013 Act (s. 14(2)). Section 9 of the Harassment Act states
no suspension. -/
def foRepresentationSuspensionDays : Nat := 60

/-- **Federal and Provincial remedies differ.** Against a Provincial Ombudsperson's s. 8(5) decision
the only stated remedy is the s. 9 representation; against a Federal Ombudsperson's the review and
the representation of the 2013 Act are stated as well. The s. 9 representation is not stated for a
decision other than one under s. 8(5). Every remedy is invoked within thirty days; a review is
decided in forty-five days and a representation in ninety. -/
theorem hw_post_decision_remedies (r : HwPostDecisionRemedy) (level : HwOmbudspersonLevel) :
    hwRemedyStated .provincial true .representationUnderHarassmentActSection9 = true ∧
    hwRemedyStated .provincial true .reviewUnderFederalOmbudsmenActSection13 = false ∧
    hwRemedyStated .provincial true .representationUnderFederalOmbudsmenActSection14 = false ∧
    hwRemedyStated .federal true r = true ∧
    hwRemedyStated level false .representationUnderHarassmentActSection9 = false ∧
    hwRemedyFilingDays r = 30 ∧
    hwRemedyInvokedInTime r 0 30 ∧ ¬ hwRemedyInvokedInTime r 0 31 ∧
    hwRemedyDecidedInTime .reviewUnderFederalOmbudsmenActSection13 30 75 ∧
    ¬ hwRemedyDecidedInTime .reviewUnderFederalOmbudsmenActSection13 30 76 ∧
    hwRemedyDecidedInTime .representationUnderFederalOmbudsmenActSection14 30 120 ∧
    ¬ hwRemedyDecidedInTime .representationUnderFederalOmbudsmenActSection14 30 121 ∧
    foRepresentationSuspensionDays = 60 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl⟩
  · cases r <;> rfl
  · cases r <;> rfl
  · cases r <;> decide +kernel
  · cases r <;> decide +kernel

def hwOmbudsPenaltyText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 10(2)"
    pdfFile := harassPdf
    pdfPage := 9
    verbatim := "shall while making the decision on the complaint may impose any of the minor or major penalties specified in subsection (4) of section 4." }

/-- Section 10(2): the Ombudsperson may impose any of the minor or major penalties of s. 4(4). The
penalties of s. 4(4) are listed "as applicable", so the same applicability condition carries over:
licence action only against an accused who holds a professional license. -/
def hwOmbudspersonMayImpose (p : HwPenalty) (accusedHoldsProfessionalLicense : Bool) : Bool :=
  hwPenaltyApplicable p accusedHoldsProfessionalLicense

def hwEmployerText : StatutoryText :=
  { act := "Protection against Harassment of Women at the Workplace Act, 2010"
    citation := "Section 11(2)-(3)"
    pdfFile := harassPdf
    pdfPage := 9
    verbatim := "(2) The management shall display copies of the Code in English as well as in language understood by the majority of employees at conspicuous place in the organization and the workplace within six months of the commencement of this Act. (3). On failure of an employer to comply with the provisions of this section any employee of an organization may file a petition before the District Court and on having been found guilty the employer shall be liable to fine which may extend to one hundred thousand rupees but shall not be less than twenty-five thousand rupees." }

/-- Months from commencement within which the Code of Conduct is displayed (s. 11(2)). -/
def hwCodeDisplayMonths : Nat := 6

/-- Fine on an employer found guilty by the District Court of failing to comply with s. 11: it may
extend to one hundred thousand rupees and is not less than twenty-five thousand (s. 11(3)). -/
def hwEmployerBand : PenaltyBand := ⟨0, 0, 25000, some 100000, false, true⟩

/-- The employer's liability is a fine only, between Rs. 25,000 and Rs. 100,000 inclusive. -/
theorem hw_employer_fine_band (p f : Nat) :
    (sentenceValid hwEmployerBand p f → p = 0 ∧ 25000 ≤ f ∧ f ≤ 100000) ∧
    sentenceValid hwEmployerBand 0 25000 ∧ ¬ sentenceValid hwEmployerBand 0 24999 ∧
    sentenceValid hwEmployerBand 0 100000 ∧ ¬ sentenceValid hwEmployerBand 0 100001 ∧
    hwCodeDisplayMonths = 6 ∧ hwOmbudspersonMayImpose .dismissalFromService false = true ∧
    hwOmbudspersonMayImpose .suspensionOrCancellationOfProfessionalLicense false = false :=
  ⟨fun h => ⟨(sentence_fine_only rfl h).1, h.2.2.2.2.1 (sentence_fine_only rfl h).2,
             sentence_fine_le_cap rfl h⟩,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

/-! ## 3. Telegraph Act, 1885 (XIII of 1885)

Imprisonment terms are counted in whole months (one year = 12 months), so a term shorter than one
month is not representable; `0` months means that no imprisonment is imposed. -/

def tgCommencementText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Section 1(3)"
    pdfFile := telegraphPdf
    pdfPage := 4
    verbatim := "(3) It shall come into force on the first day of October, 1885." }

/-- Date on which the Act came into force (s. 1(3)). -/
def tgCommencementDate : CalDate := ⟨1885, 10, 1⟩

def tgRuleFinesText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Section 7(3)"
    pdfFile := telegraphPdf
    pdfPage := 7
    verbatim := "Provided that the fines so prescribed shall not exceed the following limits, namely:- (i) when the person licensed under this Act is punishable for the breach, one thousand rupees, and in the case of a continuing breach a further fine of two hundred rupees for every day after the first during the whole or any part of which the breach continues; (ii) when a servant of the person so licensed, or any other person, is punishable for the breach, one-fourth of the amounts specified in clause (i)." }

/-- Ceiling on a fine prescribed by rules under s. 7 for a breach lasting `daysOfBreach` days
(`1` for a breach that does not continue). A licensee: one thousand rupees plus two hundred rupees
for every day after the first; a servant of the licensee or any other person: one-fourth of those
amounts (s. 7(3), proviso). -/
def tgRuleFineCeilingRs (isLicensee : Bool) (daysOfBreach : Nat) : Nat :=
  if isLicensee then 1000 + 200 * (daysOfBreach - 1) else 250 + 50 * (daysOfBreach - 1)

/-- Constructive zero-axiom helper: `4 * (250 + 50 * k) = 1000 + 200 * k`. -/
theorem z_quarter_scale (k : Nat) : 4 * (250 + 50 * k) = 1000 + 200 * k := by
  have h : 4 * (50 * k) = 200 * k := (Statutes.z_mul_assoc 4 50 k).symm
  have h1 : 4 * 250 = 1000 := rfl
  calc 4 * (250 + 50 * k) = 4 * 250 + 4 * (50 * k) := Nat.mul_add 4 250 (50 * k)
    _ = 1000 + 200 * k := by rw [h, h1]

/-- For a breach of any length, the ceiling for a servant or other person is exactly one-fourth of
the licensee's ceiling. -/
theorem tg_rule_fine_servant_is_one_fourth (days : Nat) :
    4 * tgRuleFineCeilingRs false days = tgRuleFineCeilingRs true days :=
  z_quarter_scale (days - 1)

/-- Rule-fine ceilings: Rs. 1,000 and Rs. 250 for a single-day breach; Rs. 1,400 and Rs. 350 for a
breach continuing over three days (two days "after the first"). -/
theorem tg_rule_fine_examples :
    tgRuleFineCeilingRs true 1 = 1000 ∧ tgRuleFineCeilingRs false 1 = 250 ∧
    tgRuleFineCeilingRs true 3 = 1400 ∧ tgRuleFineCeilingRs false 3 = 350 := by
  decide +kernel

def tgLocalDisputeText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Section 15"
    pdfFile := telegraphPdf
    pdfPage := 10
    verbatim := "15. Disputes between telegraph authority and local authority.-(1) If any dispute arises between the telegraph authority and a local authority in consequence of the local authority refusing the permission referred to in section 10, clause (c), or prescribing any condition under section 12, or in consequence of the telegraph authority omitting to comply with a requisition made under section 13, or otherwise in respect of the exercise of the powers conferred by this Act, it shall be determined by such officer as the Federal Government may appoint either generally or specially in this behalf. (2) An appeal from the determination of the officer so appointed shall lie to the Federal Government; and the order of the Federal Government shall be final." }

/-- Forums the Act assigns to disputes arising from the placing of telegraph lines and posts. -/
inductive TgForum where
  | officerAppointedByFederalGovernment
  | federalGovernment
  | districtJudge
  | districtMagistrate
  deriving Repr, DecidableEq

/-- A dispute between the telegraph authority and a local authority is determined by an officer
appointed by the Federal Government (s. 15(1)). -/
def tgLocalAuthorityDisputeForum : TgForum := .officerAppointedByFederalGovernment

/-- The appeal from that officer lies to the Federal Government, whose order is final (s. 15(2)). -/
def tgLocalAuthorityDisputeAppealForum : TgForum := .federalGovernment

/-- The Federal Government's order on appeal under s. 15(2) is final. -/
def tgLocalAuthorityAppealOrderFinal : Bool := true

def tgRemovalTenderText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Section 17(1), proviso"
    pdfFile := telegraphPdf
    pdfPage := 11
    verbatim := "Provided that, if compensation has been paid under section 10, clause (d), he shall, when making the requisition, tender to the telegraph authority the amount requisite to defray the expense of the removal or alteration, or half of the amount paid as compensation, whichever may be the smaller sum." }

/-- Section 17(1), proviso: where compensation was paid under s. 10(d), the person requiring removal
or alteration tenders the removal expense or half of the compensation paid, whichever is the smaller
sum. To keep "half" exact for odd amounts the comparison is made on doubled figures:
`min (2 * expense) compensation ≤ 2 * tender`. No tender is required where no compensation was
paid. -/
abbrev tgTenderSufficient (compensationPaid : Bool)
    (removalExpenseRs compensationPaidRs tenderRs : Nat) : Prop :=
  compensationPaid = true → min (2 * removalExpenseRs) compensationPaidRs ≤ 2 * tenderRs

/-- Tendering the full removal expense always satisfies the proviso. -/
theorem tg_tender_full_expense_suffices (paid : Bool) (expense comp : Nat) :
    tgTenderSufficient paid expense comp expense :=
  fun _ => Statutes.z_min_le_left (2 * expense) comp

/-- Tendering at least half of the compensation paid always satisfies the proviso, however costly
the removal. -/
theorem tg_tender_half_compensation_suffices (paid : Bool) {expense comp tender : Nat}
    (h : comp ≤ 2 * tender) : tgTenderSufficient paid expense comp tender :=
  fun _ => Nat.le_trans (Statutes.z_min_le_right (2 * expense) comp) h

/-- Tender examples: with a Rs. 1,000 removal and Rs. 600 compensation the tender is Rs. 300 (half
the compensation); with a Rs. 200 removal and Rs. 1,000 compensation it is Rs. 200 (the expense);
with no compensation paid nothing need be tendered. -/
theorem tg_tender_examples :
    tgTenderSufficient true 1000 600 300 ∧ ¬ tgTenderSufficient true 1000 600 299 ∧
    tgTenderSufficient true 200 1000 200 ∧ ¬ tgTenderSufficient true 200 1000 199 ∧
    tgTenderSufficient false 1000 600 0 := by
  decide +kernel

def tgNoticeText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Section 19A(1)-(2)"
    pdfFile := telegraphPdf
    pdfPage := 12
    verbatim := "shall give not less than one month’s notice in writing of the intended exercise of such right to the telegraph authority, or to any telegraph officer whom the telegraph authority may empower in this behalf. | order such person to abstain from dealing with such property in such manner for a period not exceeding one month from the date of his order" }

/-- Section 19A(1): not less than one month's written notice before exercising a legal right in a
way likely to damage a telegraph line or interrupt communication. The arguments are completed-month
indices on a common timeline, so the test requires the exercise to fall at least one whole month
index after the notice; it does not decide a case that turns on the days within those months.
Sub-section (3), which relaxes the notice where there is imminent danger of personal injury, is
`tgNoticeDeemedGiven`. -/
abbrev tgNoticeAdequate (noticeGivenMonth exerciseMonth : Nat) : Prop :=
  noticeGivenMonth + 1 ≤ exerciseMonth

def tgUrgentNoticeText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Section 19A(3)"
    pdfFile := telegraphPdf
    pdfPage := 12
    verbatim := "(3) A person dealing with any property in the manner referred to in sub-section (1) with the bona fide intention of averting imminent danger of personal injury to himself or any other human being shall be deemed to have complied with the provisions of the said sub-section if he gives such notice of the intended exercise of the right as is in the circumstances possible, or where no such previous notice can be given without incurring the imminent danger referred to above, if he forthwith gives notice of the actual exercise of such right to the authority or officer specified in the said sub-section." }

/-- Section 19A(3): a person acting with the bona fide intention of averting "imminent danger of
personal injury to himself or any other human being" (personal injury, not only danger to life) is
deemed to have complied with sub-section (1) if he gives such prior notice as is possible in the
circumstances, or, where no prior notice can be given without incurring the danger, if he forthwith
gives notice of the actual exercise of the right. -/
def tgNoticeDeemedGiven (bonaFideAvertingImminentDangerOfPersonalInjury gaveSuchPriorNoticeAsPossible
    priorNoticeImpossibleWithoutIncurringDanger gaveNoticeOfActualExerciseForthwith : Bool) : Bool :=
  bonaFideAvertingImminentDangerOfPersonalInjury &&
    (gaveSuchPriorNoticeAsPossible ||
      (priorNoticeImpossibleWithoutIncurringDanger && gaveNoticeOfActualExerciseForthwith))

/-- Compliance with s. 19A(1): the one month's notice was given, or compliance is deemed under
sub-section (3). -/
def tgCompliedWithSection19A1 (oneMonthNoticeGiven deemedCompliantUnderSubsection3 : Bool) : Bool :=
  oneMonthNoticeGiven || deemedCompliantUnderSubsection3

/-- Section 19A(2): a Magistrate's order to abstain may run for a period not exceeding one month
from its date. -/
abbrev tgAbstentionOrderValid (months : Nat) : Prop := months ≤ 1

def tgUnauthorizedText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Sections 20(1)-(2), 20A, 21"
    pdfFile := telegraphPdf
    pdfPage := 13
    verbatim := "20. Establishing, maintaining or working unauthorized telegraph.-(1) If any person establishes, maintains or works a telegraph within Pakistan in contravention of the provisions of section 4 or otherwise than as permitted by rules made under that section, he shall be punished, if the telegraph is a wireless telegraph, with imprisonment which may extend to three years, or with fine, or with both, and, in any other case, with a fine which may extend to one thousand rupees. (2) Notwithstanding anything contained in the Code of Criminal Procedure, 1898 (V of 1898), offences under this section in respect of a wireless telegraph shall, for the purposes of the said Code, be bailable and non-cognizable. | 20A. Breach of condition of license.-If the holder of a license granted under section 4 contravenes any condition contained in his license, he shall be punished with fine which may extend to one thousand rupees, and with a further fine which may extend to five hundred rupees for every week during which the breach of the condition continues. | 21. Using unauthorized telegraphs.-If any person, knowing or having reason to believe that a telegraph has been established or is maintained or worked, in contravention of this Act, transmits or receives any message by such telegraph, or performs any service incidental thereto, or delivers any message for transmission by such telegraph, or accepts delivery of any message sent thereby, he shall be punished with fine which may extend to fifty rupees." }

/-- Offences of Part IV that carry a single punishment band (ss. 20, 21, 23–25D, 26–30). The two
continuing-fine provisions, ss. 20A and 22, are stated separately below. -/
inductive TgOffence where
  | unauthorizedWirelessTelegraph         -- s. 20(1), wireless
  | unauthorizedOtherTelegraph            -- s. 20(1), any other case
  | usingUnauthorizedTelegraph            -- s. 21
  | intrusionOrObstruction                -- s. 23
  | intrusionToLearnContents              -- s. 24
  | intentionalDamageOrTampering          -- s. 25
  | damageInterruptingCommunication       -- s. 25A
  | theftOfTelegraphLine                  -- s. 25B
  | tamperingForWrongfulLossOrGain        -- s. 25C
  | annoyingOrObnoxiousCalls              -- s. 25D
  | officerSecretingInterceptingDisclosing -- s. 26
  | officerFraudulentUnpaidMessage        -- s. 27
  | officerMisconduct                     -- s. 28
  | fabricatedOrObsceneMessage            -- s. 29
  | imitatingDepartmentDocumentsOrStamps  -- s. 29A
  | retainingMisdeliveredMessage          -- s. 30
  deriving Repr, DecidableEq

/-- Fine ceiling for breach of a licence condition continuing for `weeksContinuing` weeks: one
thousand rupees plus five hundred rupees for every week during which the breach continues
(s. 20A). -/
def tgLicenceBreachFineCeilingRs (weeksContinuing : Nat) : Nat := 1000 + 500 * weeksContinuing

/-- Offences under s. 20 in respect of a wireless telegraph are bailable and non-cognizable
(s. 20(2)). -/
def tgWirelessOffenceBailableNonCognizable : Bool := true

def tgIntrusionText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Sections 22-25"
    pdfFile := telegraphPdf
    pdfPage := 14
    verbatim := "22. Opposing establishment of telegraphs on railway land.-If the Railway Administration or an officer of the Railway Administration neglects or refuses to comply with the provisions of section 6, it or he shall be punished with fine which may extend to one thousand rupees for every day during which the neglect or refusal continues. | he shall be punished with fine which may extend to five hundred rupees. | 24. Unlawfully attempting to learn contents of messages.-If any person does any of the acts mentioned in section 23 with the intention of unlawfully learning the contents of any message, or of committing any offence punishable under this Act, he may (in addition to the fine with which he is punishable under section 23) be punished with imprisonment for a term which may extend to one year. | damages, removes, tampers with or touches any battery, machinery, telegraph line, post or other thing whatever, being part of or used in or about any telegraph or in the working thereof, he shall be punished with imprisonment for a term which may extend to three years, or with fine, or with both." }

/-- Fine ceiling where the Railway Administration or its officer neglects or refuses to comply with
s. 6: one thousand rupees for every day during which the neglect or refusal continues (s. 22). -/
def tgRailwayRefusalFineCeilingRs (daysContinuing : Nat) : Nat := 1000 * daysContinuing

def tgLineOffencesText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Sections 25A-25D"
    pdfFile := telegraphPdf
    pdfPage := 15
    verbatim := "25A. Injury to or interference with a telegraph line or post.-If, in any case not provided for by section 25, any person deals with any property and thereby wilfully or negligently damages any telegraph line,post or works duly placed on such property in accordance with the provisions of this Act, he shall be liable to pay the telegraph authority such expenses (if any) as may be incurred in making good such damage, and shall also, if the telegraphic communication is by reason of the damage so caused interrupted, be punishable with a fine which may extend to one thousand rupees: | 25B. Theft of telegraph line.-If any person commits theft of a telegraph line, copper wire, cable or cable accessory, he shall be punished with rigorous imprisonment for a term which is not less than one year and not more than seven years and also with fine. | 25C. Penalty for tampering, etc., of telegraph line.-Any person, including a telegraph officer, who tampers with or uses a telegraph line or telegraph in order to cause wrongful loss to the Government or to any subscriber or to cause wrongful gain to any subscriber or any other person shall, without prejudice to any action which the telegraph authority is competent to take under this Act, be punishable with rigorous imprisonment for a term which is not less than one year and not more than seven years, with or without fine. | 25D. Penalty for causing annoyance, etc.-Any person, including a telegraph officer, who uses any telephone, public or private, for causing annoyance or intimidation to any person, whether a subscriber or not, or for obnoxious calls shall, without prejudice to any other action which the telegraph authority is competent to take under this Act, be punishable with imprisonment for a term which may extend to three years, or with fine, or with both." }

/-- Whether s. 25A reaches the case. Main clause: the case is "not provided for by section 25", and
the person "deals with any property and thereby wilfully or negligently damages" a telegraph line,
post or works duly placed on it. Proviso: the section does not apply where the damage or
interruption is caused in the legal exercise of a right by a person who complied with s. 19A(1)
(see `tgCompliedWithSection19A1`). -/
def tgSection25AApplies (caseProvidedForBySection25
    dealtWithPropertyAndWilfullyOrNegligentlyDamagedLine legalExerciseOfRight
    compliedWithSection19A1 : Bool) : Bool :=
  !caseProvidedForBySection25 && dealtWithPropertyAndWilfullyOrNegligentlyDamagedLine &&
    !(legalExerciseOfRight && compliedWithSection19A1)

/-- Where s. 25A applies the person is liable for the expenses (if any) of making good the damage;
the fine of up to one thousand rupees is incurred only "if the telegraphic communication is by
reason of the damage so caused interrupted". -/
def tgSection25AFineLiable (section25AApplies communicationInterrupted : Bool) : Bool :=
  section25AApplies && communicationInterrupted

def tgOfficerOffencesText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Sections 26-29"
    pdfFile := telegraphPdf
    pdfPage := 16
    verbatim := "he shall be punished with imprisonment for a term which may extend to three years or with fine, or with both. | 27. Telegraph officer fraudulently sending messages without payment.-If any telegraph officer transmits by telegraph any message on which the charge prescribed by the Federal Government, or by a person licensed under this Act, as the case may be, has not been paid, intending thereby to defraud the Federal Government or that person, he shall be punished with imprisonment for a term which may extend to three years, or with fine, or with both. | 28. Misconduct.-If any telegraph officer, or any person not being a telegraph officer but having official duties connected with any office which is used as a telegraph office, is guilty of any act of drunkenness, carelessness or other misconduct whereby the correct transmission or the delivery of any message is impeded or delayed, or if any telegraph officer loiters or delays in the transmission or delivery of any message, he shall be punished with imprisonment for a term which may extend to three months, or with fine which may extend to one hundred rupees, or with both. | 29. Sending fabricated or obscene messages.-any person transmits or causes to be transmitted by telegraph a message which he knows or has reason to believe to be false or fabricated, or a message which is indecent or obscene, he shall be punished with imprisonment for a term which may extend to three years, or with fine, or with both." }

def tgMinorOffencesText : StatutoryText :=
  { act := "Telegraph Act, 1885"
    citation := "Sections 29A, 30, 32"
    pdfFile := telegraphPdf
    pdfPage := 17
    verbatim := "he shall be punished with fine which may extend to fifty rupees. | 30. Retaining a message delivered by mistake.-If any person fraudulently retains, or wilfully secretes, makes away with or detains a message which ought to have been delivered to some other person, or, being required by a telegraph officer to deliver up any such message, neglects or refuses to do so, he shall be punished with imprisonment for a term which may extend to two years, or with fine, or with both. | 32. Attempts to commit offences.-Whoever attempts to commit any offence punishable under this Act shall be punished with the punishment herein provided for the offence." }

/-- Punishment band for each Part IV offence, exactly as worded in the sections quoted above.

* "imprisonment …, or with fine, or with both" with no stated amount gives a non-mandatory fine
  with no stated ceiling; such a fine "shall not be excessive" (`uncappedFineLawful`), which the
  band itself does not test;
* s. 24 lets the Court add imprisonment of up to one year "in addition to the fine" of up to
  Rs. 500 under s. 23, so the fine limb stays mandatory and the imprisonment optional;
* s. 25B is rigorous imprisonment of one to seven years "and also with fine";
* s. 25C is rigorous imprisonment of one to seven years "with or without fine";
* the band records terms and amounts only; the description of imprisonment named by ss. 25B and
  25C is recorded in `tgPrisonKindNamed`;
* s. 25A also makes the offender liable for the cost of making good the damage, which is not part
  of the band, and its fine is incurred only where communication is interrupted
  (`tgSection25AFineLiable`). -/
def tgBand : TgOffence → PenaltyBand
  | .unauthorizedWirelessTelegraph          => bandPrisonOrFineOrBoth 36 none
  | .unauthorizedOtherTelegraph             => bandFineOnly 1000
  | .usingUnauthorizedTelegraph             => bandFineOnly 50
  | .intrusionOrObstruction                 => bandFineOnly 500
  | .intrusionToLearnContents               => ⟨0, 12, 0, some 500, false, true⟩
  | .intentionalDamageOrTampering           => bandPrisonOrFineOrBoth 36 none
  | .damageInterruptingCommunication        => bandFineOnly 1000
  | .theftOfTelegraphLine                   => ⟨12, 84, 0, none, true, true⟩
  | .tamperingForWrongfulLossOrGain         => ⟨12, 84, 0, none, true, false⟩
  | .annoyingOrObnoxiousCalls               => bandPrisonOrFineOrBoth 36 none
  | .officerSecretingInterceptingDisclosing => bandPrisonOrFineOrBoth 36 none
  | .officerFraudulentUnpaidMessage         => bandPrisonOrFineOrBoth 36 none
  | .officerMisconduct                      => bandPrisonOrFineOrBoth 3 (some 100)
  | .fabricatedOrObsceneMessage             => bandPrisonOrFineOrBoth 36 none
  | .imitatingDepartmentDocumentsOrStamps   => bandFineOnly 50
  | .retainingMisdeliveredMessage           => bandPrisonOrFineOrBoth 24 none

/-- An attempt to commit any offence under the Act carries the punishment provided for the offence
(s. 32). -/
def tgAttemptBand (o : TgOffence) : PenaltyBand := tgBand o

/-- Description of imprisonment the section names: "rigorous imprisonment" in ss. 25B and 25C; the
other sections say only "imprisonment". -/
def tgPrisonKindNamed : TgOffence → Option PrisonKind
  | .theftOfTelegraphLine           => some .rigorous
  | .tamperingForWrongfulLossOrGain => some .rigorous
  | _                               => none

/-- The sentence is within the offence's band, of the description of imprisonment the section
names, and (where the section states no fine amount) carries no excessive fine. -/
abbrev tgSentenceOperative (o : TgOffence) (prison fine : Nat) (kind : PrisonKind)
    (fineNotExcessive : Bool) : Prop :=
  sentenceOperative (tgBand o) (tgPrisonKindNamed o) prison fine kind fineNotExcessive

/-- **Description of imprisonment and uncapped fines.** Under s. 25B one year's rigorous
imprisonment with a fine that is not excessive is operative; the same term as simple imprisonment is
not, and neither is the sentence if the fine (which s. 25B leaves without a stated amount) is
excessive. Under s. 25C imprisonment must likewise be rigorous. Under s. 25, which names no
description, either description will do; and a fine under s. 20 of any amount is within the
numerical band but is not operative if it is excessive. -/
theorem tg_operative_sentences :
    tgSentenceOperative .theftOfTelegraphLine 12 5000 .rigorous true ∧
    ¬ tgSentenceOperative .theftOfTelegraphLine 12 5000 .simple true ∧
    ¬ tgSentenceOperative .theftOfTelegraphLine 12 5000 .rigorous false ∧
    tgSentenceOperative .tamperingForWrongfulLossOrGain 12 0 .rigorous false ∧
    ¬ tgSentenceOperative .tamperingForWrongfulLossOrGain 12 0 .simple true ∧
    tgSentenceOperative .intentionalDamageOrTampering 6 0 .simple true ∧
    tgSentenceOperative .intentionalDamageOrTampering 6 0 .rigorous true ∧
    sentenceValid (tgBand .unauthorizedWirelessTelegraph) 0 1000000 ∧
    ¬ tgSentenceOperative .unauthorizedWirelessTelegraph 0 1000000 .simple false ∧
    tgSentenceOperative .unauthorizedOtherTelegraph 0 1000 .simple false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Exactly two offences name a description of imprisonment, and both name rigorous imprisonment. -/
theorem tg_rigorous_offences (o : TgOffence) :
    tgPrisonKindNamed o = some .rigorous ↔
      (o = .theftOfTelegraphLine ∨ o = .tamperingForWrongfulLossOrGain) := by
  cases o <;> decide +kernel

/-- Exactly five of the listed offences are fine-only: unauthorized non-wireless telegraphs (s. 20),
using an unauthorized telegraph (s. 21), intrusion or obstruction (s. 23), damage interrupting
communication (s. 25A) and imitating departmental documents or stamps (s. 29A). -/
theorem tg_fine_only_offences (o : TgOffence) :
    (tgBand o).maxPrison = 0 ↔
      (o = .unauthorizedOtherTelegraph ∨ o = .usingUnauthorizedTelegraph ∨
       o = .intrusionOrObstruction ∨ o = .damageInterruptingCommunication ∨
       o = .imitatingDepartmentDocumentsOrStamps) := by
  cases o <;> decide +kernel

/-- For a fine-only offence no sentence of imprisonment is valid, and the fine never exceeds one
thousand rupees. -/
theorem tg_fine_only_no_imprisonment {o : TgOffence} {p f : Nat}
    (h0 : (tgBand o).maxPrison = 0) (h : sentenceValid (tgBand o) p f) :
    p = 0 ∧ 0 < f ∧ f ≤ 1000 := by
  refine ⟨(sentence_fine_only h0 h).1, (sentence_fine_only h0 h).2, ?_⟩
  have hcap : underCap (tgBand o).maxFine f = true := h.2.2.2.1
  cases o with
  | unauthorizedOtherTelegraph => exact underCap_some hcap
  | usingUnauthorizedTelegraph =>
    exact Nat.le_trans (underCap_some hcap) (by decide +kernel)
  | intrusionOrObstruction =>
    exact Nat.le_trans (underCap_some hcap) (by decide +kernel)
  | damageInterruptingCommunication => exact underCap_some hcap
  | imitatingDepartmentDocumentsOrStamps =>
    exact Nat.le_trans (underCap_some hcap) (by decide +kernel)
  | unauthorizedWirelessTelegraph => exact absurd h0 (by decide +kernel)
  | intrusionToLearnContents => exact absurd h0 (by decide +kernel)
  | intentionalDamageOrTampering => exact absurd h0 (by decide +kernel)
  | theftOfTelegraphLine => exact absurd h0 (by decide +kernel)
  | tamperingForWrongfulLossOrGain => exact absurd h0 (by decide +kernel)
  | annoyingOrObnoxiousCalls => exact absurd h0 (by decide +kernel)
  | officerSecretingInterceptingDisclosing => exact absurd h0 (by decide +kernel)
  | officerFraudulentUnpaidMessage => exact absurd h0 (by decide +kernel)
  | officerMisconduct => exact absurd h0 (by decide +kernel)
  | fabricatedOrObsceneMessage => exact absurd h0 (by decide +kernel)
  | retainingMisdeliveredMessage => exact absurd h0 (by decide +kernel)

/-- Exactly six offences share the band "imprisonment which may extend to three years, or with fine,
or with both": wireless telegraphs without authority (s. 20), intentional damage (s. 25), annoying
calls (s. 25D), official interception or disclosure (s. 26), fraudulent unpaid messages (s. 27) and
fabricated or obscene messages (s. 29). -/
theorem tg_three_year_offences (o : TgOffence) :
    tgBand o = bandPrisonOrFineOrBoth 36 none ↔
      (o = .unauthorizedWirelessTelegraph ∨ o = .intentionalDamageOrTampering ∨
       o = .annoyingOrObnoxiousCalls ∨ o = .officerSecretingInterceptingDisclosing ∨
       o = .officerFraudulentUnpaidMessage ∨ o = .fabricatedOrObsceneMessage) := by
  cases o <;> decide +kernel

/-- No offence under the Act carries more than seven years' imprisonment, and only theft of a
telegraph line (s. 25B) and tampering for wrongful loss or gain (s. 25C) reach that ceiling or carry
a minimum term. -/
theorem tg_prison_ceiling_and_minimums (o : TgOffence) :
    (tgBand o).maxPrison ≤ 84 ∧
    ((tgBand o).maxPrison = 84 ↔
      (o = .theftOfTelegraphLine ∨ o = .tamperingForWrongfulLossOrGain)) ∧
    ((tgBand o).minPrison = 12 ↔
      (o = .theftOfTelegraphLine ∨ o = .tamperingForWrongfulLossOrGain)) := by
  cases o <;> decide +kernel

/-- Sections 25B and 25C both require at least one and at most seven years' rigorous imprisonment.
They differ on the fine: a s. 25B sentence always carries a fine, while a s. 25C sentence may be
imprisonment alone. -/
theorem tg_theft_versus_tampering (p f : Nat) :
    (sentenceValid (tgBand .theftOfTelegraphLine) p f → 12 ≤ p ∧ p ≤ 84 ∧ 0 < f) ∧
    (sentenceValid (tgBand .tamperingForWrongfulLossOrGain) p f → 12 ≤ p ∧ p ≤ 84) ∧
    ¬ sentenceValid (tgBand .theftOfTelegraphLine) 12 0 ∧
    sentenceValid (tgBand .tamperingForWrongfulLossOrGain) 12 0 ∧
    sentenceValid (tgBand .theftOfTelegraphLine) 84 1 ∧
    ¬ sentenceValid (tgBand .theftOfTelegraphLine) 85 1 ∧
    ¬ sentenceValid (tgBand .tamperingForWrongfulLossOrGain) 11 0 :=
  ⟨fun h => ⟨sentence_min_prison rfl h, h.1, (sentence_conjunctive rfl rfl h).2⟩,
   fun h => ⟨sentence_min_prison rfl h, h.1⟩,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Lesser bands: s. 24 allows up to one year's imprisonment in addition to, not instead of, the
s. 23 fine of up to Rs. 500; s. 28 allows up to three months and up to Rs. 100; s. 30 allows up to
two years; and an attempt carries the band of the completed offence. -/
theorem tg_lesser_bands_and_attempts (o : TgOffence) :
    sentenceValid (tgBand .intrusionToLearnContents) 12 500 ∧
    sentenceValid (tgBand .intrusionToLearnContents) 0 500 ∧
    ¬ sentenceValid (tgBand .intrusionToLearnContents) 13 500 ∧
    ¬ sentenceValid (tgBand .intrusionToLearnContents) 12 0 ∧
    ¬ sentenceValid (tgBand .intrusionToLearnContents) 0 501 ∧
    sentenceValid (tgBand .officerMisconduct) 3 100 ∧
    ¬ sentenceValid (tgBand .officerMisconduct) 4 0 ∧
    ¬ sentenceValid (tgBand .officerMisconduct) 0 101 ∧
    sentenceValid (tgBand .retainingMisdeliveredMessage) 24 0 ∧
    ¬ sentenceValid (tgBand .retainingMisdeliveredMessage) 25 0 ∧
    tgAttemptBand o = tgBand o :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   rfl⟩

/-- Continuing fines and notices: the s. 20A ceiling is Rs. 1,000 plus Rs. 500 a week; the s. 22
ceiling is Rs. 1,000 a day; one month's notice under s. 19A is enough and less is not; a
Magistrate's abstention order cannot exceed one month; a person averting imminent danger of personal
injury is deemed to have given notice if he gave what notice was possible, or gave notice of the
actual exercise forthwith where none was possible beforehand; s. 25A does not reach a person who
exercised a legal right after complying with s. 19A(1), nor a case provided for by s. 25, nor a
person who did no damage, and its fine needs an interruption of communication; and the Act
commenced on 1 October 1885. -/
theorem tg_continuing_fines_and_notice :
    tgLicenceBreachFineCeilingRs 0 = 1000 ∧ tgLicenceBreachFineCeilingRs 4 = 3000 ∧
    tgRailwayRefusalFineCeilingRs 1 = 1000 ∧ tgRailwayRefusalFineCeilingRs 10 = 10000 ∧
    tgNoticeAdequate 5 6 ∧ ¬ tgNoticeAdequate 5 5 ∧
    tgAbstentionOrderValid 1 ∧ ¬ tgAbstentionOrderValid 2 ∧
    tgNoticeDeemedGiven true true false false = true ∧
    tgNoticeDeemedGiven true false true true = true ∧
    tgNoticeDeemedGiven true false true false = false ∧
    tgNoticeDeemedGiven false true true true = false ∧
    tgCompliedWithSection19A1 false true = true ∧ tgCompliedWithSection19A1 false false = false ∧
    tgSection25AApplies false true true true = false ∧
    tgSection25AApplies false true true false = true ∧
    tgSection25AApplies false true false false = true ∧
    tgSection25AApplies true true false false = false ∧
    tgSection25AApplies false false false false = false ∧
    tgSection25AFineLiable true false = false ∧ tgSection25AFineLiable true true = true ∧
    tgCommencementDate = ⟨1885, 10, 1⟩ ∧ tgCommencementDate.isValid = true ∧
    tgLocalAuthorityDisputeAppealForum = .federalGovernment ∧
    tgLocalAuthorityDisputeForum ≠ .districtJudge := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> decide +kernel

/-! ## 4. Cantonments Pure Food Act, 1966 (XVI of 1966)

Imprisonment terms are counted in whole months, as in Part 3. -/

def pfLicenceText : StatutoryText :=
  { act := "Cantonments Pure Food Act, 1966"
    citation := "Section 11(2)"
    pdfFile := pureFoodPdf
    pdfPage := 8
    verbatim := "(2) A licence granted under sub-section (1) shall be valid for a period of one year unless it is earlier cancelled or is renewed in such manner and on payment of such fee as may be prescribed." }

/-- Validity of a licence under s. 11(1), in months ("a period of one year", s. 11(2)). -/
def pfLicenceValidityMonths : Nat := 12

/-- A licence is current while it has not been cancelled and its year has not run out; a renewal
starts a fresh period from the renewal (s. 11(2)). Completed-month indices: the test places the
current month within twelve month indices of the grant or renewal and does not decide the exact
calendar-day anniversary. -/
abbrev pfLicenceCurrent (grantOrRenewalMonth currentMonth : Nat) (cancelled : Bool) : Prop :=
  cancelled = false ∧ withinClock pfLicenceValidityMonths grantOrRenewalMonth currentMonth

def pfHealthCertText : StatutoryText :=
  { act := "Cantonments Pure Food Act, 1966"
    citation := "Section 13(4)"
    pdfFile := pureFoodPdf
    pdfPage := 9
    verbatim := "possession a health certificate from a Health Officer to the effect that he is free from any communicable disease and to get it renewed from year to year, till such time as he continues so to handle such articles." }

/-- A food handler's health certificate is renewed "from year to year" for as long as he continues
to handle articles of food (s. 13(4)). -/
def pfHealthCertificateRenewalMonths : Nat := 12

def pfSeizureText : StatutoryText :=
  { act := "Cantonments Pure Food Act, 1966"
    citation := "Section 16(5)-(6), (8), (10)"
    pdfFile := pureFoodPdf
    pdfPage := 10
    verbatim := "(5) When any food, apparatus or utensil is seized under sub-section (3), it may be destroyed by the Inspector with the consent in writing of the owners or the person from whose possession, custody or control it is seized. | (6) if any food seized under sub-section (3) is of a perishable nature and is, in the opinion of the Inspector, unsound, unwholesome or unfit for human consumption, it may be destroyed without such consent but in the presence of two respectable witnesses. | (8) Any person claiming anything seized under sub-section (3) may, within seven days of the seizure, complain to any Magistrate of the first class having jurisdiction at the place of seizure, and the Magistrate may, after making such enquiry as he may deem necessary, confirm or disallow such seizure, wholly or in part, and order such article, or the part or parts thereof of which seizure has been disallowed, to be restored to the claimant. | (10) If no complaint is made within the period specified in sub-section (8), the article of food or the apparatus or utensil seized shall be forfeited to the local authority." }

/-- Seized food may be destroyed with the written consent of the owner or possessor (s. 16(5)), or,
if it is perishable and in the Inspector's opinion unsound, unwholesome or unfit, without consent in
the presence of two respectable witnesses (s. 16(6)). -/
abbrev pfDestructionLawful (writtenConsent perishable unfitInInspectorsOpinion : Bool)
    (respectableWitnesses : Nat) : Prop :=
  writtenConsent = true ∨
  (perishable = true ∧ unfitInInspectorsOpinion = true ∧ 2 ≤ respectableWitnesses)

/-- A claimant may complain to a Magistrate of the first class within seven days of the seizure
(s. 16(8)). -/
abbrev pfSeizureComplaintInTime (seizureDay complaintDay : Nat) : Prop :=
  withinClock 7 seizureDay complaintDay

/-- If no complaint is made within the seven days, the thing seized is forfeited to the local
authority (s. 16(10): "If no complaint is made within the period specified in sub-section (8)").
`complaintDay` is the day a complaint was made (`none` if none was). A complaint made after the
seven days is not a complaint "within the period", so it neither prevents nor undoes the
forfeiture. -/
abbrev pfForfeitedForWantOfComplaint (seizureDay today : Nat) (complaintDay : Option Nat) : Prop :=
  doneWithinClock 7 seizureDay complaintDay = false ∧ seizureDay + 7 < today

/-- Seizure rules: without consent, perishable unfit food needs two witnesses (one is not enough,
and non-perishable food cannot be destroyed this way); a complaint on day 7 is in time and on day 8
is not; forfeiture for want of complaint occurs only after day 7; a complaint made in time prevents
it; and a complaint first made on day 9 does not defeat the forfeiture, on day 9 or later. -/
theorem pf_seizure_rules :
    pfDestructionLawful false true true 2 ∧ ¬ pfDestructionLawful false true true 1 ∧
    ¬ pfDestructionLawful false false true 5 ∧ pfDestructionLawful true false false 0 ∧
    pfSeizureComplaintInTime 10 17 ∧ ¬ pfSeizureComplaintInTime 10 18 ∧
    ¬ pfForfeitedForWantOfComplaint 10 17 none ∧ pfForfeitedForWantOfComplaint 10 18 none ∧
    ¬ pfForfeitedForWantOfComplaint 10 18 (some 17) ∧
    pfForfeitedForWantOfComplaint 0 9 (some 9) ∧ pfForfeitedForWantOfComplaint 0 30 (some 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A complaint made in time excludes forfeiture for want of complaint on every later day. -/
theorem pf_complaint_excludes_default_forfeiture {s c : Nat} (today : Nat)
    (h : pfSeizureComplaintInTime s c) : ¬ pfForfeitedForWantOfComplaint s today (some c) :=
  fun hf => Bool.noConfusion ((doneWithinClock_of_within h).symm.trans hf.1)

/-- A complaint made after the seven days leaves the forfeiture in place once the period has
run. -/
theorem pf_late_complaint_does_not_defeat_forfeiture {s c today : Nat}
    (hlate : s + 7 < c) (hrun : s + 7 < today) : pfForfeitedForWantOfComplaint s today (some c) :=
  ⟨doneWithinClock_late hlate, hrun⟩

def pfDeclarationText : StatutoryText :=
  { act := "Cantonments Pure Food Act, 1966"
    citation := "Section 18(4)"
    pdfFile := pureFoodPdf
    pdfPage := 11
    verbatim := "(4) The Inspector shall prepare, in such form as may be prescribed, a declaration in triplicate, containing full particulars, relating to the sample seized and such declaration shall be signed or marked both by the Inspector and the person from whose possession, custody or control the food has been seized and a copy thereof shall be given to such person." }

/-- The Inspector's declaration about a seized sample is prepared in triplicate (s. 18(4)). -/
def pfDeclarationCopies : Nat := 3

def pfRefundText : StatutoryText :=
  { act := "Cantonments Pure Food Act, 1966"
    citation := "Section 19(2), proviso"
    pdfFile := pureFoodPdf
    pdfPage := 12
    verbatim := "Provided that, in case the sample is found by the Public Analyst to be adulterated, any amount paid by the applicant under this sub-section shall be refunded to him." }

/-- Net cost to a private applicant of a sample purchased and analysed at his request: he pays the
cost of sample and analysis, and is refunded in full if the sample is found adulterated
(s. 19(2)). -/
def pfApplicantNetCostRs (paidRs : Nat) (foundAdulterated : Bool) : Nat :=
  if foundAdulterated then 0 else paidRs

def pfSampleText : StatutoryText :=
  { act := "Cantonments Pure Food Act, 1966"
    citation := "Sections 20(1)-(2), 21(1)"
    pdfFile := pureFoodPdf
    pdfPage := 12
    verbatim := "20. Action in respect of samples.__ (1) An Inspector shall, as soon as he has purchased or seized any food with the intention of submitting the same for analysis, divide the food into three parts and mark, seal or fasten each such part in such manner as the nature of the food may require, and also permit the person from whom the sample is taken, if such person so desires, to affix his own seal or mark on each of the three parts. (2) The Inspector shall__ (a) deliver one part of the food divided under sub-section (1) to the person from whom the food is purchased or seized ; (b) retain with him one part for future comparison ; and (c) submit one part to the Public Analyst, to be examined by him on payment of such fee as may be prescribed: | (1) The Public Analyst upon receiving sample of food from an Inspector shall, as soon as possible, analyse the same and issue to the Inspector a certificate in the prescribed form showing the result of the analysis." }

/-- How the Inspector deals with the three parts of a divided sample (s. 20(2)). In the cases
covered by the proviso to s. 20(2) (imports, goods in transit or at the place of delivery, unclaimed
goods) the first part is retained by the Inspector or forwarded to the consignor instead. -/
structure PfSampleDivision where
  toPersonSampled  : Nat
  retainedForComparison : Nat
  toPublicAnalyst  : Nat
  deriving Repr, DecidableEq

/-- Number of parts into which a sample is divided (s. 20(1)). -/
def pfSampleParts : Nat := 3

/-- The statutory division: one part each (s. 20(2)(a)–(c)). -/
def pfStatutoryDivision : PfSampleDivision := ⟨1, 1, 1⟩

/-- Numeric period for the Public Analyst's analysis stated in s. 21(1): none ("as soon as
possible"). -/
def pfAnalysisPeriodStatedInAct : Option Nat := none

/-- The sample is divided into exactly three parts, one for each destination; the declaration is in
triplicate; the applicant bears no cost when the sample is found adulterated; and the Act fixes no
numeric period for analysis. -/
theorem pf_sample_rules (paid : Nat) :
    pfStatutoryDivision.toPersonSampled + pfStatutoryDivision.retainedForComparison +
      pfStatutoryDivision.toPublicAnalyst = pfSampleParts ∧
    pfSampleParts = 3 ∧ pfDeclarationCopies = 3 ∧
    pfApplicantNetCostRs paid true = 0 ∧ pfApplicantNetCostRs paid false = paid ∧
    pfAnalysisPeriodStatedInAct = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def pfPenaltiesText : StatutoryText :=
  { act := "Cantonments Pure Food Act, 1966"
    citation := "Section 23(1)-(2)"
    pdfFile := pureFoodPdf
    pdfPage := 13
    verbatim := "23. Penalties.__ (1) Whoever contravenes any of the provisions of section 3, 4, 5, 6, 7, 8, 9, 10, 11 or 13 shall be punished__ (a) for a first offence, with rigorous imprisonment for a term which may extend to six months and with fine which shall not be less than one hundred rupees or more than two thousand rupees and also with whipping ; (b) for a second offence, with rigorous imprisonment for a term not less than three months and not more than two years and with fine which shall not be less than five hundred rupees or more than ten thousand rupees and also with whipping ; and (c) for repeated offences or for offences of large scale adulteration or adulteration with injurious substances even in the first instance, with rigorous imprisonment for a term which shall not be less than three years or more than five years and with fine which shall not be less than five thousand rupees or more than one lakh rupees and also with whipping. (2) Whoever contravenes any of the provisions of section 12, 18, 21 or 28 or of any rules shall be punished with imprisonment for a term which may extend to one year and with fine." }

/-- The three tiers of s. 23(1). -/
inductive PfTier where
  | firstOffence
  | secondOffence
  | repeatedOrLargeScaleOrInjurious
  deriving Repr, DecidableEq

/-- Tier that applies to a contravention of ss. 3–11 or 13. Large-scale adulteration and
adulteration with injurious substances fall in the third tier "even in the first instance";
otherwise the tier follows the number of earlier offences, "repeated offences" being read as a third
or later offence. -/
def pfTier (earlierOffences : Nat) (largeScaleOrInjurious : Bool) : PfTier :=
  if largeScaleOrInjurious then .repeatedOrLargeScaleOrInjurious
  else match earlierOffences with
    | 0 => .firstOffence
    | 1 => .secondOffence
    | _ => .repeatedOrLargeScaleOrInjurious

/-- Punishment band of each tier (s. 23(1)(a)–(c)). Every tier joins rigorous imprisonment and fine
with "and", so both limbs are mandatory:

* first offence — up to 6 months, and Rs. 100 to Rs. 2,000;
* second offence — 3 months to 2 years, and Rs. 500 to Rs. 10,000;
* third tier — 3 to 5 years, and Rs. 5,000 to one lakh (Rs. 100,000).

The band records terms and amounts; that the imprisonment is "rigorous" is recorded in
`pfTierPrisonKindNamed`. The whipping limb printed in each tier is not part of the band: see
`pfWhippingOperativePost1996`. -/
def pfBand : PfTier → PenaltyBand
  | .firstOffence                    => ⟨0, 6, 100, some 2000, true, true⟩
  | .secondOffence                   => ⟨3, 24, 500, some 10000, true, true⟩
  | .repeatedOrLargeScaleOrInjurious => ⟨36, 60, 5000, some 100000, true, true⟩

/-- Description of imprisonment named by every tier of s. 23(1): "rigorous imprisonment". -/
def pfTierPrisonKindNamed : Option PrisonKind := some .rigorous

/-- Description of imprisonment named by s. 23(2) and s. 23(5): none ("imprisonment"). -/
def pfOtherPrisonKindNamed : Option PrisonKind := none

/-- **Historical printed text only.** Every tier of s. 23(1) as printed adds "and also with
whipping"; the number of stripes is not stated. This records what the Pakistan Code PDF of the 1966
Act prints. It is not a statement that whipping can be imposed: see
`pfWhippingOperativePost1996`. -/
def pfWhippingInTierAsPrinted (_t : PfTier) : Bool := true

def whippingAbolitionText : StatutoryText :=
  { act := "Abolition of the Punishment of Whipping Act, 1996"
    citation := "Sections 1(2)-(3), 2, 3"
    pdfFile := whippingPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. (3) It shall come into force at once. | means the punishment of crimes laid down in the Holy Quran and Sunnah. | 3. Abolition of punishment of whipping.-Except in cases where the punishment of whipping is provided for as hadd, the sentence of whipping provided under any law, rule or regulation for the time being in force shall stand abolished: Provided that where, on the commencement of this Act, the sentence of whipping awarded by any Court or Tribunal has not been executed, such sentence of whipping shall stand remitted." }

/-- Section 3 of the Abolition of the Punishment of Whipping Act, 1996: a sentence of whipping
provided under any law, rule or regulation survives only where the punishment of whipping "is
provided for as hadd"; every other sentence of whipping "shall stand abolished". The Act extends to
the whole of Pakistan and came into force at once. -/
def whippingSurvivesAbolition (providedForAsHadd : Bool) : Bool := providedForAsHadd

/-- Section 3, proviso, of the 1996 Act: a sentence of whipping not provided for as hadd that had
been awarded by a Court or Tribunal but not executed when that Act commenced stands remitted. -/
def whippingSentenceRemittedOnCommencement (providedForAsHadd executedBeforeCommencement : Bool) :
    Bool :=
  !providedForAsHadd && !executedBeforeCommencement

/-- Whether s. 23(1) of the Pure Food Act provides for its whipping as hadd: it does not. Hadd is
"the punishment of crimes laid down in the Holy Quran and Sunnah" (s. 2 of the 1996 Act); the
whipping in s. 23(1) is a statutory addition to imprisonment and fine for contraventions of
ss. 3–11 and 13 of the Pure Food Act, and the section does not describe it as hadd. -/
def pfWhippingProvidedForAsHadd (_t : PfTier) : Bool := false

/-- **Operative position after the 1996 Act.** Whether whipping can be imposed under a tier of
s. 23(1): the limb is printed, but it survives s. 3 of the Abolition of the Punishment of Whipping
Act, 1996 only if provided for as hadd, which it is not. Proved `false` for every tier in
`pf_whipping_abolished`. -/
def pfWhippingOperativePost1996 (t : PfTier) : Bool :=
  pfWhippingInTierAsPrinted t && whippingSurvivesAbolition (pfWhippingProvidedForAsHadd t)

/-- **Whipping under s. 23(1) is abolished.** For every tier the whipping limb is printed in the
1966 text and is not operative: s. 3 of the 1996 Act abolished it, and a sentence of whipping under
the section that was unexecuted when the 1996 Act commenced stood remitted. Only a whipping provided
for as hadd survives that Act. -/
theorem pf_whipping_abolished (t : PfTier) :
    pfWhippingInTierAsPrinted t = true ∧
    pfWhippingProvidedForAsHadd t = false ∧
    pfWhippingOperativePost1996 t = false ∧
    whippingSurvivesAbolition false = false ∧ whippingSurvivesAbolition true = true ∧
    whippingSentenceRemittedOnCommencement (pfWhippingProvidedForAsHadd t) false = true ∧
    whippingSentenceRemittedOnCommencement true false = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Contraventions of ss. 12, 18, 21 or 28 or of the rules: imprisonment which may extend to one
year "and with fine", the fine having no stated amount (s. 23(2)). A fine with no stated amount
"shall not be excessive" (`uncappedFineLawful`), which the band itself does not test. -/
def pfOtherContraventionBand : PenaltyBand := ⟨0, 12, 0, none, true, true⟩

/-- Attempts and abetments of a contravention mentioned in s. 23(1) carry the same punishment as
the contravention (s. 23(3)). -/
def pfAttemptOrAbetmentBand (t : PfTier) : PenaltyBand := pfBand t

/-- Section 23(3) covers "any of the provisions mentioned in sub-section (1) or sub-section (2)":
attempts and abetments of a s. 23(2) contravention likewise carry the s. 23(2) punishment. -/
def pfAttemptOrAbetmentOfOtherContraventionBand : PenaltyBand := pfOtherContraventionBand

/-- Tier selection: a first, second and third offence fall in successive tiers, every later offence
stays in the third tier, and large-scale or injurious adulteration is in the third tier whatever the
record. -/
theorem pf_tier_selection (n : Nat) :
    pfTier 0 false = .firstOffence ∧ pfTier 1 false = .secondOffence ∧
    pfTier (n + 2) false = .repeatedOrLargeScaleOrInjurious ∧
    pfTier n true = .repeatedOrLargeScaleOrInjurious :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every sentence under s. 23(1) carries both imprisonment and a fine within the tier's limits. -/
theorem pf_sentence_within_tier {t : PfTier} {p f : Nat} (h : sentenceValid (pfBand t) p f) :
    0 < p ∧ (pfBand t).minPrison ≤ p ∧ p ≤ (pfBand t).maxPrison ∧ (pfBand t).minFine ≤ f := by
  have hp : (pfBand t).prisonMandatory = true := by cases t <;> rfl
  have hf : (pfBand t).fineMandatory = true := by cases t <;> rfl
  exact ⟨(sentence_conjunctive hp hf h).1, sentence_min_prison hp h, h.1,
         h.2.2.2.2.1 (sentence_conjunctive hp hf h).2⟩

/-- The third tier is strictly harsher than the second on imprisonment: any third-tier sentence is
at least three years, and any second-tier sentence at most two. No sentence is valid in both. -/
theorem pf_third_tier_exceeds_second {p2 f2 p3 f3 : Nat}
    (h2 : sentenceValid (pfBand .secondOffence) p2 f2)
    (h3 : sentenceValid (pfBand .repeatedOrLargeScaleOrInjurious) p3 f3) :
    p2 ≤ 24 ∧ 36 ≤ p3 ∧ p2 < p3 := by
  have a : p2 ≤ 24 := h2.1
  have b : 36 ≤ p3 := sentence_min_prison rfl h3
  exact ⟨a, b, Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le (by decide +kernel) b)⟩

/-- Tier boundaries of s. 23(1): the exact floors and ceilings of each tier, with imprisonment alone
or a fine alone never sufficient. -/
theorem pf_tier_boundaries :
    sentenceValid (pfBand .firstOffence) 6 2000 ∧ sentenceValid (pfBand .firstOffence) 1 100 ∧
    ¬ sentenceValid (pfBand .firstOffence) 7 100 ∧ ¬ sentenceValid (pfBand .firstOffence) 1 99 ∧
    ¬ sentenceValid (pfBand .firstOffence) 1 2001 ∧ ¬ sentenceValid (pfBand .firstOffence) 6 0 ∧
    ¬ sentenceValid (pfBand .firstOffence) 0 2000 ∧
    sentenceValid (pfBand .secondOffence) 3 500 ∧ sentenceValid (pfBand .secondOffence) 24 10000 ∧
    ¬ sentenceValid (pfBand .secondOffence) 2 500 ∧ ¬ sentenceValid (pfBand .secondOffence) 25 500 ∧
    ¬ sentenceValid (pfBand .secondOffence) 3 499 ∧
    ¬ sentenceValid (pfBand .secondOffence) 3 10001 ∧
    sentenceValid (pfBand .repeatedOrLargeScaleOrInjurious) 36 5000 ∧
    sentenceValid (pfBand .repeatedOrLargeScaleOrInjurious) 60 100000 ∧
    ¬ sentenceValid (pfBand .repeatedOrLargeScaleOrInjurious) 35 5000 ∧
    ¬ sentenceValid (pfBand .repeatedOrLargeScaleOrInjurious) 61 5000 ∧
    ¬ sentenceValid (pfBand .repeatedOrLargeScaleOrInjurious) 36 4999 ∧
    ¬ sentenceValid (pfBand .repeatedOrLargeScaleOrInjurious) 36 100001 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-- Section 23(2)–(3): other contraventions carry up to one year's imprisonment with a mandatory
fine of no stated amount, which must not be excessive; attempts and abetments take the band of the
contravention under either sub-section; imprisonment under s. 23(1) must be rigorous, while
s. 23(2) names no description. -/
theorem pf_other_contraventions (t : PfTier) :
    sentenceValid pfOtherContraventionBand 12 1 ∧ ¬ sentenceValid pfOtherContraventionBand 13 1 ∧
    ¬ sentenceValid pfOtherContraventionBand 12 0 ∧
    pfOtherContraventionBand.maxFine = none ∧
    pfAttemptOrAbetmentBand t = pfBand t ∧
    pfAttemptOrAbetmentOfOtherContraventionBand = pfOtherContraventionBand ∧
    sentenceOperative (pfBand .firstOffence) pfTierPrisonKindNamed 6 2000 .rigorous false ∧
    ¬ sentenceOperative (pfBand .firstOffence) pfTierPrisonKindNamed 6 2000 .simple true ∧
    sentenceOperative pfOtherContraventionBand pfOtherPrisonKindNamed 12 500 .simple true ∧
    sentenceOperative pfOtherContraventionBand pfOtherPrisonKindNamed 12 500 .rigorous true ∧
    ¬ sentenceOperative pfOtherContraventionBand pfOtherPrisonKindNamed 12 500 .simple false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def pfDisplayText : StatutoryText :=
  { act := "Cantonments Pure Food Act, 1966"
    citation := "Section 23(5)"
    pdfFile := pureFoodPdf
    pdfPage := 13
    verbatim := "(5) Where in the course of any business a person commits an offence under this Act and is convicted therefore under clause (b) or clause (c) of sub-section (1) and such business is carried on by him or by any other person of his behalf he or such other person shall, for a period of one year from the date of such conviction, prominently display on the premises in which such business is carried on a notice of the fact of such conviction, and, on his failing to so display such notice, shall be punishable with imprisonment for a term which may extend to three months or with fine or with both." }

/-- Whether a conviction in the tier is one "under clause (b) or clause (c) of sub-section (1)",
the only convictions to which s. 23(5) attaches the display duty; a first-offence conviction under
clause (a) carries none. -/
def pfTierCarriesDisplayDuty : PfTier → Bool
  | .firstOffence                    => false
  | .secondOffence                   => true
  | .repeatedOrLargeScaleOrInjurious => true

/-- Section 23(5): the notice of conviction must be displayed where the offence was committed "in
the course of any business", the conviction is under clause (b) or (c) of s. 23(1), and "such
business is carried on by him or by any other person [on] his behalf". The duty rests on the
convict or that other person and attaches to the premises in which the business is carried on; a
business that has ceased, or is carried on by someone not acting on the convict's behalf, is outside
the sub-section. -/
def pfConvictionNoticeRequired (t : PfTier) (offenceInCourseOfBusiness
    businessCarriedOnByOrOnBehalfOfConvict : Bool) : Bool :=
  pfTierCarriesDisplayDuty t && offenceInCourseOfBusiness && businessCarriedOnByOrOnBehalfOfConvict

/-- Months for which the conviction notice is displayed, from the date of conviction (s. 23(5)). -/
def pfConvictionNoticeMonths : Nat := 12

/-- Failure to display the notice: imprisonment which may extend to three months, or fine, or both
(s. 23(5)). The fine has no stated amount and must not be excessive (`uncappedFineLawful`). -/
def pfFailureToDisplayBand : PenaltyBand := bandPrisonOrFineOrBoth 3 none

/-- The display duty attaches to second-tier and third-tier convictions only, and only for an
offence in the course of a business still carried on by or on behalf of the convict; it lasts one
year, and its breach is punishable disjunctively (unlike the conjunctive bands of s. 23(1)). -/
theorem pf_conviction_notice :
    pfConvictionNoticeRequired .firstOffence true true = false ∧
    pfConvictionNoticeRequired .secondOffence true true = true ∧
    pfConvictionNoticeRequired .repeatedOrLargeScaleOrInjurious true true = true ∧
    pfConvictionNoticeRequired .secondOffence true false = false ∧
    pfConvictionNoticeRequired .repeatedOrLargeScaleOrInjurious false true = false ∧
    pfConvictionNoticeMonths = 12 ∧
    sentenceValid pfFailureToDisplayBand 3 0 ∧ sentenceValid pfFailureToDisplayBand 0 500 ∧
    ¬ sentenceValid pfFailureToDisplayBand 4 0 ∧
    ¬ sentenceOperative pfFailureToDisplayBand pfOtherPrisonKindNamed 0 500 .simple false := by
  decide +kernel

def pfWarrantyText : StatutoryText :=
  { act := "Cantonments Pure Food Act, 1966"
    citation := "Sections 29(3), 31"
    pdfFile := pureFoodPdf
    pdfPage := 15
    verbatim := "(3) No evidence of a warranty under clause (a) of sub-section (2) shall be admissible on behalf of the seller unless__ (a) the seller has, within seven days of the service of the summons upon him, sent to the Inspector a copy of the warranty with a notice stating that he intends to rely on it and specifying the name and address of the person from whom he received it and has also sent a like notice of his intention to that person ; and (b) such warranty is given by person Permanently residing or carrying on business in Pakistan. | 31. Expenses of analysis.__ When any person is convicted of an offence under this Act, the Court shall order that all fees and other expenses incidental to the analysis of any food in respect of which the conviction is made, which shall, in no case be less than thirty rupees, be paid by the person convicted, in addition to the fine which he may be sentenced to pay, and the amount of such fees and expenses shall be recovered as if it were a fine." }

/-- Evidence of a written warranty is admissible for the seller only if every element of s. 29(3) is
met. Under clause (a) the seller, within seven days of service of the summons on him, sent the
Inspector (i) a copy of the warranty, with a notice (ii) stating that he intends to rely on it and
(iii) specifying the name and address of the person from whom he received it, and (iv) "has also
sent a like notice of his intention to that person". Under clause (b) the warranty was given by a
person permanently residing or carrying on business in Pakistan. The seven days are applied here to
the sending to the Inspector; the text does not separately time the like notice to the warrantor. -/
abbrev pfWarrantyEvidenceAdmissible (summonsServedDay sentToInspectorDay : Nat)
    (copyOfWarrantySent noticeStatesIntentionToRely noticeNamesWarrantorWithAddress
     likeNoticeSentToWarrantor warrantorPermanentlyResidesOrCarriesOnBusinessInPakistan : Bool) :
    Prop :=
  withinClock 7 summonsServedDay sentToInspectorDay ∧
  copyOfWarrantySent = true ∧ noticeStatesIntentionToRely = true ∧
  noticeNamesWarrantorWithAddress = true ∧ likeNoticeSentToWarrantor = true ∧
  warrantorPermanentlyResidesOrCarriesOnBusinessInPakistan = true

/-- Analysis fees and expenses ordered against a convicted person: the amount incurred, but in no
case less than thirty rupees (s. 31). -/
def pfAnalysisExpensesPayableRs (incurredRs : Nat) : Nat := max incurredRs 30

/-- The amount ordered is never below Rs. 30 and never below the amount actually incurred. -/
theorem pf_analysis_expenses_floor (incurred : Nat) :
    30 ≤ pfAnalysisExpensesPayableRs incurred ∧ incurred ≤ pfAnalysisExpensesPayableRs incurred :=
  ⟨Statutes.z_le_max_right incurred 30, Statutes.z_le_max_left incurred 30⟩

def pfTrialText : StatutoryText :=
  { act := "Cantonments Pure Food Act, 1966"
    citation := "Section 32"
    pdfFile := pureFoodPdf
    pdfPage := 15
    verbatim := "32. Trial of offence.__ (1) No Court shall take cognizance of any offence punishable under this Act except on a report in writing of the facts constituting such offence made by an Inspector authorized in this behalf by the Director or the Federal Government. (2) No Court inferior to that of a Magistrate of the first class shall try an offence under this Act." }

/-- A Court takes cognizance only on a written report of the facts by an Inspector authorized by the
Director or the Federal Government (s. 32(1)). -/
def pfCognizanceAllowed (onInspectorsWrittenReport inspectorAuthorized : Bool) : Bool :=
  onInspectorsWrittenReport && inspectorAuthorized

/-- Warranty, expenses and trial: the warranty notice is in time on day 7 and late on day 8; a
foreign warrantor's warranty is inadmissible, as is one sent without a copy of the warranty, without
the warrantor's name and address, or without the like notice to the warrantor; Rs. 10 of analysis
expenses become Rs. 30 and Rs. 75 stay Rs. 75; cognizance needs an authorized Inspector's written
report; and a licence is current through month 12 unless cancelled. -/
theorem pf_warranty_expenses_trial :
    pfWarrantyEvidenceAdmissible 0 7 true true true true true ∧
    ¬ pfWarrantyEvidenceAdmissible 0 8 true true true true true ∧
    ¬ pfWarrantyEvidenceAdmissible 0 7 true true true true false ∧
    ¬ pfWarrantyEvidenceAdmissible 0 7 false true true true true ∧
    ¬ pfWarrantyEvidenceAdmissible 0 7 true true false true true ∧
    ¬ pfWarrantyEvidenceAdmissible 0 7 true true true false true ∧
    pfAnalysisExpensesPayableRs 10 = 30 ∧ pfAnalysisExpensesPayableRs 75 = 75 ∧
    pfCognizanceAllowed true true = true ∧ pfCognizanceAllowed true false = false ∧
    pfLicenceCurrent 0 12 false ∧ ¬ pfLicenceCurrent 0 13 false ∧ ¬ pfLicenceCurrent 0 6 true ∧
    pfHealthCertificateRenewalMonths = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## 5. Births, Deaths and Marriages Registration Act, 1886 (VI of 1886) -/

def bdmScopeText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Long title"
    pdfFile := bdmPdf
    pdfPage := 4
    verbatim := "An Act to provide for the voluntary Registration of certain Births and Deaths, for the establishment of General Registry Offices for keeping Registers of certain Births, Deaths and Marriages, and for certain other purposes" }

/-- Registration of births and deaths under the Act is voluntary (long title): the Act authorizes
persons to give notice and creates no penalty for not giving it. -/
def bdmRegistrationCompulsory : Bool := false

def bdmIctRepealNoteText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Editorial footnote to the Act title"
    pdfFile := bdmPdf
    pdfPage := 4
    verbatim := "This Act has been repealed to the extent of Islamabad Capital Territory, see Ord. No. 27 of 1981, s. 4 and 3rd Sch." }

/-- Territorial note printed in the PDF (an editorial footnote, not enacted text): the Act stands
repealed to the extent of the Islamabad Capital Territory. -/
def bdmInForceInIslamabadCapitalTerritoryPerPdfNote : Bool := false

def bdmInspectionText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Sections 8-9"
    pdfFile := bdmPdf
    pdfPage := 6
    verbatim := "8. Indexes to be open to inspection. Subject to the payment of the prescribed fees, the indexes so made shall be at all reasonable times open to inspection by any person applying to inspect them, and copies of entries in the certified copies of the registers to which the indexes relate shall be given to all persons applying for them. | shall be admissible in evidence for the purpose of proving the birth, death or marriage to which the entry relates." }

/-- The general-registry indexes are open to inspection, and copies of entries are given, to any
person applying, subject to payment of the prescribed fees (s. 8). The Act fixes no hours or days:
"at all reasonable times". -/
def bdmInspectionAllowed (prescribedFeePaid atReasonableTime : Bool) : Bool :=
  prescribedFeePaid && atReasonableTime

/-- A certified copy of an entry is admissible to prove the birth, death or marriage to which it
relates (s. 9). -/
def bdmCertifiedCopyAdmissible (certified : Bool) : Bool := certified

def bdmRegisterDutyText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 19"
    pdfFile := bdmPdf
    pdfPage := 8
    verbatim := "19. Duty of Registrar to registrar births and deaths of which notice is given. Every Registrar of Births and Deaths, on receipt of notice of a birth or death within the local area or among the class for which he is appointed, shall, if the notice is given within the prescribed time and in the prescribed mode by a person authorized by this Act to give the notice, forthwith make an entry of the birth or death in the proper register book: Provided that- (a) if he has reason to believe the notice to be in any respect false, he may refuse to register the birth or death until he receives an order from the Judge of the District Court directing him to make the entry and prescribing the manner in which the entry is to be made; and (b) he shall not enter in the register the name of any person as father of an illegitimate child, unless at the request of the mother and of the person acknowledging himself to be the father of the child." }

def bdmRegisterablePersonsText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 11"
    pdfFile := bdmPdf
    pdfPage := 6
    verbatim := "11. Persons whose births and deaths are registerable.-(1) The persons whose births and deaths shall, in the first instance, be registerable under this Chapter are the following namely:- | extend the operation of this Chapter to any other class of persons either generally or in any local area." }

def bdmExceptionalText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 26"
    pdfFile := bdmPdf
    pdfPage := 10
    verbatim := "26. Exceptional provision for registration of certain births and deaths. Notwithstanding anything in section 19, the Provincial Government may make rules authorizing Registrars of Births and Deaths, on conditions and in circumstances to be specified in the rules, to register births and deaths occurring outside the local areas or classes for which they are appointed." }

/-- Section 19: the Registrar must forthwith enter a birth or death when he receives notice of one
"within the local area or among the class for which he is appointed", given within the prescribed
time, in the prescribed mode, by an authorized person. The Chapter applies only to persons whose
births and deaths are registerable under s. 11 (the classes listed in s. 11(1), and any class to
which the Provincial Government extends the Chapter under s. 11(2)), which is the first argument.
Under proviso (a) the Registrar may refuse while he has reason to believe the notice false, until a
District Judge orders the entry. A birth or death outside the Registrar's local area or class is
outside this duty; it can be registered only under rules made under s. 26
(`bdmMayRegisterOutsideAppointment`). -/
def bdmRegistrarMustEnterForthwith (personRegisterableUnderSection11
    withinLocalAreaOrClassOfAppointment withinPrescribedTime inPrescribedMode byAuthorizedPerson
    reasonToBelieveFalse judgeOrderReceived : Bool) : Bool :=
  personRegisterableUnderSection11 && withinLocalAreaOrClassOfAppointment &&
    withinPrescribedTime && inPrescribedMode && byAuthorizedPerson &&
    (!reasonToBelieveFalse || judgeOrderReceived)

/-- Section 26: "notwithstanding anything in section 19", a Registrar may register a birth or death
occurring outside the local area or class for which he is appointed only where rules made by the
Provincial Government authorize it and the conditions and circumstances specified in those rules
are met. The section confers a rule-making power; it states no conditions itself. -/
def bdmMayRegisterOutsideAppointment (section26RulesAuthorize
    conditionsAndCircumstancesOfRulesMet : Bool) : Bool :=
  section26RulesAuthorize && conditionsAndCircumstancesOfRulesMet

/-- Section 19, proviso (b): the name of the father of an illegitimate child is entered only at the
request of the mother and of the person acknowledging himself to be the father. -/
def bdmMayEnterFatherOfIllegitimateChild (motherRequests acknowledgingFatherRequests : Bool) : Bool :=
  motherRequests && acknowledgingFatherRequests

/-- The Registrar's duty: the person must be registerable, the event within the Registrar's local
area or class, and all three conditions of the notice met; a suspected false notice suspends the
duty until a Judge's order; an event outside the local area or class is registrable only under
s. 26 rules; and a father's name needs both requests. -/
theorem bdm_registrar_duty :
    bdmRegistrarMustEnterForthwith true true true true true false false = true ∧
    bdmRegistrarMustEnterForthwith false true true true true false false = false ∧
    bdmRegistrarMustEnterForthwith true false true true true false false = false ∧
    bdmRegistrarMustEnterForthwith true true false true true false false = false ∧
    bdmRegistrarMustEnterForthwith true true true false true false false = false ∧
    bdmRegistrarMustEnterForthwith true true true true false false false = false ∧
    bdmRegistrarMustEnterForthwith true true true true true true false = false ∧
    bdmRegistrarMustEnterForthwith true true true true true true true = true ∧
    bdmMayRegisterOutsideAppointment true true = true ∧
    bdmMayRegisterOutsideAppointment false true = false ∧
    bdmMayRegisterOutsideAppointment true false = false ∧
    bdmMayEnterFatherOfIllegitimateChild true true = true ∧
    bdmMayEnterFatherOfIllegitimateChild true false = false ∧
    bdmMayEnterFatherOfIllegitimateChild false true = false := by
  decide +kernel

def bdmBirthNoticeText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 20"
    pdfFile := bdmPdf
    pdfPage := 8
    verbatim := "20. Persons authorised to give notice of birth. Any of the following persons give notice of a birth, namely:- (a) the father or mother of the child; (b) any person present at the birth; (c) any person occupying, at the time of the birth, any part of the house wherein the child was born and having knowledge of the child having been in the house; (d) any medical practitioner in attendance after the birth and having personal knowledge of the birth having occurred; (e) any person having charge of the child." }

/-- The five classes of persons authorized to give notice of a birth (s. 20(a)–(e)). -/
inductive BdmBirthInformant where
  | fatherOrMother
  | personPresentAtBirth
  | occupierOfHouse
  | medicalPractitionerInAttendanceAfterBirth
  | personHavingChargeOfChild
  deriving Repr, DecidableEq

/-- Whether the class is authorized only with knowledge: an occupier must know of the child having
been in the house (s. 20(c)), and a medical practitioner must have personal knowledge of the birth
(s. 20(d)). -/
def bdmBirthInformantNeedsKnowledge : BdmBirthInformant → Bool
  | .occupierOfHouse                            => true
  | .medicalPractitionerInAttendanceAfterBirth  => true
  | _                                           => false

/-- A person of the given class may give notice of a birth. -/
def bdmMayGiveBirthNotice (k : BdmBirthInformant) (hasRequiredKnowledge : Bool) : Bool :=
  !bdmBirthInformantNeedsKnowledge k || hasRequiredKnowledge

/-- Every class of s. 20, in statutory order. -/
def bdmBirthInformants : List BdmBirthInformant :=
  [.fatherOrMother, .personPresentAtBirth, .occupierOfHouse,
   .medicalPractitionerInAttendanceAfterBirth, .personHavingChargeOfChild]

def bdmDeathNoticeAText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 21(a)-(b)"
    pdfFile := bdmPdf
    pdfPage := 8
    verbatim := "21. Persons authorized to give notice of death. Any of the following persons may give notice of a death, namely:- (a) any relative of the deceased having knowledge of any of the particulars required to be registered concerning the death; (b) any person present at the death;" }

def bdmDeathNoticeBText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 21(c)-(e)"
    pdfFile := bdmPdf
    pdfPage := 9
    verbatim := "(c) any person occupying, at the time of the death, any part of the house wherein the death occurred and having knowledge of the deceased having died in the house; (d) any person in attendance during the last illness of the deceased; (e) any person who has seen the body of the deceased after death." }

/-- The five classes of persons authorized to give notice of a death (s. 21(a)–(e)). -/
inductive BdmDeathInformant where
  | relativeOfDeceased
  | personPresentAtDeath
  | occupierOfHouse
  | personInAttendanceDuringLastIllness
  | personWhoSawBodyAfterDeath
  deriving Repr, DecidableEq

/-- Whether the class is authorized only with knowledge: a relative must know some of the
particulars to be registered (s. 21(a)), and an occupier must know of the deceased having died in
the house (s. 21(c)). -/
def bdmDeathInformantNeedsKnowledge : BdmDeathInformant → Bool
  | .relativeOfDeceased => true
  | .occupierOfHouse    => true
  | _                   => false

/-- A person of the given class may give notice of a death. -/
def bdmMayGiveDeathNotice (k : BdmDeathInformant) (hasRequiredKnowledge : Bool) : Bool :=
  !bdmDeathInformantNeedsKnowledge k || hasRequiredKnowledge

/-- Every class of s. 21, in statutory order. -/
def bdmDeathInformants : List BdmDeathInformant :=
  [.relativeOfDeceased, .personPresentAtDeath, .occupierOfHouse,
   .personInAttendanceDuringLastIllness, .personWhoSawBodyAfterDeath]

/-- Each list is complete and has five classes; two classes in each list are conditioned on
knowledge. A parent needs no further qualification to report a birth, but a relative reporting a
death must know some of the registrable particulars. -/
theorem bdm_informant_classes (b : BdmBirthInformant) (d : BdmDeathInformant) :
    bdmBirthInformants.contains b = true ∧ bdmDeathInformants.contains d = true ∧
    bdmBirthInformants.length = 5 ∧ bdmDeathInformants.length = 5 ∧
    (bdmBirthInformants.filter bdmBirthInformantNeedsKnowledge).length = 2 ∧
    (bdmDeathInformants.filter bdmDeathInformantNeedsKnowledge).length = 2 ∧
    bdmMayGiveBirthNotice .fatherOrMother false = true ∧
    bdmMayGiveDeathNotice .relativeOfDeceased false = false ∧
    bdmMayGiveBirthNotice .occupierOfHouse false = false ∧
    bdmMayGiveDeathNotice .personWhoSawBodyAfterDeath false = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases b <;> decide +kernel
  · cases d <;> decide +kernel
  all_goals decide +kernel

def bdmSigningText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 22"
    pdfFile := bdmPdf
    pdfPage := 9
    verbatim := "22. Entry of birth or deaths to be signed by person giving notice. | the person giving notice of the birth or death must sign the entry in the register in the presence of the Registrar: | (2) Until the entry has been so signed or the conditions specified in the proviso to sub-section (1) have been complied with, the birth or death shall not be deemed to be registered under this Act. | (3) When the birth of an illegitimate child is registered, and the mother and the person acknowledging himself to be the father of the child jointly request that that person may be registered as the father, the mother and that person must both sign the entry in the register in the presence of the Registrar." }

def bdmSigningProvisoText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 22(1), proviso"
    pdfFile := bdmPdf
    pdfPage := 9
    verbatim := "Provided that it shall not be necessary for the person giving notice to attend before the Registrar or to sign the entry in the register if he has given such notice in writing and has furnished to the satisfaction of the Registrar such evidence of his identity as may be required by any rules made by the Provincial Government in this behalf." }

/-- Section 22(1), proviso: attendance and signature are dispensed with where the person giving
notice gave it in writing and furnished, to the Registrar's satisfaction, the evidence of identity
required by rules of the Provincial Government. -/
def bdmSigningProvisoMet (noticeGivenInWriting
    identityEvidenceFurnishedToRegistrarsSatisfaction : Bool) : Bool :=
  noticeGivenInWriting && identityEvidenceFurnishedToRegistrarsSatisfaction

/-- Section 22(1)–(2): a birth or death is not deemed registered until the person giving notice has
signed the entry in the Registrar's presence, or the conditions of the proviso to sub-section (1)
(`bdmSigningProvisoMet`) have been complied with. -/
def bdmDeemedRegistered (entryMade signedInRegistrarsPresence provisoConditionsMet : Bool) : Bool :=
  entryMade && (signedInRegistrarsPresence || provisoConditionsMet)

/-- Section 22(3): where the father of an illegitimate child is registered on joint request, the
mother and that person "must both sign the entry in the register in the presence of the Registrar".
Both signatures must be made in the Registrar's presence; the proviso to sub-section (1) is not
repeated in sub-section (3). -/
def bdmFatherRegistrationSigned (motherSignedInRegistrarsPresence
    acknowledgingFatherSignedInRegistrarsPresence : Bool) : Bool :=
  motherSignedInRegistrarsPresence && acknowledgingFatherSignedInRegistrarsPresence

def bdmPenaltyText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 27"
    pdfFile := bdmPdf
    pdfPage := 10
    verbatim := "27. Penalty for wilfully given false information. If any person wilfully makes, or causes to be made for the purpose of being inserted in any register of births or deaths, any false statement in connection with any notice of a birth or death under this Act, he shall be punished with imprisonment for a term which may extend to three years, or with fine, or with both." }

/-- Wilfully false statement in connection with a notice of birth or death: imprisonment which may
extend to three years, or fine, or both; the fine has no stated amount (s. 27) and so must not be
excessive (`uncappedFineLawful`). The section names no description of imprisonment. -/
def bdmFalseInformationBand : PenaltyBand := bandPrisonOrFineOrBoth 36 none

/-- Section 27 is the Act's only offence: up to three years' imprisonment, a fine of no stated
amount, or both; a fine of any amount is within the numerical band but is operative only if not
excessive. An unsigned entry is not a registration; the proviso route (written notice and
satisfactory evidence of identity, both needed) is an alternative to signing in person. -/
theorem bdm_false_information_and_signing :
    sentenceValid bdmFalseInformationBand 36 0 ∧ ¬ sentenceValid bdmFalseInformationBand 37 0 ∧
    sentenceValid bdmFalseInformationBand 0 1000000 ∧ sentenceValid bdmFalseInformationBand 36 1 ∧
    bdmFalseInformationBand.maxFine = none ∧
    sentenceOperative bdmFalseInformationBand none 0 1000000 .simple true ∧
    ¬ sentenceOperative bdmFalseInformationBand none 0 1000000 .simple false ∧
    bdmDeemedRegistered true false false = false ∧ bdmDeemedRegistered true true false = true ∧
    bdmDeemedRegistered true false true = true ∧ bdmDeemedRegistered false true true = false ∧
    bdmSigningProvisoMet true true = true ∧ bdmSigningProvisoMet true false = false ∧
    bdmSigningProvisoMet false true = false ∧
    bdmFatherRegistrationSigned true false = false ∧ bdmRegistrationCompulsory = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def bdmCorrectionText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 28(1)"
    pdfFile := bdmPdf
    pdfPage := 10
    verbatim := "If it is proved to the satisfaction of a Registrar of Births and Deaths that any entry of a birth or death in any register kept by him under this Act is erroneous in form or substance, he may, subject to such rules | with respect to the conditions and circumstances on and in which errors may be corrected, correct the error by entry in the margin, without any alteration of the original entry, and shall sign the marginal entry and add thereto the date of the correction." }

/-- Section 28(1), gate: the Registrar may correct an entry only if it is proved to his satisfaction
to be erroneous in form or substance, and subject to the rules of the Provincial Government on the
conditions and circumstances in which errors may be corrected. -/
def bdmMayCorrectEntry (errorProvedToRegistrarsSatisfaction
    withinProvincialRulesOnCorrection : Bool) : Bool :=
  errorProvedToRegistrarsSatisfaction && withinProvincialRulesOnCorrection

/-- Section 28(1), form only: a correction is made by an entry in the margin, without any alteration
of the original entry, signed by the Registrar and dated. This checks the form of the correction;
whether the Registrar was entitled to correct at all is `bdmMayCorrectEntry`. -/
def bdmCorrectionFormValid (byMarginalEntry originalEntryAltered signed dated : Bool) : Bool :=
  byMarginalEntry && !originalEntryAltered && signed && dated

def bdmOldRegistersText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 32"
    pdfFile := bdmPdf
    pdfPage := 11
    verbatim := "32. Permission to persons having custody of certain records to send them within one year to Registrar General. | he may, at any time before the first day of April 1891, send the register or record to the office of the Registrar General" }

/-- Last day before which old registers and records could be sent to the Registrar General under
s. 32: the section's body says "at any time before the first day of April 1891". -/
def bdmOldRegisterCutoff : CalDate := ⟨1891, 4, 1⟩

/-- A register sent on date `d` was sent in time under s. 32: `d` is a real calendar date before
1 April 1891. -/
abbrev bdmOldRegisterSentInTime (d : CalDate) : Prop :=
  d.isValid = true ∧ d.before bdmOldRegisterCutoff

def bdmRulesText : StatutoryText :=
  { act := "Births, Deaths and Marriages Registration Act, 1886"
    citation := "Section 36(2)(c), (3)"
    pdfFile := bdmPdf
    pdfPage := 13
    verbatim := "(c) prescribe the time within which, and the mode in which, persons authorized under this Act to give notice of a birth or death to a Registrar of Births and Deaths must give the notice; | (3) Every power to make rules conferred by this Act is subject to the condition of the rules being made after previous publication." }

/-- Numeric period for giving notice of a birth or death stated in the Act: none. The time is left
to rules (ss. 19, 36(2)(c)). -/
def bdmNoticePeriodStatedInAct : Option Nat := none

/-- Rules under the Act are made only after previous publication (s. 36(3)). -/
def bdmRulesRequirePreviousPublication : Bool := true

/-- Corrections and old registers: a correction needs a proved error and compliance with the
provincial rules, and in form must leave the original entry unaltered and be signed and dated;
31 March 1891 was in time for old registers and 1 April 1891 was not; an impossible date such as
31 February 1891 is never in time; and the Act itself fixes no notice period. -/
theorem bdm_corrections_and_old_registers :
    bdmCorrectionFormValid true false true true = true ∧
    bdmCorrectionFormValid true true true true = false ∧
    bdmCorrectionFormValid true false true false = false ∧
    bdmMayCorrectEntry true true = true ∧ bdmMayCorrectEntry false true = false ∧
    bdmMayCorrectEntry true false = false ∧
    bdmOldRegisterSentInTime ⟨1891, 3, 31⟩ ∧ ¬ bdmOldRegisterSentInTime ⟨1891, 4, 1⟩ ∧
    bdmOldRegisterSentInTime ⟨1890, 12, 31⟩ ∧
    ¬ bdmOldRegisterSentInTime ⟨1891, 2, 31⟩ ∧ ¬ bdmOldRegisterSentInTime ⟨1890, 13, 1⟩ ∧
    bdmOldRegisterCutoff.isValid = true ∧
    bdmNoticePeriodStatedInAct = none ∧ bdmRulesRequirePreviousPublication = true ∧
    bdmInspectionAllowed true true = true ∧ bdmInspectionAllowed false true = false ∧
    bdmInForceInIslamabadCapitalTerritoryPerPdfNote = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## 6. Pakistan Hotels and Restaurants Act, 1976 (LXXXI of 1976)

Periods stated in months use completed-month indices on a common timeline, and so are decided only
to the nearest whole month (see "Granularity of Clocks and Dates" above). -/

def htGuestDefText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 2(f)"
    pdfFile := hotelsPdf
    pdfPage := 3
    verbatim := "means a person who is in possession or enjoyment of accommodation provided to him in a hotel on monetary consideration" }

/-- A "guest" is in possession or enjoyment of accommodation provided to him in a hotel on monetary
consideration (s. 2(f)). -/
def htIsGuest (inPossessionOrEnjoymentOfHotelAccommodation onMonetaryConsideration : Bool) : Bool :=
  inPossessionOrEnjoymentOfHotelAccommodation && onMonetaryConsideration

def htHotelDefText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 2(g), (n)"
    pdfFile := hotelsPdf
    pdfPage := 4
    verbatim := "means a lodging, or boarding and lodging, establishment with a minimum of ten lettable bed rooms, provided for tourists on monetary consideration, which conforms to any of the prescribed minimum criteria | means a person, whether a citizen of Pakistan or not, who stays over-night or more as a guest in a hotel at a place other than his normal place of residence." }

/-- Minimum number of lettable bedrooms for an establishment to be a "hotel" (s. 2(g)). -/
def htMinLettableBedrooms : Nat := 10

/-- Size limb of the definition of "hotel" (s. 2(g)). The definition also requires conformity with
prescribed criteria and excludes certain homes, hostels and official rest houses; those limbs are
not modelled. -/
abbrev htMeetsHotelSize (lettableBedrooms : Nat) : Prop := htMinLettableBedrooms ≤ lettableBedrooms

/-- A "tourist" stays overnight or more "as a guest in a hotel" at a place other than his normal
place of residence, whether or not a citizen of Pakistan (s. 2(n)). Being a guest in a hotel
(`htIsGuest`, s. 2(f)) is part of the definition: a person staying overnight away from home
otherwise than as a hotel guest is not a tourist under the Act. -/
def htIsTourist (isGuestInHotel staysOvernightOrMore awayFromNormalResidence : Bool) : Bool :=
  isGuestInHotel && staysOvernightOrMore && awayFromNormalResidence

/-- Guest and tourist: accommodation without monetary consideration makes no guest; a guest who
stays overnight away from his normal residence is a tourist; a person who is not a hotel guest is
not a tourist however long he stays away from home. -/
theorem ht_guest_and_tourist :
    htIsGuest true true = true ∧ htIsGuest true false = false ∧
    htIsTourist true true true = true ∧ htIsTourist false true true = false ∧
    htIsTourist true false true = false ∧ htIsTourist true true false = false := by
  decide +kernel

def htCommitteeText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 4"
    pdfFile := hotelsPdf
    pdfPage := 5
    verbatim := "4. Setting up of Advisory Committee. As soon as may be after the commencement of this Act, the Federal Government may set up a Hotels and Restaurants Committee, consisting of as many members as the Federal Government may determine, to aid and advise the Federal Government in relation to such matters relating to the administration of this Act as may be prescribed." }

/-- Number of members of the Hotels and Restaurants Committee stated in the Act: none. The
Committee consists of "as many members as the Federal Government may determine", and the Act states
no composition or term of office (s. 4). -/
def htCommitteeSizeStatedInAct : Option Nat := none

/-- Setting up the Committee is discretionary ("may set up", s. 4). -/
def htCommitteeMandatory : Bool := false

def htRegistrationText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 5(1)"
    pdfFile := hotelsPdf
    pdfPage := 5
    verbatim := "5. Registration of hotels and restaurants.-(1) The owner of every hotel and restaurant shall, within a period of two months from the commencement of this Act, or from the opening of the hotel or restaurant, or from the date on which this Act becomes applicable to such hotel or restaurant, whichever is later, apply to the Controller for registration of his hotel or restaurant and for determination of fair rates in relation thereto and, in the case of a hotel, also for its classification, on payment of such fee as may be prescribed." }

/-- The registration period runs from the latest of three events: commencement of the Act, opening
of the hotel or restaurant, and the date the Act becomes applicable to it (s. 5(1)). -/
def htRegistrationTriggerMonth (commencement opening applicability : Nat) : Nat :=
  max commencement (max opening applicability)

/-- Months allowed for the application for registration (s. 5(1)). -/
def htRegistrationMonths : Nat := 2

/-- The owner applies for registration within the two months that run from the latest trigger. The
period is one "from" that trigger, so an application is counted only once the latest of the three
events has occurred: before the Act has commenced, become applicable, or the hotel or restaurant
has opened, there is nothing yet to register under s. 5(1). Completed-month indices. -/
abbrev htRegistrationApplicationInTime (commencement opening applicability applyMonth : Nat) : Prop :=
  withinClock htRegistrationMonths (htRegistrationTriggerMonth commencement opening applicability)
    applyMonth

/-- The registration period never ends earlier than two months after any one of the three
triggers. -/
theorem ht_registration_trigger_is_latest (c o a : Nat) :
    c ≤ htRegistrationTriggerMonth c o a ∧ o ≤ htRegistrationTriggerMonth c o a ∧
    a ≤ htRegistrationTriggerMonth c o a :=
  ⟨Statutes.z_le_max_left c (max o a),
   Nat.le_trans (Statutes.z_le_max_left o a) (Statutes.z_le_max_right c (max o a)),
   Nat.le_trans (Statutes.z_le_max_right o a) (Statutes.z_le_max_right c (max o a))⟩

/-- Registration examples: a hotel opened in month 40, long after commencement in month 0, may apply
from month 40 up to month 42 and is late in month 43; a document dated month 1 for an Act that
commences in month 100 is not an application within the period; ten bedrooms make a hotel by size
and nine do not. -/
theorem ht_registration_examples :
    htRegistrationTriggerMonth 0 40 0 = 40 ∧
    htRegistrationApplicationInTime 0 40 0 42 ∧ ¬ htRegistrationApplicationInTime 0 40 0 43 ∧
    htRegistrationApplicationInTime 0 40 0 40 ∧ ¬ htRegistrationApplicationInTime 0 40 0 39 ∧
    ¬ htRegistrationApplicationInTime 100 100 100 1 ∧
    htRegistrationApplicationInTime 0 0 0 2 ∧ ¬ htRegistrationApplicationInTime 0 0 0 3 ∧
    htMeetsHotelSize 10 ∧ ¬ htMeetsHotelSize 9 ∧
    htCommitteeSizeStatedInAct = none ∧ htCommitteeMandatory = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def htOneStarText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 6(a)"
    pdfFile := hotelsPdf
    pdfPage := 5
    verbatim := "6. Classification of hotels.-Subject to such general or particular directions as the Federal Government may issue, the Controller shall, according to the prescribed minimum criteria, by notification in the official Gazette, classify hotels, according to the star classification system, as- (a) one star hotels, being hotels which conform to the prescribed minimum criteria of hotels of that class, but do not conform to the prescribed minimum criteria of a higher star class hotel" }

def htFiveStarText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 6(b)-(e)"
    pdfFile := hotelsPdf
    pdfPage := 6
    verbatim := "(b) two star hotels, being hotels which conform to the prescribed minimum criteria of hotels of that class, but do not conform to the prescribed minimum criteria of a higher star class hotel; (c) three star hotels, being hotels which conform to the prescribed minimum criteria of hotels of that class, but do not conform to the prescribed minimum criteria of a higher star class hotel; (d) four star hotels, being hotels which conform to the prescribed minimum criteria of hotels of that class, but do not conform to the prescribed minimum criteria of a higher star class hotel; and (e) five star hotels, being hotels which conform to the prescribed minimum criteria of hotels of that class." }

/-- The five classes of the star classification system (s. 6(a)–(e)). -/
inductive HtStar where
  | one | two | three | four | five
  deriving Repr, DecidableEq

/-- Numeric rank of a star class. -/
def HtStar.rank : HtStar → Nat
  | .one => 1 | .two => 2 | .three => 3 | .four => 4 | .five => 5

/-- Section 6: a hotel is placed in the highest class whose prescribed minimum criteria it conforms
to. The arguments say whether the hotel conforms to the criteria of each class; `none` means it
conforms to none of them. -/
def htClassify (c1 c2 c3 c4 c5 : Bool) : Option HtStar :=
  if c5 then some .five else if c4 then some .four else if c3 then some .three
  else if c2 then some .two else if c1 then some .one else none

def htLicenceText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 7(2)-(3)"
    pdfFile := hotelsPdf
    pdfPage := 6
    verbatim := "(2) No owner shall carry on his business or, in the case of a hotel, use the classification star sign, without first getting the hotel or restaurant registered and obtaining a licence under this Act. (3) A licence granted under this section shall, unless sooner suspended or cancelled, remain in force for a period of one year from the date of issue and may thereafter be renewed for a period of one year at a time on payment of the prescribed fee: Provided that if an application for renewal of a licence is made before the expiry of the period of its validity, the licence shall continue in force until orders are passed on such application." }

/-- Months for which a licence, or each renewal of it, remains in force (s. 7(3)). -/
def htLicenceMonths : Nat := 12

/-- Outcome of an application to renew the licence for a further year (s. 7(3)). -/
inductive HtRenewal where
  /-- No application for renewal was made before the licence expired. -/
  | noApplicationBeforeExpiry
  /-- An application was made before expiry and no orders have yet been passed on it. -/
  | appliedBeforeExpiryOrdersPending
  /-- The licence was renewed "for a period of one year". -/
  | granted
  /-- An application made before expiry was refused by orders passed in `orderMonth`. -/
  | refused (orderMonth : Nat)
  deriving Repr, DecidableEq

/-- Whether the renewal position keeps the licence in force in `currentMonth`, beyond the year that
began in `startMonth`. A pending application made before expiry does ("the licence shall continue
in force until orders are passed on such application"); a granted renewal does for one further year
("renewed for a period of one year at a time"); a refusal of an application made before expiry does
only for the months before the month in which the orders were passed (the month of the orders
itself is not counted, since the index does not say on which day of it they were passed). -/
def htRenewalCovers (startMonth currentMonth : Nat) : HtRenewal → Bool
  | .noApplicationBeforeExpiry        => false
  | .appliedBeforeExpiryOrdersPending => true
  | .granted                          => decide (currentMonth ≤ startMonth + 2 * htLicenceMonths)
  | .refused orderMonth               => decide (currentMonth < orderMonth)

/-- A licence is in force during the year that began with its issue or last renewal
(`lastIssueOrRenewalStartMonth`) unless sooner suspended or cancelled, and afterwards for as long as
the renewal position keeps it in force (`htRenewalCovers`): a renewal that has been granted, or an
application made before expiry on which orders are still awaited (s. 7(3) and proviso).
Completed-month indices. -/
abbrev htLicenceInForce (lastIssueOrRenewalStartMonth currentMonth : Nat)
    (suspendedOrCancelled : Bool) (renewal : HtRenewal) : Prop :=
  suspendedOrCancelled = false ∧ lastIssueOrRenewalStartMonth ≤ currentMonth ∧
  (currentMonth ≤ lastIssueOrRenewalStartMonth + htLicenceMonths ∨
   htRenewalCovers lastIssueOrRenewalStartMonth currentMonth renewal = true)

def htExemptionText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 27"
    pdfFile := hotelsPdf
    pdfPage := 13
    verbatim := "27. Power to exempt - The Federal Government may, by notification in the official Gazette, exempt any hotel or restaurant from the operation of all or any of the provisions of this Act for such period, and on such conditions, if any, as may be specified in the notification." }

/-- Section 7(2): the business may be carried on, and a hotel's star sign used, only after both
registration and licence. The bar does not bind a hotel or restaurant that a notification under
s. 27 exempts from s. 7 for the period, and on the conditions, the notification specifies; an
exemption from other provisions only does not lift it. -/
def htMayCarryOnBusiness (registered licensed exemptFromSection7UnderSection27 : Bool) : Bool :=
  exemptFromSection7UnderSection27 || (registered && licensed)

def htTransferText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 9"
    pdfFile := hotelsPdf
    pdfPage := 7
    verbatim := "9. Obligation of the transferee, etc., of a hotel and restaurant. Where a hotel or restaurant registered and licensed under this Act is transferred or assigned to, or devolves upon, any person, it shall be incumbent upon that person to report, within one month of its taking effect, to the Controller the fact of such transfer, assignment or devolution and obtain a fresh licence under this Act." }

/-- A transferee, assignee or successor reports the change to the Controller within one month of its
taking effect and obtains a fresh licence (s. 9). -/
abbrev htTransferReportInTime (effectMonth reportMonth : Nat) : Prop :=
  withinClock 1 effectMonth reportMonth

/-- Classification and licensing: a hotel conforming to the three-star and lower criteria but not
higher is three star; conformity with none gives no class; a licence lapses after twelve months
unless a renewal has been granted (then it runs through month 24) or an application made before
expiry is still undecided; after a refusal passed in month 15 it was in force in month 13 but not
in month 15; a suspended or cancelled licence is not in force whatever the renewal position; and
both registration and licence are needed to trade unless s. 7 is lifted by a s. 27 exemption. -/
theorem ht_classification_and_licence :
    htClassify true true true false false = some .three ∧
    htClassify true true true true true = some .five ∧
    htClassify false false false false false = none ∧
    htLicenceInForce 0 12 false .noApplicationBeforeExpiry ∧
    ¬ htLicenceInForce 0 13 false .noApplicationBeforeExpiry ∧
    htLicenceInForce 0 13 false .appliedBeforeExpiryOrdersPending ∧
    htLicenceInForce 0 13 false .granted ∧ htLicenceInForce 0 24 false .granted ∧
    ¬ htLicenceInForce 0 25 false .granted ∧
    htLicenceInForce 0 13 false (.refused 15) ∧ ¬ htLicenceInForce 0 15 false (.refused 15) ∧
    ¬ htLicenceInForce 0 6 true .granted ∧
    htMayCarryOnBusiness true false false = false ∧ htMayCarryOnBusiness true true false = true ∧
    htMayCarryOnBusiness false false true = true ∧
    htTransferReportInTime 5 6 ∧ ¬ htTransferReportInTime 5 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Whatever the conformity pattern, the class assigned is one of the five star classes. -/
theorem ht_classification_rank_bounds (c1 c2 c3 c4 c5 : Bool) (s : HtStar)
    (_h : htClassify c1 c2 c3 c4 c5 = some s) : 1 ≤ s.rank ∧ s.rank ≤ 5 := by
  cases s <;> decide +kernel

def htFairRatesText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 10(3), Explanation, (6)"
    pdfFile := hotelsPdf
    pdfPage := 7
    verbatim := "(3) Fair rates may be fixed separately for daily and monthly guests. Explanation.- A guest who agrees to reserve accommodation, or for whom accommodation is reserved, for a period of one month or more shall be deemed to be a monthly guest, provided he actually stays for one month or more or has actually paid in advance for one month; and where the reservation is not for any specified period or is for a period less than a month, the guest shall be deemed to be a daily guest. | (6) An order fixing or revising fair rates shall take effect on the first day of such month following the month in which the order is made as may be specified therein." }

/-- Guest categories for fair-rate purposes (s. 10(3)). -/
inductive HtGuestKind where
  | daily
  | monthly
  deriving Repr, DecidableEq

/-- Explanation to s. 10(3). A guest with a reservation of one month or more is a monthly guest if
he actually stays a month or more or has paid a month in advance; a guest with no specified period
or a period under a month is a daily guest. The Explanation does not classify a guest who reserved
for a month or more but neither stayed a month nor paid in advance, so that case returns `none`. -/
def htGuestKind (reservedForMonthOrMore stayedMonthOrMore paidMonthInAdvance : Bool) :
    Option HtGuestKind :=
  if reservedForMonthOrMore then
    (if stayedMonthOrMore || paidMonthInAdvance then some .monthly else none)
  else some .daily

/-- An order fixing or revising fair rates takes effect on the first day of a month following the
month in which it is made (s. 10(6)). -/
abbrev htFairRateOrderEffectiveDateValid (orderMonth effectiveMonth effectiveDayOfMonth : Nat) : Prop :=
  orderMonth < effectiveMonth ∧ effectiveDayOfMonth = 1

def htReservationText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 14(3)-(4)"
    pdfFile := hotelsPdf
    pdfPage := 8
    verbatim := "(3) Where any accommodation is reserved under sub-section (1), the owner or the manager of the hotel shall make the accommodation so reserved, or such portion of it as the Controller may direct, available to the Controller for occupation by the person to whom it has been allotted, at the expiry of forty-eight hours from the service upon him of a notice in writing in this behalf by the Controller. (4) Nothing in this section shall prevent the owner or the manager of the hotel from letting any accommodation reserved under sub-section (1) to a guest other than the person to whom such accommodation is allotted by the Controller, upon the condition that if and when a notice is received from the Controller under sub-section (3) such guest will vacate the accommodation within forty-eight hours of the receipt of such notice." }

/-- Hours after service of the Controller's notice at which reserved accommodation must be made
available, and within which a guest let into it on that condition must vacate (s. 14(3)–(4)). -/
def htReservationNoticeHours : Nat := 48

/-- Hour by which the accommodation must be available, given the hour the notice was served. -/
def htAccommodationDueHour (noticeServedHour : Nat) : Nat := noticeServedHour + htReservationNoticeHours

def htExcessText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Sections 15(3), 16"
    pdfFile := hotelsPdf
    pdfPage := 9
    verbatim := "(3) Any sum paid by a guest in excess of the fair rates shall be recoverable at any time within a period of six months from the date of payment from the owner or the manager of the hotel to whom it was paid, or from the legal representative of either of these persons, and without prejudice to any other mode of recovery which may be open to him, the guest may deduct such amount from any sum payable by him for his accommodation. | power to prohibit certain trades and occupations. The Controller may, by order in writing, prohibit, within one hundred yards of a hotel or restaurant, the carrying on of any trade, profession, occupation or industry" }

/-- A sum paid by a guest in excess of the fair rates is recoverable at any time within six months
from the date of payment (s. 15(3)). -/
abbrev htExcessRecoveryInTime (paymentMonth claimMonth : Nat) : Prop :=
  withinClock 6 paymentMonth claimMonth

/-- The Controller may prohibit a trade, profession, occupation or industry carried on within one
hundred yards of a hotel or restaurant (s. 16). -/
abbrev htWithinProhibitionRange (distanceYards : Nat) : Prop := distanceYards ≤ 100

/-- Fair rates, reservation and recovery: guest classification including the unclassified case; a
rate order made in month 3 may take effect on the 1st of month 4 but not in month 3 or on the 2nd;
the reservation notice runs 48 hours; excess charges are recoverable through month 6; and the trade
prohibition reaches 100 yards. -/
theorem ht_rates_reservation_recovery :
    htGuestKind true true false = some .monthly ∧ htGuestKind true false true = some .monthly ∧
    htGuestKind false false false = some .daily ∧ htGuestKind true false false = none ∧
    htFairRateOrderEffectiveDateValid 3 4 1 ∧ ¬ htFairRateOrderEffectiveDateValid 3 3 1 ∧
    ¬ htFairRateOrderEffectiveDateValid 3 4 2 ∧
    htAccommodationDueHour 100 = 148 ∧
    htExcessRecoveryInTime 0 6 ∧ ¬ htExcessRecoveryInTime 0 7 ∧
    htWithinProhibitionRange 100 ∧ ¬ htWithinProhibitionRange 101 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def htDirectiveText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Sections 19(iv), 20(i)"
    pdfFile := hotelsPdf
    pdfPage := 10
    verbatim := "(iv) declare the site of any restaurant not registered under this Act, a fit site for a restaurant and issue directive to the management of such a restaurant to improve, within a period of six months from the date of such order, the conditions, services and facilities at the restaurant to conform to the prescribed minimum criteria; | (i) ensure that apprentices in a hotel or restaurant do not exceed ten per cent of the employees in any specified trade;" }

/-- Months allowed by a Controller's directive to an unregistered restaurant to reach the prescribed
minimum criteria (s. 19(iv)). -/
def htImprovementDirectiveMonths : Nat := 6

/-- Apprentices in a hotel or restaurant do not exceed ten per cent of the employees in any
specified trade (s. 20(i)). Stated without division as `10 * apprentices ≤ employees`, so a trade
with no employees allows no apprentices. -/
abbrev htApprenticeRatioOk (apprentices employeesInTrade : Nat) : Prop :=
  10 * apprentices ≤ employeesInTrade

/-- The ten-per-cent rule allows no apprentice in a trade of fewer than ten employees, and never
more apprentices than employees. -/
theorem ht_apprentice_ratio {a e : Nat} (h : htApprenticeRatioOk a e) :
    a ≤ e ∧ (e < 10 → a = 0) := by
  refine ⟨Nat.le_trans (Nat.le_mul_of_pos_left a (by decide +kernel)) h, ?_⟩
  intro he
  cases a with
  | zero => rfl
  | succ n =>
    have h10 : 10 ≤ 10 * (n + 1) := Nat.le_mul_of_pos_right 10 (Nat.succ_pos n)
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h10 h) he) (Nat.lt_irrefl 10)

/-- Apprentice examples: one apprentice per ten employees, two per twenty, none below ten. -/
theorem ht_apprentice_examples :
    htApprenticeRatioOk 1 10 ∧ ¬ htApprenticeRatioOk 1 9 ∧ htApprenticeRatioOk 1 19 ∧
    ¬ htApprenticeRatioOk 2 19 ∧ htApprenticeRatioOk 2 20 ∧ htApprenticeRatioOk 0 0 ∧
    ¬ htApprenticeRatioOk 1 0 ∧ htImprovementDirectiveMonths = 6 := by
  decide +kernel

def htMedicalText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 21(1)"
    pdfFile := hotelsPdf
    pdfPage := 11
    verbatim := "21. Provision of medical facilities.-(1) The owner of every hotel registered and licenced under this Act shall provide the following medical facilities for guests, namely: - (i) One and two star hotels: (a) A doctor on call available in close proximity of the hotel premises. (b) First aid equipment and a reasonable stock of life saving drugs. (c) Two employees trained and qualified in first aid. | (ii) Three star hotels: (a) As in sub clauses (a) to (c) in clause (i). | (iii) Four and five star hotels: (a) A doctor on call available in close proximity of the hotel premises. (b) A separate consulting room with reasonable stock of life saving drugs and first aid equipment. (c) Four employees trained and qualified in first aid." }

/-- Employees trained and qualified in first aid that a hotel must have: two in one, two and three
star hotels (three star hotels take over sub-clauses (a) to (c) of the first group), and four in
four and five star hotels (s. 21(1)). -/
def htFirstAidStaffRequired : HtStar → Nat
  | .one | .two | .three => 2
  | .four | .five        => 4

/-- Only four and five star hotels must keep a separate consulting room (s. 21(1)(iii)(b)). -/
def htSeparateConsultingRoomRequired : HtStar → Bool
  | .four | .five => true
  | _             => false

/-- The first-aid staffing requirement never decreases with the star class, and doubles between
three and four stars. -/
theorem ht_first_aid_staffing (s t : HtStar) (h : s.rank ≤ t.rank) :
    htFirstAidStaffRequired s ≤ htFirstAidStaffRequired t ∧
    htFirstAidStaffRequired .three = 2 ∧ htFirstAidStaffRequired .four = 4 ∧
    htSeparateConsultingRoomRequired .three = false ∧
    htSeparateConsultingRoomRequired .four = true := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  cases s <;> cases t <;> first | decide +kernel | exact absurd h (by decide +kernel)

def htPenaltiesAText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 22(1)-(4)"
    pdfFile := hotelsPdf
    pdfPage := 12
    verbatim := "22. Offences and Penalties.- (1) Any owner who fails to apply for registration within the time specified in section 5 shall be liable to pay to the Controller a penalty of such sum not exceeding five thousand rupees as the Controller may impose and, in the case of a continuing failure, an additional penalty which may extend to one thousand rupees for every day after the first during which he has persisted in the failure. (2) Any owner or manager who serves any food or beverage which is injurious to health, or who does not take sufficient care to ensure protection of food and beverage against contamination through flies or in any other way, or serves any food or beverage in unclean or contaminated utensils, shall be liable to pay to the Controller a penalty of such sum not exceeding one thousand rupees as the Controller may impose. (3) Any owner or manager who fails to comply with any order passed or direction given under the provisions of this Act by the Controller or any other authority prescribed in this behalf shall be liable to pay to the Controller a penalty of such sum not exceeding one thousand rupees as the Controller may impose. (4) Any owner or manager who charges a guest or customer any amount in excess of the fair rates shall, in addition to refund such guest or customer the amount charged in excess of fair rates, be also liable to pay to the Controller a penalty of such sum not exceeding one thousand rupees as the Controller may impose for such excess charging for the first time and, in the case of any such subsequent excess charging, a penalty not exceeding two thousand rupees." }

def htPenaltiesBText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Section 22(5)-(7)"
    pdfFile := hotelsPdf
    pdfPage := 12
    verbatim := "(5) If a restaurant not registered under this Act fails to carry out the directive issued under clause (iv) of section 19 within the period specified therein, the Controller may suspend the operation of such restaurant and may also impose a penalty of such sum not exceeding five thousand rupees as the Controller may impose on the owner of such restaurant. (6) If the owner or manager of a hotel or restaurant not licensed under this Act advertises it as a hotel or restaurant, or in any manner whatsoever uses the star sign, he shall be liable to pay to the Controller a penalty of such sum not exceeding one thousand rupees as the Controller may impose and, in the case of his continuing to so advertise or use the star sign, an additional penalty which may extend to two hundred rupees for every day after the first during which he so continues or uses star sign. (7) Any owner who fails to comply with the provisions of section 21 shall be liable to one or more of the following penalties, namely:- (a) Penalty of such sum not exceeding two thousand rupees as the Controller may impose; (b) forfeiture of licence; and (c) cancellation of registration." }

/-- Contraventions for which s. 22 lets the Controller impose a money penalty. -/
inductive HtContravention where
  | failureToApplyForRegistration        -- s. 22(1)
  | unhygienicFoodOrBeverage             -- s. 22(2)
  | nonComplianceWithOrderOrDirection    -- s. 22(3)
  | excessChargingFirstTime              -- s. 22(4)
  | excessChargingSubsequent             -- s. 22(4)
  | restaurantIgnoringImprovementDirective -- s. 22(5)
  | advertisingOrStarSignWithoutLicence  -- s. 22(6)
  | failureToProvideMedicalFacilities    -- s. 22(7)
  deriving Repr, DecidableEq

/-- Base penalty ceiling in rupees for each contravention (s. 22(1)–(7)). -/
def htBasePenaltyCeilingRs : HtContravention → Nat
  | .failureToApplyForRegistration          => 5000
  | .unhygienicFoodOrBeverage               => 1000
  | .nonComplianceWithOrderOrDirection      => 1000
  | .excessChargingFirstTime                => 1000
  | .excessChargingSubsequent               => 2000
  | .restaurantIgnoringImprovementDirective => 5000
  | .advertisingOrStarSignWithoutLicence    => 1000
  | .failureToProvideMedicalFacilities      => 2000

/-- Additional daily ceiling "for every day after the first" of a continuing contravention: Rs. 1,000
for a continuing failure to apply for registration (s. 22(1)) and Rs. 200 for continuing to
advertise or use the star sign (s. 22(6)); nothing for the other contraventions. -/
def htDailyPenaltyCeilingRs : HtContravention → Nat
  | .failureToApplyForRegistration       => 1000
  | .advertisingOrStarSignWithoutLicence => 200
  | _                                    => 0

/-- Total penalty ceiling for a contravention persisting over `days` days (`1` for a contravention
that does not continue). -/
def htPenaltyCeilingRs (c : HtContravention) (days : Nat) : Nat :=
  htBasePenaltyCeilingRs c + htDailyPenaltyCeilingRs c * (days - 1)

/-- Besides the penalty, an owner or manager who overcharges refunds the excess to the guest or
customer (s. 22(4)); this is the most he can be made to pay in total. -/
def htExcessChargeTotalLiabilityCeilingRs (excessRs : Nat) (subsequent : Bool) : Nat :=
  excessRs + (if subsequent then 2000 else 1000)

/-- Sanctions of s. 22 other than a money penalty payable to the Controller. -/
inductive HtOtherSanction where
  /-- Refund to the guest or customer of the amount charged in excess of fair rates (s. 22(4)). -/
  | refundOfExcessToGuestOrCustomer
  /-- Suspension of the operation of the restaurant (s. 22(5)). -/
  | suspensionOfOperationOfRestaurant
  /-- Forfeiture of licence (s. 22(7)(b)). -/
  | forfeitureOfLicence
  /-- Cancellation of registration (s. 22(7)(c)). -/
  | cancellationOfRegistration
  deriving Repr, DecidableEq

/-- The sanctions other than a money penalty that s. 22 attaches to each contravention: a refund of
the excess on overcharging (s. 22(4)); suspension of operation where an unregistered restaurant
ignores an improvement directive (s. 22(5)); and, for failure to provide medical facilities,
forfeiture of licence and cancellation of registration, any one or more of which may be imposed
with or instead of the money penalty (s. 22(7)). -/
def htOtherSanctions : HtContravention → List HtOtherSanction
  | .excessChargingFirstTime                => [.refundOfExcessToGuestOrCustomer]
  | .excessChargingSubsequent               => [.refundOfExcessToGuestOrCustomer]
  | .restaurantIgnoringImprovementDirective => [.suspensionOfOperationOfRestaurant]
  | .failureToProvideMedicalFacilities      => [.forfeitureOfLicence, .cancellationOfRegistration]
  | _                                       => []

/-- Term of imprisonment authorized by s. 22: none. Its sanctions are money penalties payable to
the Controller and the further sanctions listed in `htOtherSanctions` (refund, suspension of
operation, forfeiture of licence, cancellation of registration). -/
def htImprisonmentAuthorizedMonths : Nat := 0

/-- **Bounds on the maximum ceilings, not on penalties imposed.** The *ceiling* that s. 22 sets for
the base money penalty of each contravention lies between one thousand and five thousand rupees.
The Controller may impose any sum "not exceeding" the ceiling, so an actual penalty can be far below
one thousand rupees; and the total ceiling of a continuing contravention grows by the daily addition
(`htPenaltyCeilingRs`). A subsequent overcharge has twice the ceiling of a first one. -/
theorem ht_base_penalty_range (c : HtContravention) :
    1000 ≤ htBasePenaltyCeilingRs c ∧ htBasePenaltyCeilingRs c ≤ 5000 := by
  cases c <;> decide +kernel

/-- Section 22 is not confined to money penalties: overcharging carries a refund, an unregistered
restaurant that ignores a directive may have its operation suspended, and failure to provide medical
facilities may cost the licence and the registration. Four of the eight contraventions carry a money
penalty only. -/
theorem ht_sanctions_beyond_money (c : HtContravention) :
    htOtherSanctions .excessChargingFirstTime = [.refundOfExcessToGuestOrCustomer] ∧
    htOtherSanctions .restaurantIgnoringImprovementDirective =
      [.suspensionOfOperationOfRestaurant] ∧
    htOtherSanctions .failureToProvideMedicalFacilities =
      [.forfeitureOfLicence, .cancellationOfRegistration] ∧
    (htOtherSanctions c = [] ↔
      (c = .failureToApplyForRegistration ∨ c = .unhygienicFoodOrBeverage ∨
       c = .nonComplianceWithOrderOrDirection ∨ c = .advertisingOrStarSignWithoutLicence)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases c <;> decide +kernel

/-- A contravention with no daily addition has the same ceiling however long it lasts. -/
theorem ht_non_continuing_penalty_flat (c : HtContravention) (h : htDailyPenaltyCeilingRs c = 0)
    (days : Nat) : htPenaltyCeilingRs c days = htBasePenaltyCeilingRs c := by
  unfold htPenaltyCeilingRs
  rw [h, Nat.zero_mul]
  rfl

/-- Penalty ceilings: ten days of failing to register expose the owner to Rs. 14,000; ten days of
unlicensed advertising to Rs. 2,800; a repeated overcharge doubles the penalty and still requires
the refund; non-continuing contraventions do not grow with time; and no imprisonment is
authorized. -/
theorem ht_penalty_ceilings (days : Nat) :
    htPenaltyCeilingRs .failureToApplyForRegistration 1 = 5000 ∧
    htPenaltyCeilingRs .failureToApplyForRegistration 10 = 14000 ∧
    htPenaltyCeilingRs .advertisingOrStarSignWithoutLicence 10 = 2800 ∧
    htPenaltyCeilingRs .unhygienicFoodOrBeverage days = 1000 ∧
    htPenaltyCeilingRs .failureToProvideMedicalFacilities days = 2000 ∧
    htBasePenaltyCeilingRs .excessChargingSubsequent =
      2 * htBasePenaltyCeilingRs .excessChargingFirstTime ∧
    htExcessChargeTotalLiabilityCeilingRs 300 false = 1300 ∧
    htExcessChargeTotalLiabilityCeilingRs 300 true = 2300 ∧
    htImprisonmentAuthorizedMonths = 0 :=
  ⟨rfl, rfl, rfl, ht_non_continuing_penalty_flat _ rfl days,
   ht_non_continuing_penalty_flat _ rfl days, rfl, rfl, rfl, rfl⟩

def htRecoveryAppealText : StatutoryText :=
  { act := "Pakistan Hotels and Restaurants Act, 1976"
    citation := "Sections 24, 25"
    pdfFile := hotelsPdf
    pdfPage := 13
    verbatim := "24. Mode of recovery.- Any sum imposed as penalty under this Act shall be recoverable as an arrear of land revenue. 25. Appeal and Revision.- Any person aggrieved by an order under this Act may, within thirty days of the date of the order, prefer an appeal to- (a) the Deputy Controller, where such order has been passed by an Assistant Controller; (b) the Controller, where such order, not being an order passed in appeal under clause (a), has been passed by a Deputy Controller; (c) the prescribed appellate authority, where such order, not being an order passed in appeal under clause (b), has been passed by the Controller." }

/-- Officers whose orders are appealable under s. 25. -/
inductive HtOfficer where
  | assistantController
  | deputyController
  | controller
  deriving Repr, DecidableEq

/-- Appellate authorities named in s. 25. -/
inductive HtAppellateAuthority where
  | deputyController
  | controller
  | prescribedAppellateAuthority
  deriving Repr, DecidableEq

/-- Section 25: an Assistant Controller's order is appealable to the Deputy Controller; a Deputy
Controller's original order to the Controller; the Controller's original order to the prescribed
appellate authority. An order which a Deputy Controller or the Controller passed in appeal carries
no further appeal under the section (`none`). -/
def htAppealLiesTo (maker : HtOfficer) (orderPassedInAppeal : Bool) : Option HtAppellateAuthority :=
  match maker, orderPassedInAppeal with
  | .assistantController, _ => some .deputyController
  | .deputyController, false => some .controller
  | .deputyController, true  => none
  | .controller, false       => some .prescribedAppellateAuthority
  | .controller, true        => none

/-- An appeal under s. 25 is preferred within thirty days of the date of the order. -/
abbrev htAppealInTime (orderDay appealDay : Nat) : Prop := withinClock 30 orderDay appealDay

/-- Penalties under the Act are recoverable as an arrear of land revenue (s. 24). -/
def htPenaltyRecoverableAsLandRevenue : Bool := true

/-- The appeal ladder gives one appeal per order: every original order is appealable, and an order
passed in appeal by a Deputy Controller or the Controller is not appealable again. The appeal period
is thirty days from the order. -/
theorem ht_appeal_ladder (m : HtOfficer) :
    (htAppealLiesTo m false).isSome = true ∧
    htAppealLiesTo .deputyController true = none ∧ htAppealLiesTo .controller true = none ∧
    htAppealLiesTo .assistantController false = some .deputyController ∧
    htAppealLiesTo .deputyController false = some .controller ∧
    htAppealLiesTo .controller false = some .prescribedAppellateAuthority ∧
    htAppealInTime 0 30 ∧ ¬ htAppealInTime 0 31 ∧
    htPenaltyRecoverableAsLandRevenue = true := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl⟩
  cases m <;> rfl

/-! ## 7. Surveying and Mapping Act, 2014

Imprisonment terms are counted in whole months, as in Part 3. -/

def smTitleText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Title and enactment clause"
    pdfFile := surveyPdf
    pdfPage := 3
    verbatim := "THE SURVEYING AND MAPPING ACT, 2014 (ACT No. I OF 2014) 12th May, 2014" }

/-- Act number as printed in the heading of the PDF: "ACT No. I OF 2014". -/
def smActNumberAsPrinted : Nat := 1

/-- Date printed in the heading of the Act. -/
def smEnactmentDate : CalDate := ⟨2014, 5, 12⟩

def smEngineeringMapsText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 2(v)"
    pdfFile := surveyPdf
    pdfPage := 3
    verbatim := "mean the large-scale topographical maps on which engineering works, of development projects are planned and designed, generally their scale is equivalent or larger than 1: 10,000;" }

/-- "Engineering maps" are large-scale maps; "generally their scale is equivalent or larger than
1: 10,000" (s. 2(v)). The scale figure is introduced by "generally": it describes the usual scale
of such maps and is not a strict condition of the definition, so this predicate tests the usual
scale band only. A scale 1:`d` is larger when `d` is smaller, so the test is `d ≤ 10000`; `d` must
be positive to be a scale at all. -/
abbrev smWithinUsualEngineeringMapScale (scaleDenominator : Nat) : Prop :=
  0 < scaleDenominator ∧ scaleDenominator ≤ 10000

def smDepositText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 8(3)-(4)"
    pdfFile := surveyPdf
    pdfPage := 8
    verbatim := "(3) Survey of Pakistan may also take up demarcation of land or state boundaries as a deposit work on mutual agreement of the parties consisting of Federal Government, Provincial Governments, district Governments, semi-government departments, autonomous bodies, private parties or individuals or as ordered by a court of law. (4) Fifty per cent of the money received against the deposit shall be utilized for capacity building of the Survey of Pakistan in accordance with the prescribed procedure." }

/-- Fifty per cent of the money received against deposit work goes to capacity building of the
Survey of Pakistan (s. 8(4)). Stated without division: twice the share equals the money received.
An odd number of rupees has no exact whole-rupee half, so no whole-rupee share satisfies this for an
odd amount; see `smCapacityBuildingShareWholeRupee`. -/
abbrev smCapacityBuildingShareExact (depositReceivedRs shareRs : Nat) : Prop :=
  2 * shareRs = depositReceivedRs

/-- Whole-rupee projection of the fifty per cent: the largest whole number of rupees not exceeding
half of the money received (the floor). The Act says nothing about rounding; this is a modelling
convention for amounts counted in whole rupees, not a rule of s. 8(4). -/
abbrev smCapacityBuildingShareWholeRupee (depositReceivedRs shareRs : Nat) : Prop :=
  2 * shareRs ≤ depositReceivedRs ∧ depositReceivedRs ≤ 2 * shareRs + 1

/-- An exact half is also the whole-rupee projection; for an odd amount only the projection
exists. -/
theorem sm_capacity_share_whole_rupee {received share : Nat}
    (h : smCapacityBuildingShareExact received share) :
    smCapacityBuildingShareWholeRupee received share ∧
    smCapacityBuildingShareWholeRupee 100001 50000 ∧
    ¬ smCapacityBuildingShareExact 100001 50000 ∧
    ¬ smCapacityBuildingShareWholeRupee 100001 50001 := by
  have h' : 2 * share = received := h
  exact ⟨⟨Nat.le_of_eq h', Nat.le_trans (Nat.le_of_eq h'.symm) (Nat.le_succ (2 * share))⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The capacity-building share never exceeds the deposit, and leaves an equal amount over. -/
theorem sm_capacity_share_half {received share : Nat}
    (h : smCapacityBuildingShareExact received share) :
    share ≤ received ∧ share + share = received := by
  have h2 : share + share = received := by
    rw [← Nat.two_mul]
    exact h
  exact ⟨by rw [← h2]; exact Nat.le_add_left share share, h2⟩

def smSurveyDefText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 2(xxiii)"
    pdfFile := surveyPdf
    pdfPage := 5
    verbatim := "means the act of taking topographic surveying measurements and collection of spatial and non-spatial data for preparing geospatial database, its processing and analysis;" }

/-- "Survey" is defined to include the collection of spatial and non-spatial data, its processing
and analysis (s. 2(xxiii)). -/
def smSurveyIncludesDataCollection : Bool := true

def smRegistrationText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 11"
    pdfFile := surveyPdf
    pdfPage := 9
    verbatim := "11. Registration.___ (l) No public or private organization, private firm or individual, national or international, shall use, insert, print or publish maps of Pakistan or atlases, undertake any geospatial data collection, production or analysis work and surveying and mapping activities unless they are registered with Survey of Pakistan for such purpose as may be prescribed. The qualifications of staff and suitability for such work shall also be certified by Survey of Pakistan in the prescribed manner. (2) Before registration, Survey of Pakistan shall obtain clearance of such firms, organizations and individuals in accordance with such procedure as may be prescribed. (3) Sub-sections (l) and (2) shall not apply to operations of geospatial data production, analysis, surveying and mapping carried out by___ (a) any student of surveying, studying in a public educational institution or a university; and (b) any person who produces geospatial data under immediate supervision of a registered organization, firm or individual." }

/-- Activities that s. 11(1) reserves to persons registered with the Survey of Pakistan. -/
inductive SmActivity where
  /-- Using, inserting, printing or publishing maps of Pakistan or atlases (words inserted in
  2020). -/
  | usingInsertingPrintingOrPublishingMaps
  | geospatialDataCollectionProductionOrAnalysis
  | surveyingAndMapping
  deriving Repr, DecidableEq

/-- Operations to which the exemptions of s. 11(3) extend: "geospatial data production, analysis,
surveying and mapping", surveying being defined to include data collection. The words inserted in
sub-section (1) in 2020 about using, inserting, printing or publishing maps are not repeated in
sub-section (3), so the exemption is not extended to that limb here. -/
def smExemptionCovers : SmActivity → Bool
  | .usingInsertingPrintingOrPublishingMaps        => false
  | .geospatialDataCollectionProductionOrAnalysis => true
  | .surveyingAndMapping                           => true

/-- Whether an activity is permitted under s. 11.

* Section 11(1): the person is "registered with Survey of Pakistan for such purpose", that is, for
  the activity in question (registration for a different purpose does not count), **and** the
  qualifications of its staff and its suitability for the work have been certified by the Survey of
  Pakistan. Before registering, the Survey of Pakistan obtains clearance of the applicant
  (s. 11(2)); that step is a condition of obtaining registration and is not separately modelled.
* Section 11(3)(a): the operation is one the exemption covers and is carried out by a student of
  surveying studying in a public educational institution or a university.
* Section 11(3)(b): the operation is one the exemption covers and is carried out by a "person who
  produces geospatial data under immediate supervision of a registered organization, firm or
  individual". The clause is confined to a person who produces geospatial data under such
  supervision; a supervised person who does not produce geospatial data is not within it. -/
def smActivityPermitted (a : SmActivity)
    (registeredForThatPurpose staffQualificationsAndSuitabilityCertified
     publicInstitutionSurveyingStudent
     producesGeospatialDataUnderImmediateRegisteredSupervision : Bool) : Bool :=
  (registeredForThatPurpose && staffQualificationsAndSuitabilityCertified) ||
    (smExemptionCovers a &&
      (publicInstitutionSurveyingStudent ||
        producesGeospatialDataUnderImmediateRegisteredSupervision))

/-- Numeric period for registration stated in s. 11: none (the procedure is left to rules). -/
def smRegistrationPeriodStatedInAct : Option Nat := none

/-- Registration: a person registered for the purpose and certified may carry on every listed
activity; registration without certification, or certification without registration for that
purpose, is not enough; a surveying student, or a person producing geospatial data under immediate
registered supervision, may survey or produce data unregistered; the exemption as worded does not
mention the map-publication limb. -/
theorem sm_registration_rules (a : SmActivity) :
    smActivityPermitted a true true false false = true ∧
    smActivityPermitted a true false false false = false ∧
    smActivityPermitted a false true false false = false ∧
    smActivityPermitted a false false false false = false ∧
    smActivityPermitted .surveyingAndMapping false false true false = true ∧
    smActivityPermitted .geospatialDataCollectionProductionOrAnalysis false false false true = true ∧
    smActivityPermitted .usingInsertingPrintingOrPublishingMaps false false true true = false ∧
    smSurveyIncludesDataCollection = true ∧
    smRegistrationPeriodStatedInAct = none := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;> cases a <;> rfl

def smForeignText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 13"
    pdfFile := surveyPdf
    pdfPage := 10
    verbatim := "of geospatial data within Pakistan shall be undertaken by any individual, private firm or Government organization in collaboration with any foreign company or firm or non-governmental organization unless prior written approval is obtained from the concerned Division, observing the requisite channels." }

/-- Surveying, mapping or geospatial work in collaboration with a foreign company, firm or
non-governmental organization needs the prior written approval of the concerned Division
(s. 13). -/
def smForeignCollaborationPermitted (priorWrittenApprovalOfDivision : Bool) : Bool :=
  priorWrittenApprovalOfDivision

def smErroneousText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 14(1)(a), (2)"
    pdfFile := surveyPdf
    pdfPage := 10
    verbatim := "(a) may nominate an authorized official to inform by notice in writing requiring such data producer to correct the same within the time specified in the notice; | (2) The data specified in sub-section (1), if not corrected within the time specified therein, shall immediately be forfeited by Survey of Pakistan and shall not be used for any purpose whatsoever." }

/-- Period for correcting erroneous data stated in the Act: none; it is "the time specified in the
notice" (s. 14(1)(a)). -/
def smCorrectionPeriodStatedInAct : Option Nat := none

/-- Erroneous data not corrected within the time specified in the notice is immediately forfeited
and may not be used for any purpose (s. 14(2)). The time allowed is whatever the notice specifies.
`correctionDay` is the day the data was corrected (`none` if it has not been). A correction made
after the time specified is not a correction within it, so it does not prevent or reverse the
forfeiture. -/
abbrev smErroneousDataForfeited (noticeDay daysAllowedByNotice today : Nat)
    (correctionDay : Option Nat) : Prop :=
  doneWithinClock daysAllowedByNotice noticeDay correctionDay = false ∧
  noticeDay + daysAllowedByNotice < today

def smForeignClassifiedText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 16(2)"
    pdfFile := surveyPdf
    pdfPage := 11
    verbatim := "(2) No classified maps and data shall be allowed to be used by foreign consultants, firms or organizations without prior written approval of the concerned Division." }

/-- Section 16(2): classified maps and data may be used by foreign consultants, firms or
organizations only with the prior written approval of the concerned Division. This gate is separate
from, and additional to, the gates of s. 16(3) and s. 16(6). -/
def smForeignUseOfClassifiedGateMet (priorWrittenApprovalOfConcernedDivision : Bool) : Bool :=
  priorWrittenApprovalOfConcernedDivision

def smSupplyText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 16(3)-(4), (6)"
    pdfFile := surveyPdf
    pdfPage := 11
    verbatim := "(3) Without prior written approval of the Surveyor General of Pakistan, no individual, company, firm, private or Government agency shall copy, digitize or print a map or aerial photograph or a part thereof prepared by Survey of Pakistan except digitization by army survey group engineers for operational requirement of armed forces of Pakistan. (4) Any map which is top secret, secret or restricted shall not be exported out of Pakistan in any format or by any means. | (6) No one shall print, display, disseminate, use or circulate incorrect and unofficial version of map of Pakistan or any part of Pakistan in hard or digital form. All individuals, firms, organizations or departments shall get their maps vetted and cleared from the Survey of Pakistan before use, publication, dissemination or circulation." }

/-- **Section 16(3) gate only.** Copying, digitizing or printing a Survey of Pakistan map or aerial
photograph needs the prior written approval of the Surveyor General, except digitization by army
survey group engineers for operational requirements of the armed forces. Meeting this gate is not
by itself permission for everything done with the map: use of classified material by foreign
consultants needs the concerned Division's approval (s. 16(2)), export of classified maps is barred
(s. 16(4)), maps must be vetted and cleared before use or publication (s. 16(6)), and maps falling
in the responsibility of the Survey of Pakistan may not be printed and published by others
(s. 22(1)). -/
def smCopyingApprovalGateMet (surveyorGeneralPriorWrittenApproval
    armySurveyGroupOperationalDigitization : Bool) : Bool :=
  surveyorGeneralPriorWrittenApproval || armySurveyGroupOperationalDigitization

/-- Security classification of a map. -/
inductive SmClassification where
  | topSecret
  | secret
  | restricted
  | unclassified
  deriving Repr, DecidableEq

/-- Whether s. 16(4) forbids export: a map which is top secret, secret or restricted "shall not be
exported out of Pakistan in any format or by any means". The sub-section contains no exception. -/
def smExportBarred : SmClassification → Bool
  | .unclassified => false
  | _             => true

/-- **Section 16(6) vetting gate only** (added in 2020): maps must be vetted and cleared by the
Survey of Pakistan before use, publication, dissemination or circulation. Clearance is a necessary
step, not a general licence: the other restrictions of ss. 16 and 22(1) continue to apply (see
`smCopyingApprovalGateMet`). -/
def smMapVettingGateMet (vettedAndClearedBySurveyOfPakistan : Bool) : Bool :=
  vettedAndClearedBySurveyOfPakistan

/-- Section 16(6), first sentence: no one shall print, display, disseminate, use or circulate an
"incorrect and unofficial version" of the map of Pakistan or any part of it, in hard or digital
form. The text joins the two adjectives with "and". -/
def smVersionBarredBySection16_6 (incorrect unofficial : Bool) : Bool := incorrect && unofficial

def smSurveyMarkText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 18(3), (5)"
    pdfFile := surveyPdf
    pdfPage := 12
    verbatim := "(3) No individual or organization shall carry out any type of construction within a radius of ten metres of a survey mark, except with prior permission of Survey of Pakistan and such individual or organization shall bear all expenses incurred on removal or re-establishment of the survey mark. | (5) The local administration shall be responsible for protection of all survey marks under its area of jurisdiction and shall send to Survey of Pakistan annual report on prescribed form about condition of the survey marks." }

/-- Radius, in metres, around a survey mark within which construction needs prior permission of the
Survey of Pakistan (s. 18(3)). -/
def smSurveyMarkRadiusMetres : Nat := 10

/-- Construction at the given distance from a survey mark needs prior permission. -/
abbrev smConstructionNeedsPermission (distanceMetres : Nat) : Prop :=
  distanceMetres ≤ smSurveyMarkRadiusMetres

/-- The local administration reports on the condition of survey marks annually (s. 18(5)). -/
def smSurveyMarkReportsPerYear : Nat := 1

def smNamingText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 19(1)"
    pdfFile := surveyPdf
    pdfPage := 12
    verbatim := "shall establish, by notification in the official Gazette, a National Naming Authority which shall consist of not more than ten members and shall be chaired by the Surveyor General of Pakistan." }

/-- The National Naming Authority "shall consist of not more than ten members and shall be chaired
by the Surveyor General of Pakistan" (s. 19(1)). The count is the total membership including the
chair, so a constituted Authority has at least one member (its chair) and at most ten. Counting the
chair within the ten is the reading adopted here; the text does not say that the chair is
additional to the members. -/
abbrev smNamingAuthorityValid (membersIncludingChair : Nat) (chairedBySurveyorGeneral : Bool) :
    Prop :=
  1 ≤ membersIncludingChair ∧ membersIncludingChair ≤ 10 ∧ chairedBySurveyorGeneral = true

/-- Data, security and naming rules: uncorrected data is forfeited only after the time in the notice
has run; a correction within that time prevents forfeiture and a later one does not reverse it;
classified maps of every grade are barred from export; construction ten metres from a mark needs
permission and eleven metres does not; the Naming Authority may have ten members but not eleven, and
not none; s. 16(6) bars a version that is both incorrect and unofficial. -/
theorem sm_data_security_and_naming :
    ¬ smErroneousDataForfeited 0 15 15 none ∧ smErroneousDataForfeited 0 15 16 none ∧
    ¬ smErroneousDataForfeited 0 15 16 (some 15) ∧
    smErroneousDataForfeited 0 15 16 (some 16) ∧ smErroneousDataForfeited 0 15 40 (some 20) ∧
    smExportBarred .topSecret = true ∧ smExportBarred .secret = true ∧
    smExportBarred .restricted = true ∧ smExportBarred .unclassified = false ∧
    smCopyingApprovalGateMet false false = false ∧ smCopyingApprovalGateMet false true = true ∧
    smForeignUseOfClassifiedGateMet false = false ∧
    smVersionBarredBySection16_6 true true = true ∧ smVersionBarredBySection16_6 true false = false ∧
    smConstructionNeedsPermission 10 ∧ ¬ smConstructionNeedsPermission 11 ∧
    smNamingAuthorityValid 10 true ∧ ¬ smNamingAuthorityValid 11 true ∧
    ¬ smNamingAuthorityValid 0 true ∧ smNamingAuthorityValid 1 true ∧
    ¬ smNamingAuthorityValid 5 false ∧
    smWithinUsualEngineeringMapScale 10000 ∧ smWithinUsualEngineeringMapScale 500 ∧
    ¬ smWithinUsualEngineeringMapScale 50000 ∧ ¬ smWithinUsualEngineeringMapScale 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> decide +kernel

def smAdminPenaltyText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 20(a)-(c)"
    pdfFile := surveyPdf
    pdfPage := 12
    verbatim := "20. Offences.___ Any organization, firm, individual or group of individuals engaged in any unauthorized activity within the meanings of this Act shall render itself an accused of illegal practices and (a) shall be asked by Survey of Pakistan to immediately suspend all such activities; (b) Survey of Pakistan shall ask concerned police to register a criminal case on such activities; (c) depending upon nature of such violations, the accused shall be asked by Survey of Pakistan or its designated official to deposit with the department of Survey of Pakistan the entire received money and a penalty up to fifty thousand rupees; and" }

/-- Administrative penalty ceiling under s. 20(c), in rupees. -/
def smAdminPenaltyCeilingRs : Nat := 50000

/-- A demand under s. 20(c): the accused is asked to deposit the entire money received for the
unauthorized activity and a penalty of up to fifty thousand rupees. -/
abbrev smAdminDemandValid (moneyReceivedRs depositDemandedRs penaltyRs : Nat) : Prop :=
  depositDemandedRs = moneyReceivedRs ∧ penaltyRs ≤ smAdminPenaltyCeilingRs

/-- The total of a valid demand is at most the money received plus fifty thousand rupees. -/
theorem sm_admin_demand_total {received deposit penalty : Nat}
    (h : smAdminDemandValid received deposit penalty) :
    deposit + penalty ≤ received + 50000 := by
  have hd : deposit = received := h.1
  rw [hd]
  exact Nat.add_le_add_left h.2 received

def smCourtPenaltiesAText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 20(d)(i)-(iv)"
    pdfFile := surveyPdf
    pdfPage := 13
    verbatim := "(d) in case Survey of Pakistan is convinced of major offence on part of the accused then his case shall be referred to a court of law and shall be tried for the following, namely:___ (i) any individual or group causing hindrance and obstruction to the work being done by Survey of Pakistan and a registered surveyor shall be liable to be imprisoned for a term which may extend upto one month and a fine upto fifty thousand rupees; (ii) any individual or group causing damage to survey mark shall be liable to be imprisoned for a term which may extend upto three months and a fine upto one hundred thousand rupees; (iii) an individual who engages in geospatial data production, analysis and surveying and mapping activities in violation of the provisions of this Act shall be liable to be imprisoned for a term which may extend up to one year and a fine up to one million rupees; (iv) every act of damaging, destroying, removing, seizing, occupying or establishing a mark resembling a permanent survey mark of Survey of Pakistan shall be an offence under this Act, punishable with imprisonment for a term which may extend up to one month and a fine up to fifty thousand rupees;" }

def smCourtPenaltiesBText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 20(d)(v)-(vi)"
    pdfFile := surveyPdf
    pdfPage := 13
    verbatim := "(v) the owners, directors or managers whosoever of any accused organization, firm, individual or group of individuals, which engages in geospatial data production, analysis, surveying and mapping activities or any related activities in violation of the provisions of this Act, shall, if it is proved that such activities have been committed with the consent or connivance on the part of the owner, director or manager, as the case be, be liable to be imprisoned for a term which may extend up to one year and a fine upto five million rupees; and (vi) any individual, firm, organization or department involved in printing, displaying, disseminating, using or circulating incorrect and unofficial version of map of Pakistan or any part of Pakistan in hard or digital form shall be liable to be imprisoned for a term which may extend up to five years or a fine of five million rupees or both." }

/-- The six offences tried by a court on reference under s. 20(d). -/
inductive SmOffence where
  | hindranceOrObstruction                 -- s. 20(d)(i)
  | damageToSurveyMark                     -- s. 20(d)(ii)
  | unauthorizedActivityByIndividual       -- s. 20(d)(iii)
  | interferingWithOrImitatingSurveyMark   -- s. 20(d)(iv)
  | consentingOwnerDirectorOrManager       -- s. 20(d)(v)
  | incorrectAndUnofficialMapOfPakistan    -- s. 20(d)(vi): "incorrect and unofficial version"
  deriving Repr, DecidableEq

/-- Punishment band for each offence of s. 20(d).

Sub-clauses (i)–(v) say the offender is liable to imprisonment "for a term which may extend" to a
stated period "**and** a fine" up to a stated amount. The limbs are joined by "and", so both are
recorded as mandatory: a sentence under these sub-clauses carries imprisonment and a fine, as under
the "and with fine" provisions of the other Acts in this file. Sub-clause (vi) instead says "or a
fine of five million rupees or both", so either limb alone suffices there; it says "a fine *of*
five million rupees", not "up to", and read literally a fine imposed under it is exactly that
amount, which the band records as an equal floor and ceiling.

Terms are counted in whole months. Sub-clauses (i) and (iv) allow imprisonment of "upto one month";
shorter terms that a court could impose under them are not representable here, so the conjunctive
check is satisfied on this scale only by one whole month. -/
def smBand : SmOffence → PenaltyBand
  | .hindranceOrObstruction               => ⟨0, 1, 0, some 50000, true, true⟩
  | .damageToSurveyMark                   => ⟨0, 3, 0, some 100000, true, true⟩
  | .unauthorizedActivityByIndividual     => ⟨0, 12, 0, some 1000000, true, true⟩
  | .interferingWithOrImitatingSurveyMark => ⟨0, 1, 0, some 50000, true, true⟩
  | .consentingOwnerDirectorOrManager     => ⟨0, 12, 0, some 5000000, true, true⟩
  | .incorrectAndUnofficialMapOfPakistan  => ⟨0, 60, 5000000, some 5000000, false, false⟩

/-- The connective between imprisonment and fine as printed: "and" in sub-clauses (i)–(v), "or … or
both" in sub-clause (vi). -/
def smLimbsJoinedByAnd : SmOffence → Bool
  | .incorrectAndUnofficialMapOfPakistan => false
  | _                                    => true

/-- Sub-clause (vi), like s. 16(6), reaches a version of the map that is "incorrect and unofficial":
the offence is defined with both adjectives joined by "and". -/
def smMapOffenceElementsMet (versionIncorrect versionUnofficial : Bool) : Bool :=
  versionIncorrect && versionUnofficial

/-- **Sub-clauses (i)–(v) are conjunctive.** Every sentence within the band of an offence whose
limbs are joined by "and" carries both imprisonment and a fine. -/
theorem sm_conjunctive_limbs {o : SmOffence} {p f : Nat} (hj : smLimbsJoinedByAnd o = true)
    (h : sentenceValid (smBand o) p f) : 0 < p ∧ 0 < f := by
  cases o with
  | hindranceOrObstruction => exact sentence_conjunctive rfl rfl h
  | damageToSurveyMark => exact sentence_conjunctive rfl rfl h
  | unauthorizedActivityByIndividual => exact sentence_conjunctive rfl rfl h
  | interferingWithOrImitatingSurveyMark => exact sentence_conjunctive rfl rfl h
  | consentingOwnerDirectorOrManager => exact sentence_conjunctive rfl rfl h
  | incorrectAndUnofficialMapOfPakistan => exact absurd hj (by decide +kernel)

/-- The band records the connective: both limbs are mandatory exactly where the text says "and". -/
theorem sm_band_matches_connective (o : SmOffence) :
    (smBand o).prisonMandatory = smLimbsJoinedByAnd o ∧
    (smBand o).fineMandatory = smLimbsJoinedByAnd o := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- Conjunctive and disjunctive boundaries. Under sub-clause (iv) a fine alone (0 months, Rs. 1)
and imprisonment alone (1 month, no fine) are both outside the band, and one month with Rs. 1 is
inside. Under sub-clause (vi) imprisonment alone or the fine alone is inside, and a sentence of
nothing at all is not. The offence under (vi) needs a version that is both incorrect and
unofficial. -/
theorem sm_connective_boundaries :
    ¬ sentenceValid (smBand .interferingWithOrImitatingSurveyMark) 0 1 ∧
    ¬ sentenceValid (smBand .interferingWithOrImitatingSurveyMark) 1 0 ∧
    sentenceValid (smBand .interferingWithOrImitatingSurveyMark) 1 1 ∧
    ¬ sentenceValid (smBand .hindranceOrObstruction) 0 50000 ∧
    ¬ sentenceValid (smBand .damageToSurveyMark) 3 0 ∧
    ¬ sentenceValid (smBand .unauthorizedActivityByIndividual) 0 1000000 ∧
    ¬ sentenceValid (smBand .consentingOwnerDirectorOrManager) 12 0 ∧
    sentenceValid (smBand .incorrectAndUnofficialMapOfPakistan) 60 0 ∧
    sentenceValid (smBand .incorrectAndUnofficialMapOfPakistan) 0 5000000 ∧
    ¬ sentenceValid (smBand .incorrectAndUnofficialMapOfPakistan) 0 0 ∧
    smMapOffenceElementsMet true true = true ∧ smMapOffenceElementsMet true false = false ∧
    smMapOffenceElementsMet false true = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Liability of an owner, director or manager under sub-clause (v) depends on proof that the
activity was committed with his consent or connivance. -/
def smOfficerLiable (consentOrConnivanceProved : Bool) : Bool := consentOrConnivanceProved

/-- No sentence under s. 20(d) exceeds five years' imprisonment or a fine of five million rupees. -/
theorem sm_sentence_ceilings {o : SmOffence} {p f : Nat} (h : sentenceValid (smBand o) p f) :
    p ≤ 60 ∧ f ≤ 5000000 := by
  have hp : p ≤ (smBand o).maxPrison := h.1
  have hcap : underCap (smBand o).maxFine f = true := h.2.2.2.1
  cases o with
  | hindranceOrObstruction =>
    exact ⟨Nat.le_trans hp (by decide +kernel),
           Nat.le_trans (underCap_some hcap) (by decide +kernel)⟩
  | damageToSurveyMark =>
    exact ⟨Nat.le_trans hp (by decide +kernel),
           Nat.le_trans (underCap_some hcap) (by decide +kernel)⟩
  | unauthorizedActivityByIndividual =>
    exact ⟨Nat.le_trans hp (by decide +kernel),
           Nat.le_trans (underCap_some hcap) (by decide +kernel)⟩
  | interferingWithOrImitatingSurveyMark =>
    exact ⟨Nat.le_trans hp (by decide +kernel),
           Nat.le_trans (underCap_some hcap) (by decide +kernel)⟩
  | consentingOwnerDirectorOrManager =>
    exact ⟨Nat.le_trans hp (by decide +kernel), underCap_some hcap⟩
  | incorrectAndUnofficialMapOfPakistan => exact ⟨hp, underCap_some hcap⟩

/-- The incorrect-map offence added in 2020 carries the longest term (five years); every other
offence is capped at one year or less. -/
theorem sm_incorrect_map_is_gravest (o : SmOffence) :
    (smBand o).maxPrison ≤ (smBand .incorrectAndUnofficialMapOfPakistan).maxPrison ∧
    (o ≠ .incorrectAndUnofficialMapOfPakistan → (smBand o).maxPrison ≤ 12) ∧
    (smLimbsJoinedByAnd o = false ↔ o = .incorrectAndUnofficialMapOfPakistan) := by
  cases o <;> decide +kernel

/-- Damage to a survey mark is addressed by two sub-clauses with different ceilings: three months
and Rs. 100,000 under (ii), one month and Rs. 50,000 under (iv). A sentence of three months and
Rs. 100,000 is within (ii) but outside (iv). -/
theorem sm_survey_mark_double_coverage :
    (smBand .damageToSurveyMark).maxPrison = 3 ∧
    (smBand .interferingWithOrImitatingSurveyMark).maxPrison = 1 ∧
    sentenceValid (smBand .damageToSurveyMark) 3 100000 ∧
    ¬ sentenceValid (smBand .interferingWithOrImitatingSurveyMark) 3 100000 ∧
    sentenceValid (smBand .interferingWithOrImitatingSurveyMark) 1 50000 ∧
    smBand .hindranceOrObstruction = smBand .interferingWithOrImitatingSurveyMark := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Fine ceilings: an individual's unauthorized activity is capped at one million rupees and a
consenting owner, director or manager at five million, with the same one-year term; under
sub-clause (vi) a fine, if imposed, is exactly five million rupees. -/
theorem sm_fine_structure (p f : Nat) :
    sentenceValid (smBand .unauthorizedActivityByIndividual) 12 1000000 ∧
    ¬ sentenceValid (smBand .unauthorizedActivityByIndividual) 12 1000001 ∧
    sentenceValid (smBand .consentingOwnerDirectorOrManager) 12 5000000 ∧
    ¬ sentenceValid (smBand .consentingOwnerDirectorOrManager) 13 0 ∧
    (sentenceValid (smBand .incorrectAndUnofficialMapOfPakistan) p f → 0 < f → f = 5000000) ∧
    sentenceValid (smBand .incorrectAndUnofficialMapOfPakistan) 60 0 ∧
    sentenceValid (smBand .incorrectAndUnofficialMapOfPakistan) 60 5000000 ∧
    ¬ sentenceValid (smBand .incorrectAndUnofficialMapOfPakistan) 0 4999999 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   fun h hf => Nat.le_antisymm (sentence_fine_le_cap rfl h) (h.2.2.2.2.1 hf),
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def smJurisdictionText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 21"
    pdfFile := surveyPdf
    pdfPage := 13
    verbatim := "21. Jurisdiction of courts.___ (1) Notwithstanding anything contained in the Code of Criminal Procedure, 1898 (Act V of 1898), no court other than a court of Magistrate of the First Class shall have jurisdiction to try an offence under this Act. (2) The offences under this Act shall be non-cognizable and bailable." }

/-- Only a court of a Magistrate of the First Class may try an offence under the Act (s. 21(1)). -/
def smTrialCourtIsMagistrateFirstClass : Bool := true

/-- Offences under the Act are non-cognizable and bailable (s. 21(2)). -/
def smOffencesCognizable : Bool := false

/-- See `smOffencesCognizable`. -/
def smOffencesBailable : Bool := true

def smPrintingBarText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 22(1)"
    pdfFile := surveyPdf
    pdfPage := 14
    verbatim := "(1) Any of the maps and geospatial data, whole or part thereof, falling in the responsibility of Survey of Pakistan, shall not be printed and published by any firm, individual or organization." }

/-- Section 22(1): maps and geospatial data, whole or part, "falling in the responsibility of Survey
of Pakistan" shall not be printed and published by any firm, individual or organization. The
sub-section states no exception; approval under s. 16(3) and clearance under s. 16(6) are distinct
gates and are not expressed to lift this bar. -/
def smPrintingAndPublishingBarredBySection22 (fallsInResponsibilityOfSurveyOfPakistan : Bool) :
    Bool :=
  fallsInResponsibilityOfSurveyOfPakistan

def smPressListText : StatutoryText :=
  { act := "Surveying and Mapping Act, 2014"
    citation := "Section 22(2)"
    pdfFile := surveyPdf
    pdfPage := 14
    verbatim := "(2) During an emergency, selected printing presses of Pakistan shall come under command of Survey of Pakistan on required basis. A list of selected printing presses shall be prepared and updated, on annual basis, by Survey of Pakistan and notified by the Government of Pakistan." }

/-- The list of selected printing presses is prepared and updated on an annual basis (s. 22(2)). -/
def smPressListUpdatesPerYear : Nat := 1

/-- Procedure and housekeeping: offences are non-cognizable and bailable and triable only by a
Magistrate of the First Class; the administrative penalty stops at Rs. 50,000; survey-mark reports
and the press list are annual; the heading prints Act No. I of 2014, dated 12 May 2014. -/
theorem sm_procedure_facts :
    smOffencesCognizable = false ∧ smOffencesBailable = true ∧
    smTrialCourtIsMagistrateFirstClass = true ∧
    smAdminDemandValid 200000 200000 50000 ∧ ¬ smAdminDemandValid 200000 200000 50001 ∧
    ¬ smAdminDemandValid 200000 150000 0 ∧
    smSurveyMarkReportsPerYear = 1 ∧ smPressListUpdatesPerYear = 1 ∧
    smCapacityBuildingShareExact 100000 50000 ∧ ¬ smCapacityBuildingShareExact 100000 40000 ∧
    smForeignCollaborationPermitted false = false ∧ smMapVettingGateMet false = false ∧
    smPrintingAndPublishingBarredBySection22 true = true ∧
    smOfficerLiable false = false ∧
    smActNumberAsPrinted = 1 ∧ smEnactmentDate = ⟨2014, 5, 12⟩ ∧
    smCorrectionPeriodStatedInAct = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## 8. Administrator General's Act, 1913 (III of 1913)

Periods stated in months or years use completed-month or completed-year indices on a common
timeline, and so are decided only to the nearest whole month or year (see "Granularity of Clocks and
Dates" above). -/

def agAppointmentText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 3(2)"
    pdfFile := admGenPdf
    pdfPage := 6
    verbatim := "(2) No person shall be appointed to the office of the Administrator General who is not an advocate practising in a High Court or a person already in the service of the State." }

/-- An Administrator General must be an advocate practising in a High Court or a person already in
the service of the State (s. 3(2)). -/
def agAppointmentQualified (advocatePractisingInHighCourt alreadyInServiceOfState : Bool) : Bool :=
  advocatePractisingInHighCourt || alreadyInServiceOfState

def agMandatoryAdminText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 9"
    pdfFile := admGenPdf
    pdfPage := 7
    verbatim := "If any person, not being an exempted person, has died leaving within any Province assets exceeding the value of ten thousand rupees, and if no person to whom any Court would have jurisdiction to commit administration of such assets has, within one month after his death, applied in such Province for probate of his will, or for letters of administration of his estate, | the Administrator General of the Province in which such assets are shall, subject to any rules made by the Government, within a reasonable time after he has had notice of the death of such person, and of his having left such assets, take such proceedings as may be necessary to obtain" }

/-- Value of assets within a Province above which the Administrator General must seek letters of
administration for a non-exempted person's estate (s. 9, as printed: "ten thousand rupees"). -/
def agMandatoryThresholdRs : Nat := 10000

/-- Section 9: the duty to take proceedings arises where the deceased was not an exempted person,
left assets in the Province exceeding ten thousand rupees, and "no person to whom any Court would
have jurisdiction to commit administration of such assets has, within one month after his death,
applied in such Province" for probate or letters of administration. Only an application by such a
qualifying person, made in that Province and within the month, displaces the duty; an application
made elsewhere, later, or by a person to whom administration could not be committed does not.

The Administrator General then acts "subject to any rules made by the Government, within a
reasonable time after he has had notice of the death of such person, and of his having left such
assets": the duty is one to act once he has that notice (`hasNoticeOfDeathAndAssets`), and the
section fixes no numeric period for doing so. Unlike s. 31, the section contains no express
exclusion of savings-bank or provident-fund money; whether such money is "assets" as defined in
s. 2(1) is not decided here, and the amount of the assets is an input. -/
abbrev agMustSeekLetters (exemptedPerson : Bool) (assetsInProvinceRs : Nat)
    (oneMonthSinceDeathElapsed qualifyingApplicantAppliedInProvinceWithinMonth
     hasNoticeOfDeathAndAssets : Bool) : Prop :=
  exemptedPerson = false ∧ agMandatoryThresholdRs < assetsInProvinceRs ∧
  oneMonthSinceDeathElapsed = true ∧ qualifyingApplicantAppliedInProvinceWithinMonth = false ∧
  hasNoticeOfDeathAndAssets = true

def agNotPrecludedText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 14"
    pdfFile := admGenPdf
    pdfPage := 9
    verbatim := "Nothing in this Act shall be deemed to preclude the Administrator General from applying to the Court for letters of administration in any case within the period of one month from the death of the deceased." }

/-- The Administrator General is not precluded from applying for letters within the first month
after the death (s. 14); the one-month wait in s. 9 conditions his duty, not his power. -/
def agMayApplyWithinFirstMonth : Bool := true

/-- Section 9 boundaries: Rs. 10,000 exactly does not trigger the duty and Rs. 10,001 does; an
exempted person's estate never does; nor does an estate for which a qualifying person applied in the
Province within the month, one where the month has not yet run, or one of which the Administrator
General has no notice. -/
theorem ag_mandatory_administration_boundaries :
    ¬ agMustSeekLetters false 10000 true false true ∧
    agMustSeekLetters false 10001 true false true ∧
    ¬ agMustSeekLetters true 500000 true false true ∧
    ¬ agMustSeekLetters false 500000 true true true ∧
    ¬ agMustSeekLetters false 500000 false false true ∧
    ¬ agMustSeekLetters false 500000 true false false ∧
    agMayApplyWithinFirstMonth = true ∧
    agAppointmentQualified false false = false ∧ agAppointmentQualified true false = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def agRecallMainText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 18"
    pdfFile := admGenPdf
    pdfPage := 9
    verbatim := "If an executor or next-of-kin of the deceased, who has not been personally served with a citation or who has not had notice thereof in time to appear pursuant thereto establishes to the satisfaction of the Court a claim to probate of a will or to letters of administration in preference to the Administrator General, any letters of administration granted in accordance with the provisions of this Act to the Administrator General may be revoked, and probate or letters of administration may be granted to such executor or next-of-kin as the case may be:" }

/-- Section 18, main clause: the ground for recalling the Administrator General's letters. The
applicant is an executor or next-of-kin of the deceased; he was not personally served with a
citation, or had no notice of it in time to appear; and he establishes to the Court's satisfaction a
claim to probate or letters in preference to the Administrator General. Revocation then lies in the
Court's discretion ("may be revoked"). -/
def agRecallGroundMade (applicantIsExecutorOrNextOfKin
    notPersonallyServedOrNoTimelyNoticeOfCitation establishesPreferentialClaimToCourt : Bool) : Bool :=
  applicantIsExecutorOrNextOfKin && notPersonallyServedOrNoTimelyNoticeOfCitation &&
    establishesPreferentialClaimToCourt

def agRevocationText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Sections 18 (proviso), 20 (proviso)"
    pdfFile := admGenPdf
    pdfPage := 10
    verbatim := "Provided that no letters of administration granted to the Administrator General shall be revoked for the cause aforesaid, except in cases in which a will of the deceased is proved in the Division, unless the application for that purpose is made within six months after the grant to the Administrator General and the Court is satisfied that there has been no unreasonable delay in making the application, or in transmitting the authority under which the application is made. | Provided that no notice of a will or of any other fact which would render any such letters void shall affect the Administrator General or any person acting under his authority in pursuance of such letters unless, within the period of one month from the time of giving such notice, proceedings are commenced to prove the will, or to cause the letters to be revoked, and such proceedings are prosecuted without unreasonable delay." }

/-- **Section 18, proviso: the time gate only.** Letters granted to the Administrator General are
not revoked "for the cause aforesaid" unless the application is made within six months after the
grant and the Court is satisfied that there has been no unreasonable delay; that restriction does
not apply "in cases in which a will of the deceased is proved in the Division". An application to
recall presupposes a grant, so in either branch it cannot precede the grant
(`grantMonth ≤ applicationMonth`). This gate is additional to the ground of the main clause
(`agRecallGroundMade`): passing it does not by itself entitle the applicant to revocation.
Completed-month indices. -/
abbrev agRecallProvisoGateMet (willProvedInDivision : Bool) (grantMonth applicationMonth : Nat)
    (noUnreasonableDelay : Bool) : Prop :=
  grantMonth ≤ applicationMonth ∧
  (willProvedInDivision = true ∨
   (applicationMonth ≤ grantMonth + 6 ∧ noUnreasonableDelay = true))

/-- An application for recall is open to the Court only where both the ground of the main clause is
made out and the proviso's gate is met. -/
abbrev agRecallOpenToCourt (groundMade willProvedInDivision : Bool)
    (grantMonth applicationMonth : Nat) (noUnreasonableDelay : Bool) : Prop :=
  groundMade = true ∧
  agRecallProvisoGateMet willProvedInDivision grantMonth applicationMonth noUnreasonableDelay

/-- Section 20, proviso: notice of a will or other invalidating fact affects the Administrator
General only if proceedings to prove the will or revoke the letters are commenced within one month
of the notice and prosecuted without unreasonable delay. Completed-month indices. -/
abbrev agNoticeOfWillEffective (noticeMonth proceedingsMonth : Nat)
    (prosecutedWithoutUnreasonableDelay : Bool) : Prop :=
  withinClock 1 noticeMonth proceedingsMonth ∧ prosecutedWithoutUnreasonableDelay = true

def agDistributionText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 26(1)"
    pdfFile := admGenPdf
    pdfPage := 11
    verbatim := "26. Distribution of assets.___ (1) When the Administrator General has given the prescribed notice for creditors and others to send in to him their claims against the estate of the deceased, he shall, at the expiration of the time therein named for sending in claims, be at liberty to distribute the assets or any part thereof in discharge of such lawful claims as he has notice of." }

/-- The Administrator General may distribute assets among the claims he has notice of once the time
named in his prescribed notice to creditors has expired (s. 26(1)). The length of that time is left
to the notice. -/
def agMayDistribute (prescribedNoticeGiven timeNamedInNoticeExpired : Bool) : Bool :=
  prescribedNoticeGiven && timeNamedInNoticeExpired

def agClaimsText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 26(3), (5)"
    pdfFile := admGenPdf
    pdfPage := 12
    verbatim := "(3) No notice of any claim which has been sent in and has been rejected or disallowed in part by theAdministrator General shall affect him unless proceedings to enforce such claim are commenced within one month after notice of the rejection or disallowance of such claim has been given in the prescribed manner and unless such proceedings are prosecuted without unreasonable delay. | (5) In computing the period of limitation for any suit, appeal or application under the provisions of any law for the time being in force, the period between the date of submission of the claim of a creditor to the Administrator General and the date of the final decision of the Administrator General on such claim shall be excluded." }

/-- A claim rejected or disallowed in part continues to affect the Administrator General only if
proceedings to enforce it are commenced within one month after notice of the rejection and are
prosecuted without unreasonable delay (s. 26(3)). -/
abbrev agRejectedClaimPreserved (rejectionNoticeMonth proceedingsMonth : Nat)
    (prosecutedWithoutUnreasonableDelay : Bool) : Prop :=
  withinClock 1 rejectionNoticeMonth proceedingsMonth ∧ prosecutedWithoutUnreasonableDelay = true

/-- Section 26(5): in computing limitation for any suit, appeal or application, the period between
submission of a creditor's claim to the Administrator General and his final decision on it is
excluded. -/
def agLimitationDaysCounted (elapsedDays claimPendingDays : Nat) : Nat :=
  elapsedDays - claimPendingDays

/-- The days counted against the creditor plus the days his claim was pending make up the days
elapsed, whenever the pending period lies within the elapsed period. -/
theorem ag_limitation_exclusion_exact {elapsed pending : Nat} (h : pending ≤ elapsed) :
    agLimitationDaysCounted elapsed pending + pending = elapsed :=
  Statutes.z_sub_add_cancel h

/-- Revocation and claims clocks: the s. 18 gate is open through month 6 after the grant and closed
in month 7 unless a will is proved in the Division; no application can precede the grant, will or no
will; the gate without the ground of the main clause opens nothing; one month is allowed to act on a
notice of a will or on a rejected claim; and 100 days elapsed with the claim pending for 40 of them
count as 60. -/
theorem ag_revocation_and_claim_clocks :
    agRecallProvisoGateMet false 0 6 true ∧ ¬ agRecallProvisoGateMet false 0 7 true ∧
    agRecallProvisoGateMet true 0 7 false ∧ ¬ agRecallProvisoGateMet false 0 3 false ∧
    ¬ agRecallProvisoGateMet true 5 2 true ∧ ¬ agRecallProvisoGateMet false 5 2 true ∧
    agRecallGroundMade true true true = true ∧ agRecallGroundMade false true true = false ∧
    agRecallGroundMade true false true = false ∧ agRecallGroundMade true true false = false ∧
    agRecallOpenToCourt true false 0 6 true ∧ ¬ agRecallOpenToCourt false true 0 6 true ∧
    agNoticeOfWillEffective 4 5 true ∧ ¬ agNoticeOfWillEffective 4 6 true ∧
    agRejectedClaimPreserved 4 5 true ∧ ¬ agRejectedClaimPreserved 4 6 true ∧
    ¬ agRejectedClaimPreserved 4 5 false ∧
    agLimitationDaysCounted 100 40 = 60 ∧
    agMayDistribute true false = false ∧ agMayDistribute true true = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

def agCertificateText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 31"
    pdfFile := admGenPdf
    pdfPage := 13
    verbatim := "31. In what case Administrator General may grant certificate.___ Whenever any person has died leaving assets within any Province, and the Administrator General of such Province, is satisfied that such assets, excluding any sum of money deposited in a Government Savings Bank, or in any Provident Fund to which the provisions of the Provident Funds Act, 1925 (XIX of 1925) apply, did not at the date of death exceed in the whole ten thousand rupees___ in value, he may, after the lapse of one month from the death if he thinks fit, or before the lapse of the said month if he is requested so to do by writing under the hand of the executor or the widow or other person entitled to administer the estate of the deceased, grant to any person, claiming otherwise than as a creditor to be interested in such assets, or in the due administration thereof, a certificate under his hand entitling the claimant to receive the assets therein mentioned left by the deceased, within the Province to a value not exceeding in the whole ten thousand rupees: Provided that no certificate shall be granted under this section- (i) where probate of the deceased’s will or letters of administration of his estate has or have been granted, or (ii) in respect of any sum of money deposited in a Government Savings Bank or in any Provident Fund to which the provisions of the Provident Funds Act, 1925(XIX of 1925), apply." }

/-- Value of an estate at the date of death, with the two kinds of money that s. 31 leaves out of
account. -/
structure AgEstate where
  totalAssetsRs          : Nat
  governmentSavingsBankRs : Nat
  providentFundRs        : Nat
  deriving Repr, DecidableEq

/-- The excluded sums are part of the total. -/
abbrev AgEstate.wellFormed (e : AgEstate) : Prop :=
  e.governmentSavingsBankRs + e.providentFundRs ≤ e.totalAssetsRs

/-- Assets counted for s. 31: everything except money in a Government Savings Bank or in a Provident
Fund to which the Provident Funds Act, 1925 applies. -/
def AgEstate.countableRs (e : AgEstate) : Nat :=
  e.totalAssetsRs - (e.governmentSavingsBankRs + e.providentFundRs)

/-- Ceiling for a certificate under s. 31 (as printed: "ten thousand rupees"). -/
def agCertificateCeilingRs : Nat := 10000

/-- Section 31: the Administrator General may grant a certificate where a person "has died leaving
assets" within the Province, the countable assets did not exceed ten thousand rupees at the date of
death, no probate or letters of administration have been granted (proviso (i)), the claimant is a
"person, claiming otherwise than as a creditor to be interested in such assets, or in the due
administration thereof", and either a month has passed since the death or the executor, widow or
other person entitled to administer asked in writing for an earlier grant. Standing has two parts:
the claimant must claim an interest in the assets left in the Province or in their due
administration (`claimsInterestInProvincialAssets`), and must not claim as a creditor; a stranger
who claims no such interest cannot take the certificate. The grant is discretionary ("may … if he
thinks fit"). -/
abbrev agCertificateAvailable (e : AgEstate) (probateOrLettersGranted claimsAsCreditor
    claimsInterestInProvincialAssets oneMonthSinceDeathElapsed earlyWrittenRequest : Bool) : Prop :=
  e.wellFormed ∧ 0 < e.totalAssetsRs ∧ e.countableRs ≤ agCertificateCeilingRs ∧
  probateOrLettersGranted = false ∧ claimsAsCreditor = false ∧
  claimsInterestInProvincialAssets = true ∧
  (oneMonthSinceDeathElapsed = true ∨ earlyWrittenRequest = true)

/-- What a certificate may cover. It entitles the claimant "to receive the assets therein
mentioned … to a value not exceeding in the whole ten thousand rupees", and proviso (ii) forbids a
certificate "in respect of any sum of money deposited in a Government Savings Bank or in any
Provident Fund". A certificate that mentions any such deposit is invalid whatever its total
(`coversExcludedDeposit` must be `false`); it must mention some assets (`0 <`), no more than the
countable assets, and no more than the ceiling. -/
abbrev agCertificateValueValid (e : AgEstate) (certificateValueRs : Nat)
    (coversExcludedDeposit : Bool) : Prop :=
  coversExcludedDeposit = false ∧ 0 < certificateValueRs ∧
  certificateValueRs ≤ e.countableRs ∧ certificateValueRs ≤ agCertificateCeilingRs

/-- Section 31 boundaries: countable assets of Rs. 10,000 qualify and Rs. 10,001 do not; a creditor
cannot take this certificate, nor can a stranger who claims no interest in the assets or their
administration; an existing grant bars it; before the month has run it needs a written request; and
an estate with no assets supports none. -/
theorem ag_certificate_boundaries :
    agCertificateAvailable ⟨10000, 0, 0⟩ false false true true false ∧
    ¬ agCertificateAvailable ⟨10001, 0, 0⟩ false false true true false ∧
    ¬ agCertificateAvailable ⟨5000, 0, 0⟩ false true true true false ∧
    ¬ agCertificateAvailable ⟨5000, 0, 0⟩ false false false true false ∧
    ¬ agCertificateAvailable ⟨5000, 0, 0⟩ true false true true false ∧
    ¬ agCertificateAvailable ⟨5000, 0, 0⟩ false false true false false ∧
    agCertificateAvailable ⟨5000, 0, 0⟩ false false true false true ∧
    ¬ agCertificateAvailable ⟨0, 0, 0⟩ false false true true false ∧
    agCertificateValueValid ⟨10000, 0, 0⟩ 10000 false ∧
    ¬ agCertificateValueValid ⟨10000, 0, 0⟩ 10001 false ∧
    ¬ agCertificateValueValid ⟨10000, 0, 0⟩ 0 false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The s. 9 threshold and the s. 31 ceiling are the same figure, but s. 31 expressly leaves
savings-bank and provident-fund money out of account. An estate of Rs. 500,000 of which Rs. 495,000
is in a Government Savings Bank is within s. 31 (countable assets Rs. 5,000). The certificate cannot
reach the savings-bank money: a certificate for more than the countable Rs. 5,000 is invalid, and so
is a certificate of any amount, even Rs. 1,000, that covers an excluded deposit. -/
theorem ag_certificate_excludes_savings_bank_money :
    agMandatoryThresholdRs = agCertificateCeilingRs ∧
    (AgEstate.mk 500000 495000 0).countableRs = 5000 ∧
    agCertificateAvailable ⟨500000, 495000, 0⟩ false false true true false ∧
    agCertificateValueValid ⟨500000, 495000, 0⟩ 5000 false ∧
    ¬ agCertificateValueValid ⟨500000, 495000, 0⟩ 5001 false ∧
    ¬ agCertificateValueValid ⟨500000, 495000, 0⟩ 1000 true ∧
    ¬ agCertificateValueValid ⟨500000, 495000, 0⟩ 5000 true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- No valid certificate covers an excluded deposit, is empty, or exceeds ten thousand rupees. -/
theorem ag_certificate_value_core {e : AgEstate} {v : Nat} {c : Bool}
    (h : agCertificateValueValid e v c) : c = false ∧ 0 < v ∧ v ≤ 10000 :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- Measured on the same amount, the two figures do not overlap: assets either exceed ten thousand
rupees (the s. 9 test) or do not (the s. 31 test), never both. -/
theorem ag_thresholds_partition_plain_estates (assets : Nat) :
    (agMandatoryThresholdRs < assets ∨ assets ≤ agCertificateCeilingRs) ∧
    ¬ (agMandatoryThresholdRs < assets ∧ assets ≤ agCertificateCeilingRs) :=
  ⟨Nat.lt_or_ge agCertificateCeilingRs assets,
   fun h => Nat.lt_irrefl assets (Nat.lt_of_le_of_lt h.2 h.1)⟩

def agCreditorCertificateText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 32"
    pdfFile := admGenPdf
    pdfPage := 13
    verbatim := "32. Grant of certificate to creditors and powers to take charge of certain estates.___ If, in cases falling within section 31, no person claiming to be interested otherwise than as a creditor in such assets or in the due administration thereof obtains, within three months of the death of the deceased a certificate from the Administrator General under the same section, or probate of a will or letters of administration of the estate of the deceased, and such deceased was not an exempted person, or was an exempted person who has left assets within the ordinary original civil jurisdiction of the High Court, or within any area notified by the Government in this behalf in the official Gazette, the Administrator General may administer the estate without letters of administration, in the same manner as if such letters had been granted to him; and if he neglects or refuses to administer such estate, he shall, upon the application of a creditor, grant a certificate to him in the same manner as if he were interested in such assets otherwise than as a creditor." }

/-- Section 32: in a s. 31 case where, within three months of the death, no non-creditor has obtained
a certificate, probate or letters, the Administrator General may administer the estate without
letters, provided the deceased was not an exempted person, or was an exempted person who left assets
within the ordinary original civil jurisdiction of the High Court or a notified area. -/
def agMayAdministerWithoutLetters (caseWithinSection31 threeMonthsElapsedWithoutGrant
    exemptedPerson assetsInHighCourtOriginalJurisdictionOrNotifiedArea : Bool) : Bool :=
  caseWithinSection31 && threeMonthsElapsedWithoutGrant &&
    (!exemptedPerson || assetsInHighCourtOriginalJurisdictionOrNotifiedArea)

/-- If the Administrator General neglects or refuses to administer such an estate, he must grant a
certificate to a creditor who applies (s. 32). -/
def agMustGrantCreditorCertificate (mayAdministerWithoutLetters neglectsOrRefuses
    creditorApplies : Bool) : Bool :=
  mayAdministerWithoutLetters && neglectsOrRefuses && creditorApplies

def agSurrenderText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 36(2)"
    pdfFile := admGenPdf
    pdfPage := 14
    verbatim := "(2) If such person wilfully and without reasonable cause omits to deliver up the certificate, he shall be punishable with imprisonment which may extend to three months, or with fine which may extend to one thousand rupees, or with both." }

/-- Wilful omission, without reasonable cause, to deliver up a revoked certificate: imprisonment
which may extend to three months, or fine which may extend to one thousand rupees, or both
(s. 36(2)). -/
def agCertificateNonSurrenderBand : PenaltyBand := bandPrisonOrFineOrBoth 3 (some 1000)

def agOverValueSuitText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Sections 37, 40(1)"
    pdfFile := admGenPdf
    pdfPage := 15
    verbatim := "37. Administrator General not bound to take out administration on account of assets for which he has granted certificate.___ The Administrator General shall not be bound to take out letters of administration of the estate of any deceased person on account of the assets in respect of which he grants any certificate, under section 31 or section 32, but he may do so if he revokes such certificate under section 35 or ascertains that the value of the estate exceeded ten thousand rupees. | (1) If any suit be brought by a creditor against any Administrator General, such creditor shall be liable to pay the costs of the suit unless he proves that not less than one month previous to the institution of the suit he had applied in writing to the Administrator General, stating the amount and other particulars of his claim, and had given such evidence in support thereof as, in the circumstances of the case, the Administrator General was reasonably entitled to require." }

/-- After granting a certificate the Administrator General may still take out letters if he revokes
the certificate or finds that the estate exceeded ten thousand rupees (s. 37). -/
def agMayTakeLettersAfterCertificate (certificateRevoked : Bool) (estateValueRs : Nat) : Bool :=
  certificateRevoked || decide (agCertificateCeilingRs < estateValueRs)

/-- Section 40(1): a creditor suing the Administrator General bears the costs of the suit unless he
applied in writing not less than one month before suing, stating his claim, and gave the evidence
the Administrator General was reasonably entitled to require. Completed-month indices: the test
requires the suit to fall at least one whole month index after the application. -/
abbrev agCreditorBearsCosts (appliedInWritingWithParticulars gaveEvidenceReasonablyRequired : Bool)
    (applicationMonth suitMonth : Nat) : Prop :=
  ¬ (appliedInWritingWithParticulars = true ∧ gaveEvidenceReasonablyRequired = true ∧
     applicationMonth + 1 ≤ suitMonth)

/-- Creditor route, penalty and costs: the s. 32 route needs the three months to have run and is
closed for an exempted person whose assets are outside the named areas; non-surrender of a revoked
certificate is capped at three months and Rs. 1,000; and a creditor who sues less than a month after
applying bears the costs. -/
theorem ag_creditor_route_and_costs :
    agMayAdministerWithoutLetters true true false false = true ∧
    agMayAdministerWithoutLetters true false false false = false ∧
    agMayAdministerWithoutLetters true true true false = false ∧
    agMayAdministerWithoutLetters true true true true = true ∧
    agMustGrantCreditorCertificate true true true = true ∧
    agMustGrantCreditorCertificate true false true = false ∧
    sentenceValid agCertificateNonSurrenderBand 3 1000 ∧
    ¬ sentenceValid agCertificateNonSurrenderBand 4 0 ∧
    ¬ sentenceValid agCertificateNonSurrenderBand 0 1001 ∧
    agMayTakeLettersAfterCertificate false 10000 = false ∧
    agMayTakeLettersAfterCertificate false 10001 = true ∧
    ¬ agCreditorBearsCosts true true 3 4 ∧ agCreditorBearsCosts true true 3 3 ∧
    agCreditorBearsCosts false true 0 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def agAuditText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 44"
    pdfFile := admGenPdf
    pdfPage := 16
    verbatim := "44. Audit of Administrator General’s Accounts.___ The accounts of every Administrator General shall be audited at least once annually, and at any other time if the Government so direct, by the prescribed person and in the prescribed manner." }

/-- The Administrator General's accounts are audited at least once annually (s. 44). -/
abbrev agAuditFrequencyOk (auditsInYear : Nat) : Prop := 1 ≤ auditsInYear

def agUnclaimedText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Sections 52, 53(1)"
    pdfFile := admGenPdf
    pdfPage := 19
    verbatim := "All assets in the charge of the Administrator General which have been in his custody for a period of twelve years or upwards whether before or after the commencement of this Act without any application for payment thereof having been made and granted by him shall be transferred, in the prescribed manner, to the account and credit of the Government | Provided that this section shall not authorise the transfer of any such assets as aforesaid, if any suit or proceeding is pending in respect thereof in any Court. | shall pay to the claimant the amount of the principal so transferred to its account and credit or so much thereof as appears to be due to the claimant." }

/-- Years of custody after which unclaimed assets are transferred to the Government (s. 52:
"twelve years or upwards"). -/
def agUnclaimedYears : Nat := 12

/-- Section 52: assets in the Administrator General's custody for twelve years or upwards, for which
no application for payment has been made and granted, are transferred to the account and credit of
the Government, unless a suit or proceeding about them is pending in any Court. -/
abbrev agTransferToGovernmentDue (yearsInCustody : Nat)
    (applicationMadeAndGranted suitOrProceedingPending : Bool) : Prop :=
  agUnclaimedYears ≤ yearsInCustody ∧ applicationMadeAndGranted = false ∧
  suitOrProceedingPending = false

/-- Section 53(1): a claimant who later establishes his claim is paid the principal transferred, or
so much of it as appears due to him; the sub-section provides for no more than the principal. -/
def agLateClaimPayableRs (principalTransferredRs amountDueToClaimantRs : Nat) : Nat :=
  min principalTransferredRs amountDueToClaimantRs

/-- A late claimant never receives more than the principal transferred, nor more than is due to
him. -/
theorem ag_late_claim_capped (principal due : Nat) :
    agLateClaimPayableRs principal due ≤ principal ∧ agLateClaimPayableRs principal due ≤ due :=
  ⟨Statutes.z_min_le_left principal due, Statutes.z_min_le_right principal due⟩

def agDistrictJudgeText : StatutoryText :=
  { act := "Administrator General's Act, 1913"
    citation := "Section 54(1)(c)-(d), (3)(b)"
    pdfFile := admGenPdf
    pdfPage := 20
    verbatim := "(c) the names and addresses of the surviving next-of-kin of the deceased, and, on the lapse of one month from the date of the death, (d) whether or not any one has applied for probate of the will of the deceased or letters of administration of his estate. | (b) the payment of wages due for services rendered to the deceased within three months next preceding his death by any labourer, artizan or domestic servant," }

/-- Out of assets in his charge the District Judge may pay wages due to a labourer, artizan or
domestic servant for services rendered within three months next preceding the death
(s. 54(3)(b)). -/
abbrev agWagesPayableFromAssets (monthsBeforeDeathServicesRendered : Nat) : Prop :=
  monthsBeforeDeathServicesRendered ≤ 3

/-- Months after the death at which the District Judge reports whether anyone has applied for
probate or letters (s. 54(1)(d)). -/
def agDistrictJudgeFollowUpMonths : Nat := 1

/-- Unclaimed assets and housekeeping: transfer is due at exactly twelve years (not eleven), and is
blocked by a pending suit or a granted application; a late claimant with Rs. 7,000 due out of
Rs. 20,000 transferred receives Rs. 7,000, and one with Rs. 30,000 due receives Rs. 20,000; audits
are at least annual; wages reach back three months. -/
theorem ag_unclaimed_assets_and_housekeeping :
    agTransferToGovernmentDue 12 false false ∧ ¬ agTransferToGovernmentDue 11 false false ∧
    ¬ agTransferToGovernmentDue 20 false true ∧ ¬ agTransferToGovernmentDue 20 true false ∧
    agLateClaimPayableRs 20000 7000 = 7000 ∧ agLateClaimPayableRs 20000 30000 = 20000 ∧
    agAuditFrequencyOk 1 ∧ ¬ agAuditFrequencyOk 0 ∧
    agWagesPayableFromAssets 3 ∧ ¬ agWagesPayableFromAssets 4 ∧
    agDistrictJudgeFollowUpMonths = 1 ∧ agUnclaimedYears = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## 9. Cantonments (House-Accommodation) Act, 1923 (VI of 1923)

Day-counted periods use day numbers on a common timeline; lease periods are in years or months as
the Act states them. -/

def haCommencementText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 1(3)"
    pdfFile := houseAccPdf
    pdfPage := 3
    verbatim := "(3) It shall come into force on the first day of April, 1923, but it shall not become operative in any cantonment or part of a cantonment until the issue, or otherwise than in pursuance, of a notification as hereinafter provided by section 3:" }

/-- Date on which the Act came into force (s. 1(3)). -/
def haCommencementDate : CalDate := ⟨1923, 4, 1⟩

/-- The Act is operative in a cantonment, or part of one, only under a notification issued under
s. 3 (s. 1(3)). -/
def haOperativeInCantonment (section3NotificationInForce : Bool) : Bool :=
  section3NotificationInForce

def haInspectionText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 6(1)"
    pdfFile := houseAccPdf
    pdfPage := 6
    verbatim := "requiring the owner to permit the house to be inspected, measured and surveyed by such person and on such date, not being less than three clear days form the service of the notice, and at such time between sunrise and sunset, as may be specified in the notice." }

/-- The inspection date in a notice under s. 6(1) is "not being less than three clear days" from
service. Clear days exclude both the day of service and the day of inspection, so at least three
whole days lie between them. -/
abbrev haInspectionDateValid (serviceDay inspectionDay : Nat) : Prop :=
  serviceDay + 3 < inspectionDay

def haLeaseText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 7(1)-(2)"
    pdfFile := houseAccPdf
    pdfPage := 6
    verbatim := "(a) require the owner to execute a lease of the house to the Federal Government for a specified period which shall not be less than five years; (b) require the existing occupier, if any, to vacate the house; and (c) require the owner to execute within such time as may be specified in the notice such repairs as may, in the opinion of the Officer Commanding the station, be necessary for the purpose of putting the house into a state of reasonable repair. (2) Every notice issued under sub-section (1) shall state the amount of the annual rent proposed as reasonable for the house, calculated on the assumption that the owner will carry out the required repairs, if any. It shall also contain an estimate of the cost of such repairs." }

/-- Minimum period, in years, of a lease required under s. 7(1)(a). -/
def haMinLeaseYears : Nat := 5

/-- The specified lease period "shall not be less than five years" (s. 7(1)(a)). The Act states a
minimum and no maximum. -/
abbrev haLeasePeriodValid (years : Nat) : Prop := haMinLeaseYears ≤ years

/-- A notice under s. 7(1) must state the annual rent proposed as reasonable, "calculated on the
assumption that the owner will carry out the required repairs, if any", and contain an estimate of
the cost of "such repairs" (s. 7(2)). Where no repairs are required there are no such repairs to
estimate, so an estimate is needed only when repairs are required. -/
def haNoticeContentsValid (statesProposedAnnualRent repairsRequired containsRepairEstimate : Bool) :
    Bool :=
  statesProposedAnnualRent && (!repairsRequired || containsRepairEstimate)

/-- Five years is a floor, not a ceiling: every period of five years or more is a valid lease
period, and no period under five years is. A notice requiring repairs needs an estimate of their
cost; a notice requiring none does not. -/
theorem ha_lease_period_is_a_minimum (years : Nat) :
    (haLeasePeriodValid years ↔ 5 ≤ years) ∧
    haLeasePeriodValid 5 ∧ ¬ haLeasePeriodValid 4 ∧ haLeasePeriodValid 30 ∧
    haInspectionDateValid 10 14 ∧ ¬ haInspectionDateValid 10 13 ∧
    haNoticeContentsValid true true false = false ∧
    haNoticeContentsValid true true true = true ∧
    haNoticeContentsValid true false false = true ∧
    haNoticeContentsValid false false true = false :=
  ⟨Iff.rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, rfl, rfl, rfl, rfl⟩

def haExemptText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 10"
    pdfFile := houseAccPdf
    pdfPage := 7
    verbatim := "10. Houses not to be appropriated in certain cases. No notice shall be issued under section 7 if the house___ (a) was, at the date of the issue of the notification declaring this Act or the Cantonments (House-Accommodation) Act 1902 (II of 1902), as the case may be, to be operative in the cantonment or part of the cantonment, or is, with such sanction as is required by section 9, occupied as a hospital, school, school hostel, bank, hotel or shop, and has been so occupied continuously during the three years immediately preceding the time when the occasion for issuing the notice arises, or (b) was, at the date of such a notification as is referred to in clause (a), or is, with such sanction as aforesaid, occupied by a railway administration or by a company or firm engaged in trade or business or by a club, or (c) is occupied by the owner, or (d) has been appropriated by the Provincial Government with the concurrence of the Officer Commanding the District, or by the Federal Government, for use as a public office or for any other purpose." }

/-- Occupation of a house that bears on the exemptions of s. 10. -/
inductive HaOccupation where
  /-- Hospital, school, school hostel, bank, hotel or shop (s. 10(a)). -/
  | institutional
  /-- Railway administration, company or firm engaged in trade or business, or club (s. 10(b)). -/
  | railwayCompanyOrClub
  /-- Occupied by the owner (s. 10(c)). -/
  | ownerOccupied
  /-- Appropriated by the Provincial Government with the concurrence of the Officer Commanding the
  District, or by the Federal Government, for a public office or other purpose (s. 10(d)). -/
  | appropriatedByGovernment
  | otherOccupation
  deriving Repr, DecidableEq

/-- Whether s. 10 bars a notice under s. 7. Institutional and commercial occupation count only if
the house was so occupied at the date of the notification or is so occupied with the sanction
required by s. 9. Institutional occupation must in addition have been continuous during the three
years immediately preceding (read here as qualifying both limbs of clause (a)); clause (b) has no
such requirement. -/
def haExemptFromAppropriation (occ : HaOccupation)
    (atNotificationDateOrWithSanction : Bool) (yearsContinuouslySoOccupied : Nat) : Bool :=
  match occ with
  | .institutional            => atNotificationDateOrWithSanction && decide (3 ≤ yearsContinuouslySoOccupied)
  | .railwayCompanyOrClub     => atNotificationDateOrWithSanction
  | .ownerOccupied            => true
  | .appropriatedByGovernment => true
  | .otherOccupation          => false

/-- Exemptions: a school of two years' standing is not exempt and one of three years is; a company
in occupation at the notification date is exempt without any period; an owner-occupied house is
always exempt; an unsanctioned institutional use is not. -/
theorem ha_exemptions (q : Bool) (y : Nat) :
    haExemptFromAppropriation .institutional true 2 = false ∧
    haExemptFromAppropriation .institutional true 3 = true ∧
    haExemptFromAppropriation .institutional false 10 = false ∧
    haExemptFromAppropriation .railwayCompanyOrClub true 0 = true ∧
    haExemptFromAppropriation .railwayCompanyOrClub false 10 = false ∧
    haExemptFromAppropriation .ownerOccupied q y = true ∧
    haExemptFromAppropriation .appropriatedByGovernment q y = true ∧
    haExemptFromAppropriation .otherOccupation q y = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, rfl⟩

def haPossessionText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 11(1)-(2)"
    pdfFile := houseAccPdf
    pdfPage := 7
    verbatim := "11. Time to be allowed for giving possession of house.___(1) If a house is unoccupied, a notice issued under section 7 may require the owner to give possession of the same to the Officer Commanding the station within twenty-one days from the service of the notice. | (2) If a house is occupied, a notice issued under section 7 shall not require its vacation in less than thirty days from the service of the notice." }

/-- Days from service within which a notice may require possession of an unoccupied house
(s. 11(1)). -/
def haUnoccupiedPossessionDays : Nat := 21

/-- The owner of an unoccupied house gives possession in time. -/
abbrev haPossessionGivenInTime (serviceDay possessionDay : Nat) : Prop :=
  withinClock haUnoccupiedPossessionDays serviceDay possessionDay

/-- For an occupied house the notice "shall not require its vacation in less than thirty days" from
service (s. 11(2)). -/
abbrev haVacationPeriodValid (daysAllowed : Nat) : Prop := 30 ≤ daysAllowed

def haLeaseStartText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 11(3)"
    pdfFile := houseAccPdf
    pdfPage := 8
    verbatim := "(3) where a notice has been issued under section 7 and the house has been vacated in pursuance thereof, the lease shall be deemed to have commenced on the date on which the house was so vacated." }

/-- Where the house is vacated in pursuance of the notice, the lease is deemed to commence on the
date on which it was so vacated (s. 11(3)). -/
def haLeaseCommencementDay (vacatedDay : Nat) : Nat := vacatedDay

/-- Possession clocks: an unoccupied house is due by day 21; an occupier cannot be given fewer than
thirty days; the lease starts on the day of vacation. -/
theorem ha_possession_clocks (v : Nat) :
    haPossessionGivenInTime 0 21 ∧ ¬ haPossessionGivenInTime 0 22 ∧
    haVacationPeriodValid 30 ∧ ¬ haVacationPeriodValid 29 ∧ haVacationPeriodValid 60 ∧
    haLeaseCommencementDay v = v :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   rfl⟩

def haLongLeaseText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 14"
    pdfFile := houseAccPdf
    pdfPage := 8
    verbatim := "14. Provision where house is held on long lease by a tenant.___ (1) If a house, in respect of which a notice is issued under section 7, is occupied by a tenant holding in good faith and for valuable consideration under a registered lease for any term exceeding one year, the Federal Government shall, for the term of one year from the date on which the house is vacated in pursuance of the notice, or for the unexpired term of the lease whichever is the shorter, be liable to the owner for the rent fixed by the registered lease instead of for the rent payable under this Act if the rent so fixed exceeds the rent so payable. (2) If a house, in respect of which a notice is issued under section 7, is occupied by a tenant holding in good faith and for valuable consideration under a registered lease from year to year, the Federal Government shall be liable as aforesaid for the term of six months from the date on which the house is vacated in pursuance of the notice. (3) Nothing in this section shall be deemed___ (a) to render the Federal Government so liable unless an application in writing in this behalf is made by the owner to the Officer Commanding the station within fifteen days from the service of the notice; or (b) to limit or otherwise affect any agreement between the Government and the owner." }

/-- Kind of registered lease under which a tenant in good faith and for valuable consideration
occupies the house (s. 14(1)–(2)). -/
inductive HaRegisteredLease where
  | termExceedingOneYear
  | fromYearToYear
  deriving Repr, DecidableEq

/-- Months, from the date the house is vacated, for which the Government is liable for the rent
fixed by the registered lease: one year or the unexpired term, whichever is the shorter, for a lease
exceeding one year (s. 14(1)); six months for a lease from year to year (s. 14(2)). -/
def haLeaseRentLiabilityMonths (k : HaRegisteredLease) (unexpiredTermMonths : Nat) : Nat :=
  match k with
  | .termExceedingOneYear => min 12 unexpiredTermMonths
  | .fromYearToYear       => 6

/-- The owner's written application under s. 14(3)(a) is made within fifteen days from service of
the notice. -/
abbrev haLongLeaseApplicationInTime (serviceDay applicationDay : Nat) : Prop :=
  withinClock 15 serviceDay applicationDay

/-- Monthly rent for which the Government is liable during the liability period under s. 14 itself:
the rent fixed by the registered lease, if the house is occupied by a tenant "holding in good faith
and for valuable consideration" under the registered lease, the owner applied in time, and that rent
exceeds the rent payable under the Act; otherwise the rent payable under the Act (s. 14(1),
(3)(a)). -/
def haSection14RentRs (tenantHoldsInGoodFaithForValue applicationInTime : Bool)
    (leaseRentRs actRentRs : Nat) : Nat :=
  if tenantHoldsInGoodFaithForValue && applicationInTime && decide (actRentRs < leaseRentRs)
  then leaseRentRs else actRentRs

/-- Rent payable, taking s. 14(3)(b) into account: nothing in s. 14 limits or otherwise affects any
agreement between the Government and the owner, so where they have agreed a rent
(`agreementWithOwnerRs = some r`) the agreement governs and s. 14 is not applied; absent an
agreement the rent is `haSection14RentRs`. -/
def haRentPayableRs (tenantHoldsInGoodFaithForValue applicationInTime : Bool)
    (agreementWithOwnerRs : Option Nat) (leaseRentRs actRentRs : Nat) : Nat :=
  match agreementWithOwnerRs with
  | some agreed => agreed
  | none        => haSection14RentRs tenantHoldsInGoodFaithForValue applicationInTime
                     leaseRentRs actRentRs

/-- The liability period never exceeds twelve months, nor the unexpired term of a fixed-term
lease. -/
theorem ha_lease_rent_liability_bounds (k : HaRegisteredLease) (unexpired : Nat) :
    haLeaseRentLiabilityMonths k unexpired ≤ 12 ∧
    haLeaseRentLiabilityMonths .termExceedingOneYear unexpired ≤ unexpired := by
  refine ⟨?_, Statutes.z_min_le_right 12 unexpired⟩
  cases k with
  | termExceedingOneYear => exact Statutes.z_min_le_left 12 unexpired
  | fromYearToYear =>
    have h6 : (6 : Nat) ≤ 12 := by decide +kernel
    exact h6

/-- Absent an agreement, section 14 never reduces what the owner receives: the rent payable is at
least the rent under the Act. -/
theorem ha_rent_payable_floor (goodFaith inTime : Bool) (leaseRent actRent : Nat) :
    actRent ≤ haRentPayableRs goodFaith inTime none leaseRent actRent := by
  show actRent ≤ haSection14RentRs goodFaith inTime leaseRent actRent
  unfold haSection14RentRs
  by_cases h : (goodFaith && inTime && decide (actRent < leaseRent)) = true
  · rw [if_pos h]
    cases goodFaith with
    | false => exact absurd h Bool.false_ne_true
    | true =>
      cases inTime with
      | false => exact absurd h Bool.false_ne_true
      | true => exact Nat.le_of_lt (of_decide_eq_true h)
  · rw [if_neg h]
    exact Nat.le_refl actRent

/-- Long-lease examples: thirty unexpired months give twelve months' liability and five give five; a
year-to-year lease gives six; a late application, a lower lease rent, or a tenant not holding in
good faith and for valuable consideration leaves the Act rent in place; and an agreement between the
Government and the owner governs whatever s. 14 would give. -/
theorem ha_long_lease_examples :
    haLeaseRentLiabilityMonths .termExceedingOneYear 30 = 12 ∧
    haLeaseRentLiabilityMonths .termExceedingOneYear 5 = 5 ∧
    haLeaseRentLiabilityMonths .fromYearToYear 30 = 6 ∧
    haLongLeaseApplicationInTime 0 15 ∧ ¬ haLongLeaseApplicationInTime 0 16 ∧
    haRentPayableRs true true none 900 600 = 900 ∧ haRentPayableRs true false none 900 600 = 600 ∧
    haRentPayableRs true true none 500 600 = 600 ∧
    haRentPayableRs false true none 900 600 = 600 ∧
    haRentPayableRs true true (some 750) 900 600 = 750 ∧
    haRentPayableRs false false (some 400) 900 600 = 400 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def limitationClosedCourtText : StatutoryText :=
  { act := "Limitation Act, 1908"
    citation := "Section 4"
    pdfFile := limitationPdf
    pdfPage := 4
    verbatim := "4. Where Court is closed when period expires. Where the period of limitation prescribed for any suit, appeal or application expires on a day when the Court is closed, the suit, appeal or application may be instituted, preferred or made on the day that the Court re-opens." }

def limitationExclusionText : StatutoryText :=
  { act := "Limitation Act, 1908"
    citation := "Section 12(1)-(2)"
    pdfFile := limitationPdf
    pdfPage := 7
    verbatim := "12. Exclusion of time in legal proceedings. (1) In computing the period of limitation prescribed for any suit, appeal or application, the day from which such period is to be reckoned shall be excluded. (2) In computing the period of limitation prescribed for an appeal, an application for leave to appeal and an application for a review of judgment, the day on which the judgment complained of was pronounced, and the time requisite for obtaining a copy of the decree, sentence or order appealed from or sought to be reviewed, shall be excluded." }

def haFinalityLimitationText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Sections 32(1), 33, 34A"
    pdfFile := houseAccPdf
    pdfPage := 11
    verbatim := "shall be final, and shall not be questioned in any Court otherwise than on the ground that the house is situate in a cantonment, or part of a cantonment, in which this Act is not operative: | 33. Suspension of action pending appeal. Where an appeal has been presented under section 30 within the period prescribed therein, all action on the notice shall, on the application of the appellant, be held in abeyance pending the decision of the appeal. | 34A. Computation of periods of limitation. The period prescribed for making any reference or preferring any appeal under this Act shall be computed in accordance with the provisions of the Limitation Act, 1908." }

/-- Last day of a period of `limitDays` reckoned from `triggerDay`. Writing the last day as
`triggerDay + limitDays` already gives effect to s. 12(1) of the Limitation Act, 1908 ("the day
from which such period is to be reckoned shall be excluded"): the count starts on the day after the
trigger, so the trigger day is not one of the `limitDays`. `otherDaysExcluded` is any *further*
time that Act excludes: for an appeal, the time requisite for obtaining a copy of the decree or
order appealed from (s. 12(2)–(3)). The trigger day must not be counted again in that figure. This
file does not decide which exclusions the Limitation Act allows for which proceeding; the figure is
an input. -/
def haLastDay (limitDays triggerDay otherDaysExcluded : Nat) : Nat :=
  triggerDay + limitDays + otherDaysExcluded

/-- Section 4 of the Limitation Act, 1908: where the period expires on a day when the Court is
closed, the step may be taken "on the day that the Court re-opens". `courtReopeningDay = some r`
records that the Court was closed on the last day and re-opened on day `r`; `none` records that the
Court was open on the last day. The rule admits a step taken on the re-opening day itself, and only
where that day falls after the last day. -/
def haClosedCourtRule (lastDay actDay : Nat) : Option Nat → Bool
  | none              => false
  | some reopeningDay => decide (lastDay < reopeningDay) && decide (actDay = reopeningDay)

/-- Section 34A: the period for making a reference or preferring an appeal under the Act is computed
in accordance with the Limitation Act, 1908. The step is in time if it is taken on or after the
trigger and either (i) not later than the last day (`haLastDay`, which embodies s. 12(1) and any
further time excluded), or (ii) on the day the Court re-opens, where the Court was closed on the
last day (s. 4). With nothing further excluded and the Court open on the last day the test is the
plain clock. -/
abbrev haPeriodKept (limitDays triggerDay actDay otherDaysExcluded : Nat)
    (courtReopeningDay : Option Nat) : Prop :=
  triggerDay ≤ actDay ∧
  (actDay ≤ haLastDay limitDays triggerDay otherDaysExcluded ∨
   haClosedCourtRule (haLastDay limitDays triggerDay otherDaysExcluded) actDay courtReopeningDay
     = true)

/-- An act within the plain period is within the period however much further time the Limitation
Act excludes and whether or not the Court was closed on the last day. -/
theorem ha_period_kept_of_plain_clock {l t a : Nat} (x : Nat) (c : Option Nat)
    (h : withinClock l t a) : haPeriodKept l t a x c :=
  ⟨h.1, Or.inl (Nat.le_trans h.2 (Nat.le_add_right (t + l) x))⟩

/-- With nothing further excluded and the Court open on the last day, the Limitation Act computation
is the plain clock. -/
theorem ha_period_kept_zero_exclusion (l t a : Nat) :
    haPeriodKept l t a 0 none ↔ withinClock l t a :=
  ⟨fun h => ⟨h.1, h.2.elim id (fun hf => absurd hf Bool.false_ne_true)⟩,
   fun h => ⟨h.1, Or.inl h.2⟩⟩

/-- **Limitation Act computation.** For a thirty-day period reckoned from day 0:

* s. 12(1): day 0 is excluded exactly once, so day 30 is the last day and day 31 is late; the
  trigger day is not excluded a second time through the further-exclusion figure;
* s. 12(2): with five days requisite for obtaining a copy, day 35 is the last day;
* s. 4: if the Court is closed on day 30 and re-opens on day 33, a step on day 33 is in time, a step
  on day 34 is not, and without a closure day 33 is late; a "re-opening" that does not fall after
  the last day adds nothing. -/
theorem ha_limitation_act_computation :
    haPeriodKept 30 0 30 0 none ∧ ¬ haPeriodKept 30 0 31 0 none ∧
    haPeriodKept 30 0 35 5 none ∧ ¬ haPeriodKept 30 0 36 5 none ∧
    haPeriodKept 30 0 33 0 (some 33) ∧ ¬ haPeriodKept 30 0 34 0 (some 33) ∧
    ¬ haPeriodKept 30 0 33 0 none ∧
    ¬ haPeriodKept 30 0 31 0 (some 29) ∧
    haPeriodKept 30 0 38 5 (some 38) ∧
    haLastDay 30 0 0 = 30 ∧ haLastDay 30 100 5 = 135 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The decision of the Officer Commanding the District on a s. 30 appeal is final and can be
questioned in a Court only on the ground that the house is in a cantonment, or part, where the Act
is not operative (s. 32(1)). -/
def haAppealDecisionOpenToChallenge (groundIsActNotOperativeThere : Bool) : Bool :=
  groundIsActNotOperativeThere

/-- Action on the notice is held in abeyance "pending the decision of the appeal" when a s. 30
appeal was presented within the period and the appellant applies (s. 33). The abeyance lasts only
while the decision is pending; once the appeal is decided the section no longer holds action
back. -/
def haActionHeldInAbeyance (appealPresentedInTime appellantApplies appealDecisionPending : Bool) :
    Bool :=
  appealPresentedInTime && appellantApplies && appealDecisionPending

def haRentReferenceText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 15(1)"
    pdfFile := houseAccPdf
    pdfPage := 8
    verbatim := "15. Power for owner to refer to Civil Court on question of rent.___ (1) lf the owner considers that the rent stated in a notice issued under section 7 is not reasonable, he may, within a period of thirty days from the service of such notice, refer the matter to a Civil Court, in accordance with the provisions of Chapter IV:" }

def haRentDeemedText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 15(1) proviso, (2)"
    pdfFile := houseAccPdf
    pdfPage := 9
    verbatim := "Provided that where an appeal has been made to the Officer Commanding the District under section 30, the period of thirty days shall be reckoned from the date on which the owner received notice of the result of the appeal under sub-section (2) of section 32. (2) If the owner does not make such a reference within the said period, he shall be deemed to have accepted the rent so offered." }

/-- Day from which the thirty days for a reference on rent or repairs run: service of the notice, or,
where an appeal was made under s. 30, the day the owner received notice of its result (provisos to
ss. 15(1) and 16(2)). -/
def haReferenceTriggerDay (appealMadeUnderSection30 : Bool)
    (noticeServiceDay appealResultNoticeDay : Nat) : Nat :=
  if appealMadeUnderSection30 then appealResultNoticeDay else noticeServiceDay

/-- A reference to the Civil Court on rent (s. 15(1)) or on repairs (s. 16(2)) is made within thirty
days of its trigger, computed under s. 34A (see `haPeriodKept`). -/
abbrev haReferenceInTime (appealMadeUnderSection30 : Bool)
    (noticeServiceDay appealResultNoticeDay referenceDay otherDaysExcluded : Nat)
    (courtReopeningDay : Option Nat) : Prop :=
  haPeriodKept 30 (haReferenceTriggerDay appealMadeUnderSection30 noticeServiceDay
    appealResultNoticeDay) referenceDay otherDaysExcluded courtReopeningDay

/-- An owner who makes no reference within the period is deemed to have accepted the rent offered
(s. 15(2)). -/
def haRentDeemedAccepted (referenceMadeInTime : Bool) : Bool := !referenceMadeInTime

def haRepairsText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 16(1)-(2)"
    pdfFile := houseAccPdf
    pdfPage := 9
    verbatim := "16. Power for owner to refer to Civil Court on question of repairs.___(1) If the owner fails to execute any repairs to a house as required by a notice issued to him under section 7, the Officer Commanding the station may by notice require the owner to execute the repairs within such period, not being less than thirty days, as may be specified in the notice. (2) If the owner objects to any requisition contained in a notice issued under sub-section (1), he may, within thirty days from the service of the notice, refer the matter to a Civil Court in accordance with the provisions of Chapter IV:" }

/-- A second notice requiring repairs allows a period "not being less than thirty days"
(s. 16(1)). -/
abbrev haRepairPeriodValid (daysAllowed : Nat) : Prop := 30 ≤ daysAllowed

def haForumAppealText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Sections 19, 29, 30"
    pdfFile := houseAccPdf
    pdfPage := 10
    verbatim := "19. Jurisdiction in references. All references under this Act shall be made by application, to and tried by, the Court of the District Judge. | 29. Appeal to High Court.___(1) An appeal shall lie to the High Court against the decision of the Court of the District Judge upon a reference tried by it. (2) No appeal under this section shall be admitted unless it is made within thirty days from the date of the decision against which it is preferred. | 30. Appeal to Officer Commanding the District. The owner or any tenant of a house in respect of which a notice has been issued under section 7 may, within a period of ten days from the date of the service thereof, appeal to the Officer Commanding the District against the decision of the Officer Commanding the Station to appropriate the house." }

/-- References under the Act are tried by the Court of the District Judge (s. 19), with an appeal to
the High Court (s. 29(1)). -/
inductive HaForum where
  | districtJudge
  | highCourt
  | officerCommandingTheDistrict
  deriving Repr, DecidableEq

/-- Forum for a reference on rent or repairs (s. 19). -/
def haReferenceForum : HaForum := .districtJudge

/-- Forum for an appeal against the decision on a reference (s. 29(1)). -/
def haReferenceAppealForum : HaForum := .highCourt

/-- Forum for an appeal against the decision to appropriate the house (s. 30). -/
def haAppropriationAppealForum : HaForum := .officerCommandingTheDistrict

/-- An appeal to the High Court is entertained only if made within thirty days from the date of the
decision (s. 29(2)), computed under s. 34A. For an appeal the further time excluded is typically
the time requisite for obtaining a copy of the order appealed from (Limitation Act s. 12(2)). -/
abbrev haHighCourtAppealInTime (decisionDay appealDay otherDaysExcluded : Nat)
    (courtReopeningDay : Option Nat) : Prop :=
  haPeriodKept 30 decisionDay appealDay otherDaysExcluded courtReopeningDay

/-- An appeal to the Officer Commanding the District is made within ten days from service of the
s. 7 notice (s. 30), computed under s. 34A. Both the owner and any tenant may appeal. Section 4 of
the Limitation Act speaks of a day when "the Court" is closed; whether it reaches an appeal
preferred to an officer is not decided here, and the re-opening day is an input. -/
abbrev haAppropriationAppealInTime (noticeServiceDay appealDay otherDaysExcluded : Nat)
    (reopeningDay : Option Nat) : Prop :=
  haPeriodKept 10 noticeServiceDay appealDay otherDaysExcluded reopeningDay

/-- Reference and appeal clocks. With nothing further excluded and no closure: a reference on day 30
is in time and on day 31 late; where a s. 30 appeal was decided and its result notified on day 25,
the reference may be made up to day 55; the High Court appeal is due by day 30 and the appeal to
the Officer Commanding the District by day 10. With five days of copy time excluded, a High Court
appeal on day 35 is in time; with the Court closed on day 30 and re-opening on day 32, an appeal on
day 32 is in time. -/
theorem ha_reference_and_appeal_clocks :
    haReferenceInTime false 0 0 30 0 none ∧ ¬ haReferenceInTime false 0 0 31 0 none ∧
    haReferenceInTime true 0 25 55 0 none ∧ ¬ haReferenceInTime true 0 25 56 0 none ∧
    haHighCourtAppealInTime 0 30 0 none ∧ ¬ haHighCourtAppealInTime 0 31 0 none ∧
    haHighCourtAppealInTime 0 35 5 none ∧ ¬ haHighCourtAppealInTime 0 36 5 none ∧
    haHighCourtAppealInTime 0 32 0 (some 32) ∧ ¬ haHighCourtAppealInTime 0 33 0 (some 32) ∧
    haAppropriationAppealInTime 0 10 0 none ∧ ¬ haAppropriationAppealInTime 0 11 0 none ∧
    haRepairPeriodValid 30 ∧ ¬ haRepairPeriodValid 29 ∧
    haRentDeemedAccepted false = true ∧ haRentDeemedAccepted true = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- An owner who appeals under s. 30 does not lose time for the reference on rent: when the appeal
result is notified on or after the service of the notice, a reference that would have been in time
without the appeal (within the last day computed from service) is still in time once the appeal has
intervened. -/
theorem ha_appeal_extends_reference_window {s r d x : Nat} (c : Option Nat) (hsr : s ≤ r)
    (hrd : r ≤ d) (h : d ≤ haLastDay 30 s x) : haReferenceInTime true s r d x c :=
  ⟨hrd, Or.inl (Nat.le_trans h (Nat.add_le_add_right (Nat.add_le_add_right hsr 30) x))⟩

/-- Forums and finality: references go to the District Judge and from there to the High Court; the
appropriation decision is appealed to the Officer Commanding the District, whose decision can be
challenged in Court only on the non-operation ground; and an appeal stays action only on the
appellant's application, for an appeal presented in time, and only while its decision is pending. -/
theorem ha_forums_and_finality :
    haReferenceForum = .districtJudge ∧ haReferenceAppealForum = .highCourt ∧
    haAppropriationAppealForum = .officerCommandingTheDistrict ∧
    haAppealDecisionOpenToChallenge false = false ∧ haAppealDecisionOpenToChallenge true = true ∧
    haActionHeldInAbeyance true false true = false ∧ haActionHeldInAbeyance true true true = true ∧
    haActionHeldInAbeyance false true true = false ∧
    haActionHeldInAbeyance true true false = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def haDevolutionText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 18"
    pdfFile := houseAccPdf
    pdfPage := 9
    verbatim := "18. Notice to be given of devolution of interest in house in cantonment. Every person on whom devolves, by transfer, by succession or by operation of law, the interest of an owner in any house, or in any part of any house, situate in a cantonment or part of a cantonment in respect of which a notification under sub-section (1) of section 3 is for the time being in force, shall be bound to give notice of the fact to the Officer Commanding the station within one month from the date of such devolution, and, if he, without reasonable cause, fails to do so, he shall be punishable with fine which may extend to fifty rupees." }

/-- A person on whom an owner's interest devolves gives notice to the Officer Commanding the station
within one month from the devolution (s. 18). Completed-month indices. -/
abbrev haDevolutionNoticeInTime (devolutionMonth noticeMonth : Nat) : Prop :=
  withinClock 1 devolutionMonth noticeMonth

/-- Failure, without reasonable cause, to give the devolution notice: fine which may extend to fifty
rupees (s. 18). -/
def haDevolutionBand : PenaltyBand := bandFineOnly 50

def haObstructionText : StatutoryText :=
  { act := "Cantonments (House-Accommodation) Act, 1923"
    citation := "Section 36(4)"
    pdfFile := houseAccPdf
    pdfPage := 12
    verbatim := "(4) In making any rule under clause (b) of sub-section (2) of section 35, the Federal Government may direct that whoever obstructs any person, not being a public servant within the meaning of section 21 of the Pakistan Penal Code (XLV of 1860), in making any entry, inspection, measurement or survey, shall be punishable with fine which may extend to fifty rupees, and, in the case of a continuing offence, with fine which, in addition to such fine as aforesaid, may extend to five rupees for every day after the first during which such offence continues." }

/-- Whether a fine directed under s. 36(4) can reach the obstruction. The sub-section is confined to
obstructing "any person, not being a public servant within the meaning of section 21 of the
Pakistan Penal Code", in making an entry, inspection, measurement or survey. Obstruction of a public
servant is outside it and is left to the general criminal law. -/
def haSection36_4FineApplies (obstructedPersonIsPublicServant : Bool) : Bool :=
  !obstructedPersonIsPublicServant

/-- Ceiling on the fine that rules may attach to obstructing a person who is not a public servant
in making an entry, inspection, measurement or survey: fifty rupees, plus five rupees for every day
after the first of a continuing offence (s. 36(4)). The ceiling is relevant only where
`haSection36_4FineApplies` holds. -/
def haObstructionFineCeilingRs (daysOfOffence : Nat) : Nat := 50 + 5 * (daysOfOffence - 1)

/-- Minor penalties and commencement: both fines start at a Rs. 50 ceiling and neither provision
authorizes imprisonment; ten days of continuing obstruction raise the ceiling to Rs. 95; the
devolution notice is due within a month; the Act commenced on 1 April 1923 and operates only under
a s. 3 notification. -/
theorem ha_minor_penalties_and_commencement (p f : Nat) :
    (sentenceValid haDevolutionBand p f → p = 0 ∧ f ≤ 50) ∧
    sentenceValid haDevolutionBand 0 50 ∧ ¬ sentenceValid haDevolutionBand 0 51 ∧
    haObstructionFineCeilingRs 1 = 50 ∧ haObstructionFineCeilingRs 10 = 95 ∧
    haSection36_4FineApplies false = true ∧ haSection36_4FineApplies true = false ∧
    haDevolutionNoticeInTime 3 4 ∧ ¬ haDevolutionNoticeInTime 3 5 ∧
    haCommencementDate = ⟨1923, 4, 1⟩ ∧ haCommencementDate.isValid = true ∧
    haOperativeInCantonment false = false :=
  ⟨fun h => ⟨(sentence_fine_only rfl h).1, sentence_fine_le_cap rfl h⟩,
   by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel,
   rfl, by decide +kernel, rfl⟩

/-! ## 10. Sacked Employees (Re-instatement) Act, 2010 (XXII of 2010)

This Part formalizes the Act as printed in the Pakistan Code PDF. It makes no claim about later
judicial treatment of the Act or about whether it is presently in operation. Periods counted "of the
enactment of this Act" use the number of days after the day of enactment. -/

def seEnactmentText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Title and enactment date"
    pdfFile := sackedPdf
    pdfPage := 3
    verbatim := "THE SACKED EMPLOYEES (RE-INSTATEMENT) ACT, 2010. | 8th December, 2010" }

/-- Date printed in the heading of the Act. -/
def seEnactmentDate : CalDate := ⟨2010, 12, 8⟩

def seWindowText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Preamble"
    pdfFile := sackedPdf
    pdfPage := 3
    verbatim := "WHEREAS it is expedient for the purpose of providing relief to persons who were appointed in a corporation service or autonomous or semi-autonomous bodies or in Government service during the period from the 1st day of November, 1993 to the 30th day of November, 1996 (both days inclusive) and were dismissed, removed or terminated from service during the period from the 1st day of November, 1996 to the 12th day of October, 1999 (both days inclusive)" }

/-- First day of the appointment window. -/
def seAppointmentWindowStart : CalDate := ⟨1993, 11, 1⟩

/-- Last day of the appointment window. -/
def seAppointmentWindowEnd : CalDate := ⟨1996, 11, 30⟩

/-- First day of the sacking window. -/
def seSackingWindowStart : CalDate := ⟨1996, 11, 1⟩

/-- Last day of the sacking window. -/
def seSackingWindowEnd : CalDate := ⟨1999, 10, 12⟩

/-- The appointment (or, under s. 7, re-instatement) fell on a real calendar date between 1 November
1993 and 30 November 1996, both days inclusive. -/
abbrev seInAppointmentWindow (d : CalDate) : Prop :=
  CalDate.inWindow seAppointmentWindowStart seAppointmentWindowEnd d

/-- The dismissal, removal or termination fell on a real calendar date between 1 November 1996 and
12 October 1999, both days inclusive. -/
abbrev seInSackingWindow (d : CalDate) : Prop :=
  CalDate.inWindow seSackingWindowStart seSackingWindowEnd d

/-- Both windows include their end days, and exclude the day before the start and the day after the
end. Impossible dates are in neither window: 28 February 1994 is in the appointment window and
"31 February 1994" is not; "30 February 1997" is not in the sacking window. -/
theorem se_window_boundaries :
    seInAppointmentWindow ⟨1993, 11, 1⟩ ∧ seInAppointmentWindow ⟨1996, 11, 30⟩ ∧
    ¬ seInAppointmentWindow ⟨1993, 10, 31⟩ ∧ ¬ seInAppointmentWindow ⟨1996, 12, 1⟩ ∧
    seInSackingWindow ⟨1996, 11, 1⟩ ∧ seInSackingWindow ⟨1999, 10, 12⟩ ∧
    ¬ seInSackingWindow ⟨1996, 10, 31⟩ ∧ ¬ seInSackingWindow ⟨1999, 10, 13⟩ ∧
    seInAppointmentWindow ⟨1994, 2, 28⟩ ∧ ¬ seInAppointmentWindow ⟨1994, 2, 31⟩ ∧
    ¬ seInAppointmentWindow ⟨1995, 13, 1⟩ ∧ ¬ seInAppointmentWindow ⟨1995, 6, 0⟩ ∧
    seInAppointmentWindow ⟨1996, 2, 29⟩ ∧ ¬ seInAppointmentWindow ⟨1995, 2, 29⟩ ∧
    ¬ seInSackingWindow ⟨1997, 2, 30⟩ ∧
    seAppointmentWindowStart.isValid = true ∧ seAppointmentWindowEnd.isValid = true ∧
    seSackingWindowStart.isValid = true ∧ seSackingWindowEnd.isValid = true ∧
    seEnactmentDate.isValid = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

def seChargesDefText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 2(f)(iv)"
    pdfFile := sackedPdf
    pdfPage := 4
    verbatim := "(iv) a persons who was appointed during the period from the 1st day of November, 1993 to the 30th day of November, 1996 (both days inclusive) and dismissed, removed or terminated from Government or corporation service on any charges or allegations during or after the period from the 1st day of November, 1996 to the 12th day of October, 1999 (both days inclusive), whether re-instated or taken back into service or not on orders of any tribunal or court including the Supreme Court or a High Court or any other authority" }

def seClosureDefText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 2(f)(v)"
    pdfFile := sackedPdf
    pdfPage := 4
    verbatim := "(v) a person who was appointed or re-instated in service of employer during the period from the 1st day of November, 1993 to the 30th day of November, 1996 (both days inclusive) and dismissed or removed or terminated or dissociated or was discontinued from service on account of closure of his or her employer or office or organization," }

def seReinstatedEntryText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 7(1), (3)"
    pdfFile := sackedPdf
    pdfPage := 9
    verbatim := "7. Sacked employees re-instated and again removed from service.__ (1) Provisions of this Act shall apply in full to a sacked employee who was re-instated during the period from the 1st day of November, 1993 to the 30th day of November, 1996 (both days inclusive) and was again removed or dismissed or terminated from service in any way or whose contract period was expired or was given forced golden hand shake during the period from the 1st day of November, 1996 to the 12th day of October, 1999 (both days inclusive). | (3) For the purpose of sub-sections (1) and (2), the word 'appointed', wherever appearing in this Act, shall, wherever needed, be read as 're-instated'" }

/-- The event in the first window on which eligibility is founded: an appointment, or a
re-instatement. Sub-clauses (iii), (v) and (vi) of s. 2(f) say "appointed or re-instated";
sub-clauses (i), (ii) and (iv) say "appointed"; and s. 7(1), (3) apply the Act in full to a person
re-instated in the first window and again removed in the second, reading "appointed" as
"re-instated" wherever needed. -/
inductive SeEntry where
  | appointment
  | reinstatement
  deriving Repr, DecidableEq

/-- Ground of separation, following the limbs of the definition of "sacked employee" in s. 2(f).
The second limb of sub-clause (iii) (intermittent dismissal and re-instatement after 1 November
1996) is not modelled. -/
inductive SeGround where
  /-- Dismissal, removal, termination, expiry of contract or forced golden hand shake
  (s. 2(f)(i)–(iii)). -/
  | general
  /-- Dismissal, removal or termination on charges or allegations (s. 2(f)(iv)). -/
  | onChargesOrAllegations
  /-- Separation on account of closure of the employer, office or organization (s. 2(f)(v)). -/
  | closureOfEmployer
  /-- Absence from duty, misconduct, misappropriation or medical unfitness (s. 2(f)(vi)). -/
  | absenceMisconductMisappropriationOrMedical
  deriving Repr, DecidableEq

/-- The condition each limb places on the date of separation: within the sacking window for the
general limbs; "during or after" that window for separations on charges (s. 2(f)(iv)); and no date
condition for closure (s. 2(f)(v)) or for absence, misconduct, misappropriation or medical unfitness
(s. 2(f)(vi)), whose sub-clauses state none. -/
abbrev seSackingDateOk (g : SeGround) (sacked : CalDate) : Prop :=
  match g with
  | .general                                    => seInSackingWindow sacked
  | .onChargesOrAllegations                     => seSackingWindowStart.onOrBefore sacked
  | .closureOfEmployer                          => True
  | .absenceMisconductMisappropriationOrMedical => True

/-- The further condition where the person relies on a *re-instatement* in the first window instead
of an appointment. The general limb (s. 2(f)(iii), s. 7(1)) and the limbs of s. 2(f)(v)–(vi) say
"appointed or re-instated" and add nothing. Sub-clause (iv) (separation on charges) says only
"appointed"; a re-instated person comes within it through s. 7(1) and (3), which require that he
was "again removed or dismissed or terminated … during" the sacking window, so the "or after" of
sub-clause (iv) is not available on a re-instatement. -/
abbrev seReinstatementEntryOk (g : SeGround) (sacked : CalDate) : Prop :=
  match g with
  | .general                                    => True
  | .onChargesOrAllegations                     => seInSackingWindow sacked
  | .closureOfEmployer                          => True
  | .absenceMisconductMisappropriationOrMedical => True

/-- A "sacked employee" under the modelled limbs of s. 2(f), read with s. 7: appointed or
re-instated on a date in the first window, separated on a real calendar date on or after that
date, meeting the date condition of the limb relied on, and, where the entry is a re-instatement,
the further condition of `seReinstatementEntryOk`. -/
abbrev seIsSackedEmployee (g : SeGround) (entry : SeEntry)
    (appointedOrReinstated sacked : CalDate) : Prop :=
  seInAppointmentWindow appointedOrReinstated ∧ sacked.isValid = true ∧
  appointedOrReinstated.onOrBefore sacked ∧ seSackingDateOk g sacked ∧
  (entry = .reinstatement → seReinstatementEntryOk g sacked)

/-- The two windows overlap for the whole of November 1996: a person appointed on 15 November 1996
and removed on 20 November 1996 is a sacked employee. A separation that precedes the appointment
never qualifies, whatever the limb. -/
theorem se_windows_overlap_in_november_1996 :
    seInAppointmentWindow ⟨1996, 11, 15⟩ ∧ seInSackingWindow ⟨1996, 11, 15⟩ ∧
    seIsSackedEmployee .general .appointment ⟨1996, 11, 15⟩ ⟨1996, 11, 20⟩ ∧
    ¬ seIsSackedEmployee .general .appointment ⟨1996, 11, 20⟩ ⟨1996, 11, 15⟩ ∧
    ¬ seIsSackedEmployee .closureOfEmployer .appointment ⟨1996, 11, 20⟩ ⟨1996, 11, 15⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The limbs differ on late separations: a removal in 2003 is outside the general limb, inside the
limb for separations on charges ("during or after" the window), and inside the closure limb. No limb
reaches a person appointed or re-instated after 30 November 1996. -/
theorem se_grounds_differ_on_late_separation (g : SeGround) (e : SeEntry) (sacked : CalDate) :
    ¬ seIsSackedEmployee .general .appointment ⟨1995, 6, 1⟩ ⟨2003, 3, 1⟩ ∧
    seIsSackedEmployee .onChargesOrAllegations .appointment ⟨1995, 6, 1⟩ ⟨2003, 3, 1⟩ ∧
    seIsSackedEmployee .closureOfEmployer .appointment ⟨1995, 6, 1⟩ ⟨2003, 3, 1⟩ ∧
    ¬ seIsSackedEmployee .onChargesOrAllegations .appointment ⟨1995, 6, 1⟩ ⟨1996, 10, 1⟩ ∧
    ¬ seIsSackedEmployee g e ⟨1996, 12, 1⟩ sacked := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h
    have hw : ¬ seInAppointmentWindow ⟨1996, 12, 1⟩ := by decide +kernel
    exact hw h.1

/-- **Appointment or re-instatement.** A person re-instated (not first appointed) in the first
window and again removed in the second is a sacked employee under the general limb, and under the
closure limb whenever the closure occurred. On charges, a re-instated person qualifies if again
removed during the sacking window but not if removed only after it, although an appointed person
removed after it does qualify. Impossible dates never qualify. -/
theorem se_appointment_or_reinstatement :
    seIsSackedEmployee .general .reinstatement ⟨1995, 6, 1⟩ ⟨1997, 3, 1⟩ ∧
    seIsSackedEmployee .closureOfEmployer .reinstatement ⟨1995, 6, 1⟩ ⟨2003, 3, 1⟩ ∧
    seIsSackedEmployee .onChargesOrAllegations .reinstatement ⟨1995, 6, 1⟩ ⟨1998, 3, 1⟩ ∧
    ¬ seIsSackedEmployee .onChargesOrAllegations .reinstatement ⟨1995, 6, 1⟩ ⟨2003, 3, 1⟩ ∧
    seIsSackedEmployee .onChargesOrAllegations .appointment ⟨1995, 6, 1⟩ ⟨2003, 3, 1⟩ ∧
    ¬ seIsSackedEmployee .general .appointment ⟨1994, 2, 31⟩ ⟨1997, 3, 1⟩ ∧
    ¬ seIsSackedEmployee .closureOfEmployer .appointment ⟨1995, 6, 1⟩ ⟨2003, 2, 30⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def seDefunctText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 2(c)"
    pdfFile := sackedPdf
    pdfPage := 3
    verbatim := "means the employer, office, organization or institution which was closed, abandoned or wound-up or any employer organization which ceased to exist on or before the 13th day of February, 2009" }

/-- Cut-off attached to the "ceased to exist" limb of the definition of "defunct organization"
(s. 2(c)): "any employer organization which ceased to exist on or before the 13th day of February,
2009". -/
def seCeasedToExistCutoff : CalDate := ⟨2009, 2, 13⟩

/-- The "ceased to exist" limb: the employer organization ceased to exist on a real calendar date on
or before the cut-off. This is one limb only. The other limb ("the employer, office, organization
or institution which was closed, abandoned or wound-up") is printed without a date, and this file
does not decide whether the cut-off also qualifies it. -/
abbrev seCeasedToExistLimbMet (ceasedToExist : CalDate) : Prop :=
  ceasedToExist.isValid = true ∧ ceasedToExist.onOrBefore seCeasedToExistCutoff

/-- A "defunct organization" under s. 2(c): one that was closed, abandoned or wound up, or one that
meets the "ceased to exist" limb. -/
def seIsDefunctOrganization (closedAbandonedOrWoundUp ceasedToExistLimbMet : Bool) : Bool :=
  closedAbandonedOrWoundUp || ceasedToExistLimbMet

def seClosureEmployerText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 6(a)"
    pdfFile := sackedPdf
    pdfPage := 8
    verbatim := "(a) the Secretary, Establishment Division shall be treated as the employer of the sacked employee for purpose of section 3, who shall, within fifteen days of application filed by the sacked employee under section 3, re-instate the sacked employee or shall take him back in service" }

/-- Where the employer was closed, disbanded or wound up, or ceased to exist on or before
13 February 2009, the Secretary, Establishment Division is treated as the employer for the purpose
of the s. 3 application and acts on it within fifteen days (s. 6(a)). -/
def seSecretaryEstablishmentTreatedAsEmployer (employerClosedDisbandedWoundUpOrCeasedToExist : Bool) :
    Bool :=
  employerClosedDisbandedWoundUpOrCeasedToExist

def seApplicationText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 3(1)"
    pdfFile := sackedPdf
    pdfPage := 5
    verbatim := "3. Application of sacked employee.__ (1) A sacked employee, as defined in section 2 above, may file an application, within ninety days of the enactment of this Act, to an officer of his employer for re-instatement of his service where the sacked employee shall clearly write the date of application appearing on the face of application." }

/-- An application for re-instatement is filed within ninety days of the enactment of the Act
(s. 3(1)); the argument is the number of days after the day of enactment. -/
abbrev seApplicationInTime (daysAfterEnactment : Nat) : Prop := daysAfterEnactment ≤ 90

def seOneScaleText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 4, clause (a)"
    pdfFile := sackedPdf
    pdfPage := 5
    verbatim := "Notwithstanding anything contained in any law, for the time being in force, or any judgment of any tribunal or any court including the Supreme Court and a High Court or any terms and conditions of appointment on contract basis or otherwise, all sacked employees shall be re-instated in service and their service shall be regularized with effect from the date of enactment of this Act, in the manner provided as under, namely:- (a) a sacked employee appointed on permanent or temporary basis or regular or ad hoc basis or otherwise in any corporation or Government service against a regular or temporary post shall be re-instated and regularized in regular service of the employer on one scale higher to his substantive scale, grade, cadre, group, post or designation, whatever the case may be, held by the sacked employee at the time of his dismissal, removal or termination from service or at the time forced golden hand shake was given to the sacked employee" }

/-- The clause of s. 4 under which a sacked employee is re-instated. The Act does not say which
clause prevails where more than one fits the same employee, so the clause is an input here. -/
inductive SeReinstatementClause where
  /-- Appointed against a regular or temporary post on any basis (s. 4(a)). -/
  | regularOrTemporaryPost
  /-- Appointed on contract basis (s. 4(b)). -/
  | contractBasis
  /-- Dismissed on charges or allegations and proved not guilty (s. 4(c)). -/
  | chargesNotProved
  deriving Repr, DecidableEq

def seContractText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 4(b), (c)"
    pdfFile := sackedPdf
    pdfPage := 6
    verbatim := "(b) a sacked employee appointed on contract basis against a regular or a temporary post and dismissed, removed or terminated from service before or after expiry of the contract period and whether or not he was again appointed and allowed to complete the period of contract, irrespective of the fact that whether a letter or notification for dismissal, removal or termination of the Sacked employee's service or expiry of the contract was issued or not, shall be re-instated and regularized against a regular post of the same scale, grade, cadre, group, post or designation, whatever the case may be, in regular service of the employer | (c) a sacked employee who was dismissed, removed or terminated from service of Government or any autonomous or semi-autonomous organization on any charges or allegations levelled against him and during or in the result of any enquiry held by the employer or otherwise on directions of any administrative authority or any tribunal or court including the Supreme Court or a High Court, or any other authority, the sacked employee is proved not guilty of those charges or allegations, he shall be re-instated and regularized in service of the employer in same scale, cadre, group, post or designation, whatever the case may be, in following manner" }

/-- Scale on re-instatement: one scale higher than the substantive scale held at the time of
separation under clause (a); the same scale under clauses (b) and (c). Scales are numbered upwards.
Section 10 separately provides for one scale higher where the service structure was changed after
1 November 1996. -/
def seReinstatementScale (c : SeReinstatementClause) (substantiveScale : Nat) : Nat :=
  match c with
  | .regularOrTemporaryPost => substantiveScale + 1
  | .contractBasis          => substantiveScale
  | .chargesNotProved       => substantiveScale

/-- Re-instatement is never to a lower scale; it is to a strictly higher scale exactly under clause
(a), and then by exactly one scale. -/
theorem se_reinstatement_scale (c : SeReinstatementClause) (s : Nat) :
    s ≤ seReinstatementScale c s ∧ seReinstatementScale c s ≤ s + 1 ∧
    (s < seReinstatementScale c s ↔ c = .regularOrTemporaryPost) := by
  cases c with
  | regularOrTemporaryPost =>
    exact ⟨Nat.le_succ s, Nat.le_refl (s + 1), fun _ => rfl, fun _ => Nat.lt_succ_self s⟩
  | contractBasis =>
    exact ⟨Nat.le_refl s, Nat.le_succ s, fun h => absurd h (Nat.lt_irrefl s),
           fun h => by cases h⟩
  | chargesNotProved =>
    exact ⟨Nat.le_refl s, Nat.le_succ s, fun h => absurd h (Nat.lt_irrefl s),
           fun h => by cases h⟩

def seDeemedText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 4(f)-(h)"
    pdfFile := sackedPdf
    pdfPage := 7
    verbatim := "(f) a sacked employee re-instated under this Act shall be regularized in the service of the employer in post, scale, grade, cadre, group or designation, whatever the case may be, on which he is re-instated under this Act, as a permanent and a regular employee, with effect from the day of enactment of this Act, at par with other regular employees of the employer concerned and shall be placed at bottom of the seniority list, effective as on the date of enactment of this Act, for scale, grade, cadre, post, group or designation, whatever the case may be, in which the sacked employee is re-instated in accordance with the provisions of this Act; (g) in cases where employer fails to re-instate such sacked employee within fifteen days of the date of application, filed by the employee under section 3, such sacked employee shall stand re-instated with effect from the date of enactment of this Act, on first working day after fifteen days of the application filed under section 3; and (h) in cases where employer fails to regularize such sacked employee within fifteen days of the date of application filed by the sacked employee under section 3,such sacked employee shall stand regularized with effect from the date of enactment of this Act, on first working day after fifteen days of the date of the application filed under section 3." }

/-- Days from the application within which the employer is to re-instate or regularize, failing
which the employee stands re-instated or regularized (s. 4(g)–(h)). -/
def seEmployerActionDays : Nat := 15

/-- The day on which a sacked employee stands re-instated (s. 4(g)) or regularized (s. 4(h)) by
default: the "first working day after fifteen days" of the application. The sixteenth day after
the application is the first day after the fifteen; if it and the days following it are not working
days, the default day moves on by that run of non-working days
(`nonWorkingDaysImmediatelyAfterExpiry`, zero when the sixteenth day is a working day). -/
def seDeemedReinstatementDay (applicationDay nonWorkingDaysImmediatelyAfterExpiry : Nat) : Nat :=
  applicationDay + seEmployerActionDays + 1 + nonWorkingDaysImmediatelyAfterExpiry

/-- `deemedDay` is the day of default re-instatement: it is exactly the first working day after the
fifteen days, not any later day. -/
abbrev seDeemedReinstatementDayOk (applicationDay deemedDay
    nonWorkingDaysImmediatelyAfterExpiry : Nat) : Prop :=
  deemedDay = seDeemedReinstatementDay applicationDay nonWorkingDaysImmediatelyAfterExpiry

/-- Whatever the working calendar, the default day falls after the fifteen days. -/
theorem se_deemed_day_after_fifteen_days {a d k : Nat} (h : seDeemedReinstatementDayOk a d k) :
    a + seEmployerActionDays < d := by
  have hd : d = a + seEmployerActionDays + 1 + k := h
  rw [hd]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (a + seEmployerActionDays))
    (Nat.le_add_right (a + seEmployerActionDays + 1) k)

/-- Re-instatement and regularization, actual or deemed, take effect from the date of enactment of
the Act (ss. 4, 4(f)–(h)), whatever day they occur on. -/
def seReinstatementEffectiveDate (_dayItOccurs : Nat) : CalDate := seEnactmentDate

/-- A re-instated employee is placed at the bottom of the seniority list (s. 4(f)). -/
def sePlacedAtBottomOfSeniorityList : Bool := true

/-- Application and default re-instatement: day 90 after enactment is in time and day 91 is not; on
an application of day 10 the default day is day 26 when that is a working day, and day 28 when days
26 and 27 are not working days; it is never an arbitrary later day such as day 40; it takes effect
from 8 December 2010 whenever it occurs; an employer that ceased to exist on 13 February 2009 meets
the "ceased to exist" limb and one that ceased the next day does not, though an employer that was
closed, abandoned or wound up is a defunct organization under the other limb. -/
theorem se_application_and_deemed_reinstatement (d : Nat) :
    seApplicationInTime 90 ∧ ¬ seApplicationInTime 91 ∧
    seDeemedReinstatementDayOk 10 26 0 ∧ ¬ seDeemedReinstatementDayOk 10 25 0 ∧
    ¬ seDeemedReinstatementDayOk 10 40 0 ∧
    seDeemedReinstatementDayOk 10 28 2 ∧ ¬ seDeemedReinstatementDayOk 10 26 2 ∧
    seReinstatementEffectiveDate d = ⟨2010, 12, 8⟩ ∧
    seCeasedToExistLimbMet ⟨2009, 2, 13⟩ ∧ ¬ seCeasedToExistLimbMet ⟨2009, 2, 14⟩ ∧
    ¬ seCeasedToExistLimbMet ⟨2008, 2, 30⟩ ∧
    seIsDefunctOrganization true false = true ∧ seIsDefunctOrganization false true = true ∧
    seIsDefunctOrganization false false = false ∧
    seSecretaryEstablishmentTreatedAsEmployer true = true ∧
    sePlacedAtBottomOfSeniorityList = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel,
   by decide +kernel, rfl, rfl, rfl, rfl, rfl⟩

def seSuperannuatedAText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 5(a)"
    pdfFile := sackedPdf
    pdfPage := 7
    verbatim := "5. Sacked employee already reached at the age of superannuation.__ In cases where a sacked employee has already reached at the age of superannuation on or before the date of enactment of this Act,__ (a) such sacked employee shall be re-instated and regularized in service of the employer with effect from the date of enactment of this Act, in the manner provided in this Act and shall be notified to have retired from service of the employer with effect from one day after the enactment of this Act, irrespective of age of the sacked employee" }

/-- A sacked employee who had reached the age of superannuation on or before the date of enactment
is re-instated with effect from the date of enactment and notified as retired with effect from one
day after it (s. 5(a)). Days are counted from the day of enactment. -/
def seSuperannuatedReinstatedEffectiveDay : Nat := 0

/-- See `seSuperannuatedReinstatedEffectiveDay`. -/
def seSuperannuatedRetiredEffectiveDay : Nat := 1

def seSuperannuatedBText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 5(b), (d)"
    pdfFile := sackedPdf
    pdfPage := 8
    verbatim := "(b) such sacked employee shall be paid an amount equal to three years emoluments as provided under section 16 | (d) if the employer fails to notify the re-instatement or regularization or retirement of the sacked employee within specified time as provided in this Act, the sacked employee on fifteenth day of the enactment of this Act, shall stand re-instated and regularized in regular service of the employer with effect from the date of enactment of this Act and on sixteenth day of enactment of this Act shall stand retired from regular service of the employer with effect from one day after the date of enactment of this Act." }

/-- If the employer fails to notify in time, such an employee stands re-instated on the fifteenth
day of the enactment and retired on the sixteenth (s. 5(d)), with the same effective dates. -/
def seSuperannuatedDeemedReinstatedOnDay : Nat := 15

/-- See `seSuperannuatedDeemedReinstatedOnDay`. -/
def seSuperannuatedDeemedRetiredOnDay : Nat := 16

/-- A superannuated sacked employee serves, in law, for exactly one day: re-instated with effect
from the day of enactment and retired with effect from the next day. On the employer's default the
two events are deemed on consecutive days, the fifteenth and sixteenth. -/
theorem se_superannuated_one_day_service :
    seSuperannuatedRetiredEffectiveDay = seSuperannuatedReinstatedEffectiveDay + 1 ∧
    seSuperannuatedDeemedRetiredOnDay = seSuperannuatedDeemedReinstatedOnDay + 1 ∧
    seSuperannuatedDeemedReinstatedOnDay = 15 := by
  decide +kernel

def seJoinText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Sections 8-10"
    pdfFile := sackedPdf
    pdfPage := 9
    verbatim := "8. Joining of duty by sacked employees.__ Sacked employee shall resume his duties within ninety days of the letter issued for his re-instatement or the day the sacked employee stands re-instated under the provisions of this Act 9. Sacked employee presently engaged in any other service.__ If any sacked employee is presently engaged in any employment, other than the employment he was dismissed or removed or terminated from, as provided under this Act, shall exercise an option in writing to either resume his service under this Act or continue his present employment, within forty five days of issuance of letter of his re-instatement or within forty five days of the day the sacked employee stands re-instated under the provisions of this Act. 10. Change in service structure.__ In cases where any change in structure of any scale, grade, cadre, group, post or designation, whatever the case may be, has been made by the competent authority or employer after the 1st day of November, 1996, the sacked employee on re-instatement shall be placed in service of the employer on one scale higher than the scale, grade, cadre, group or designation, whatever the case may be, from which he was dismissed, removed or terminated from service or given forced golden hand shake." }

/-- A sacked employee resumes duty within ninety days of the letter of re-instatement or of the day
he stands re-instated (s. 8). -/
abbrev seJoiningInTime (reinstatementDay joiningDay : Nat) : Prop :=
  withinClock 90 reinstatementDay joiningDay

/-- A sacked employee engaged in other employment opts in writing, within forty-five days of the
same events, either to resume service under the Act or to continue his present employment
(s. 9). -/
abbrev seOptionInTime (reinstatementDay optionDay : Nat) : Prop :=
  withinClock 45 reinstatementDay optionDay

/-- Where the structure of the scale, grade, cadre, group, post or designation was changed after
1 November 1996, the employee is placed one scale higher than the scale from which he was separated
(s. 10). -/
def seScaleAfterStructureChange (scaleAtSeparation : Nat) : Nat := scaleAtSeparation + 1

/-- Joining and option clocks: ninety days to resume duty and forty-five to exercise the option, so
the option period is half the joining period; an option exercised in time always leaves the joining
period open. -/
theorem se_joining_and_option {r o : Nat} (h : seOptionInTime r o) :
    seJoiningInTime r o ∧
    seJoiningInTime 0 90 ∧ ¬ seJoiningInTime 0 91 ∧
    seOptionInTime 0 45 ∧ ¬ seOptionInTime 0 46 ∧
    seScaleAfterStructureChange 16 = 17 :=
  ⟨withinClock_mono (by decide +kernel) h, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, rfl⟩

def seBoardText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 12(1)-(3)"
    pdfFile := sackedPdf
    pdfPage := 10
    verbatim := "There is hereby established a Sacked Employees' Review Board consisting of five members including a Joint Secretary or any other officer equivalent to Joint Secretary or a BPS-20 officer from__ (i) Establishment Division; (ii) Ministry of Law and Justice; (iii) Ministry of Finance; and (iv) the Ministry under which the sacked employee or his employer was working on the day of enactment of this Act, and as its head a Chairman, who shall be a person who is a retired Judge of the Supreme Court or of a High Court and appointed by the Federal Government to review the cases, of sacked employees as provided in section 11. (2) The Chairman of the Sacked Employee's Review Board shall be appointed on full time basis, who shall hold office till the time none of the petitions remains pending. (3) The Sacked Employees' Review Board and the Chairman shall be provided sufficient office accommodation by the Establishment Division in Federal Capital Territory, Islamabad, within ten days of enactment of this Act." }

/-- Composition of the Sacked Employees' Review Board (s. 12(1)): five members, "including a Joint
Secretary or any other officer equivalent to Joint Secretary or a BPS-20 officer from" each of the
four named bodies (the Establishment Division, the Ministry of Law and Justice, the Ministry of
Finance, and the Ministry under which the sacked employee or his employer was working on the day of
enactment), "and as its head a Chairman" who is a retired Judge of the Supreme Court or of a High
Court "and appointed by the Federal Government". Each `…OfficerOfRank` field records that the body
named supplies a member of the required rank; an officer of one body cannot fill another body's
seat. -/
structure SeReviewBoard where
  members                              : Nat
  establishmentDivisionOfficerOfRank   : Bool
  lawAndJusticeOfficerOfRank           : Bool
  financeOfficerOfRank                 : Bool
  concernedMinistryOfficerOfRank       : Bool
  chairmanIsRetiredSuperiorCourtJudge  : Bool
  chairmanAppointedByFederalGovernment : Bool
  deriving Repr, DecidableEq

/-- Number of members of the Review Board (s. 12(1)). -/
def seReviewBoardMembers : Nat := 5

/-- The Board is validly composed: five members in all; an officer of the required rank from each of
the four named bodies; and a Chairman who is a retired superior-court Judge appointed by the Federal
Government. -/
abbrev seReviewBoardValid (b : SeReviewBoard) : Prop :=
  b.members = seReviewBoardMembers ∧
  b.establishmentDivisionOfficerOfRank = true ∧ b.lawAndJusticeOfficerOfRank = true ∧
  b.financeOfficerOfRank = true ∧ b.concernedMinistryOfficerOfRank = true ∧
  b.chairmanIsRetiredSuperiorCourtJudge = true ∧ b.chairmanAppointedByFederalGovernment = true

/-- Days from enactment within which the Board is given office accommodation (s. 12(3)). -/
def seBoardAccommodationDays : Nat := 10

def sePetitionText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Sections 12(6), 13(1), 13(4)"
    pdfFile := sackedPdf
    pdfPage := 11
    verbatim := "(6) The Secretary, Establishment Division shall provide stationary, office equipments and appliances and any other item needed and requisitioned by the Chairman or any officer working under his administrative control, within three days of the date of requisition. | 13. Petition to the Review Board.__ (1) A sacked employee, as provided in section 11, may within ninety days of the enactment of this Act, prefer a petition to the Sacked Employee's Review Board for review of such order of sacked employee's dismissal or removal or termination from service on account of absence from duty or misconduct or mis-appropriation of Government money or stock or unfitness on medical grounds. | (4) The Review Board shall decide and dispose of the petition within ninety days from the date of petition filed under section 11." }

/-- Days within which requisitioned stationery, equipment and other items are provided to the
Chairman (s. 12(6)). -/
def seRequisitionDays : Nat := 3

/-- A petition to the Review Board is preferred within ninety days of the enactment of the Act
(s. 13(1)); the argument is the number of days after the day of enactment. -/
abbrev sePetitionInTime (daysAfterEnactment : Nat) : Prop := daysAfterEnactment ≤ 90

/-- The Review Board decides and disposes of a petition within ninety days from the date of the
petition (s. 13(4)). -/
abbrev seBoardDecisionInTime (petitionDay decisionDay : Nat) : Prop :=
  withinClock 90 petitionDay decisionDay

/-- The four grounds of dismissal that are reviewed by the Board (ss. 11, 13(1)). -/
inductive SeReviewGround where
  | absenceFromDuty
  | misconduct
  | misappropriation
  | unfitnessOnMedicalGround
  deriving Repr, DecidableEq

def seDeemedReviewText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 13(7)-(8)"
    pdfFile := sackedPdf
    pdfPage := 12
    verbatim := "(7) The Review Board if fails to deliver its decision on any petition within specified period, as provided in sub-section (4), the sacked employee shall stand re-instated and regularized, subject to and in accordance with the provisions of this Act, in regular service of the employer except sacked employees dismissed, removed or terminated from service on account of mis-appropriation of money or stock. (8) The order of the Sacked Employees' Review Board passed on the review petition under sub-section (5) or (6) or the sacked employee stood re-instated and regularized under sub-section (7), shall be final and shall not be called in question in any court, authority or tribunal." }

/-- Section 13(7): if the Board fails to decide within the ninety days, the petitioner stands
re-instated and regularized, except where he was dismissed on account of misappropriation of money
or stock. -/
def seDeemedReinstatedOnBoardDefault (decidedWithinPeriod : Bool) (g : SeReviewGround) : Bool :=
  !decidedWithinPeriod && decide (g ≠ .misappropriation)

/-- The Board's order, and a deemed re-instatement under s. 13(7), are final and may not be called
in question in any court, authority or tribunal (s. 13(8)). -/
def seBoardOutcomeFinal : Bool := true

/-- On the Board's default every petitioner is deemed re-instated except one dismissed for
misappropriation; a decision given in time displaces the default for every ground. -/
theorem se_board_default (g : SeReviewGround) :
    (seDeemedReinstatedOnBoardDefault false g = true ↔ g ≠ .misappropriation) ∧
    seDeemedReinstatedOnBoardDefault true g = false := by
  cases g <;> decide +kernel

/-- A petition filed on the last permitted day and decided on the Board's last permitted day is
disposed of within 180 days of enactment. -/
theorem se_petition_to_decision_180_days {p d : Nat}
    (hp : sePetitionInTime p) (hd : seBoardDecisionInTime p d) : d ≤ 180 :=
  Nat.le_trans hd.2 (Nat.add_le_add_right hp 90)

/-- Review Board facts: an officer of rank from each of the four named bodies and a retired Judge
appointed by the Federal Government as Chairman make the five members. A Board is invalid if any of
the four bodies supplies no officer of the required rank (four officers from one Ministry do not
fill the other seats), if the Chairman is not a retired superior-court Judge or was not appointed by
the Federal Government, or if it has four or six members. The petition and the decision each have
ninety days. -/
theorem se_review_board_facts :
    seReviewBoardValid ⟨5, true, true, true, true, true, true⟩ ∧
    ¬ seReviewBoardValid ⟨5, true, false, true, true, true, true⟩ ∧
    ¬ seReviewBoardValid ⟨5, true, true, false, true, true, true⟩ ∧
    ¬ seReviewBoardValid ⟨5, false, false, false, true, true, true⟩ ∧
    ¬ seReviewBoardValid ⟨5, true, true, true, false, true, true⟩ ∧
    ¬ seReviewBoardValid ⟨5, true, true, true, true, false, true⟩ ∧
    ¬ seReviewBoardValid ⟨5, true, true, true, true, true, false⟩ ∧
    ¬ seReviewBoardValid ⟨4, true, true, true, true, true, true⟩ ∧
    ¬ seReviewBoardValid ⟨6, true, true, true, true, true, true⟩ ∧
    seReviewBoardMembers = 5 ∧ seBoardAccommodationDays = 10 ∧ seRequisitionDays = 3 ∧
    sePetitionInTime 90 ∧ ¬ sePetitionInTime 91 ∧
    seBoardDecisionInTime 90 180 ∧ ¬ seBoardDecisionInTime 90 181 ∧
    seBoardOutcomeFinal = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def seCompensationText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 16(1)-(2)"
    pdfFile := sackedPdf
    pdfPage := 13
    verbatim := "16. Payment of compensation on re-instatement.__ (1) Each sacked employee, whether re-instated in service of corporation or autonomous or semi-autonomous organization or Government under provisions of this Act, or regularized, where sacked employee is already taken back in service under order of any tribunal or any court including the Supreme Court or a High Court, shall be paid compensation out of employer’s own resources, without waiting for any type of transfer or receipt of funds from any other organization or Ministry, equal to gross monthly emoluments of three years, at the rate of monthly pay and allowances payable at the time of disbursement of installment for the relevant post, grade, cadre, group or designation, whatever the case may be, in which the sacked employee is being re-instated or regularized, if already taken back in service. (2) The emoluments under sub-section (1) shall be paid to the sacked employee in lump sum or in the following manner, namely:__ (a) first installment equal to twelve months emoluments shall be paid immediately and shall not be delayed beyond seven days of re-instatement; (b) second installment equal to twelve months emoluments shall be paid immediately after payment of first installment and shall not be delayed beyond one hundred eighty days of re­instatement; and (c) third installment equal to twelve months emoluments shall be paid immediately after payment of second installment and shall not be delayed beyond three hundred sixty days of re-instatement." }

/-- Compensation on re-instatement, in months of gross emoluments: three years (s. 16(1)). -/
def seCompensationMonths : Nat := 36

/-- Months of emoluments in each of the three installments (s. 16(2)(a)–(c)). -/
def seInstallmentMonths : Nat := 12

/-- The three installments of s. 16(2)(a)–(c). -/
inductive SeInstallment where
  | first
  | second
  | third
  deriving Repr, DecidableEq

/-- Latest day after re-instatement for the first, second and third installment: seven, one hundred
and eighty, and three hundred and sixty days (s. 16(2)). -/
def seInstallmentDeadlineDays : SeInstallment → Nat
  | .first  => 7
  | .second => 180
  | .third  => 360

/-- Amount of one installment: twelve months at the monthly pay and allowances payable at the time
that installment is disbursed (s. 16(1)–(2)). -/
def seInstallmentRs (monthlyEmolumentsAtDisbursementRs : Nat) : Nat :=
  seInstallmentMonths * monthlyEmolumentsAtDisbursementRs

/-- Installment `i`, paid on `paidDay` after re-instatement on `reinstatementDay`, is not delayed
beyond its deadline. -/
abbrev seInstallmentPaidInTime (i : SeInstallment) (reinstatementDay paidDay : Nat) : Prop :=
  withinClock (seInstallmentDeadlineDays i) reinstatementDay paidDay

/-- The two modes of payment that s. 16(2) allows: "in lump sum or in the following manner". -/
inductive SePaymentMode where
  | lumpSum
  | threeInstallments
  deriving Repr, DecidableEq

/-- Amount of a lump-sum payment: the whole three years' emoluments at the monthly rate payable at
the time of disbursement. Section 16(2) states the seven, one hundred and eighty and three hundred
and sixty day limits for the installments only; it states no separate day limit for a lump sum. -/
def seLumpSumRs (monthlyEmolumentsAtDisbursementRs : Nat) : Nat :=
  seCompensationMonths * monthlyEmolumentsAtDisbursementRs

/-- The installment schedule of s. 16(2)(a)–(c) is kept: each installment is paid within its own
limit, and the installments are paid in order, since the second is payable "immediately after
payment of first installment" and the third "immediately after payment of second installment". An
installment cannot be paid before the one that precedes it. -/
abbrev seInstallmentScheduleKept (reinstatementDay firstPaidDay secondPaidDay thirdPaidDay : Nat) :
    Prop :=
  seInstallmentPaidInTime .first reinstatementDay firstPaidDay ∧
  seInstallmentPaidInTime .second reinstatementDay secondPaidDay ∧
  seInstallmentPaidInTime .third reinstatementDay thirdPaidDay ∧
  firstPaidDay ≤ secondPaidDay ∧ secondPaidDay ≤ thirdPaidDay

/-- The three installments together are the three years' emoluments: `3 × 12 = 36` months, and at a
constant monthly rate `m` the three installments add up to `36 * m`. -/
theorem se_installments_make_three_years (m : Nat) :
    3 * seInstallmentMonths = seCompensationMonths ∧
    seInstallmentRs m + seInstallmentRs m + seInstallmentRs m = seCompensationMonths * m := by
  refine ⟨rfl, ?_⟩
  have h : (12 + 12 + 12) * m = 12 * m + 12 * m + 12 * m := by
    rw [Statutes.z_add_mul, Statutes.z_add_mul]
  exact h.symm

/-- Because each installment is paid at the rate current when it is disbursed, emoluments that do
not fall between installments make the total at least thirty-six months at the first rate. -/
theorem se_compensation_at_least_36_months_at_first_rate {m1 m2 m3 : Nat}
    (h12 : m1 ≤ m2) (h23 : m2 ≤ m3) :
    seCompensationMonths * m1 ≤ seInstallmentRs m1 + seInstallmentRs m2 + seInstallmentRs m3 := by
  have e := (se_installments_make_three_years m1).2
  rw [← e]
  have a : seInstallmentRs m1 ≤ seInstallmentRs m2 := Nat.mul_le_mul_left 12 h12
  have b : seInstallmentRs m1 ≤ seInstallmentRs m3 :=
    Nat.mul_le_mul_left 12 (Nat.le_trans h12 h23)
  exact z_add_le_add (z_add_le_add (Nat.le_refl _) a) b

/-- Installment deadlines: 7, 180 and 360 days after re-instatement, each strictly later than the
one before; payment of the first installment on day 8 is late. The installments are sequential: a
schedule paid on days 7, 180 and 360 is kept, as is one in which all three are paid by day 7, but
not one in which the second is paid before the first. A lump sum equals the three installments at a
constant rate. -/
theorem se_installment_deadlines (m : Nat) :
    seInstallmentDeadlineDays .first = 7 ∧ seInstallmentDeadlineDays .second = 180 ∧
    seInstallmentDeadlineDays .third = 360 ∧
    seInstallmentDeadlineDays .first < seInstallmentDeadlineDays .second ∧
    seInstallmentDeadlineDays .second < seInstallmentDeadlineDays .third ∧
    seInstallmentPaidInTime .first 100 107 ∧ ¬ seInstallmentPaidInTime .first 100 108 ∧
    seInstallmentPaidInTime .third 100 460 ∧ ¬ seInstallmentPaidInTime .third 100 461 ∧
    seInstallmentScheduleKept 0 7 180 360 ∧ seInstallmentScheduleKept 0 5 6 7 ∧
    ¬ seInstallmentScheduleKept 0 7 5 360 ∧ ¬ seInstallmentScheduleKept 0 7 180 170 ∧
    ¬ seInstallmentScheduleKept 0 8 180 360 ∧
    seLumpSumRs m = seInstallmentRs m + seInstallmentRs m + seInstallmentRs m ∧
    seLumpSumRs 50000 = 1800000 ∧
    seInstallmentRs 50000 = 600000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   (se_installments_make_three_years m).2.symm, by decide +kernel, by decide +kernel⟩

def sePenaltyText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Sections 18(1), 19, 20(1)"
    pdfFile := sackedPdf
    pdfPage := 14
    verbatim := "18. Penalty for disobeying or willfully creating hurdles.__ (1) Any one found guilty of willfully disobeying the provisions of this Act or willfully creating hurdles for implementation of the provision of this Act, shall be liable to maximum punishment of removal from service or any other major or minor penalty as may be determined by the appointing authority of such accused officer or employee. | 19. Re-instated employees not to claim other service benefits.__ Any sacked employee in corporation or autonomous or semi-autonomous organization or Government service who is re-Instated under this Act shall not he entitled to claim seniority or arrears of pay or other service benefits save as provided in this Act. | 20. Act to override other laws.__ (1) The provisions of this Act shall have effect, notwithstanding anything to the contrary, contained in any other law, for the time being in force, or in any judgment of any tribunal or court including the Supreme Court and a High Court." }

/-- Disciplinary outcomes open against a person who wilfully disobeys the Act or wilfully creates
hurdles for its implementation (s. 18(1)). The appointing authority chooses among them. -/
inductive SeDisciplinaryOutcome where
  | minorPenalty
  | otherMajorPenalty
  | removalFromService
  deriving Repr, DecidableEq

/-- Severity ranking in which removal from service is the "maximum punishment" named by
s. 18(1). -/
def SeDisciplinaryOutcome.severity : SeDisciplinaryOutcome → Nat
  | .minorPenalty       => 1
  | .otherMajorPenalty  => 2
  | .removalFromService => 3

def seFutureBenefitsText : StatutoryText :=
  { act := "Sacked Employees (Re-instatement) Act, 2010"
    citation := "Section 14"
    pdfFile := sackedPdf
    pdfPage := 12
    verbatim := "14. Promotion and other benefits, privileges, facilities and payments admissible to sacked employees during future service. Subject to provisions of this Act, sacked employee once placed in seniority list of the employer, shall be entitled to further promotion and every type of service benefits, privileges, facilities or payments, during his service and after retirement" }

/-- Section 19 bars a re-instated employee from claiming seniority, arrears of pay or other service
benefits "save as provided in this Act". What the Act itself provides is saved: placement at the
bottom of the seniority list with effect from the date of enactment (s. 4(f)), further promotion and
service benefits once so placed (s. 14), and the compensation of s. 16. The argument records
whether the benefit claimed is one the Act provides. -/
def seMayClaimBenefit (providedInThisAct : Bool) : Bool := providedInThisAct

/-- The Act has effect notwithstanding anything to the contrary in any other law or in any judgment
of any tribunal or court, including the Supreme Court and a High Court (s. 20(1), as enacted). -/
def seOverridingClauseAsEnacted : Bool := true

/-- Removal from service is the ceiling of s. 18(1): no outcome is more severe. The Act authorizes
no fine or imprisonment for obstruction; it bars claims to seniority, arrears and other benefits
except those it provides itself, and compensates with the thirty-six months of s. 16. -/
theorem se_penalty_and_benefits (o : SeDisciplinaryOutcome) :
    o.severity ≤ SeDisciplinaryOutcome.removalFromService.severity ∧
    seMayClaimBenefit false = false ∧ seMayClaimBenefit true = true ∧ seCompensationMonths = 36 ∧
    seOverridingClauseAsEnacted = true ∧ seEnactmentDate = ⟨2010, 12, 8⟩ := by
  cases o <;> decide +kernel

/-! ## 11. Cross-Statute Comparative Theorems

These theorems compare provisions of different Acts formalized above. They assert nothing beyond
what the individual Parts state. -/

/-- **Thirty-day challenge periods are common, but not universal.** An act on the twenty-fifth day
after its trigger is in time for an appeal under the Harassment Act (s. 6), a representation under
its s. 9, an appeal under the Hotels Act (s. 25) and an appeal to the High Court under the
House-Accommodation Act (s. 29), but late for the ten-day appeal to the Officer Commanding the
District (s. 30). The Family Courts Act states no period at all for filing an appeal. -/
theorem cross_thirty_day_challenge_periods :
    hwAppealInTime .complainant 0 0 25 ∧ hwRepresentationInTime 0 25 ∧
    htAppealInTime 0 25 ∧ haHighCourtAppealInTime 0 25 0 none ∧
    ¬ haAppropriationAppealInTime 0 25 0 none ∧
    fcAppealFilingPeriodStatedInAct = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- What the Act itself attaches to a decision-maker's failure to decide within its stated
period. -/
inductive DefaultConsequence where
  /-- Either party may apply to a higher court for directions. -/
  | applicationToHigherCourt
  /-- The applicant obtains the relief sought by operation of law. -/
  | reliefDeemedGranted
  /-- An interim order lapses. -/
  | interimOrderLapses
  /-- The Act states no consequence. -/
  | noneStated
  deriving Repr, DecidableEq

/-- Decision periods formalized above that bind a court, tribunal or authority. The Review Board's
clock carries the ground of the petition, because the consequence of its default depends on it. -/
inductive DecisionClock where
  | familyCourtTrial            -- Family Courts Act s. 12A: 6 months
  | familyCourtStayApplication  -- Family Courts Act s. 25-B: 30 days
  | familyAppellateCourt        -- Family Courts Act s. 14(4): 4 months
  | harassmentOmbudsperson      -- Harassment Act s. 8(6): 90 days; federally also 2013 Act s. 9(5): 60
  | sackedEmployeesReviewBoard (ground : SeReviewGround)  -- Sacked Employees Act s. 13(4): 90 days
  deriving Repr, DecidableEq

/-- The consequence each Act states for overrunning the period: an application to the High Court
(s. 12A proviso), lapse of the interim stay (s. 25-B proviso), and none for the appellate Court
under s. 14(4) or for the Ombudsperson under s. 8(6) of the Harassment Act or s. 9(5) of the 2013
Act. For the Sacked Employees' Review Board the consequence depends on the ground: deemed
re-instatement under s. 13(7), **except** for a petitioner dismissed on account of misappropriation
of money or stock, for whom the Act states no consequence of the Board's default. -/
def defaultConsequence : DecisionClock → DefaultConsequence
  | .familyCourtTrial           => .applicationToHigherCourt
  | .familyCourtStayApplication => .interimOrderLapses
  | .familyAppellateCourt       => .noneStated
  | .harassmentOmbudsperson     => .noneStated
  | .sackedEmployeesReviewBoard g =>
      if seDeemedReinstatedOnBoardDefault false g then .reliefDeemedGranted else .noneStated

/-- **Only one decision period is self-executing in the applicant's favour, and not for every
ground.** The Review Board's default hands the petitioner re-instatement on every ground except
misappropriation, where no consequence is stated. The other four clocks never do: two carry a
different consequence and two carry none. -/
theorem cross_decision_clock_consequences (g : SeReviewGround) :
    (defaultConsequence (.sackedEmployeesReviewBoard g) = .reliefDeemedGranted ↔
      g ≠ .misappropriation) ∧
    defaultConsequence (.sackedEmployeesReviewBoard .misappropriation) = .noneStated ∧
    defaultConsequence (.sackedEmployeesReviewBoard .misconduct) = .reliefDeemedGranted ∧
    defaultConsequence .familyCourtTrial = .applicationToHigherCourt ∧
    defaultConsequence .familyCourtStayApplication = .interimOrderLapses ∧
    defaultConsequence .familyAppellateCourt = .noneStated ∧
    defaultConsequence .harassmentOmbudsperson = .noneStated ∧
    hwOmbudspersonDecisionDays = 90 ∧ foComplaintDisposalDays = 60 ∧
    fcDisposalMonths = 6 ∧ fcAppealDisposalMonths = 4 := by
  cases g <;> decide +kernel

/-- Deemed relief arises on default only before the Review Board, and only for a ground other than
misappropriation. -/
theorem cross_only_review_board_default_grants_relief (c : DecisionClock)
    (h : defaultConsequence c = .reliefDeemedGranted) :
    ∃ g, c = .sackedEmployeesReviewBoard g ∧ g ≠ .misappropriation := by
  cases c with
  | familyCourtTrial => exact absurd h (by decide +kernel)
  | familyCourtStayApplication => exact absurd h (by decide +kernel)
  | familyAppellateCourt => exact absurd h (by decide +kernel)
  | harassmentOmbudsperson => exact absurd h (by decide +kernel)
  | sackedEmployeesReviewBoard g =>
    refine ⟨g, rfl, ?_⟩
    cases g with
    | absenceFromDuty => decide +kernel
    | misconduct => decide +kernel
    | misappropriation => exact absurd h (by decide +kernel)
    | unfitnessOnMedicalGround => decide +kernel

/-- **A comparison of selected offence bands, not a ranking of every provision.** Among the bands
compared here, seven years under the Telegraph Act (ss. 25B, 25C) is the highest term; the Pure
Food Act's third tier and the incorrect-map offence of the Surveying and Mapping Act both stop at
five years; false registration information carries three years; non-surrender of a revoked
certificate three months. The provisions selected from the Hotels Act, the Family Courts Act
(summary powers), the Harassment Act (employer's fine) and the House-Accommodation Act (devolution
notice) authorize no imprisonment. Offences of these Acts that are not listed are not compared. -/
theorem cross_imprisonment_ceilings :
    (tgBand .theftOfTelegraphLine).maxPrison = 84 ∧
    (pfBand .repeatedOrLargeScaleOrInjurious).maxPrison = 60 ∧
    (smBand .incorrectAndUnofficialMapOfPakistan).maxPrison = 60 ∧
    bdmFalseInformationBand.maxPrison = 36 ∧
    agCertificateNonSurrenderBand.maxPrison = 3 ∧
    htImprisonmentAuthorizedMonths = 0 ∧
    fcContemptBand.maxPrison = 0 ∧ fcWitnessDisobedienceBand.maxPrison = 0 ∧
    hwEmployerBand.maxPrison = 0 ∧ haDevolutionBand.maxPrison = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Mandatory minimum terms.** Four of the punishment bands formalized here force a stated
minimum term of imprisonment on conviction: theft of a telegraph line and tampering for wrongful
gain (one year each) and the second and third tiers of the Pure Food Act (three months and three
years). The Surveying and Mapping Act states no minimum term for any offence, although sub-clauses
(i)–(v) of its s. 20(d) join imprisonment and fine with "and". -/
theorem cross_mandatory_minimums (o : SmOffence) :
    (tgBand .theftOfTelegraphLine).minPrison = 12 ∧
    (tgBand .tamperingForWrongfulLossOrGain).minPrison = 12 ∧
    (pfBand .secondOffence).minPrison = 3 ∧
    (pfBand .repeatedOrLargeScaleOrInjurious).minPrison = 36 ∧
    (pfBand .firstOffence).minPrison = 0 ∧
    (smBand o).minPrison = 0 ∧ (smBand o).prisonMandatory = smLimbsJoinedByAnd o := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> cases o <;> rfl

/-- **Fine ceilings span five orders of magnitude.** The nineteenth-century and early
twentieth-century fines remain at Rs. 50 (Telegraph Act ss. 21, 29A; House-Accommodation Act s. 18),
while the Surveying and Mapping Act reaches Rs. 5,000,000: one hundred thousand times as much. -/
theorem cross_fine_ceiling_spread :
    (tgBand .usingUnauthorizedTelegraph).maxFine = some 50 ∧
    haDevolutionBand.maxFine = some 50 ∧
    fcContemptBand.maxFine = some 2000 ∧
    hwEmployerBand.maxFine = some 100000 ∧
    (pfBand .repeatedOrLargeScaleOrInjurious).maxFine = some 100000 ∧
    (smBand .consentingOwnerDirectorOrManager).maxFine = some 5000000 ∧
    50 * 100000 = 5000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **One-year licences.** A food licence in a cantonment (Pure Food Act s. 11(2)) and a hotel or
restaurant licence (Hotels Act s. 7(3)) both run for twelve months. Of the two, the Hotels Act alone
states that a licence continues while a renewal application made in time is undecided. -/
theorem cross_one_year_licences :
    pfLicenceValidityMonths = htLicenceMonths ∧ pfLicenceValidityMonths = 12 ∧
    ¬ pfLicenceCurrent 0 13 false ∧
    htLicenceInForce 0 13 false .appliedBeforeExpiryOrdersPending := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Periods for a respondent to act.** A defendant has thirty days from service of the notice to
ask a Family Court to set aside an ex-parte decree; an accused under the Harassment Act has seven
days to file a written defence before the Inquiry Committee and five before the Ombudsperson. -/
theorem cross_answer_periods :
    hwDefenceDays .inquiryCommittee = 7 ∧ hwDefenceDays .ombudsperson = 5 ∧
    hwDefenceDays .ombudsperson < hwDefenceDays .inquiryCommittee ∧
    fcSetAsideTimely 0 0 30 ∧ ¬ fcSetAsideTimely 0 0 31 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Estate and requisition thresholds are inclusive on opposite sides.** A certificate under s. 31
of the Administrator General's Act is available *up to and including* Rs. 10,000, while mandatory
administration under s. 9 starts only *above* Rs. 10,000; likewise dower of exactly Rs. 30,000 is
non-appealable under the Family Courts Act and a lease of exactly five years satisfies the
House-Accommodation Act. -/
theorem cross_inclusive_thresholds :
    agCertificateAvailable ⟨10000, 0, 0⟩ false false true true false ∧
    ¬ agMustSeekLetters false 10000 true false true ∧
    fcAppealLies (.dowerOrDowry 30000) = false ∧
    haLeasePeriodValid 5 ∧
    agTransferToGovernmentDue 12 false false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Statutes.FamilyWorkplaceAndCivicLaws
