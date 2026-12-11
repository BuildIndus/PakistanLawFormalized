import Statutes.Source

/-!
# Executive Business, Transport, Arms, Railway, Carriage, Maritime-Safety and Toll Statutes

Exact statutory rules from **12 federal instruments**, each read directly from its official
primary-source PDF in `src-data/pdfs/`, with every formalized rule sitting directly beneath its
verbatim `StatutoryText`:

1. **Rules of Business, 1973** (as amended up to 11 May 2026) — inter-Division reply clock
   (3 working days, r. 8(1A)); Secretaries' Committee cadence (r. 9); Finance concurrence bar
   (r. 12(2)); Law Division consultation (r. 14(1)(c)); Schedule V-A references (r. 15(1)(g)–(h));
   summary length and 2-clear-day agenda cut-off (r. 18); deemed acceptance on circulation
   (r. 19(1)); weekly meetings and 2-day circulars (r. 20); 24-hour minute-correction clocks;
   5-clear-day NEC cut-off (r. 22(3)); prompt implementation (r. 24); 60-day Year Book notice
   (r. 25(3)); 5-day pre-session lists (r. 36); 14-day Senate money-bill window (r. 41(1));
   joint-sitting majority and 10-day deemed assent (r. 42A); Schedule V-A rank/grade thresholds
   and V-B Article 252 aerodrome/port routing.
2. **Motor Vehicles Act, 1939 (IV of 1939)** — only Chapters VII, VIII and s. 125 are printed.
   Compulsory third-party insurance (s. 94); policy limits (s. 95(2)); sum-assured cap and the
   s. 96(2)(a) cancellation defence (pre-accident cancellation plus surrender, affidavit, or
   cancellation proceedings after s. 105 compliance within 14 days of the accident) (s. 96);
   7-day surrender, notification and production clocks
   (ss. 104–106); Rs. 15/day capped at Rs. 500 (s. 104(2)); co-operative insurer fund and
   12-month premium period (s. 108); uninsured driving (s. 125).
3. **Civil Aviation Ordinance, 1960 (XXXII of 1960)** — emergency-order offence and forfeiture
   (s. 6(5)); 15-km obstruction radius (s. 6A); s. 6D penalty; repealed accident-investigation
   power (s. 7); 3 + 3-month provisional health rules (s. 10(3)); dangerous flying with owner's
   reverse burden (s. 11); rule-penalty, 3-week previous-publication and Rs. 1 lakh composition
   ceilings (s. 15); abetment parity (s. 16); forfeiture (s. 17); overflight trespass bar (s. 18).
4. **Arms Act, 1878 (XI of 1878)** — licensing prohibitions (ss. 5, 6) and the private-use
   proviso; cancellation (s. 18); the surviving s. 19 offences (3 years / uncapped fine), secret
   breaches (s. 20, 7 years), licence breach (s. 21), residual rule breach (s. 23), confiscation
   (s. 24), double-punishment bar (s. 31) and the 1-month notice / 3-month limitation (s. 33).
5. **Railways Order, 1962 (P.O. No. 33 of 1962)**, as amended by Act VIII of 2026 — Railway
   Board composition (Art. 3(2)), tenure (Art. 3(3)), line decisions and defence approval
   (Art. 4(4)) against the provincial-approval rule (Art. 5(c)), yearly reporting (Art. 4A(14)),
   4% return (Art. 8(2)) and no transfer compensation (Art. 9(6)).
6. **Railways (Transport of Goods) Act, 1947 (XII of 1947)** — 31-year sunset (s. 1(3)),
   sponsored transport (s. 2(2)), directions (ss. 3–4) and the Schedule conditions.
7. **Stage-Carriages Act, 1861 (XVI of 1861)** — licensing, Rs. 5 / one-year licence (s. 4),
   capacity offences with first/subsequent tiers and the proprietor presumption (ss. 7–8),
   fine ceilings (ss. 6, 9, 12, 20A(3)), 2-mile seizure / 20-day detention / 2-month surplus
   (s. 11), proprietor's vicarious liability and the Magistrate's discretion to discharge (s. 13),
   default-imprisonment tiers (s. 18), extent (s. 22), Provincial exemption (s. 23), and repeal
   for Islamabad Capital Territory.
8. **Hackney-carriage Act, 1879 (XIV of 1879)** — application (s. 3), 6-mile extension (s. 5),
   passenger limits (s. 6(k)), Rs. 50 rule fine (s. 7), fare-dispute finality (s. 9), and the
   1-month / Rs. 50 refusal offence (s. 10).
9. **Obstructions in Fairways Act, 1881 (XVI of 1881)** — Government-vessel exclusion (s. 1),
   removal power (s. 2), notice (s. 4), sale timing (s. 5), 1-year surplus claim (s. 6), penalty
   (s. 9) and inland-waterway substitution (s. 13).
10. **Dangerous Cargoes Act, 1953 (V of 1953)** — 150 °F petroleum flash-point test (s. 2(1)(b)),
    emergency declaration (s. 5), peace/war delegation (s. 7), ¾-crew requisition (s. 8), the
    2-year / Rs. 5,000 penalty (s. 9) and arrest without warrant (s. 10).
11. **Tolls Act, 1851 (VIII of 1851)** — Punjab extent (s. 1A), seizure / 24-hour / next-open-day
    sale clock (s. 3) and double-toll release proviso, the sole police exemption (s. 4),
    illegal-collection offence (s. 6), table of tolls (s. 7) and 1-year composition (s. 9).
12. **Tolls (Army and Air Force) Act, 1901 (II of 1901)** — military exemptions and the canal
    proviso (s. 3), local-authority vessel tolls (s. 4), Rs. 50 fine (s. 5), compensation (s. 6).

## Cross-statute overlays

* **General Clauses Act, 1897 s. 25 + Pakistan Penal Code s. 63.** Where an offence clause
  expresses no fine ceiling (Arms Act ss. 19–20), `SentenceBand.maxFine = none` and
  `sentenceLawful` additionally demands a caller-supplied `fineNotExcessive = true`; an uncapped
  fine is never accepted silently (`sentenceLawful_uncapped_needs_nonexcessive`).
* **Limitation Act, 1908 ss. 4, 12, 15(2), 29(2); General Clauses Act, 1897 s. 9.** The only
  special limitation on legal proceedings in the twelve instruments is Arms Act s. 33. (Other
  time limits are claim windows, not limitation on proceedings: the 1-year sale-proceeds claim
  under Obstructions in Fairways Act s. 6 and the 2-month surplus claim under Stage-Carriages Act
  s. 11.) Section 33 governs a "proceeding other than a suit", so s. 15(2) (notice exclusion for a
  *suit*) has nothing to act on; s. 4 (court closed on the last day) is modelled as an explicit,
  caller-gated overlay because ss. 4 and 29(2) are framed for a "suit, appeal or application".
  For the same reason, the accrual day is excluded under **General Clauses Act s. 9** ("from"),
  not Limitation Act s. 12(1), and months are reckoned by the corresponding-date rule.
* **Abolition of the Punishment of Whipping Act, 1996.** None of the twelve printed texts
  prescribes whipping, so the 1996 Act has nothing to displace here.

## Conventions

Sentence validation rejects `(0, 0)`; the `both` mode would demand both components (no section
here is conjunctive: every offence is fine-only, "or" without "or both" (Tolls Act s. 6) or
"or … or with both"). None of the twelve texts specifies rigorous or simple imprisonment, so
every band records `description := .unstated`, modelled as admitting either description.
Day, hour and working-day clocks are inclusive `trigger ≤ action ≤ trigger + limit` windows on
whole-unit counters supplied by the caller (working-day counters must already exclude
non-working days). Where a text says "from" a day, that day is excluded (General Clauses Act
s. 9, `gcaS9Text`; for Acts older than 1868 it is applied as the general rule of construction);
"clear" days and periods "between" two days exclude both end days (`clearDaysBefore`).
Calendar-month and year clocks use validated Gregorian `Date`s and the
corresponding-date rule clamped to month end. Distances are whole yards (1 mile = 1,760 yards)
or whole metres.

## Primary-source findings (anomalies, gaps, and divergences from the task brief)

* **Motor Vehicles Act, 1939:** the official PDF prints only Chapters VII, VIII and s. 125; it
  records that Chapters I–VI were repealed in West Pakistan by the Provincial Motor Vehicles
  Ordinance, 1965. It therefore contains **no licensing ages, learner, renewal or
  disqualification clocks**; none is modelled. Section 106(2) still points to "the report
  required by section 89", a section not printed in this edition. Printer's slips: s. 95(1)(b)
  "insurers the person" (for "insures"), s. 96(2)(a) "surrounded to the insurer" (for
  "surrendered"). The s. 95(2)(c) "any other class" (private) vehicle must be covered for the
  full liability incurred, while goods and passenger vehicles are capped at Rs. 20,000.
* **Civil Aviation Ordinance, 1960:** s. 5(2)(v) reads "issued elsewhere than in Bangladesh";
  s. 6B cross-refers to "clauses (a) and (g)" of s. 6(3) (apparently meaning (a) to (g)) and
  reads "nay direction"; s. 6D opens without a "(1)" although it has a "(2)"; s. 18 reads
  "wind, whether and all the circumstances"; s. 7 (accident investigation) is repealed by the
  Pakistan Air Safety Investigation Act, 2023, so no accident-investigation clock is modelled.
  The Ordinance fixes no licensing age or airworthiness number; those are left to rules. Further
  slips: s. 6 opens "— 1)" (missing bracket); s. 6A(1) reads "safety or aircraft operations" and
  "as may specified", and s. 6A(1)(b) and (3) read "height or any building" (for "of").
* **Arms Act, 1878:** s. 19's heading still lists "sections 5, 6, 10, 13 to 17" though ss. 10
  and 13–16 and clauses (b), (d)–(f), (i) are omitted; **s. 22 and s. 29 are omitted** (no
  sanction clock survives); s. 18(a) still names the "District Coordination Officer"; s. 17(b)
  refers to Act XXXI of 1860, which the Act's own (repealed) s. 3 repealed. A footnote records
  repeal in West Pakistan, save certain provisions, by W.P. Ordinance XX of 1965.
* **Railways Order, 1962:** no quorum is prescribed for the Railway Board. Art. 3(3)'s
  "re-appointment for two further years" is modelled as one re-appointment of two years.
  Art. 4(4) gives the Board the decision on new / closed lines while Art. 5(c)(ii) still
  requires prior Provincial Government approval, and Art. 4(1) still speaks of "a Board in a
  Province". Rules of Business Schedule V-A item 14 still lists the appointment of "the Chairman,
  General Manager and Members" under "Article 3(1) and (4)" although, after Act VIII of 2026,
  the Chairperson and the Senior General Manager are *ex officio* and only the three independent
  members are appointed by the Prime Minister (Art. 3(2)(b)).
* **Railways (Transport of Goods) Act, 1947:** in force from 25 March 1947 "for thirty-one
  years only" (Act 46 of 1973), i.e. until 24 March 1978 on the face of the printed text; it
  contains **no penalty provision** at all. Schedule items 8 and 14 have no printed condition
  (the third column is blank, with no "Nil."; the 17 "Nil." entries cover items 3–5, 7, 9–13
  and 15–22); both are treated alike as `.notPrinted`. Items 11 and 16 read "manners" and
  "coconuts ad ground nuts"; item 22(11) reads "100 Chrome Ore"; s. 2(2) still mentions an
  "Acceding State".
* **Stage-Carriages Act, 1861:** fixes **no limitation period** and no passenger number (the
  licence fixes it, s. 3). Section 6 refers to "particulars specified in section 3". Title
  footnote 2 (p. 3) records: "This Act has been repealed to the extent of Islamabad Capital
  Territory, see Ordinance: No. 27 of 1981, s. 4 and 3rd sch."; `stageActApplies` therefore
  returns `false` in ICT and for carriages exempted under s. 23.
* **Hackney-carriage Act, 1879:** s. 3 reads "in the the Punjab or the District of Sylhet in
  East Pakistan"; a footnote cites "General Clauses Act, 1891 (10 of 1897)". Title footnote 1
  (p. 2) likewise records repeal "to the extent of Islamabad Capital Territory" by Ordinance
  XXVII of 1981, s. 4 and 3rd Sch.
* **Obstructions in Fairways Act, 1881:** s. 2 reads "timber of other thing".
* **Dangerous Cargoes Act, 1953:** the brief's "Commander-in-Chief" was replaced by "Chief of
  the Naval Staff" (Act XLIII of 1974); s. 6(a) reads "safety or vessels".
* **Tolls (Army and Air Force) Act, 1901:** s. 4(2) has an unbalanced bracket
  "the 2 Federal Government]]"; s. 3(h) reads "carriages and horses belong to" (for
  "belonging"). Section 3(a) names only the Army, the Air Force and Irregular Corps, so Navy
  personnel get no exemption under it (`TollUser.navyMember`).
* **Rules of Business, 1973:** r. 2(1)(xv) "shall having"; Schedule V-A item 4
  "imprisonment of death"; the contents call Schedule V-A "Schedule 5A".
-/

namespace Statutes.TransportArmsAndCivicRegulation

open Statutes

private def robPdf : String :=
  "pdfs/administratorcbfbe0b7ea25fbbcf8b10e53b794b6a5-e9fdca0f6d2b.pdf"

private def mvaPdf : String :=
  "pdfs/administrator3be2bbbbc7621df62a783ab22a9a81fd-3091d35d2265.pdf"

private def caoPdf : String :=
  "pdfs/administratorb60fe60d8c74ce862aafd15e48a035af-2dc5cb2589b5.pdf"

private def armsPdf : String :=
  "pdfs/administrator95dda114739682aed8b784a819634050-c6706c6c3fd9.pdf"

private def rlyoPdf : String :=
  "pdfs/administrator9e9e8b54e59a07c23a231cce62c9bc97-e36b58a2d035.pdf"

private def rtgPdf : String :=
  "pdfs/administrator96adf8fa0f924275586ee1a77b062568-972a0cc212cb.pdf"

private def stagePdf : String :=
  "pdfs/administratorbb98c6a045200104d017480f99031251-b939f381cc9d.pdf"

private def hackPdf : String :=
  "pdfs/administrator5d6b74fcde759f340d6d706574476e01-9433ec2d32bb.pdf"

private def fairPdf : String :=
  "pdfs/administratoraa71b2d6c7283e25f47c4f51796523e1-98f0e38bc678.pdf"

private def dcPdf : String :=
  "pdfs/administrator95a0bab5f0250b1437cafcb6508cc415-676e0eff77d2.pdf"

private def tollPdf : String :=
  "pdfs/administratorb1a231a9ecd9e3713ac761743c6a6986-343adbfdd62e.pdf"

private def tollArmyPdf : String :=
  "pdfs/administrator41dfd979f8bb1b89882ff6f34a5c5b3a-17bb06dca985.pdf"

/-- Overlay sources: Pakistan Penal Code, Limitation Act, 1908, General Clauses Act, 1897. -/
private def ppcPdf : String :=
  "pdfs/administratord5622ea3f15bfa00b17d2cf7770a8434-2e8ffbdbe21c.pdf"

private def limPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

private def gcaPdf : String :=
  "pdfs/administratore8a332cad1093952d0ecb86288b38c75-ded5b433181b.pdf"

/-! ## 0. Shared zero-axiom primitives (modelling infrastructure, not statutory rules) -/

/-- Left conjunct of a true Boolean `&&`. -/
private theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

/-- Right conjunct of a true Boolean `&&`. -/
private theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

/-- Both conjuncts true make `&&` true. -/
private theorem z_and_intro {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

/-- `a && false = false`. -/
private theorem z_and_false_right (a : Bool) : (a && false) = false := by
  cases a <;> rfl

/-- Three-way disjunction of `&& false` terms is false. -/
private theorem z_or3_false (a b : Bool) :
    ((a && false) || (b && false) || (a && false)) = false := by
  cases a <;> cases b <;> rfl

/-- `a ≤ a + b`, by induction (axiom-free). -/
private theorem z_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans ih (Nat.le_succ (a + b))

/-- Inclusive clock: an act at `action` is timely after a trigger at `trigger` under a
`limit`-unit clock iff `trigger ≤ action ≤ trigger + limit`. -/
def withinWindow (trigger action limit : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + limit)

/-- An act strictly before its trigger is never timely. -/
theorem withinWindow_before_trigger {t a limit : Nat} (hlt : a < t) :
    withinWindow t a limit = false := by
  show (decide (t ≤ a) && decide (a ≤ t + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- `trigger + limit` is the last timely unit and `trigger + limit + 1` is late. -/
theorem withinWindow_boundary (t limit : Nat) :
    withinWindow t (t + limit) limit = true ∧
    withinWindow t (t + limit + 1) limit = false := by
  refine ⟨z_and_intro (decide_eq_true (z_le_add_right t limit))
            (decide_eq_true (Nat.le_refl (t + limit))), ?_⟩
  show (decide (t ≤ t + limit + 1) && decide (t + limit + 1 ≤ t + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (t + limit))), z_and_false_right]

/-- Acting earlier (but not before the trigger) preserves timeliness. -/
theorem withinWindow_earlier {t a₁ a₂ limit : Nat} (ht : t ≤ a₁) (hle : a₁ ≤ a₂)
    (h : withinWindow t a₂ limit = true) : withinWindow t a₁ limit = true :=
  z_and_intro (decide_eq_true ht)
    (decide_eq_true (Nat.le_trans hle (of_decide_eq_true (z_and_right h))))

/-- Minimum lead: `action` is at least `gap` units after `trigger` (`trigger + gap ≤ action`). -/
def atLeastAfter (trigger action gap : Nat) : Bool :=
  decide (trigger + gap ≤ action)

/-- `trigger + gap` meets a minimum lead; `trigger + gap` is also the earliest unit that does,
stated here as: one unit fewer (when `gap > 0`) fails. -/
theorem atLeastAfter_boundary (t g : Nat) (hg : 0 < g) :
    atLeastAfter t (t + g) g = true ∧ atLeastAfter t (t + g - 1) g = false := by
  refine ⟨decide_eq_true (Nat.le_refl (t + g)), ?_⟩
  apply decide_eq_false
  intro hle
  have hpos : 0 < t + g := Nat.lt_of_lt_of_le hg (Nat.le_add_left g t)
  have hlt : t + g - 1 < t + g := Nat.sub_lt hpos Nat.zero_lt_one
  exact Nat.lt_irrefl (t + g) (Nat.lt_of_le_of_lt hle hlt)

/-- "`clear` clear days": at least `clear` whole days lie strictly between the day of receipt
and the day of the event (both terminal days excluded), i.e. `receipt + clear + 1 ≤ event`. -/
def clearDaysBefore (receiptDay eventDay clear : Nat) : Bool :=
  decide (receiptDay + clear + 1 ≤ eventDay)

/-- Clear-day boundary: receipt `clear + 1` days ahead complies; `clear` days ahead (which
leaves only `clear - 1` intervening days) does not. -/
theorem clearDaysBefore_boundary (r c : Nat) :
    clearDaysBefore r (r + c + 1) c = true ∧ clearDaysBefore r (r + c) c = false := by
  refine ⟨decide_eq_true (Nat.le_refl (r + c + 1)), ?_⟩
  exact decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (r + c)))

/-! ### Gregorian dates (validated) for calendar-month and calendar-year clocks -/

structure Date where
  y : Nat
  m : Nat
  d : Nat
  deriving Repr

def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 => 31 | 2 => if isLeapYear y then 29 else 28 | 3 => 31 | 4 => 30 | 5 => 31 | 6 => 30
  | 7 => 31 | 8 => 31 | 9 => 30 | 10 => 31 | 11 => 30 | 12 => 31 | _ => 0

/-- A real calendar date: month `1..12`, day `1..daysInMonth`. -/
def Date.valid (x : Date) : Bool :=
  decide (1 ≤ x.m) && decide (x.m ≤ 12) && decide (1 ≤ x.d) && decide (x.d ≤ daysInMonth x.y x.m)

/-- Order key; for valid dates `key` order is chronological order. -/
def Date.key (x : Date) : Nat := x.y * 10000 + x.m * 100 + x.d

def Date.le (a b : Date) : Bool := decide (a.key ≤ b.key)

def Date.lt (a b : Date) : Bool := decide (a.key < b.key)

/-- Corresponding date `k` calendar months later, clamped to the last day of a shorter month
(e.g. 31 January + 1 month = 28/29 February). -/
def Date.addMonths (x : Date) (k : Nat) : Date :=
  let total := x.m - 1 + k
  let ny := x.y + total / 12
  let nm := total % 12 + 1
  { y := ny, m := nm, d := min x.d (daysInMonth ny nm) }

/-- Calendar sanity: 29 February exists in 2024 and 2000 but not in 1977 or 1900; a corresponding
date from 31 January clamps to the end of February. -/
theorem date_calendar_checks :
    (Date.valid ⟨2024, 2, 29⟩ = true) ∧ (Date.valid ⟨2000, 2, 29⟩ = true) ∧
    (Date.valid ⟨1977, 2, 29⟩ = false) ∧ (Date.valid ⟨1900, 2, 29⟩ = false) ∧
    ((Date.addMonths ⟨2024, 1, 31⟩ 1).key = 20240229) ∧
    ((Date.addMonths ⟨2023, 1, 31⟩ 1).key = 20230228) ∧
    ((Date.addMonths ⟨2023, 11, 30⟩ 3).key = 20240229) := by
  decide +kernel

/-! ### Sentencing bands -/

inductive ImprisonmentKind where
  | simple
  | rigorous
  deriving Repr

/-- Description of imprisonment the section allows. `unstated`: the section says only
"imprisonment"; modelled as admitting either description (the section itself is silent). -/
inductive PrisonDescription where
  | eitherDescription
  | simpleOnly
  | rigorousOnly
  | unstated
  deriving Repr

/-- How imprisonment and fine combine.
* `both`: conjunctive "imprisonment and fine" (mandatory fine).
* `eitherOrBoth`: "imprisonment … or fine … or both".
* `eitherOnly`: "imprisonment … or fine" with no "or both" (Tolls Act, 1851 s. 6).
* `fineOnly`, `imprisonmentOnly`. -/
inductive SentenceMode where
  | both
  | eitherOrBoth
  | eitherOnly
  | fineOnly
  | imprisonmentOnly
  deriving Repr

inductive TermUnit where
  | months
  | years
  deriving Repr

/-- Maximum term in `unit`; `maxFine = none` means the section expresses no ceiling
(PPC s. 63 via General Clauses Act s. 25: unlimited but not excessive). -/
structure SentenceBand where
  unit        : TermUnit
  maxTerm     : Nat
  maxFine     : Option Nat
  description : PrisonDescription
  mode        : SentenceMode
  deriving Repr

def kindOk (d : PrisonDescription) (k : ImprisonmentKind) : Bool :=
  match d, k with
  | .simpleOnly, .rigorous => false
  | .rigorousOnly, .simple => false
  | _, _ => true

def termOk (b : SentenceBand) (term : Nat) (k : ImprisonmentKind) : Bool :=
  decide (0 < term) && decide (term ≤ b.maxTerm) && kindOk b.description k

/-- A positive fine within the expressed ceiling; with no expressed ceiling, the caller's
judgement that the fine is not excessive (PPC s. 63) is required. -/
def fineOk (b : SentenceBand) (fine : Nat) (fineNotExcessive : Bool) : Bool :=
  decide (0 < fine) &&
    match b.maxFine with
    | none => fineNotExcessive
    | some cap => decide (fine ≤ cap)

/-- Whether a concrete sentence (`term` in `b.unit`, `kind`, `fine` in rupees) is within `b`.
A `0` component means that component is not imposed. -/
def sentenceLawful (b : SentenceBand) (term : Nat) (k : ImprisonmentKind) (fine : Nat)
    (fineNotExcessive : Bool) : Bool :=
  match b.mode with
  | .both => termOk b term k && fineOk b fine fineNotExcessive
  | .eitherOrBoth =>
      (termOk b term k && decide (fine = 0)) ||
      (decide (term = 0) && fineOk b fine fineNotExcessive) ||
      (termOk b term k && fineOk b fine fineNotExcessive)
  | .eitherOnly =>
      (termOk b term k && decide (fine = 0)) ||
      (decide (term = 0) && fineOk b fine fineNotExcessive)
  | .fineOnly => decide (term = 0) && fineOk b fine fineNotExcessive
  | .imprisonmentOnly => termOk b term k && decide (fine = 0)

/-- **No zero sentence:** for every band, the empty sentence (no imprisonment, no fine) is
rejected. -/
theorem sentenceLawful_rejects_zero (b : SentenceBand) (k : ImprisonmentKind) (e : Bool) :
    sentenceLawful b 0 k 0 e = false := by
  obtain ⟨u, t, f, d, m⟩ := b
  cases m <;> rfl

/-- **Conjunctive bands:** in `both` mode, omitting the fine or omitting the imprisonment is
rejected. -/
theorem sentenceLawful_both_requires_both (b : SentenceBand) (hm : b.mode = .both)
    (t f : Nat) (k : ImprisonmentKind) (e : Bool) :
    sentenceLawful b t k 0 e = false ∧ sentenceLawful b 0 k f e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hm
  exact ⟨by show (termOk _ t k && fineOk _ 0 e) = false; exact z_and_false_right _, rfl⟩

/-- **Fine-only bands** never admit a positive term of imprisonment. -/
theorem sentenceLawful_fineOnly_no_prison (b : SentenceBand) (hm : b.mode = .fineOnly)
    {t : Nat} (ht : 0 < t) (k : ImprisonmentKind) (f : Nat) (e : Bool) :
    sentenceLawful b t k f e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hm
  show (decide (t = 0) && fineOk _ f e) = false
  rw [decide_eq_false (fun h : t = 0 => Nat.lt_irrefl 0 (h ▸ ht))]
  rfl

/-- **"Or" without "or both"** (`eitherOnly`): a positive term combined with a positive fine is
rejected. -/
theorem sentenceLawful_eitherOnly_exclusive (b : SentenceBand) (hm : b.mode = .eitherOnly)
    {t f : Nat} (ht : 0 < t) (hf : 0 < f) (k : ImprisonmentKind) (e : Bool) :
    sentenceLawful b t k f e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hm
  show ((termOk _ t k && decide (f = 0)) || (decide (t = 0) && fineOk _ f e)) = false
  rw [decide_eq_false (fun h : f = 0 => Nat.lt_irrefl 0 (h ▸ hf)),
    decide_eq_false (fun h : t = 0 => Nat.lt_irrefl 0 (h ▸ ht)), z_and_false_right]
  rfl

/-- **PPC s. 63 overlay:** where the band expresses no fine ceiling, no sentence that includes a
positive fine is accepted unless the fine is judged not excessive. -/
theorem sentenceLawful_uncapped_needs_nonexcessive (b : SentenceBand) (hcap : b.maxFine = none)
    (t : Nat) (k : ImprisonmentKind) {f : Nat} (hf : 0 < f) :
    sentenceLawful b t k f false = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hcap
  have hfine : fineOk ⟨u, mt, none, d, m⟩ f false = false := by
    show (decide (0 < f) && false) = false
    exact z_and_false_right _
  have hf0 : decide (f = 0) = false :=
    decide_eq_false (fun h : f = 0 => Nat.lt_irrefl 0 (h ▸ hf))
  cases m with
  | both =>
    show (termOk _ t k && fineOk _ f false) = false
    rw [hfine]; exact z_and_false_right _
  | eitherOrBoth =>
    show ((termOk _ t k && decide (f = 0)) || (decide (t = 0) && fineOk _ f false) ||
      (termOk _ t k && fineOk _ f false)) = false
    rw [hfine, hf0]
    exact z_or3_false _ _
  | eitherOnly =>
    show ((termOk _ t k && decide (f = 0)) || (decide (t = 0) && fineOk _ f false)) = false
    rw [hfine, hf0, z_and_false_right, z_and_false_right]; rfl
  | fineOnly =>
    show (decide (t = 0) && fineOk _ f false) = false
    rw [hfine]; exact z_and_false_right _
  | imprisonmentOnly =>
    show (termOk _ t k && decide (f = 0)) = false
    rw [hf0]; exact z_and_false_right _

/-- **PPC s. 63 overlay (converse):** in an "or … or both" band with no expressed ceiling, a
fine-only sentence of any positive amount judged not excessive is accepted. -/
theorem sentenceLawful_uncapped_fine_only_ok (b : SentenceBand) (hcap : b.maxFine = none)
    (hm : b.mode = .eitherOrBoth) (k : ImprisonmentKind) {f : Nat} (hf : 0 < f) :
    sentenceLawful b 0 k f true = true := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hcap
  cases hm
  have hfine : fineOk ⟨u, mt, none, d, .eitherOrBoth⟩ f true = true := by
    show (decide (0 < f) && true) = true
    rw [decide_eq_true hf]
    rfl
  show ((termOk _ 0 k && decide (f = 0)) || (decide (0 = 0) && fineOk _ f true) ||
    (termOk _ 0 k && fineOk _ f true)) = true
  rw [hfine]
  rfl

/-! ### Overlay texts: PPC s. 63, General Clauses Act s. 25, Limitation Act ss. 4, 12, 15(2), 29(2) -/

def ppcS63Text : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (Act XLV of 1860)"
    citation := "Section 63"
    pdfFile := ppcPdf
    pdfPage := 41
    verbatim := "63. Amount of fine. Where no sum is expressed to which a fine may extend, the amount of fine to which the offender is liable is unlimited, but shall not be excessive." }

def gcaS25Text : StatutoryText :=
  { act := "General Clauses Act, 1897 (X of 1897)"
    citation := "Section 25"
    pdfFile := gcaPdf
    pdfPage := 22
    verbatim := "25. Recovery of fines. Sections 63 to 70 of the Pakistan Penal Code and the | provisions of the Code of Criminal Procedure for the time being in force in relation to the issue and the execution of warrants for the levy of fines shall apply to all fines imposed under any Act Regulation, rule or bye-law unless the Act, Regulation, rule or bye-law contains an express provision to the" }

/-- The s. 63 overlay as a predicate on an uncapped fine (the PPC s. 63 / GCA s. 25 rule): the
fine must be positive and judged not excessive; there is no numeric ceiling. -/
def uncappedFineLawful (fine : Nat) (fineNotExcessive : Bool) : Bool :=
  decide (0 < fine) && fineNotExcessive

/-- An uncapped fine judged excessive is unlawful however small; one judged not excessive is
lawful however large. -/
theorem uncappedFine_turns_on_excessiveness (f : Nat) (hf : 0 < f) :
    uncappedFineLawful f false = false ∧ uncappedFineLawful f true = true :=
  ⟨z_and_false_right _, z_and_intro (decide_eq_true hf) rfl⟩

def limS4Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 4"
    pdfFile := limPdf
    pdfPage := 4
    verbatim := "4. Where Court is closed when period expires. Where the period of limitation prescribed for any suit, appeal or application expires on a day when the Court is closed, the suit, appeal or application may be instituted, preferred or made on the day that the Court re-opens." }

def limS12Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 12(1)–(2)"
    pdfFile := limPdf
    pdfPage := 7
    verbatim := "12. Exclusion of time in legal proceedings. (1) In computing the period of limitation prescribed for any suit, appeal or application, the day from which such period is to be reckoned shall be excluded. (2) In computing the period of limitation prescribed for an appeal, an application for leave to appeal and an application for a review of judgment, the day on which the judgment complained of was pronounced, and the time requisite for obtaining a copy of the decree, sentence or order appealed from or sought to be reviewed, shall be excluded." }

def limS15Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 15(2)"
    pdfFile := limPdf
    pdfPage := 8
    verbatim := "(2) In computing the period of limitation prescribed for any suit of which notice has been given in accordance with the requirements of any enactment for the time being in force, the period of such notice shall be excluded." }

def limS29Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 29(2)"
    pdfFile := limPdf
    pdfPage := 13
    verbatim := "(2) Where any special or local law prescribes for any suit, appeal or application a period of limitation different from the period prescribed therefor by the first schedule, the provisions of section 3 shall apply, as if such period were prescribed therefor in that schedule, and for the purpose of determining any period of limitation prescribed for any suit, appeal or application by any special or local law (a) the provisions contained in section 4, sections 9 to 18, and section 22 shall apply only in so far as, and to the extent to which, they are not expressly excluded by such special or local law; and (b) the remaining provisions of this Act shall not apply." }

/-- Kind of proceeding, for the Limitation Act overlays. -/
inductive ProceedingKind where
  | suit
  | appeal
  | application
  | otherProceeding
  deriving Repr

/-- Limitation Act s. 15(2): the statutory notice period is excluded only for a **suit**. -/
def limS15NoticeExcluded : ProceedingKind → Bool
  | .suit => true
  | _ => false

/-- Limitation Act ss. 4 and 29(2)(a): the court-closure rule reaches a suit, appeal or
application, not any other proceeding. -/
def limS4Reaches : ProceedingKind → Bool
  | .otherProceeding => false
  | _ => true

/-- s. 15(2) excludes notice only for suits; s. 4 reaches suits, appeals and applications but not
other proceedings. -/
theorem limitation_overlay_reach :
    limS15NoticeExcluded .suit = true ∧ limS15NoticeExcluded .application = false ∧
    limS15NoticeExcluded .otherProceeding = false ∧
    limS4Reaches .application = true ∧ limS4Reaches .otherProceeding = false := by
  decide +kernel

/-! ## 1. Rules of Business, 1973 -/

def robR8Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 8(1A)"
    pdfFile := robPdf
    pdfPage := 9
    verbatim := "(1A) The Division should normally furnish its views to the referring Division within three working days of the receipt of reference. If more time is required because of the complicated nature of the case, the referring Division should invariably be informed of the position by the end of three working days indicating, simultaneously, the time by which the reply would be sent." }

/-- Rule 8(1A): on a working-day counter (non-working days already excluded by the caller), the
consulted Division complies if it either replies, or (where more time is needed) sends an
interim intimation stating the reply date, within three working days of receipt. The rule says
"should normally", so this is the normal standard, not an absolute bar. -/
def robR8ReplyCompliant (receiptWD : Nat) (replyWD : Option Nat) (interimWD : Option Nat) : Bool :=
  (match replyWD with | some r => withinWindow receiptWD r 3 | none => false) ||
  (match interimWD with | some i => withinWindow receiptWD i 3 | none => false)

/-- Rule 8(1A): a reply on working day `receipt + 3` complies; one on `receipt + 4` with no
timely interim intimation does not; an interim intimation on `receipt + 3` saves a later reply. -/
theorem robR8_three_working_days :
    robR8ReplyCompliant 10 (some 13) none = true ∧
    robR8ReplyCompliant 10 (some 14) none = false ∧
    robR8ReplyCompliant 10 (some 20) (some 13) = true ∧
    robR8ReplyCompliant 10 (some 20) (some 14) = false := by
  decide +kernel

def robR9Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 9(4), (7)"
    pdfFile := robPdf
    pdfPage := 10
    verbatim := "(4) The Cabinet Secretary, at least once in a quarter, shall present before the Cabinet a resume of the decisions and recommendations made by Secretaries' Committee on various issues. | (7) The Secretaries’ Committee shall meet at least once a month unless there are no items for discussion." }

/-- Rule 9(7): the Secretaries' Committee must meet in a calendar month unless that month has no
items for discussion. Rule 9(4): at least one resume to the Cabinet per quarter. -/
def robR9CadenceMet (meetingsInMonth itemsPending resumesInQuarter : Nat) : Bool :=
  (decide (itemsPending = 0) || decide (1 ≤ meetingsInMonth)) && decide (1 ≤ resumesInQuarter)

/-- Rule 9: a month with pending items and no meeting breaches r. 9(7); a month with no items
needs no meeting; a quarter without a resume breaches r. 9(4). -/
theorem robR9_cadence :
    robR9CadenceMet 0 3 1 = false ∧ robR9CadenceMet 0 0 1 = true ∧
    robR9CadenceMet 1 3 1 = true ∧ robR9CadenceMet 1 3 0 = false := by
  decide +kernel

def robR12Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 12(2)"
    pdfFile := robPdf
    pdfPage := 12
    verbatim := "(2) No proposal to which the previous concurrence of the Finance Division is required shall, so long as concurrence is refused, be proceeded with. If a Minister cannot reach agreement with the Minister for Finance and desires to press the proposal, he shall submit it to the Prime Minister or, if the Prime Minister so desires to the Cabinet. Formal orders shall not issue until the Finance Division has given its scrutiny to the details of the proposal, where no such details have been supplied with the proposal." }

/-- Rule 12(2): a proposal needing Finance concurrence proceeds only if concurrence is given or,
where the Minister presses it after disagreement, the Prime Minister (or Cabinet) decides it. -/
def robR12MayProceed (needsConcurrence financeConcurred pmOrCabinetOverride : Bool) : Bool :=
  !needsConcurrence || financeConcurred || pmOrCabinetOverride

/-- Rule 12(2), last sentence: even once the proposal may proceed, **formal orders** on a proposal
needing Finance concurrence may not issue until the Finance Division has scrutinised its details,
unless those details were supplied with the proposal. -/
def robR12FormalOrdersMayIssue (needsConcurrence financeConcurred pmOrCabinetOverride
    detailsSuppliedWithProposal financeDivisionScrutinyCompletedForFormalOrders : Bool) : Bool :=
  robR12MayProceed needsConcurrence financeConcurred pmOrCabinetOverride &&
    (!needsConcurrence || detailsSuppliedWithProposal ||
      financeDivisionScrutinyCompletedForFormalOrders)

/-- Rule 12(2): while concurrence is refused and no Prime Minister / Cabinet decision exists, the
proposal cannot proceed. -/
theorem robR12_refusal_blocks : robR12MayProceed true false false = false := rfl

/-- Rule 12(2): after a Prime Minister override, formal orders on a proposal sent without details
still wait for Finance Division scrutiny; with scrutiny, or with details supplied, they may issue. -/
theorem robR12_formal_orders_need_scrutiny :
    robR12FormalOrdersMayIssue true false true false false = false ∧
    robR12FormalOrdersMayIssue true false true false true = true ∧
    robR12FormalOrdersMayIssue true false true true false = true ∧
    robR12FormalOrdersMayIssue true false false true true = false := by
  decide +kernel

def robR14Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 14(1)(c)"
    pdfFile := robPdf
    pdfPage := 12
    verbatim := "(c) before the issue of or authorization of the issue of an order, rule, regulation, by-law, notification, etc. in exercise of statutory powers;" }

/-- Rule 14(1)(c): an instrument issued under statutory powers needs prior Law and Justice
Division consultation. -/
def robR14IssueLawful (underStatutoryPower lawDivisionConsulted : Bool) : Bool :=
  !underStatutoryPower || lawDivisionConsulted

/-- Rule 14(1)(c): a statutory instrument issued without Law and Justice Division consultation fails; with it, it passes. -/
theorem robR14_requires_law_division :
    robR14IssueLawful true false = false ∧ robR14IssueLawful true true = true := by
  decide +kernel

def robR15Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 15(1)(g)–(h)"
    pdfFile := robPdf
    pdfPage := 14
    verbatim := "(g) cases enumerated in Schedule V-A; and (h) cases involving sanction for the prosecution of the holder of a post referred to in Schedule V-A." }

/-- Service ladder used for Schedule V-A item 2 (equivalent ranks across the three Services:
Captain (Navy) = Colonel (Army) = Group Captain (Air Force) = level 6; Lieutenant General
and equivalents = level 9). -/
inductive ServiceRank where
  | major | ltColonel | colonel | brigadier | majorGeneral | lieutenantGeneral | general
  deriving Repr

def ServiceRank.level : ServiceRank → Nat
  | .major => 4 | .ltColonel => 5 | .colonel => 6 | .brigadier => 7 | .majorGeneral => 8
  | .lieutenantGeneral => 9 | .general => 10

def robSchVAItem2Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Schedule V-A, item 2"
    pdfFile := robPdf
    pdfPage := 80
    verbatim := "2. Appointment of, and above the rank of, Captain in the Navy, Colonel in the Army and Group Captain in the air Force, except Chairman, Joint Chiefs of Staff Committee, and the Chiefs of the Army Staff, Naval Staff and Air Staff. | Provided the appointment of, and above the rank of, Lieutenant General in the Army and equivalent ranks in the other Defence Services will be made by the Prime Minister in consultation with the President." }

/-- Schedule V-A item 2 (via r. 15(1)(g)): a Service appointment goes to the Prime Minister for
orders iff it is of or above Colonel-equivalent and is not one of the four top appointments
(those are in Schedule V-B item 12A). -/
def robVAItem2PMOrders (r : ServiceRank) (isCJCSCOrServiceChief : Bool) : Bool :=
  decide (6 ≤ r.level) && !isCJCSCOrServiceChief

/-- Colonel-equivalent is the threshold; a Lieutenant-Colonel is below it; a Service Chief
appointment is excluded. -/
theorem robVAItem2_threshold :
    robVAItem2PMOrders .colonel false = true ∧ robVAItem2PMOrders .ltColonel false = false ∧
    robVAItem2PMOrders .general true = false := by
  decide +kernel

/-- Schedule V-A item 2 proviso: an item-2 appointment of, or above, Lieutenant General (or the
equivalent in the other Services) is made by the Prime Minister **in consultation with the
President**. -/
def robVAItem2PresidentConsulted (r : ServiceRank) (isCJCSCOrServiceChief : Bool) : Bool :=
  robVAItem2PMOrders r isCJCSCOrServiceChief && decide (9 ≤ r.level)

/-- Schedule V-A item 2 proviso: a Lieutenant-General appointment needs consultation with the
President; a Major-General appointment (still a Prime Minister matter) does not. -/
theorem robVAItem2_proviso_president :
    robVAItem2PresidentConsulted .lieutenantGeneral false = true ∧
    robVAItem2PresidentConsulted .general false = true ∧
    robVAItem2PresidentConsulted .majorGeneral false = false ∧
    robVAItem2PMOrders .majorGeneral false = true := by
  decide +kernel

def robSchVAItem12Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Schedule V-A, item 12"
    pdfFile := robPdf
    pdfPage := 81
    verbatim := "12. Prosecution of an officer BPS-17 to 22 and heads of autonomous and semi autonomous bodies under the Federal Government in M-1 or equivalent grade and Provincial Chief Secretaries." }

/-- Schedule V-A item 12 read with r. 15(1)(h): sanction to prosecute an officer in BPS 17–22
(inclusive) needs the Prime Minister's orders. -/
def robVAProsecutionToPM (bps : Nat) : Bool := decide (17 ≤ bps) && decide (bps ≤ 22)

/-- Schedule V-A item 12: BPS-17 and BPS-22 are inside the band; BPS-16 and BPS-23 are outside it. -/
theorem robVAItem12_band :
    robVAProsecutionToPM 16 = false ∧ robVAProsecutionToPM 17 = true ∧
    robVAProsecutionToPM 22 = true ∧ robVAProsecutionToPM 23 = false := by
  decide +kernel

def robSchVAItem18Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Schedule V-A, item 18(a)–(b)"
    pdfFile := robPdf
    pdfPage := 81
    verbatim := "(a) Secretaries to the Government of Pakistan and Officers in the Federal Secretariat down to the rank of Joint Secretary. (b) All Heads of Departments holding posts in BPS-20 and above or equivalent under the Federal Government." }

/-- Schedule V-A item 18(b): appointment of a Head of Department in BPS-20 or above. -/
def robVAHeadOfDeptToPM (bps : Nat) : Bool := decide (20 ≤ bps)

/-- Schedule V-A item 18(b): BPS-20 is the threshold; BPS-19 is below it. -/
theorem robVAItem18_threshold :
    robVAHeadOfDeptToPM 19 = false ∧ robVAHeadOfDeptToPM 20 = true := by
  decide +kernel

def robR18SummaryText : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 18(3)"
    pdfFile := robPdf
    pdfPage := 17
    verbatim := "(3) The summary shall be self-contained as far as possible, not exceeding two printed pages" }

/-- Rule 18(3): a Cabinet summary of at most two printed pages (appendices excluded). -/
def robR18SummaryLengthOk (printedPages : Nat) : Bool :=
  decide (0 < printedPages) && decide (printedPages ≤ 2)

/-- Rule 18(3): a two-page summary complies; a three-page one does not. -/
theorem robR18_two_pages :
    robR18SummaryLengthOk 2 = true ∧ robR18SummaryLengthOk 3 = false := by
  decide +kernel

def robR18AgendaText : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 18(6)"
    pdfFile := robPdf
    pdfPage := 17
    verbatim := "(6) No case for inclusion in the agenda of a meeting of the Cabinet shall be accepted unless it reaches the Cabinet Secretary at least two clear days in advance of the meeting:" }

/-- Rule 18(6) and its proviso: a case is accepted for the agenda if it reaches the Cabinet
Secretary at least two **clear** days before the meeting, or if it is urgent and the Prime
Minister approved its inclusion. -/
def robR18AgendaAccepted (receiptDay meetingDay : Nat) (urgentWithPMApproval : Bool) : Bool :=
  clearDaysBefore receiptDay meetingDay 2 || urgentWithPMApproval

/-- Rule 18(6): received Monday (day 1) for a Thursday (day 4) meeting leaves two clear days
(Tuesday, Wednesday) and is accepted; received Tuesday is too late without PM approval. -/
theorem robR18_two_clear_days :
    robR18AgendaAccepted 1 4 false = true ∧ robR18AgendaAccepted 2 4 false = false ∧
    robR18AgendaAccepted 2 4 true = true := by
  decide +kernel

def robR19Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 19(1)"
    pdfFile := robPdf
    pdfPage := 17
    verbatim := "19. Procedure regarding circulation of Cabinet cases.--(1) When a case is circulated to Cabinet for recording opinion, the Cabinet Secretary shall specify the time by which opinions should be communicated to him. If a Minister does not communicate his opinion by that time, it shall be assumed that he accepts the recommendations contained in the summary." }

/-- A Minister's position on a circulated summary. -/
inductive CirculationOpinion where
  | accepts
  | dissents
  deriving Repr

/-- Rule 19(1): an opinion communicated by the specified time counts as given; silence by that
time (or a late opinion) is deemed acceptance of the summary's recommendations. -/
def robR19EffectiveOpinion (deadline : Nat) (opinion : Option (Nat × CirculationOpinion)) :
    CirculationOpinion :=
  match opinion with
  | some (t, o) => if t ≤ deadline then o else .accepts
  | none => .accepts

def CirculationOpinion.isAccept : CirculationOpinion → Bool
  | .accepts => true
  | .dissents => false

/-- Rule 19(1): a timely dissent stands; a late dissent and silence are both read as acceptance. -/
theorem robR19_deemed_acceptance :
    (robR19EffectiveOpinion 10 (some (10, .dissents))).isAccept = false ∧
    (robR19EffectiveOpinion 10 (some (11, .dissents))).isAccept = true ∧
    (robR19EffectiveOpinion 10 none).isAccept = true := by
  decide +kernel

def robR20Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 20(1), (5)"
    pdfFile := robPdf
    pdfPage := 18
    verbatim := "20. Procedure regarding Cabinet Meetings.-(1) Meeting of the Cabinet to discuss ordinary business shall normally be held once a week, on a day and time to be specified by the Prime Minister. | (5) The Cabinet Secretary shall ordinarily issue to the Ministers, two days in advance of a meeting, a circular showing the cases proposed to be placed on the agenda, together with the summaries relating to such cases. In the case of special meetings, the agenda may be issued less than two days in advance." }

/-- Rule 20(5): the agenda circular for an ordinary meeting issues at least two days before the
meeting ("ordinarily"); for a special meeting a shorter lead is allowed. Note the contrast with
r. 18(6), which counts **clear** days. -/
def robR20CircularOk (issueDay meetingDay : Nat) (specialMeeting : Bool) : Bool :=
  decide (issueDay ≤ meetingDay) && (specialMeeting || atLeastAfter issueDay meetingDay 2)

/-- Rule 20(5): for an ordinary meeting on day 4, a circular on day 2 complies and one on day 3 does not; for a special meeting a same-day circular complies, but never one issued after the meeting. -/
theorem robR20_circular_lead :
    robR20CircularOk 2 4 false = true ∧ robR20CircularOk 3 4 false = false ∧
    robR20CircularOk 4 4 true = true ∧ robR20CircularOk 5 4 true = false := by
  decide +kernel

/-- Rule 18(6) counts clear days while r. 20(5) does not: with the meeting on day 4, a circular
the Cabinet Secretary **issues** on day 2 (two days ahead) satisfies the r. 20(5) lead, but a case
that **reaches** the Cabinet Secretary on day 2 misses the r. 18(6) two-clear-day cut-off (only
day 3 lies between). -/
theorem robR18_vs_R20_day_counting :
    robR20CircularOk 2 4 false = true ∧ robR18AgendaAccepted 2 4 false = false := by
  decide +kernel

def robR20MinutesText : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 20(12), (14)"
    pdfFile := robPdf
    pdfPage := 19
    verbatim := "(12) The Cabinet Secretary shall circulate to the Ministers, and if so desired by the Prime Minister, to the Advisers and Special Assistants to the Prime Minister a copy of the above record for perusal and return within twenty four hours of issue. | (14) If a Minister considers that there has been a mistake or omission in recording the minutes, he shall point it out to the Cabinet Secretary within 24 hours of the issue of the minutes." }

/-- Rule 20(12) and (14) on an hour counter: return of the record, and a correction request,
within 24 hours of issue. -/
def robR20Within24h (issueHour actHour : Nat) : Bool := withinWindow issueHour actHour 24

/-- Rule 20(12), (14): issue at hour 100 — hour 124 is timely, hour 125 is late, and hour 99 (before issue) does not count. -/
theorem robR20_24_hours :
    robR20Within24h 100 124 = true ∧ robR20Within24h 100 125 = false ∧
    robR20Within24h 100 99 = false := by
  decide +kernel

def robR22Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 22(3)"
    pdfFile := robPdf
    pdfPage := 20
    verbatim := "Economic Council except that the summary shall reach the Cabinet Division at least five clear days in advance of the commencement of the meeting." }

/-- Rule 22(3): an NEC summary needs five clear days before the meeting. -/
def robR22NECSummaryTimely (receiptDay meetingDay : Nat) : Bool :=
  clearDaysBefore receiptDay meetingDay 5

/-- Rule 22(3): receipt on day 1 for a day-7 meeting leaves five clear days (days 2–6) and complies; receipt on day 2 leaves four and does not. -/
theorem robR22_five_clear_days :
    robR22NECSummaryTimely 1 7 = true ∧ robR22NECSummaryTimely 2 7 = false := by
  decide +kernel

def robR24Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 24(1)"
    pdfFile := robPdf
    pdfPage := 20
    verbatim := "24. Action on decisions of the Cabinet, National Economic Council or their Committees, etc.--(1) When a case has been decided by the Cabinet or the National Economic Council or their Committees, the Minister-in-Charge shall take prompt action to give effect to the decision." }

/-- Rule 24(1)–(2) duties on a Cabinet / NEC decision: prompt action by the Minister and, by the
Secretary, acknowledgement, transmission, a register and coordination. The rule fixes **no day
count**; "prompt" is left to the caller. -/
def robR24Complied (promptAction acknowledged transmitted registered coordinated : Bool) : Bool :=
  promptAction && acknowledged && transmitted && registered && coordinated

/-- Rule 24: discharging all five duties complies; omitting the register does not. -/
theorem robR24_all_duties :
    robR24Complied true true true true true = true ∧
    robR24Complied true true true false true = false := by
  decide +kernel

def robR25Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 25(3)"
    pdfFile := robPdf
    pdfPage := 22
    verbatim := "(3) Secretary of each Division shall inform the Cabinet Secretary, within sixty days at the end of the financial year under report" }

/-- Rule 25(3), read as "within sixty days after the end of the financial year" (the text says
"at the end"): day counter from the last day of the financial year. -/
def robR25YearBookNoticeTimely (fyEndDay noticeDay : Nat) : Bool :=
  withinWindow fyEndDay noticeDay 60

/-- Rule 25(3): day 60 after the financial year's end is timely; day 61 is late. -/
theorem robR25_sixty_days :
    robR25YearBookNoticeTimely 0 60 = true ∧ robR25YearBookNoticeTimely 0 61 = false := by
  decide +kernel

def robR36Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 36"
    pdfFile := robPdf
    pdfPage := 25
    verbatim := "36. Review of official and non-official business.-- As soon as a notification under sub-rule (3) of rule 32, sub-rule (1) of rule 34, or sub-rule (1) of rule 35 is issued, all Divisions shall undertake a review of official and non-official business intended to be brought before the Assembly, the Senate, both Houses or the joint sitting, as the case may be, and shall promptly forward to the Parliamentary Affairs Division detailed lists of such business, not later than five days before the commencement of the session." }

/-- Rule 36: the business lists reach the Parliamentary Affairs Division after the summoning
notification and not later than five days before the session commences. -/
def robR36ListsTimely (notificationDay forwardDay sessionDay : Nat) : Bool :=
  decide (notificationDay ≤ forwardDay) && atLeastAfter forwardDay sessionDay 5

/-- Rule 36: for a session on day 15, lists forwarded on day 10 comply, on day 11 do not, and lists dated before the summoning notification (day 12) do not count. -/
theorem robR36_five_days :
    robR36ListsTimely 0 10 15 = true ∧ robR36ListsTimely 0 11 15 = false ∧
    robR36ListsTimely 12 10 15 = false := by
  decide +kernel

def robR41Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 41(1), proviso"
    pdfFile := robPdf
    pdfPage := 26
    verbatim := "Provided that simultaneously when a Money Bill including the Finance Bill containing the Annual Budget Statement is presented in the National Assembly, a copy thereof shall be transmitted to the Senate which may, within fourteen days, make recommendations thereon to the National Assembly." }

/-- Rule 41(1) proviso: Senate recommendations on a Money Bill within fourteen days of
transmission. -/
def robR41SenateRecommendationTimely (transmittedDay recommendedDay : Nat) : Bool :=
  withinWindow transmittedDay recommendedDay 14

/-- Rule 41(1) proviso: transmission on day 5 — recommendations on day 19 are timely, on day 20 late. -/
theorem robR41_fourteen_days :
    robR41SenateRecommendationTimely 5 19 = true ∧
    robR41SenateRecommendationTimely 5 20 = false := by
  decide +kernel

def robR42AText : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Rule 42A"
    pdfFile := robPdf
    pdfPage := 27
    verbatim := "42A Reconsideration of Bill by Majlis-e-Shoora (Parliament).− When the President has returned a Bill to the Majlis-e-Shoora (Parliament), it shall be reconsidered by the Majlis-e-Shoora (Parliament) in joint sitting and if it is passed by the votes of the majority of the members of both Houses present and voting, it shall be deemed for the purposes of the Constitution to have been passed by both Houses and shall be presented to the President, and the President shall give his assent within ten days, failing which such assent shall be deemed to have been given." }

/-- Rule 42A majority: more than half of the members present and voting, with the guards
`0 < presentVoting` and `votesFor ≤ presentVoting`. -/
def robR42AMajority (votesFor presentVoting : Nat) : Bool :=
  decide (0 < presentVoting) && decide (votesFor ≤ presentVoting) &&
    decide (presentVoting < 2 * votesFor)

/-- A tie is not a majority; one more vote is; more votes than members voting is impossible. -/
theorem robR42A_majority :
    robR42AMajority 100 200 = false ∧ robR42AMajority 101 200 = true ∧
    robR42AMajority 201 200 = false ∧ robR42AMajority 0 0 = false := by
  decide +kernel

/-- Rule 42A deemed assent on a day counter: assent is given, or deemed once the ten days after
presentation (the day of presentation excluded) have run out, i.e. from day `presented + 11`. -/
def robR42AAssented (presentedDay currentDay : Nat) (assentGiven : Bool) : Bool :=
  assentGiven || decide (presentedDay + 10 < currentDay)

/-- Rule 42A: presentation on day 0 — on day 10 assent is not yet deemed, on day 11 it is; actual assent counts whenever given. -/
theorem robR42A_deemed_assent :
    robR42AAssented 0 10 false = false ∧ robR42AAssented 0 11 false = true ∧
    robR42AAssented 0 3 true = true := by
  decide +kernel

def robSchVBText : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Schedule V-B, item 15A"
    pdfFile := robPdf
    pdfPage := 83
    verbatim := "15A. Directions as to the application of Law to a major aerodrome. Article 252" }

def robSchVB36FText : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Schedule V-B, item 36F"
    pdfFile := robPdf
    pdfPage := 85
    verbatim := "36F. Direction as to the application of a law to major port. Article 252" }

/-- Who issues the order in a case under the Rules. -/
inductive Route where
  | minister
  | primeMinister
  | presidentOnPMAdvice
  | presidentInDiscretion
  deriving Repr

def Route.isPresidentOnAdvice : Route → Bool
  | .presidentOnPMAdvice => true
  | _ => false

/-- Infrastructure reached by an Article 252 direction. -/
inductive Art252Object where
  | majorAerodrome
  | majorPort
  deriving Repr

/-- Schedule V-B items 15A and 36F (r. 15-A(1)): Article 252 directions for a major aerodrome
(Defence Division) or major port (Maritime Affairs Division) need the President's orders on the
Prime Minister's advice. -/
def robArt252Route : Art252Object → Route
  | .majorAerodrome => .presidentOnPMAdvice
  | .majorPort => .presidentOnPMAdvice

/-- Schedule V-B items 15A and 36F: both Article 252 directions go to the President on the Prime Minister's advice. -/
theorem robArt252_routes :
    (robArt252Route .majorAerodrome).isPresidentOnAdvice = true ∧
    (robArt252Route .majorPort).isPresidentOnAdvice = true := by
  decide +kernel

/-! ## 2. Motor Vehicles Act, 1939 (IV of 1939) -/

def mvaScopeText : StatutoryText :=
  { act := "Motor Vehicles Act, 1939 (IV of 1939)"
    citation := "Editorial note before Chapter VII"
    pdfFile := mvaPdf
    pdfPage := 3
    verbatim := "Chapters I to VI have been repealed in its application to the Province of West Pakistan by the Provincial Motor Vehicles Ordinance, 1965 (XIX of 1965) section 122 and 14th Schedule." }

/-- Parts of the Act printed in the official edition: Chapters VII and VIII (and, of Chapter IX,
only s. 125). Chapters I–VI are not printed, so this file models no licensing age or
licence clock. -/
def mvaChapterPrinted (chapter : Nat) : Bool := decide (chapter = 7) || decide (chapter = 8)

/-- Only Chapters VII and VIII are printed; Chapters I, II and VI are not. -/
theorem mva_only_chapters_VII_VIII_printed :
    mvaChapterPrinted 1 = false ∧ mvaChapterPrinted 2 = false ∧ mvaChapterPrinted 6 = false ∧
    mvaChapterPrinted 7 = true ∧ mvaChapterPrinted 8 = true := by
  decide +kernel

def mvaS94Text : StatutoryText :=
  { act := "Motor Vehicles Act, 1939 (IV of 1939)"
    citation := "Section 94(1), Explanation, (2)(i), (iii)"
    pdfFile := mvaPdf
    pdfPage := 5
    verbatim := "94. Necessity for insurance against third party risk.-(1) No person shall use except as a passenger or cause or allow any other person to use a motor vehicle in a public place, unless there is in force in relation to use of the vehicle by that person or that other person, as the case may be, a policy of insurance complying with the requirements of this Chapter. | Explanation.⸻A person driving a motor vehicle merely as a paid employee, while there is in force in relation to the use of the vehicle no such policy as is required by this sub-section, shall not be deemed to act in contravention of the sub-section unless he know or has reason to believe that there is no such policy in force. | (2) Subject to any prescribed conditions, sub-section (1) shall not apply to any vehicle owned by any of the following authorities, namely:⸻ (i) the Federal Government; | (iii) any Provincial Government;" }

/-- Owner categories relevant to the s. 94(2) exemption. -/
inductive VehicleOwner where
  | federalGovernment
  | provincialGovernment
  | exemptedLocalAuthority
  | other
  deriving Repr

def VehicleOwner.exempt : VehicleOwner → Bool
  | .other => false
  | _ => true

/-- Section 94: using a vehicle in a public place (otherwise than as a passenger) without a
complying policy contravenes s. 94(1), unless the owner is exempt under s. 94(2); a mere paid
employee driving contravenes it only if he knows or has reason to believe there is no policy. -/
def mvaS94Contravention (asPassenger policyInForce : Bool) (owner : VehicleOwner)
    (paidEmployeeDriver knewOrReasonToBelieve : Bool) : Bool :=
  !asPassenger && !policyInForce && !owner.exempt && (!paidEmployeeDriver || knewOrReasonToBelieve)

/-- Section 94: an uninsured private use contravenes it; a Government-owned vehicle does not; an
unknowing paid driver does not; a knowing paid driver does. -/
theorem mvaS94_cases :
    mvaS94Contravention false false .other false false = true ∧
    mvaS94Contravention false false .federalGovernment false false = false ∧
    mvaS94Contravention false false .other true false = false ∧
    mvaS94Contravention false false .other true true = true ∧
    mvaS94Contravention false true .other false false = false := by
  decide +kernel

def mvaS95Text : StatutoryText :=
  { act := "Motor Vehicles Act, 1939 (IV of 1939)"
    citation := "Section 95(2)"
    pdfFile := mvaPdf
    pdfPage := 6
    verbatim := "(2) Subject to the proviso to sub-section (1), a policy of insurance shall cover any liability incurred in respect of any one accident up to the following limits, namely.__ (a) where the vehicle is a goods vehicle, a limit of twenty thousand rupees in all, the liabilities, if any, arising under the Workmen’s Compensation Act, 1923 (VIII of 1923), in respect of the death of, or bodily injury to, employees other than the driver being carried in the vehicle being limited to six such employees; (b) where the vehicle is a vehicle in which passengers are carried for hire or reward or by reason of or in pursuance of a contract of employment, in respect of persons other than passengers carried for hire or reward, a limit of twenty thousand rupees; and in respect of passengers a limit of twenty thousand rupees in all, and four thousand rupees in respect of an individual passenger, if the vehicle is registered to carry not more than six passengers excluding the driver or two thousand rupees in respect of an individual passenger, if the vehicle is registered to carry more than six passengers excluding the driver; (c) where the vehicle is a vehicle of any other class the amount of the liability incurred." }

inductive MvaVehicleClass where
  | goods
  | passengerHire
  | otherClass
  deriving Repr

/-- Section 95(2) per-accident limit for third parties other than carried passengers:
Rs. 20,000 for goods and passenger-hire vehicles; no limit (the full liability) otherwise. -/
def mvaThirdPartyLimit : MvaVehicleClass → Option Nat
  | .goods => some 20000
  | .passengerHire => some 20000
  | .otherClass => none

/-- Cover a complying policy must provide for a third-party liability of `liability` rupees in
one accident (s. 95(2)(a)–(c)). -/
def mvaRequiredCover (cls : MvaVehicleClass) (liability : Nat) : Nat :=
  match mvaThirdPartyLimit cls with
  | none => liability
  | some cap => min liability cap

/-- Section 95(2)(b): individual passenger limit, by registered seating (driver excluded). -/
def mvaIndividualPassengerLimit (registeredPassengers : Nat) : Nat :=
  if registeredPassengers ≤ 6 then 4000 else 2000

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Section 95(2)(b): cover for carried passengers in one accident — each claim capped at the
individual limit, and the total capped at Rs. 20,000 "in all". -/
def mvaPassengerCover (registeredPassengers : Nat) (claims : List Nat) : Nat :=
  min (sumNat (claims.map (fun c => min c (mvaIndividualPassengerLimit registeredPassengers))))
    20000

/-- The aggregate passenger cover never exceeds Rs. 20,000. -/
theorem mvaPassengerCover_le_aggregate (n : Nat) (cs : List Nat) :
    mvaPassengerCover n cs ≤ 20000 :=
  z_min_le_right _ _

/-- Section 95(2): six Rs. 5,000 passenger claims in a six-seat vehicle are individually capped
at Rs. 4,000 and then the Rs. 20,000 aggregate binds (24,000 → 20,000); in a larger vehicle the
Rs. 2,000 individual cap applies; a private ("other class") vehicle must cover the full
liability; goods vehicles cap at Rs. 20,000. -/
theorem mvaS95_limits :
    mvaPassengerCover 6 [5000, 5000, 5000, 5000, 5000, 5000] = 20000 ∧
    mvaPassengerCover 6 [5000, 1000] = 5000 ∧
    mvaPassengerCover 7 [3000, 3000, 3000] = 6000 ∧
    mvaRequiredCover .otherClass 1000000 = 1000000 ∧
    mvaRequiredCover .goods 1000000 = 20000 ∧
    mvaRequiredCover .passengerHire 15000 = 15000 := by
  decide +kernel

/-- Section 95(2)(a): Workmen's Compensation liability for carried employees (driver excluded) is
required to be covered for at most six of them. -/
def mvaGoodsEmployeesCovered (carriedEmployees : Nat) : Nat := min carriedEmployees 6

/-- Section 95(2)(a): four carried employees are all within the required cover; of nine, only six. -/
theorem mvaS95a_six_employees :
    mvaGoodsEmployeesCovered 4 = 4 ∧ mvaGoodsEmployeesCovered 9 = 6 := by
  decide +kernel

def mvaS96Text : StatutoryText :=
  { act := "Motor Vehicles Act, 1939 (IV of 1939)"
    citation := "Section 96(1), (2)(a)"
    pdfFile := mvaPdf
    pdfPage := 7
    verbatim := "the insurer shall, subject to the provisions of this section, pay to the person entitled to the benefit of the decree any sum not exceeding the sum assured payable thereunder | (a) that the policy was cancelled by mutual consent or by virtue of any provision contained therein before the accident giving rise to the liability, and that either the certificate of insurance was surrounded to the insurer or that the person to whom the certificate was issued has made an affidavit stating that the certificate has been lost or destroyed, or that either before or not later than fourteen days after the happening of the accident the insurer has commenced proceedings for cancellation of the certificate after compliance with the provisions of section 105; or" }

/-- Section 96(1): the insurer pays the decretal sum up to the sum assured, plus costs and
interest payable by law. -/
def mvaS96InsurerPays (decree sumAssured costs interest : Nat) : Nat :=
  min decree sumAssured + costs + interest

/-- Section 96(1): the principal component never exceeds the sum assured. -/
theorem mvaS96_principal_capped (decree sumAssured : Nat) :
    min decree sumAssured ≤ sumAssured :=
  z_min_le_right _ _

/-- Section 96(2)(a), in full: the defence needs **both** (i) that the policy was cancelled, by
mutual consent or under a policy provision, before the accident giving rise to the liability, and
(ii) one of three alternatives: the certificate was surrendered (printed "surrounded") to the
insurer; the certificate-holder made an affidavit that it was lost or destroyed; or the insurer,
after complying with s. 105 (notice of cancellation to the registering authority), commenced
certificate-cancellation proceedings before the accident or not later than fourteen days after it
(day counter, accident on `accidentDay`; `none` = no proceedings commenced). -/
def mvaS96CancellationDefence (cancelledBeforeAccident certificateSurrendered
    affidavitOfLossMade s105Complied : Bool) (accidentDay : Nat)
    (cancellationProceedingsDay : Option Nat) : Bool :=
  cancelledBeforeAccident &&
    (certificateSurrendered || affidavitOfLossMade ||
      (s105Complied &&
        match cancellationProceedingsDay with
        | some p => decide (p ≤ accidentDay + 14)
        | none => false))

/-- Section 96: on a Rs. 50,000 decree with Rs. 20,000 assured, Rs. 1,000 costs and Rs. 500
interest the insurer pays Rs. 21,500. With the policy cancelled before an accident on day 100,
proceedings (after s. 105 compliance) on day 90 or day 114 support the defence and on day 115 do
not; proceedings without s. 105 compliance do not; surrender or an affidavit suffices alone. -/
theorem mvaS96_fourteen_days :
    mvaS96InsurerPays 50000 20000 1000 500 = 21500 ∧
    mvaS96CancellationDefence true false false true 100 (some 90) = true ∧
    mvaS96CancellationDefence true false false true 100 (some 114) = true ∧
    mvaS96CancellationDefence true false false true 100 (some 115) = false ∧
    mvaS96CancellationDefence true false false false 100 (some 110) = false ∧
    mvaS96CancellationDefence true true false false 100 none = true ∧
    mvaS96CancellationDefence true false true false 100 none = true ∧
    mvaS96CancellationDefence true false false true 100 none = false := by
  decide +kernel

/-- Section 96(2)(a): without a cancellation before the accident (an uncancelled policy, or one
cancelled only afterwards) the defence fails whatever else is shown. -/
theorem mvaS96_requires_pre_accident_cancellation (surrendered affidavit s105 : Bool)
    (accidentDay : Nat) (proceedings : Option Nat) :
    mvaS96CancellationDefence false surrendered affidavit s105 accidentDay proceedings = false :=
  rfl

def mvaS104Text : StatutoryText :=
  { act := "Motor Vehicles Act, 1939 (IV of 1939)"
    citation := "Sections 104 and 105"
    pdfFile := mvaPdf
    pdfPage := 12
    verbatim := "104. Duty to surrender certificate on cancellation of policy.- (1) Whenever the period of cover under a policy of insurance issued under the provisions of this Chapter is terminated or suspended by any means before its expiration by effluxion of time, the insured person shall within seven days after such termination or suspension deliver to the insurer by whom the policy was issued the latest certificate of insurance given by the insurer in respect of the said policy, or, if the said certificate has been lost or destroyed, made an affidavit to that effect. (2) Whoever fails to surrender a certificate of insurance or to make an affidavit, as the case may be, in accordance with the provisions of this section shall be punishable with fine which may extend to fifteen rupees for every day that the offence continues subject to a maximum of five hundred rupees. 105. Duty of insurer to notify registering authority cancellation or suspension of the policy. Whenever a policy of insurance issued under the provisions of this Chapter is cancelled or suspended by the insurer who has issued the policy, the insurer shall within seven days notify such cancellation or suspension to the registering authority in whose records the registration of the vehicle covered by the policy of insurance is recorded or to such other authority as the Provincial Government may prescribe." }

/-- Sections 104(1) and 105: seven-day surrender (insured) and notification (insurer) clocks. -/
def mvaSevenDayClock (eventDay actDay : Nat) : Bool := withinWindow eventDay actDay 7

/-- Section 104(2): fine ceiling for a default continuing `days` days — Rs. 15 a day, capped at
Rs. 500 in all (fine only). -/
def mvaS104MaxFine (days : Nat) : Nat := min (15 * days) 500

def mvaS104FineLawful (days fine : Nat) : Bool :=
  decide (0 < fine) && decide (fine ≤ mvaS104MaxFine days)

/-- The s. 104(2) ceiling never exceeds Rs. 500. -/
theorem mvaS104_cap_le_500 (days : Nat) : mvaS104MaxFine days ≤ 500 := z_min_le_right _ _

/-- Section 104: day 7 is the last timely day; the Rs. 500 cap first binds on day 34
(33 × 15 = 495, 34 × 15 = 510). -/
theorem mvaS104_clocks_and_cap :
    mvaSevenDayClock 10 17 = true ∧ mvaSevenDayClock 10 18 = false ∧
    mvaS104MaxFine 33 = 495 ∧ mvaS104MaxFine 34 = 500 ∧
    mvaS104FineLawful 10 150 = true ∧ mvaS104FineLawful 10 151 = false ∧
    mvaS104FineLawful 100 500 = true ∧ mvaS104FineLawful 100 501 = false ∧
    mvaS104FineLawful 5 0 = false := by
  decide +kernel

def mvaS106Text : StatutoryText :=
  { act := "Motor Vehicles Act, 1939 (IV of 1939)"
    citation := "Section 106(2), (2A)"
    pdfFile := mvaPdf
    pdfPage := 12
    verbatim := "he shall produce the certificate of insurance at the police station at which he makes the report required by section 89: | (2A) No person shall be liable to conviction under sub-section (1) or sub-section (2) by reason only of the failure to produce the certificate of insurance if, within seven days from the date on which its production was required under sub-section (1) or, as the case may be, from the date of occurrence of the accident, he produces the certificate at such police station as may have been specified by him to the police officer who required its production or, as the case may be, to the police officer at the site of accident or to the officer in charge of the police station at which he reported the accident:" }

/-- Section 106(2A): later production within seven days excuses a failure to produce, except
for the driver of a transport vehicle (the proviso; prescribed modifications are not modelled). -/
def mvaS106Excused (requiredDay : Nat) (producedDay : Option Nat) (transportVehicleDriver : Bool) :
    Bool :=
  !transportVehicleDriver &&
    match producedDay with
    | some p => withinWindow requiredDay p 7
    | none => false

/-- Section 106(2A): production on day 10 after a requirement on day 3 excuses and day 11 does not; a transport-vehicle driver is not excused; no production, no excuse. -/
theorem mvaS106_seven_days :
    mvaS106Excused 3 (some 10) false = true ∧ mvaS106Excused 3 (some 11) false = false ∧
    mvaS106Excused 3 (some 4) true = false ∧ mvaS106Excused 3 none false = false := by
  decide +kernel

def mvaS108FundText : StatutoryText :=
  { act := "Motor Vehicles Act, 1939 (IV of 1939)"
    citation := "Section 108(1)(a)"
    pdfFile := mvaPdf
    pdfPage := 13
    verbatim := "(a) the society shall establish and maintain a fund of not less than twenty-five thousand rupees for the first fifty vehicles or fractional part thereof and pro rata for every additional vehicle in the possession of members of and insured with, the society and the said fund shall be lodged in such custody as the Provincial Government may prescribe and shall not be available for meeting claims or other expenses except in the event of the winding up of the society;" }

/-- Section 108(1)(a): minimum fund of a co-operative insurer — Rs. 25,000 for up to 50 vehicles
("or fractional part thereof") and pro rata (Rs. 500 a vehicle) beyond. -/
def mvaCoopMinFund (vehicles : Nat) : Nat :=
  if vehicles ≤ 50 then 25000 else 500 * vehicles

def mvaCoopFundSufficient (vehicles fund : Nat) : Bool := decide (mvaCoopMinFund vehicles ≤ fund)

/-- Section 108(1)(a): Rs. 25,000 covers 1 to 50 vehicles; 51 vehicles need Rs. 25,500 and 120 need Rs. 60,000. -/
theorem mvaS108_fund :
    mvaCoopMinFund 1 = 25000 ∧ mvaCoopMinFund 50 = 25000 ∧ mvaCoopMinFund 51 = 25500 ∧
    mvaCoopMinFund 120 = 60000 ∧
    mvaCoopFundSufficient 51 25499 = false ∧ mvaCoopFundSufficient 51 25500 = true := by
  decide +kernel

def mvaS108PremiumText : StatutoryText :=
  { act := "Motor Vehicles Act, 1939 (IV of 1939)"
    citation := "Section 108(1)(f)(i)"
    pdfFile := mvaPdf
    pdfPage := 14
    verbatim := "(f) the society shall operate on an insurance basis, that is to say,__ (i) it shall levy | its premiums in respect of a period not exceeding twelve months, during which period the insured shall be held covered in respect of all accidents arising, subject to the limits of liability specified in" }

/-- Section 108(1)(f)(i): premium period of 1 to 12 calendar months. -/
def mvaCoopPremiumPeriodOk (months : Nat) : Bool := decide (0 < months) && decide (months ≤ 12)

/-- Section 108(1)(f)(i): a 12-month premium period complies; 13 months does not. -/
theorem mvaS108_twelve_months :
    mvaCoopPremiumPeriodOk 12 = true ∧ mvaCoopPremiumPeriodOk 13 = false := by
  decide +kernel

def mvaS125Text : StatutoryText :=
  { act := "Motor Vehicles Act, 1939 (IV of 1939)"
    citation := "Section 125"
    pdfFile := mvaPdf
    pdfPage := 15
    verbatim := "125. Driving uninsured vehicles. Whoever drives a motor vehicle or causes or allows a motor vehicle to be driven in contravention of the provisions of section 94 shall be punishable with imprisonment which may extend to three months, or with fine which may extend to five hundred rupees, or with both." }

/-- Section 125: up to 3 months, or up to Rs. 500, or both. -/
def mvaS125Band : SentenceBand :=
  { unit := .months, maxTerm := 3, maxFine := some 500, description := .unstated,
    mode := .eitherOrBoth }

/-- Section 125: 3 months with Rs. 500 is lawful; 4 months, a Rs. 501 fine, or no sentence at all is not. -/
theorem mvaS125_band :
    sentenceLawful mvaS125Band 3 .simple 500 false = true ∧
    sentenceLawful mvaS125Band 4 .simple 0 false = false ∧
    sentenceLawful mvaS125Band 0 .simple 501 true = false ∧
    sentenceLawful mvaS125Band 0 .simple 0 true = false := by
  decide +kernel

/-! ## 3. Civil Aviation Ordinance, 1960 (XXXII of 1960) -/

def caoS5vText : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Section 5(2)(v)"
    pdfFile := caoPdf
    pdfPage := 6
    verbatim := "(v) the recognition, for the purposes of this Ordinance, of licences and certificates issued elsewhere than in Bangladesh relating to aircraft or to the qualifications of persons employed in the operation, manufacture, repair or maintenance of aircraft;" }

inductive IssuingState where
  | pakistan
  | bangladesh
  | otherState
  deriving Repr

/-- Section 5(2)(v) **as printed**: rules may recognise licences "issued elsewhere than in
Bangladesh". Read literally this covers Pakistani licences and excludes Bangladeshi ones — an
apparent misprint for "Pakistan". -/
def caoS5vLiteralScope : IssuingState → Bool
  | .bangladesh => false
  | _ => true

/-- Section 5(2)(v) as printed reaches licences issued in Pakistan and excludes those issued in Bangladesh. -/
theorem caoS5v_misprint :
    caoS5vLiteralScope .pakistan = true ∧ caoS5vLiteralScope .bangladesh = false := by
  decide +kernel

def caoS6Text : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Section 6(5)"
    pdfFile := caoPdf
    pdfPage := 8
    verbatim := "(5) Whoever knowingly disobeys, fails to comply with, or does any act in contravention of an order made under sub-section (1) shall be punishable with imprisonment for a term which may extend to three years, or with fine which may extend to five thousand rupees, or with both, and the court by which he is convicted may direct that the aircraft or thing, if any, in respect of which the offence has been committed, or any part of such thing, shall be forfeited to the" }

/-- Section 6(5): up to 3 years, or up to Rs. 5,000, or both; forfeiture is discretionary. -/
def caoS6Band : SentenceBand :=
  { unit := .years, maxTerm := 3, maxFine := some 5000, description := .unstated,
    mode := .eitherOrBoth }

/-- Section 6(5): 3 years with Rs. 5,000 is lawful; a Rs. 5,001 fine or 4 years is not. -/
theorem caoS6_band :
    sentenceLawful caoS6Band 3 .rigorous 5000 false = true ∧
    sentenceLawful caoS6Band 0 .simple 5001 true = false ∧
    sentenceLawful caoS6Band 4 .simple 0 false = false := by
  decide +kernel

def caoS6AText : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Section 6A(1)(a)–(b)"
    pdfFile := caoPdf
    pdfPage := 8
    verbatim := "(a) direct that no building or structure shall be constructed or erected, or no tree shall be planted on any land within such radius not exceeding fifteen kilometers from the aerodrome reference point, | (b) direct that no building or structure higher than such height as may specified in the notification shall be constructed or erected, or no tree, which is likely to grow or ordinarily grows higher than such height as may be specified in the notification, shall be planted, on any land within such radius, not exceeding fifteen kilometers from the aerodrome reference point" }

/-- Section 6A(1): the notified radius (whole metres from the aerodrome reference point) may not
exceed 15 km, and a land parcel is caught only if it lies within the notified radius. -/
def caoS6ARadiusLawful (notifiedRadiusM : Nat) : Bool :=
  decide (0 < notifiedRadiusM) && decide (notifiedRadiusM ≤ 15000)

/-- Section 6A(1), **whole-notification reading** (an interpretive choice, not printed text): a
notification specifying a radius over 15 km is treated as wholly outside the power, so it catches
no parcel at all. The alternative **severance reading** is `caoS6ACaughtSevered`. -/
def caoS6ACaught (notifiedRadiusM parcelDistanceM : Nat) : Bool :=
  caoS6ARadiusLawful notifiedRadiusM && decide (parcelDistanceM ≤ notifiedRadiusM)

/-- Section 6A(1), **severance reading** (the alternative interpretive choice): an over-radius
notification stays good up to the statutory 15 km, and only the excess is cut off, so a parcel
is caught iff `distance ≤ min notifiedRadius 15000`. -/
def caoS6ACaughtSevered (notifiedRadiusM parcelDistanceM : Nat) : Bool :=
  decide (0 < notifiedRadiusM) && decide (parcelDistanceM ≤ min notifiedRadiusM 15000)

/-- Section 6A(1): a 15,000 m radius is lawful and 15,001 m is not; a parcel at 14,999 m under a
15 km notification is caught. Under an over-radius 20 km notification the two readings part:
the whole-notification reading catches nothing, while severance still catches a parcel at 100 m,
though not one at 15,001 m. -/
theorem caoS6A_fifteen_km :
    caoS6ARadiusLawful 15000 = true ∧ caoS6ARadiusLawful 15001 = false ∧
    caoS6ACaught 15000 14999 = true ∧ caoS6ACaught 20000 100 = false ∧
    caoS6ACaughtSevered 20000 100 = true ∧ caoS6ACaughtSevered 20000 15001 = false ∧
    caoS6ACaughtSevered 15000 14999 = true := by
  decide +kernel

def caoS6DText : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Section 6D"
    pdfFile := caoPdf
    pdfPage := 10
    verbatim := "6D. Penalty for failure to comply with direction issued under section 6A.-If any person willfully fails to comply with any direction contained in any notification issued under section 6A, he shall be punishable with imprisonment for a term which may extend to six months or with fine which may extend to one lakh rupees, or with both." }

def caoS6DBand : SentenceBand :=
  { unit := .months, maxTerm := 6, maxFine := some 100000, description := .unstated,
    mode := .eitherOrBoth }

/-- Section 6D: 6 months with Rs. 1 lakh is lawful; a Rs. 100,001 fine or 7 months is not. -/
theorem caoS6D_band :
    sentenceLawful caoS6DBand 6 .simple 100000 false = true ∧
    sentenceLawful caoS6DBand 0 .simple 100001 false = false ∧
    sentenceLawful caoS6DBand 7 .simple 0 false = false := by
  decide +kernel

def caoS7Text : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Section 7"
    pdfFile := caoPdf
    pdfPage := 10
    verbatim := "7. Power to make rules for investigation of accidents. Repealed" }

/-- Section 7 (accident-investigation rules) is repealed (by the Pakistan Air Safety
Investigation Act, 2023, per the footnote); this Ordinance now confers no such power. -/
def caoS7InForce : Bool := false

/-- Section 7 is not in force. -/
theorem caoS7_repealed : caoS7InForce = false := rfl

def caoS8Text : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Section 8(1)"
    pdfFile := caoPdf
    pdfPage := 10
    verbatim := "8. Power to detain aircraft.- (1) Any authority authorized in this behalf by the Federal Government may detain any aircraft, if in the opinion of such authority- (a) having regard to the nature of an intended flight, the flight of such aircraft would involve danger to persons in the aircraft or to any other person or property; or (b) such detention is necessary to secure compliance with any of the provisions of this Ordinance or the rules or to prevent a contravention of any rule made under clause (i), (j) or (k) of sub-section (2) of section 5." }

/-- Section 8(1): detention by an authorised authority on either ground. -/
def caoS8DetentionLawful (authorised dangerousFlight needForCompliance : Bool) : Bool :=
  authorised && (dangerousFlight || needForCompliance)

/-- Section 8(1): an authorised authority may detain on the danger ground; not without a ground, and not without authorisation. -/
theorem caoS8_grounds :
    caoS8DetentionLawful true true false = true ∧ caoS8DetentionLawful true false false = false ∧
    caoS8DetentionLawful false true true = false := by
  decide +kernel

def caoS10Text : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Section 10(3)"
    pdfFile := caoPdf
    pdfPage := 11
    verbatim := "(3) Notwithstanding anything contained in section 15, the power to make rules under sub-section (2) shall not be subject to the condition of previous publication, but such rules shall not remain in force for more than three months from the date of notification: Provided that the Federal Government may, by special order, continue them in force for a further period or periods of not more than three months in all." }

/-- Section 10(3): provisional health rules notified on `notif` are in force on `d` if
`notif ≤ d ≤ notif + (3 + extension)` calendar months, with total extensions of at most three
months (inclusive corresponding-date reading; both dates must be valid). -/
def caoS10ProvisionalRuleInForce (notif d : Date) (extensionMonths : Nat) : Bool :=
  notif.valid && d.valid && decide (extensionMonths ≤ 3) && notif.le d &&
    d.le (notif.addMonths (3 + extensionMonths))

/-- Section 10(3): rules of 15 January 2024 lapse after 15 April 2024 unless continued; a full
three-month continuation carries them to 15 July 2024 and no further; a four-month continuation
is not allowed. -/
theorem caoS10_three_plus_three :
    caoS10ProvisionalRuleInForce ⟨2024, 1, 15⟩ ⟨2024, 4, 15⟩ 0 = true ∧
    caoS10ProvisionalRuleInForce ⟨2024, 1, 15⟩ ⟨2024, 4, 16⟩ 0 = false ∧
    caoS10ProvisionalRuleInForce ⟨2024, 1, 15⟩ ⟨2024, 7, 15⟩ 3 = true ∧
    caoS10ProvisionalRuleInForce ⟨2024, 1, 15⟩ ⟨2024, 7, 16⟩ 3 = false ∧
    caoS10ProvisionalRuleInForce ⟨2024, 1, 15⟩ ⟨2024, 5, 1⟩ 4 = false := by
  decide +kernel

def caoS11Text : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Section 11"
    pdfFile := caoPdf
    pdfPage := 11
    verbatim := "11. Penalty for flying so as to cause danger. Where an aircraft is flown in such manner as may cause unnecessary danger to any person or property on land or water, the pilot or the person in charge of the aircraft, and, unless he proves to the satisfaction of the court that the aircraft was so flown without his actual fault or privity, the owner thereof, shall be punishable with imprisonment for a term which may extend to six months, or with fine which may extend to one thousand rupees, or with both." }

def caoS11Band : SentenceBand :=
  { unit := .months, maxTerm := 6, maxFine := some 1000, description := .unstated,
    mode := .eitherOrBoth }

inductive AircraftRole where
  | pilotOrInCharge
  | owner
  | other
  deriving Repr

/-- Section 11: the pilot / person in charge is liable; the owner (including a charterer) is
liable unless he proves the flight was without his actual fault or privity. -/
def caoS11Liable (r : AircraftRole) (ownerProvesNoFaultOrPrivity : Bool) : Bool :=
  match r with
  | .pilotOrInCharge => true
  | .owner => !ownerProvesNoFaultOrPrivity
  | .other => false

/-- Section 11: the owner is liable unless he proves absence of actual fault or privity; the pilot is liable regardless; 6 months with Rs. 1,000 is within the band and a Rs. 1,001 fine is not. -/
theorem caoS11_liability_and_band :
    caoS11Liable .owner false = true ∧ caoS11Liable .owner true = false ∧
    caoS11Liable .pilotOrInCharge true = true ∧
    sentenceLawful caoS11Band 6 .simple 1000 false = true ∧
    sentenceLawful caoS11Band 0 .simple 1001 false = false := by
  decide +kernel

def caoS15Text : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Section 15(1)–(3)"
    pdfFile := caoPdf
    pdfPage := 12
    verbatim := "15. Provisions relating to rules.-(1) Rules may provide that a breach of any of them shall be punishable with imprisonment for a term not exceeding six months or with fine not exceeding one lakh rupees or with both. (2) Save as provided in sub-section (3) of section 10, any power to make rules conferred by this Ordinance is subject to the condition of previous publication, and a period of not less than three weeks shall have elapsed between such publication and the making of the rules. | or to compound any such offence for a sum not exceeding one lakh rupees" }

/-- Section 15(1): the ceiling rules may attach to a breach — up to 6 months, or up to
Rs. 1 lakh, or both. -/
def caoS15RuleBand : SentenceBand :=
  { unit := .months, maxTerm := 6, maxFine := some 100000, description := .unstated,
    mode := .eitherOrBoth }

/-- Section 15(2) on a day counter: "not less than three weeks shall have elapsed **between**
such publication and the making of the rules". Read, like the clear days of RoB r. 18(6), as
21 **clear** days lying strictly between the two days (both excluded), so the earliest making day
is `publicationDay + 22`. The looser inclusive reading (`publicationDay + 21`) is not adopted,
because "between" leaves out both end days. Provisional rules made under s. 10(3) are exempt. -/
def caoS15RuleMakingLawful (publicationDay makingDay : Nat) (s10ProvisionalRule : Bool) : Bool :=
  s10ProvisionalRule || clearDaysBefore publicationDay makingDay 21

/-- Section 15(3): a composition sum of at most Rs. 1 lakh. -/
def caoS15CompositionLawful (sumRs : Nat) : Bool := decide (0 < sumRs) && decide (sumRs ≤ 100000)

/-- Section 15: 6 months with Rs. 1 lakh is a permissible rule penalty and 7 months is not; rules made on day 22 after publication on day 0 (21 clear days between) comply and day 21 does not, unless they are s. 10(3) provisional rules; composition up to Rs. 1 lakh only. -/
theorem caoS15_ceilings_and_clock :
    sentenceLawful caoS15RuleBand 6 .simple 100000 false = true ∧
    sentenceLawful caoS15RuleBand 7 .simple 0 false = false ∧
    caoS15RuleMakingLawful 0 22 false = true ∧ caoS15RuleMakingLawful 0 21 false = false ∧
    caoS15RuleMakingLawful 0 0 true = true ∧
    caoS15CompositionLawful 100000 = true ∧ caoS15CompositionLawful 100001 = false := by
  decide +kernel

def caoS16Text : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Sections 16 and 17"
    pdfFile := caoPdf
    pdfPage := 12
    verbatim := "16. Penalty for abetment of offences and attempted offences. Whoever abets the commission of any offence under this Ordinance or the rules, or attempts to commit such offence and in such attempt does any act towards the commission of the offence, shall be liable to the punishment provided for the offence. 17. Power of court to order forfeiture. Where any person is convicted of an offence for breach of any rule made under clause (l) or clause (r) of sub-section (2) of section 5, the court by which he is convicted may direct that the aircraft or article or substance, as the case may be in respect of which the offence has been committed, shall be forfeited to the" }

/-- Section 16: abetment, and an attempt with an act towards commission, carry the band of the
principal offence. -/
def caoS16AbetmentBand (principal : SentenceBand) : SentenceBand := principal

/-- Section 17: forfeiture is available only on conviction for breach of a rule made under
s. 5(2)(l) (prohibited areas) or (r) (carriage of articles). -/
def caoS17ForfeitureAvailable (ruleClause : Char) : Bool :=
  ruleClause == 'l' || ruleClause == 'r'

/-- Sections 16–17: an abettor of a s. 11 offence may receive 6 months; forfeiture is available for rules under s. 5(2)(l) and (r) but not (k). -/
theorem caoS16_S17 :
    sentenceLawful (caoS16AbetmentBand caoS11Band) 6 .simple 0 false = true ∧
    caoS17ForfeitureAvailable 'l' = true ∧ caoS17ForfeitureAvailable 'r' = true ∧
    caoS17ForfeitureAvailable 'k' = false := by
  decide +kernel

def caoS18Text : StatutoryText :=
  { act := "Civil Aviation Ordinance, 1960 (XXXII of 1960)"
    citation := "Section 18"
    pdfFile := caoPdf
    pdfPage := 13
    verbatim := "18. Bar to certain suits. No suit shall be brought in any civil court in respect of trespass or in respect of nuisance by reason only of the flight of aircraft over any property at a height above the ground which having regard to wind, whether and all the circumstances of the case is reasonable, or by reason only of the ordinary incidents of such flight." }

/-- Section 18: a trespass / nuisance suit is barred where it rests **only** on overflight at a
reasonable height or on the ordinary incidents of flight. -/
def caoS18SuitBarred (onlyOverflight heightReasonable onlyOrdinaryIncidents : Bool) : Bool :=
  (onlyOverflight && heightReasonable) || onlyOrdinaryIncidents

/-- Section 18: a suit resting only on overflight at a reasonable height is barred; at an unreasonable height it is not; one resting only on ordinary incidents of flight is barred. -/
theorem caoS18_bar :
    caoS18SuitBarred true true false = true ∧ caoS18SuitBarred true false false = false ∧
    caoS18SuitBarred false false true = true := by
  decide +kernel

/-! ## 4. Arms Act, 1878 (XI of 1878) -/

def armsS4Text : StatutoryText :=
  { act := "Arms Act, 1878 (XI of 1878)"
    citation := "Section 4 (\"appropriate Government\")"
    pdfFile := armsPdf
    pdfPage := 5
    verbatim := "“appropriate Government” means__ (a) in relation to military stores; and import, export and inter-provincial trade or transport, the Federal Government; and (b) in relation to other matters, the Provincial Government:" }

inductive ArmsMatter where
  | militaryStores
  | importExport
  | interProvincialTradeOrTransport
  | otherMatter
  deriving Repr

/-- Section 4: `true` = the Federal Government is the appropriate Government; `false` = the
Provincial Government. -/
def armsFederalIsAppropriate : ArmsMatter → Bool
  | .otherMatter => false
  | _ => true

/-- Section 4: the Federal Government for import/export; the Provincial Government for other matters. -/
theorem armsS4_appropriate_government :
    armsFederalIsAppropriate .importExport = true ∧
    armsFederalIsAppropriate .otherMatter = false := by
  decide +kernel

def armsS6Text : StatutoryText :=
  { act := "Arms Act, 1878 (XI of 1878)"
    citation := "Section 6 and proviso"
    pdfFile := armsPdf
    pdfPage := 6
    verbatim := "6. Unlicensed importation and exportation prohibited. No person shall bring or take by air, sea or land into or out of Pakistan any arms, ammunition or military stores except under a license and in the manner and to the extent permitted by such license. Importation and exportation of arms and ammunition for private use. Nothing in the first clause of this section extends to arms (other than cannon) or ammunition imported or exported in reasonable quantities for his own private use by any person lawfully entitled to possess such arms or ammunition; but the Collector of Customs or any other officer empowered by the Federal Government in this behalf by name or in virtue of his office may at any time detain such arms or ammunition until he receives the orders of the" }

/-- Section 6: a licence is needed to import/export arms, ammunition or military stores, except
non-cannon arms or ammunition in reasonable quantities for the importer's own private use where
he is lawfully entitled to possess them (Customs may still detain them pending orders). -/
def armsS6LicenceRequired (isCannon isMilitaryStores reasonableQty ownPrivateUse
    lawfullyEntitled : Bool) : Bool :=
  !(!isCannon && !isMilitaryStores && reasonableQty && ownPrivateUse && lawfullyEntitled)

/-- Section 6: no licence for a reasonable private-use import of non-cannon arms by an entitled person; a licence for cannon, for unreasonable quantities, or for a person not entitled. -/
theorem armsS6_private_use :
    armsS6LicenceRequired false false true true true = false ∧
    armsS6LicenceRequired true false true true true = true ∧
    armsS6LicenceRequired false false false true true = true ∧
    armsS6LicenceRequired false false true true false = true := by
  decide +kernel

def armsS18Text : StatutoryText :=
  { act := "Arms Act, 1878 (XI of 1878)"
    citation := "Section 18(a)–(b)"
    pdfFile := armsPdf
    pdfPage := 8
    verbatim := "18. Cancelling and suspension of license. Any license may be cancelled or suspended- (a) by the officer by whom the same was granted, or by any authority to which he may be subordinate, or by any District Coordination Officer, | within the local limits of whose jurisdiction the holder of such license may be, when, for reasons to be recorded in writing, such officer or authority | deems it necessary for the security of the public peace to cancel or suspend such license; or (b) by any Judge or Magistrate before whom the holder of such license is convicted of an offence against this Act, or against the rules made under this Act; and" }

/-- Section 18: cancellation / suspension (a) by the granting officer, a superior or the
District Coordination Officer with written reasons for public peace, (b) by the convicting Judge
or Magistrate, or by Government notification (the closing words). -/
def armsS18Cancellable (competentOfficer reasonsInWriting publicPeace : Bool)
    (convictingCourt holderConvicted : Bool) (governmentNotification : Bool) : Bool :=
  (competentOfficer && reasonsInWriting && publicPeace) || (convictingCourt && holderConvicted) ||
    governmentNotification

/-- Section 18: an officer without written reasons cannot cancel; with reasons and a public-peace ground he can; a convicting court can. -/
theorem armsS18_grounds :
    armsS18Cancellable true false true false false false = false ∧
    armsS18Cancellable true true true false false false = true ∧
    armsS18Cancellable false false false true true false = true := by
  decide +kernel

def armsS19Text : StatutoryText :=
  { act := "Arms Act, 1878 (XI of 1878)"
    citation := "Section 19 (surviving clauses (a), (c), (g), (h))"
    pdfFile := armsPdf
    pdfPage := 8
    verbatim := "19. For breach of sections 5, 6, 10, 13 to 17. Whoever commits any of the following offences (namely):- (a) manufactures or converts any arms, ammunition or military stores in contravention of the provisions of section 5; | (c) imports or exports any arms ammunition or military stores in contravention of the provisions of section 6; | (g) intentionally makes any false entry in a record or account which, by a rule made under section 17, clause (c), he is required to keep; (h) intentionally fails to exhibit anything which, by a rule made under section 17, clause (e), he is required to exhibit; or | shall be punished with imprisonment for a term which may extend to three years, or with fine, or with both." }

/-- Section 19: up to 3 years, or a fine with **no expressed ceiling** (PPC s. 63), or both. -/
def armsS19Band : SentenceBand :=
  { unit := .years, maxTerm := 3, maxFine := none, description := .unstated,
    mode := .eitherOrBoth }

def armsS20Text : StatutoryText :=
  { act := "Arms Act, 1878 (XI of 1878)"
    citation := "Section 20"
    pdfFile := armsPdf
    pdfPage := 9
    verbatim := "or (c) of section 19, in such manner as to indicate an intention that such act may not be known to any public servant as defined in the Pakistan Penal Code (Act XLV of 1860), or to any person employed upon a railway or to the servant of any public carrier shall be punished with imprisonment for a term which may extend to seven years or with fine, or with both." }

/-- Section 20: a secret breach of s. 19(a) or (c) — up to 7 years, or uncapped fine, or both. -/
def armsS20Band : SentenceBand :=
  { unit := .years, maxTerm := 7, maxFine := none, description := .unstated,
    mode := .eitherOrBoth }

def armsS21Text : StatutoryText :=
  { act := "Arms Act, 1878 (XI of 1878)"
    citation := "Sections 21 and 23"
    pdfFile := armsPdf
    pdfPage := 9
    verbatim := "21. For breach of license. Whoever, in violation of a condition subject to which a license has been granted, does or omits to do any act shall, when the doing or omitting to do such act is not punishable under section 19 or section 20, be punished with imprisonment for a term which may extend to six months, or with fine which may extend to five hundred rupees, or with both. | 23. Penalty for breach of rule. Any person violating any rule made under this Act, and for the violation of which no penalty is provided by this Act, shall be punished with imprisonment for a term which may extend to one month, or with fine which may extend to two hundred rupees, or with both." }

def armsS21Band : SentenceBand :=
  { unit := .months, maxTerm := 6, maxFine := some 500, description := .unstated,
    mode := .eitherOrBoth }

def armsS23Band : SentenceBand :=
  { unit := .months, maxTerm := 1, maxFine := some 200, description := .unstated,
    mode := .eitherOrBoth }

/-- The surviving Arms Act offence conduct. -/
inductive ArmsConduct where
  | manufactureOrConvert      -- s. 19(a), breach of s. 5
  | importOrExport            -- s. 19(c), breach of s. 6
  | falseEntryInRecord        -- s. 19(g), rule under s. 17(c)
  | failToExhibitStock        -- s. 19(h), rule under s. 17(e)
  | licenceConditionBreach    -- s. 21 (only if not within ss. 19–20)
  | otherRuleBreach           -- s. 23 (only if no other penalty)
  deriving Repr

/-- The penal section that governs: s. 20 displaces s. 19 for a secret breach of clause (a) or
(c); s. 21 and s. 23 are residual by their own words. -/
def armsSection (c : ArmsConduct) (secret : Bool) : Nat :=
  match c with
  | .manufactureOrConvert => if secret then 20 else 19
  | .importOrExport => if secret then 20 else 19
  | .falseEntryInRecord => 19
  | .failToExhibitStock => 19
  | .licenceConditionBreach => 21
  | .otherRuleBreach => 23

def armsBand (c : ArmsConduct) (secret : Bool) : SentenceBand :=
  match armsSection c secret with
  | 20 => armsS20Band
  | 21 => armsS21Band
  | 23 => armsS23Band
  | _ => armsS19Band

/-- Arms Act tiers: secret unlicensed manufacture goes to s. 20 (7 years) while the open form
stays under s. 19 (3 years); secrecy does not lift a false-entry offence out of s. 19; five
years is lawful only on the secret footing. -/
theorem arms_offence_tiers :
    armsSection .manufactureOrConvert true = 20 ∧ armsSection .manufactureOrConvert false = 19 ∧
    armsSection .falseEntryInRecord true = 19 ∧
    sentenceLawful (armsBand .importOrExport true) 5 .rigorous 0 false = true ∧
    sentenceLawful (armsBand .importOrExport false) 5 .rigorous 0 false = false ∧
    sentenceLawful (armsBand .licenceConditionBreach false) 6 .simple 500 false = true ∧
    sentenceLawful (armsBand .otherRuleBreach false) 2 .simple 0 false = false ∧
    sentenceLawful (armsBand .otherRuleBreach false) 0 .simple 200 false = true := by
  decide +kernel

/-- PPC s. 63 on ss. 19–20: a fine-only sentence of any positive amount is lawful exactly when
it is judged not excessive (flag `false` rejects it, flag `true` accepts it). -/
theorem arms_uncapped_fines (f : Nat) (hf : 0 < f) (secret : Bool) :
    sentenceLawful (armsBand .manufactureOrConvert secret) 0 .simple f false = false ∧
    sentenceLawful (armsBand .manufactureOrConvert secret) 0 .simple f true = true :=
  ⟨sentenceLawful_uncapped_needs_nonexcessive _ (by cases secret <;> rfl) 0 .simple hf,
   sentenceLawful_uncapped_fine_only_ok _ (by cases secret <;> rfl) (by cases secret <;> rfl)
     .simple hf⟩

def armsS24Text : StatutoryText :=
  { act := "Arms Act, 1878 (XI of 1878)"
    citation := "Section 24"
    pdfFile := armsPdf
    pdfPage := 9
    verbatim := "24. Power to confiscate. When any person is convicted of an offence punishable under this Act, committed by him in respect of any arms, ammunition or military stores, it shall be in the discretion of the convicting Court or Magistrate further to direct that the whole or any portion of such arms, ammunition or military stores, and any vessel, cart or baggage-animal used to convey the same, and any box, package or bale in which the same may have been concealed, together with the other contents of such box, package or bale, shall be confiscated." }

/-- Section 24: confiscation is a discretionary add-on available only after a conviction for an
offence committed in respect of arms, ammunition or military stores. -/
def armsS24ConfiscationAvailable (convicted offenceRespectsArms : Bool) : Bool :=
  convicted && offenceRespectsArms

/-- Section 24: no confiscation without a conviction; available after conviction for an arms offence. -/
theorem armsS24_requires_conviction :
    armsS24ConfiscationAvailable false true = false ∧
    armsS24ConfiscationAvailable true true = true := by
  decide +kernel

def armsS29Text : StatutoryText :=
  { act := "Arms Act, 1878 (XI of 1878)"
    citation := "Section 29 (omitted)"
    pdfFile := armsPdf
    pdfPage := 10
    verbatim := "29. Sanction required to certain proceedings under section 19, clause (f). Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981 (XXVII of 1981), s. 3 and IInd Sch." }

/-- Section 29 (sanction for s. 19(f) proceedings) is omitted, with s. 19(f) itself: no prior
sanction requirement survives in the printed Act. -/
def armsSanctionRequired : Bool := false

/-- Section 29 is omitted: no sanction requirement survives. -/
theorem armsS29_omitted : armsSanctionRequired = false := rfl

def armsS31Text : StatutoryText :=
  { act := "Arms Act, 1878 (XI of 1878)"
    citation := "Section 31"
    pdfFile := armsPdf
    pdfPage := 10
    verbatim := "31. Operation of other laws not barred. Nothing in this Act shall be deemed to prevent any person from being prosecuted under any other law for any act or omission which constitutes an offence against this Act or the rules made under it, or from being liable under such other law to any higher punishment or penalty than that provided by this Act: Provided that no person shall be punished twice for the same offence." }

/-- Section 31 proviso: at most one punishment for the same offence, whichever law is used. -/
def armsS31Lawful (punishmentsForSameOffence : Nat) : Bool := decide (punishmentsForSameOffence ≤ 1)

/-- Section 31 proviso: one punishment for the same offence is lawful; two are not. -/
theorem armsS31_no_double_punishment :
    armsS31Lawful 1 = true ∧ armsS31Lawful 2 = false := by
  decide +kernel

def gcaS9Text : StatutoryText :=
  { act := "General Clauses Act, 1897 (X of 1897)"
    citation := "Section 9"
    pdfFile := gcaPdf
    pdfPage := 17
    verbatim := "9. Commencement and termination of time.—(1) In any Central Act or Regulation made after the commencement of this Act, it shall be sufficient, for the purpose of excluding the first in a series of days or any other period of time, to use the word “from”, and, for the purpose of including the last in a series of days or any other period of time, to use the word “to”. (2) This section applies also to all Central Acts made after the third day of January, 1868, and to all Regulations made on or after the fourteenth day of January, 1887." }

def armsS33Text : StatutoryText :=
  { act := "Arms Act, 1878 (XI of 1878)"
    citation := "Section 33"
    pdfFile := armsPdf
    pdfPage := 10
    verbatim := "33. Notice and limitation of proceedings. No proceeding other than a suit shall be commenced against any person for anything done in pursuance of this Act, without having given him at least one month’s previous notice in writing of the intended proceeding and of the cause thereof, nor after the expiration of three months from the accrual of such cause." }

/-- Section 33 (calendar dates, validated): a non-suit proceeding needs written notice given on
or after accrual of the cause, commencement at least one calendar month after the notice, and
commencement not after three calendar months from accrual. Suits fall outside s. 33.

* **Limitation boundary.** "three months **from** the accrual": under General Clauses Act, 1897
  s. 9 (`gcaS9Text`), "from" excludes the day of accrual, so the period ends on the corresponding
  date three months on (clamped to month end), which is the last permitted day. Limitation Act
  s. 12(1) is not the source here: it covers only a "suit, appeal or application".
* **Notice boundary.** "at least one month's previous notice" is read **inclusively**: commencing
  on the corresponding date one month after the notice (`notice.addMonths 1`) complies. A
  stricter reading, under which the whole month must have run out before the proceeding begins,
  would move the earliest commencement one day later (1 March instead of 29 February 2024 in
  `armsS33_clock`). The text does not settle the point, so this is an interpretive choice. -/
def armsS33NotBarred (kind : ProceedingKind) (accrual notice commence : Date) : Bool :=
  match kind with
  | .suit => true
  | _ =>
    accrual.valid && notice.valid && commence.valid && accrual.le notice &&
      (notice.addMonths 1).le commence && commence.le (accrual.addMonths 3)

/-- Section 33 with the Limitation Act s. 4 overlay, applied only where s. 4 reaches the
proceeding (an application; not an "other proceeding") and the court was closed on the last day:
commencement on the re-opening day `reopen` (after the expiry date) is then saved. -/
def armsS33NotBarredWithS4 (kind : ProceedingKind) (accrual notice commence : Date)
    (reopen : Option Date) : Bool :=
  match kind with
  | .suit => true
  | _ =>
    let expiry := accrual.addMonths 3
    accrual.valid && notice.valid && commence.valid && accrual.le notice &&
      (notice.addMonths 1).le commence &&
      (commence.le expiry ||
        (limS4Reaches kind &&
          match reopen with
          | some r => r.valid && expiry.lt r && commence.le r
          | none => false))

/-- Section 33 boundaries: cause accrues 31 January 2024; notice the same day; the earliest
commencement is 29 February 2024 (leap-year clamp) and the latest 30 April 2024. Commencing on
1 May is barred for an "other proceeding" even if the court was closed on 30 April, but an
application within Limitation Act s. 4 may be made on the re-opening day. Suits are outside
s. 33. -/
theorem armsS33_clock :
    armsS33NotBarred .otherProceeding ⟨2024, 1, 31⟩ ⟨2024, 1, 31⟩ ⟨2024, 2, 29⟩ = true ∧
    armsS33NotBarred .otherProceeding ⟨2024, 1, 31⟩ ⟨2024, 1, 31⟩ ⟨2024, 2, 28⟩ = false ∧
    armsS33NotBarred .otherProceeding ⟨2024, 1, 31⟩ ⟨2024, 1, 31⟩ ⟨2024, 4, 30⟩ = true ∧
    armsS33NotBarred .otherProceeding ⟨2024, 1, 31⟩ ⟨2024, 1, 31⟩ ⟨2024, 5, 1⟩ = false ∧
    armsS33NotBarredWithS4 .otherProceeding ⟨2024, 1, 31⟩ ⟨2024, 1, 31⟩ ⟨2024, 5, 1⟩
      (some ⟨2024, 5, 1⟩) = false ∧
    armsS33NotBarredWithS4 .application ⟨2024, 1, 31⟩ ⟨2024, 1, 31⟩ ⟨2024, 5, 1⟩
      (some ⟨2024, 5, 1⟩) = true ∧
    armsS33NotBarred .suit ⟨2024, 1, 31⟩ ⟨2024, 1, 31⟩ ⟨2030, 1, 1⟩ = true ∧
    armsS33NotBarred .otherProceeding ⟨2024, 2, 30⟩ ⟨2024, 3, 1⟩ ⟨2024, 4, 1⟩ = false := by
  decide +kernel

/-- Section 33 squeeze: if notice is given later than two months after accrual (here notice on
16 March 2024 for a cause accruing 15 January 2024), **no** commencement date satisfies both
the one-month notice and the three-month limit. -/
theorem armsS33_late_notice_bars_all (commence : Date) :
    armsS33NotBarred .otherProceeding ⟨2024, 1, 15⟩ ⟨2024, 3, 16⟩ commence = false := by
  cases h : armsS33NotBarred .otherProceeding ⟨2024, 1, 15⟩ ⟨2024, 3, 16⟩ commence with
  | false => rfl
  | true =>
    have h1 : (Date.addMonths ⟨2024, 3, 16⟩ 1).le commence = true :=
      z_and_right (z_and_left h)
    have h2 : commence.le (Date.addMonths ⟨2024, 1, 15⟩ 3) = true := z_and_right h
    have k1 : 20240416 ≤ commence.key := of_decide_eq_true h1
    have k2 : commence.key ≤ 20240415 := of_decide_eq_true h2
    exact absurd (Nat.le_trans k1 k2) (by decide)

/-! ## 5. Railways Order, 1962 (President's Order No. 33 of 1962), as amended by Act VIII of 2026 -/

def rlyoArt3Text : StatutoryText :=
  { act := "Railways Order, 1962 (P.O. No. 33 of 1962)"
    citation := "Article 3(1), (2)(a)(i)–(ii)"
    pdfFile := rlyoPdf
    pdfPage := 2
    verbatim := "(1) For the guidance, supervision and management of the Railways in Pakistan there shall be a Railway Board consisting of a Chairperson and members as enlisted in clause (2). (2) The Board shall consist of the following members, namely:- (a) the following shall be ex officio members, namely:- (i) Secretary, Railways Division who shall be the Chairperson of the Board;" }

def rlyoArt3bText : StatutoryText :=
  { act := "Railways Order, 1962 (P.O. No. 33 of 1962)"
    citation := "Article 3(2)(a)(iv)–(v), (2)(b), (3)"
    pdfFile := rlyoPdf
    pdfPage := 3
    verbatim := "(iv) Senior General Manager, Pakistan Railways; and (v) Chief Secretary of each Province or his nominee not below the scale of BPS-20; and (b) three independent members, including at least one female, to be appointed by the Prime Minister. (3) A member, not being an ex officio member, shall hold office for a period of three years and shall be eligible for re-appointment for two further years on the recommendation of the Ministry of Railways." }

/-- A Railway Board as constituted. Ex officio: the Railways Secretary (Chairperson), the
Finance and Planning Secretaries (or BPS-20 nominees), the Senior General Manager, and one
Chief Secretary (or BPS-20 nominee) per Province; plus independent members. -/
structure RailwayBoard where
  provinces          : Nat
  independent        : Nat
  femaleIndependents : Nat
  nomineeMinBps      : Nat
  deriving Repr

def RailwayBoard.exOfficio (b : RailwayBoard) : Nat := 4 + b.provinces

def RailwayBoard.seats (b : RailwayBoard) : Nat := b.exOfficio + b.independent

/-- Article 3(2): exactly three independent members, at least one of them female, a Chief
Secretary seat for each Province, and nominees not below BPS-20. The Order prescribes **no
quorum**. -/
def railwayBoardLawful (b : RailwayBoard) : Bool :=
  decide (0 < b.provinces) && decide (b.independent = 3) && decide (1 ≤ b.femaleIndependents) &&
    decide (b.femaleIndependents ≤ b.independent) && decide (20 ≤ b.nomineeMinBps)

/-- With Pakistan's four Provinces the Board has 8 ex officio and 3 independent members (11);
a Board without a female independent member, or with BPS-19 nominees, is not lawfully
constituted. -/
theorem railwayBoard_composition :
    RailwayBoard.seats ⟨4, 3, 1, 20⟩ = 11 ∧ RailwayBoard.exOfficio ⟨4, 3, 1, 20⟩ = 8 ∧
    railwayBoardLawful ⟨4, 3, 1, 20⟩ = true ∧ railwayBoardLawful ⟨4, 3, 0, 20⟩ = false ∧
    railwayBoardLawful ⟨4, 4, 1, 20⟩ = false ∧ railwayBoardLawful ⟨4, 3, 1, 19⟩ = false := by
  decide +kernel

/-- Article 3(3), read as one three-year term plus at most one re-appointment of two years (on
the Ministry of Railways' recommendation): total independent tenure at most five years.
(The words "for two further years" could also be read as two further terms; this file adopts
the first reading.) Ex officio members serve by virtue of office. -/
def railwayBoardTenureOk (exOfficio reappointedOnRecommendation : Bool) (yearsServed : Nat) :
    Bool :=
  exOfficio || decide (yearsServed ≤ (if reappointedOnRecommendation then 5 else 3))

/-- Article 3(3): three years without re-appointment and five with it are within tenure; a fourth (resp. sixth) year is not. -/
theorem railwayBoard_tenure :
    railwayBoardTenureOk false false 3 = true ∧ railwayBoardTenureOk false false 4 = false ∧
    railwayBoardTenureOk false true 5 = true ∧ railwayBoardTenureOk false true 6 = false := by
  decide +kernel

/-- Roles named on the Board. -/
inductive BoardRole where
  | chairperson
  | seniorGeneralManager
  | otherExOfficio
  | independentMember
  deriving Repr

/-- Article 3(2) after Act VIII of 2026: only independent members are appointed (by the Prime
Minister); the others sit ex officio. -/
def rlyoAppointedByPM : BoardRole → Bool
  | .independentMember => true
  | _ => false

def robSchVAItem14Text : StatutoryText :=
  { act := "Rules of Business, 1973"
    citation := "Schedule V-A, item 14"
    pdfFile := robPdf
    pdfPage := 81
    verbatim := "14. Appointment and terms and conditions of the Chairman, General Manager and Members of Railways Board. Article 3(1) and (4) of President's Order No.33 of 1962." }

/-- Schedule V-A item 14 lists the appointment of the Chairman, the General Manager and the
Members of the Railways Board as Prime Minister's cases. -/
def robVAItem14Lists : BoardRole → Bool
  | .otherExOfficio => false
  | _ => true

/-- **Cross-instrument mismatch:** Schedule V-A item 14 still treats the Chairman and General
Manager as appointments, while the amended Art. 3(2) makes them ex officio (no appointment);
the two agree only on the independent members. -/
theorem railwayBoard_scheduleVA_mismatch :
    robVAItem14Lists .chairperson = true ∧ rlyoAppointedByPM .chairperson = false ∧
    robVAItem14Lists .seniorGeneralManager = true ∧
    rlyoAppointedByPM .seniorGeneralManager = false ∧
    robVAItem14Lists .independentMember = true ∧ rlyoAppointedByPM .independentMember = true := by
  decide +kernel

def rlyoArt4Text : StatutoryText :=
  { act := "Railways Order, 1962 (P.O. No. 33 of 1962)"
    citation := "Article 4(4) and proviso"
    pdfFile := rlyoPdf
    pdfPage := 3
    verbatim := "(4) The Board shall take decision on the construction of new railway lines or the modification, closing or dismantling of any railway line and shall coordinate on rail movements into and from ports: Provided that the Board shall not alter the terms and conditions of any contract relating to the conveyance of defence traffic, alter the priority of movement in respect of defence traffic and close or dismantle any railway line or make any modifications in the defence lines except with the approval of Ministry of Defence." }

def rlyoArt5Text : StatutoryText :=
  { act := "Railways Order, 1962 (P.O. No. 33 of 1962)"
    citation := "Article 5(c)(i)–(ii)"
    pdfFile := rlyoPdf
    pdfPage := 6
    verbatim := "(c) obtain the prior approval of the Provincial Government in respect of__ (i) the Capital and Revenue Budget of the Railway; (ii) the construction of new railway lines or the modification, closing or dismantling of any railway line;" }

/-- Articles 4(4) and 5(c)(ii) read together: a line closure / dismantling needs the Board's
decision, the prior approval of the Provincial Government (Art. 5(c)(ii), still unamended), and,
for any line closure or a modification of defence lines, the Ministry of Defence's approval
(the Art. 4(4) proviso as printed applies the MoD condition to closure of "any railway line"). -/
def rlyoLineClosureLawful (boardDecision provincialApproval modApproval : Bool) : Bool :=
  boardDecision && provincialApproval && modApproval

/-- Even a Board decision with Defence approval is insufficient without the Provincial
Government's prior approval required by the unamended Art. 5(c)(ii). -/
theorem rlyo_board_and_province_overlap :
    rlyoLineClosureLawful true false true = false ∧ rlyoLineClosureLawful true true false = false ∧
    rlyoLineClosureLawful true true true = true := by
  decide +kernel

def rlyoArt4A14Text : StatutoryText :=
  { act := "Railways Order, 1962 (P.O. No. 33 of 1962)"
    citation := "Article 4A(14)"
    pdfFile := rlyoPdf
    pdfPage := 6
    verbatim := "(14) The Board shall require the parties and Pakistan Railways to furnish periodically, but not later than one year, the operating and financial results and any other information that may be necessary." }

/-- Article 4A(14): successive operating / financial results at intervals of no more than one
year (calendar-date reading: next report on or before the anniversary of the last). -/
def rlyoArt4AReportTimely (lastReport nextReport : Date) : Bool :=
  lastReport.valid && nextReport.valid && lastReport.le nextReport &&
    nextReport.le (lastReport.addMonths 12)

/-- Article 4A(14): a report on the anniversary is timely and one a day later is late; from 29 February 2024 the anniversary clamps to 28 February 2025. -/
theorem rlyoArt4A_yearly :
    rlyoArt4AReportTimely ⟨2025, 6, 30⟩ ⟨2026, 6, 30⟩ = true ∧
    rlyoArt4AReportTimely ⟨2025, 6, 30⟩ ⟨2026, 7, 1⟩ = false ∧
    rlyoArt4AReportTimely ⟨2024, 2, 29⟩ ⟨2025, 2, 28⟩ = true ∧
    rlyoArt4AReportTimely ⟨2024, 2, 29⟩ ⟨2025, 3, 1⟩ = false := by
  decide +kernel

def rlyoArt8Text : StatutoryText :=
  { act := "Railways Order, 1962 (P.O. No. 33 of 1962)"
    citation := "Article 8(2)"
    pdfFile := rlyoPdf
    pdfPage := 8
    verbatim := "(2) The Provincial Government shall pay to the Federal Government every year in respect of the Railway transferred to it a return at the rate of four per cent per annum on the Federal Government’s investments made up to the 30th day of June, 1962." }

/-- Article 8(2): the yearly return paid covers four per cent of the investment
(cross-multiplied: `4 × investment ≤ 100 × paid`). -/
def rlyoArt8ReturnSufficient (investmentRs paidRs : Nat) : Bool :=
  decide (4 * investmentRs ≤ 100 * paidRs)

/-- Article 8(2): Rs. 40,000 on Rs. 10 lakh meets four per cent; Rs. 39,999 does not. -/
theorem rlyoArt8_four_percent :
    rlyoArt8ReturnSufficient 1000000 40000 = true ∧
    rlyoArt8ReturnSufficient 1000000 39999 = false := by
  decide +kernel

def rlyoArt9Text : StatutoryText :=
  { act := "Railways Order, 1962 (P.O. No. 33 of 1962)"
    citation := "Article 9(6)"
    pdfFile := rlyoPdf
    pdfPage := 11
    verbatim := "(6) No such person as aforesaid shall, notwithstanding anything contained in any law, be entitled to any compensation because of such transfer." }

/-- Article 9(6): compensation payable to a railway servant because of the statutory transfer of
service is nil, notwithstanding any law. -/
def rlyoTransferCompensation (_claimedRs : Nat) : Nat := 0

/-- Article 9(6): transfer compensation is nil whatever is claimed. -/
theorem rlyoArt9_no_compensation (c : Nat) : rlyoTransferCompensation c = 0 := rfl

/-! ## 6. Railways (Transport of Goods) Act, 1947 (XII of 1947) -/

def rtgS1Text : StatutoryText :=
  { act := "Railways (Transport of Goods) Act, 1947 (XII of 1947)"
    citation := "Long title; Section 1(3)"
    pdfFile := rtgPdf
    pdfPage := 2
    verbatim := "An Act to confer for a limited period special powers for regulating the transport of goods on railways. | (3) It shall come into force on the 25th day of March 1947, and shall remain in force for thirty | one years only." }

def rtgCommencement : Date := ⟨1947, 3, 25⟩

/-- Section 1(3): 31 years from commencement (Act 46 of 1973 substituted "thirty-one" for
"twenty-six"). -/
def rtgExpiry : Date := rtgCommencement.addMonths (31 * 12)

/-- In force on `d` iff `25 Mar 1947 ≤ d < 25 Mar 1978` (the 31 years counted inclusive of the
commencement day), for a valid date `d`. -/
def rtgInForce (d : Date) : Bool :=
  d.valid && rtgCommencement.le d && d.lt rtgExpiry

/-- **Sunset:** on the face of the printed text the Act ran out on 24 March 1978; it is not in
force on 25 March 1978 or on 11 May 2026 (the date to which the Rules of Business are amended),
although the Pakistan Code still prints it. Invalid dates are rejected. -/
theorem rtg_sunset :
    rtgExpiry.key = 19780325 ∧
    rtgInForce ⟨1947, 3, 25⟩ = true ∧ rtgInForce ⟨1947, 3, 24⟩ = false ∧
    rtgInForce ⟨1978, 3, 24⟩ = true ∧ rtgInForce ⟨1978, 3, 25⟩ = false ∧
    rtgInForce ⟨2026, 5, 11⟩ = false ∧ rtgInForce ⟨1977, 2, 29⟩ = false := by
  decide +kernel

def rtgS2Text : StatutoryText :=
  { act := "Railways (Transport of Goods) Act, 1947 (XII of 1947)"
    citation := "Section 2(2)"
    pdfFile := rtgPdf
    pdfPage := 3
    verbatim := "(2) For the purposes of this Act the transport of goods shall be deemed to be sponsored only if such transport__ (a) is required on the written demand of, or (b) is in accordance with any programme of transport drawn up in writing by, or (c) is certified in this behalf on the consignment note relating to the goods by__ the Federal Government, a Provincial Government * * * or the Government of an Acceding State, or any person authorised in writing in this behalf by any such Government as aforesaid" }

inductive SponsorMode where
  | writtenDemand
  | writtenProgramme
  | consignmentNoteCertificate
  | oralRequest
  deriving Repr

inductive SponsorBody where
  | federalGovernment
  | provincialGovernment
  | accedingStateGovernment
  | authorisedInWriting
  | privateParty
  deriving Repr

/-- Section 2(2): sponsored **only** if by one of the three written modes and by a Government
(or a person authorised in writing by one). The "Acceding State" limb is obsolete. -/
def rtgSponsored (mode : SponsorMode) (body : SponsorBody) : Bool :=
  (match mode with | .oralRequest => false | _ => true) &&
    (match body with | .privateParty => false | _ => true)

/-- Section 2(2): a Provincial Government's consignment-note certificate sponsors; an oral request, or a private party's written demand, does not. -/
theorem rtgS2_sponsored :
    rtgSponsored .consignmentNoteCertificate .provincialGovernment = true ∧
    rtgSponsored .oralRequest .federalGovernment = false ∧
    rtgSponsored .writtenDemand .privateParty = false := by
  decide +kernel

def rtgS3Text : StatutoryText :=
  { act := "Railways (Transport of Goods) Act, 1947 (XII of 1947)"
    citation := "Section 3(a)(i)–(ii), (b)"
    pdfFile := rtgPdf
    pdfPage := 4
    verbatim := "(i) for the transport of the goods specified in the second column of the Schedule, on compliance with the conditions, if any set out in the corresponding entry in the third column thereof, or (ii) if the Federal Government or the person so authorized deems it necessary for reasons of urgent public interest, for the transport of any goods or classes of goods not so specified, or (b) to refuse to carry such goods or classes of goods as may be specified in the order, either absolutely or between places so specified. | 4. Directions to be complied with. Notwithstanding anything to the contrary contained in the Railways Act, 1890 (IX of 1890), every railway administration shall be bound to comply with any direction given to it under section 3." }

def rtgScheduleText : StatutoryText :=
  { act := "Railways (Transport of Goods) Act, 1947 (XII of 1947)"
    citation := "Schedule, items 1, 2 and 6"
    pdfFile := rtgPdf
    pdfPage := 5
    verbatim := "1. Stores (including medical stores) for relief in time of famine, rehabilitation of refugees, or other emergency. When transport is sponsored. | 2. Arms, ammunitions, stores and equipment of Military and police, and stores and equipment of other Government Departments. Do. | 6. Petroleum and all petroleum products, insecticides, water proofing compounds, explosives, arms and ammunitions. | When consigned by Oil Companies or dealers and importers of explosives, petroleum products, arms and ammunitions." }

def rtgScheduleItem8Text : StatutoryText :=
  { act := "Railways (Transport of Goods) Act, 1947 (XII of 1947)"
    citation := "Schedule, items 8, 11 and 14"
    pdfFile := rtgPdf
    pdfPage := 6
    verbatim := "8. Empty gunnies and other containers for food, petroleum and petroleum products, and other industrial products. 9. Fuels | 11. Cattle food and cattle fodder, manners and seeds. Nil. | 14. Plant, stores and raw materials for and finished products of the following" }

/-- Third-column condition of a Schedule item. `notPrinted`: the column is blank. That is so for
items 8 and 14 only: neither a condition nor "Nil." is printed against either, while the 17
"Nil." entries cover items 3–5, 7, 9–13 and 15–22. -/
inductive ScheduleCondition where
  | whenSponsored
  | nilCondition
  | consignedByTradeImporters
  | notPrinted
  deriving Repr

/-- Section 3(a)(i) Schedule, items 1–22 (item 2's "Do." repeats item 1). -/
def rtgScheduleCondition (item : Nat) : Option ScheduleCondition :=
  if item = 1 ∨ item = 2 then some .whenSponsored
  else if item = 6 then some .consignedByTradeImporters
  else if item = 8 ∨ item = 14 then some .notPrinted
  else if 1 ≤ item ∧ item ≤ 22 then some .nilCondition
  else none

/-- Section 3(a): a preference direction may cover a Schedule item if its printed condition is
met; any goods (listed or not) if urgent public interest is found under s. 3(a)(ii). For the
blank items 8 and 14 the condition is treated as unmet unless s. 3(a)(ii) is used. That is an
interpretive choice: a blank column might instead be read as "no condition", like "Nil.". -/
def rtgPreferenceAvailable (item : Nat) (sponsored tradeConsignor urgentPublicInterest : Bool) :
    Bool :=
  urgentPublicInterest ||
    match rtgScheduleCondition item with
    | some .whenSponsored => sponsored
    | some .nilCondition => true
    | some .consignedByTradeImporters => tradeConsignor
    | some .notPrinted => false
    | none => false

/-- Schedule: relief stores need sponsorship; item 2 ("Do.") likewise; petroleum needs a trade
consignor; items 8 and 14 have no printed condition (unlike the "Nil." items 13 and 15) and need
urgent public interest; unlisted goods need urgent public interest. -/
theorem rtg_schedule_conditions :
    rtgPreferenceAvailable 1 false false false = false ∧
    rtgPreferenceAvailable 2 true false false = true ∧
    rtgPreferenceAvailable 6 false true false = true ∧
    rtgPreferenceAvailable 5 false false false = true ∧
    rtgPreferenceAvailable 8 true true false = false ∧
    rtgPreferenceAvailable 14 true true false = false ∧
    rtgPreferenceAvailable 14 false false true = true ∧
    rtgPreferenceAvailable 13 false false false = true ∧
    rtgPreferenceAvailable 15 false false false = true ∧
    rtgPreferenceAvailable 23 false false false = false ∧
    rtgPreferenceAvailable 23 false false true = true := by
  decide +kernel

/-! ## 7. Stage-Carriages Act, 1861 (XVI of 1861) -/

def stageS1Text : StatutoryText :=
  { act := "Stage-Carriages Act, 1861 (XVI of 1861)"
    citation := "Sections 1–3"
    pdfFile := stagePdf
    pdfPage := 3
    verbatim := "1. Definition of stage-carriage. Every carriage drawn by one or more | horses which shall ordinarily be used for the purpose of conveying passengers for hire to or from any place in Pakistan shall, without regard to the form or construction of such carriage, be deemed to be a stage-carriage within the meaning of this Act: | 2. Carriage to be licensed. No carriage shall be used as a stage-carriage unless licensed by a | 3. Power to refuse license. The Magistrate * * * to whom the application for a license of stage-carriage is made may refuse to license the same if he shall be of opinion that such stage-carriage is unserviceable or is unsafe or unfit for public accommodation or use. | the largest number of passengers and the greatest weight of luggage to be carried in or on such carriage, the number of horses by which such carriage is to be drawn" }

/-- Section 1 (with s. 21: "horses" includes any draught animal): a stage-carriage is an
animal-drawn carriage ordinarily used to carry passengers for hire. -/
def stageIsStageCarriage (animalDrawn ordinarilyForHire : Bool) : Bool :=
  animalDrawn && ordinarilyForHire

/-- Section 1: an animal-drawn carriage ordinarily plying for hire is a stage-carriage; one not animal-drawn is not. -/
theorem stageS1_definition :
    stageIsStageCarriage true true = true ∧ stageIsStageCarriage false true = false := by
  decide +kernel

def stageS4Text : StatutoryText :=
  { act := "Stage-Carriages Act, 1861 (XVI of 1861)"
    citation := "Section 4"
    pdfFile := stagePdf
    pdfPage := 3
    verbatim := "For every such license there shall be paid by the proprietor of the stage-carriage the sum of five rupees or such less sum as the Provincial Government may fix, and such license shall be in force for one year from the date thereof." }

/-- Section 4: the fee is Rs. 5, or any lesser sum the Provincial Government fixes. -/
def stageLicenceFee (provincialLesserSum : Option Nat) : Nat :=
  match provincialLesserSum with
  | some s => if s < 5 then s else 5
  | none => 5

/-- Section 4: "in force for one year **from** the date thereof". This file reads "from" in
every clock as excluding the day it names (the General Clauses Act s. 9 rule; `gcaS9Text`).
Section 9(2) extends that rule only to Central Acts made after 3 January 1868, so for this 1861
Act it is borrowed as the general rule of construction, not applied by statute. So the year runs
from the day after the licence date to the corresponding date one year on, inclusive; the licence
is also in force on its own date. In force on `d` iff `issue ≤ d ≤ issue + 12 months`. -/
def stageLicenceInForce (issue d : Date) : Bool :=
  issue.valid && d.valid && issue.le d && d.le (issue.addMonths 12)

/-- Section 4: the fee is Rs. 5, or a lesser provincially fixed sum (Rs. 3), but a higher figure (Rs. 8) does not raise it; a licence of 1 July 2025 is still in force on 1 July 2026 (the last day of the year counted from 2 July 2025) but not on 2 July 2026. -/
theorem stageS4_fee_and_year :
    stageLicenceFee none = 5 ∧ stageLicenceFee (some 3) = 3 ∧ stageLicenceFee (some 8) = 5 ∧
    stageLicenceInForce ⟨2025, 7, 1⟩ ⟨2026, 6, 30⟩ = true ∧
    stageLicenceInForce ⟨2025, 7, 1⟩ ⟨2026, 7, 1⟩ = true ∧
    stageLicenceInForce ⟨2025, 7, 1⟩ ⟨2026, 7, 2⟩ = false := by
  decide +kernel

def stageS6Text : StatutoryText :=
  { act := "Stage-Carriages Act, 1861 (XVI of 1861)"
    citation := "Sections 6–9"
    pdfFile := stagePdf
    pdfPage := 4
    verbatim := "6. Penalty for letting carriage without having particulars painted. The proprietor of any licensed stage-carriage who shall let such stage-carriage for hire without the particulars specified in section 3 being painted on such carriage in the manner directed in the last preceding section shall be liable to a fine not exceeding one hundred rupees. | 7. Penalty for letting for hire unlicensed carriage. Whoever lets for hire any stage-carriage without the same being licensed as provided by this Act, shall be liable, on a first conviction, to a fine not exceeding one hundred rupees, and on any subsequent conviction, to a fine which may extend to five hundred rupees. | 8. Penalty for allowing carriage to be drawn by fewer animals or more passengers, etc., to be carried than provided by license. Any proprietor, or agent of a proprietor, or any driver of a licensed stage-carriage, who knowingly permits such carriage to be drawn by a less number of horses, or who knowingly permits a larger number of passengers, or a greater weight of luggage, to be carried by such stage-carriage than shall be provided by the license, shall be liable on a first conviction to a fine not exceeding one hundred rupees, and on any subsequent conviction, to a fine which may extend to five hundred rupees. | In every case where such stage-carriage shall be proved to have been drawn by a less number of horses, or to have carried a larger number of passengers or a greater weight of luggage, than shall be provided by the license, the proprietor of such carriage shall be held to have knowingly permitted such offence, unless he shall prove that the offence was not committed with his connivance, and that he had taken every reasonable precaution and had made reasonable provision to prevent the commission of the offence. | 9. Penalty for ill-treating animals. Any person who shall cruelly beat, ill-treat, over-drive, abuse, torture or cause or procure to be cruelly beaten, ill-treated, over-driven, abused or tortured, any horse employed in drawing or harnessed to any stage-carriage, or who shall harness to or drive in any stage-carriage any horse which from sickness, age, wounds or other cause is unfit to be driven in such stage-carriage, shall for every such offence be liable to a fine not exceeding one hundred rupees." }

/-- Fine-only band with ceiling `cap` rupees. -/
def fineOnlyBand (cap : Nat) : SentenceBand :=
  { unit := .months, maxTerm := 0, maxFine := some cap, description := .unstated, mode := .fineOnly }

/-- Sections 7 and 8: Rs. 100 on a first conviction, Rs. 500 on any subsequent conviction
(fine only). Sections 6, 9 and 12: Rs. 100. -/
def stageRepeatBand (priorConvictions : Nat) : SentenceBand :=
  if priorConvictions = 0 then fineOnlyBand 100 else fineOnlyBand 500

/-- Section 8: the licensed limits are breached by more passengers, more luggage, or fewer
horses than the licence provides. -/
def stageS8Overload (licPassengers passengers licLuggage luggage licHorses horses : Nat) : Bool :=
  decide (licPassengers < passengers) || decide (licLuggage < luggage) || decide (horses < licHorses)

/-- Section 8 presumption: the proprietor is held to have knowingly permitted an overload unless
he proves all three of: no connivance, every reasonable precaution, reasonable provision. -/
def stageS8ProprietorLiable (overload noConnivance reasonablePrecaution reasonableProvision : Bool) :
    Bool :=
  overload && !(noConnivance && reasonablePrecaution && reasonableProvision)

/-- Sections 7–8: a first conviction caps at Rs. 100 and a repeat at Rs. 500, never imprisonment;
one extra passenger over a 12-passenger licence is an overload; the proprietor escapes only by
proving all three statutory matters. -/
theorem stage_capacity_and_tiers :
    sentenceLawful (stageRepeatBand 0) 0 .simple 100 false = true ∧
    sentenceLawful (stageRepeatBand 0) 0 .simple 101 false = false ∧
    sentenceLawful (stageRepeatBand 1) 0 .simple 500 false = true ∧
    sentenceLawful (stageRepeatBand 1) 0 .simple 501 false = false ∧
    sentenceLawful (stageRepeatBand 1) 1 .simple 0 false = false ∧
    stageS8Overload 12 13 200 200 2 2 = true ∧ stageS8Overload 12 12 200 200 2 2 = false ∧
    stageS8Overload 12 10 200 150 2 1 = true ∧
    stageS8ProprietorLiable true true true false = true ∧
    stageS8ProprietorLiable true true true true = false := by
  decide +kernel

def stageS11Text : StatutoryText :=
  { act := "Stage-Carriages Act, 1861 (XVI of 1861)"
    citation := "Sections 11–13"
    pdfFile := stagePdf
    pdfPage := 5
    verbatim := "11. Penalty for not conforming to provisions of section 5. In any station or place in which a Magistrate shall reside and be, any police-officer may, in any place within two miles of the office of such Magistrate, seize any stage-carriage with the horse harnessed thereto, if the full particulars of the license of such stage carriage be not distinctly painted on such stage-carriage in the manner provided in section 5 of this Act. | and if such fine be not paid, such stage-carriage and horse may be detained for twenty days as security for the payment thereof; and if the fine be not sooner paid, they may be sold and the proceeds applied (so far as they extend) to the payment of the said fine, and all costs and charges incurred on account of the detention and sale; and the surplus (if any), when claimed, shall be paid to the proprietor of such carriage and horse; and if such surplus be not claimed within a further period of two months from such sale, the same shall be forfeited to the State. | 12. Penalty for misconduct on part of drivers. If any driver of any stage-carriage, or any other person having the care thereof, shall, through intoxication, neglect or by wanton or furious driving or by any other misconduct, endanger the safety of any passenger or other person, or shall injure or endanger the property of the proprietor of such stage-carriage or of any other person, every such person so offending shall be liable to a fine not exceeding one hundred rupees. | 13. Penalty when recoverable from proprietor. Whenever the driver of any stage-carriage or the owner of any horse employed in drawing any stage-carriage shall have committed any offence against this Act for the commission whereof any penalty is by this Act imposed, other than an offence specified in section 8, | the Magistrate may discharge the proprietor from such penalty, and shall levy the same upon such driver or owner when found." }

/-- Section 11: seizure is lawful only within two miles (3,520 yards) of the Magistrate's office
where particulars are not painted. -/
def stageS11SeizureLawful (yardsFromOffice : Nat) (particularsNotPainted : Bool) : Bool :=
  particularsNotPainted && decide (yardsFromOffice ≤ 3520)

/-- Section 11: if the fine is unpaid, the carriage and horse "may be detained for twenty days"
and only then, "if the fine be not sooner paid", sold. Day counter, with the fine imposed (and
detention beginning) on `fineDay`. As with the other clocks in this file, the starting day is
excluded, so the twenty full days of detention are days `fineDay + 1` to `fineDay + 20`, and sale
opens on day `fineDay + 21`. -/
def stageS11SaleOpen (fineDay saleDay : Nat) (finePaid : Bool) : Bool :=
  !finePaid && decide (fineDay + 20 < saleDay)

/-- Section 11: the surplus is forfeited to the State if unclaimed "within a further period of
two months from such sale" (calendar dates; the sale day is excluded, so the last day for a claim
is the corresponding date two months on, and forfeiture bites the day after). -/
def stageS11SurplusForfeited (sale today : Date) (claimed : Bool) : Bool :=
  !claimed && sale.valid && today.valid && (sale.addMonths 2).lt today

/-- Section 12: wanton or furious driving etc. — fine up to Rs. 100 only. -/
def stageS12Band : SentenceBand := fineOnlyBand 100

/-- Section 11–12: 3,520 yards is within the seizure radius and 3,521 is not; sale may follow
only after twenty full days of detention (day 21, not day 20); surplus unclaimed beyond two months
is forfeited; furious driving carries a fine of at most Rs. 100 and no imprisonment. -/
theorem stage_seizure_detention_misconduct :
    stageS11SeizureLawful 3520 true = true ∧ stageS11SeizureLawful 3521 true = false ∧
    stageS11SaleOpen 0 20 false = false ∧ stageS11SaleOpen 0 21 false = true ∧
    stageS11SaleOpen 0 30 true = false ∧
    stageS11SurplusForfeited ⟨2025, 1, 10⟩ ⟨2025, 3, 10⟩ false = false ∧
    stageS11SurplusForfeited ⟨2025, 1, 10⟩ ⟨2025, 3, 11⟩ false = true ∧
    stageS11SurplusForfeited ⟨2025, 1, 10⟩ ⟨2025, 3, 11⟩ true = false ∧
    sentenceLawful stageS12Band 0 .simple 100 false = true ∧
    sentenceLawful stageS12Band 1 .simple 0 false = false := by
  decide +kernel

/-- Section 13: for any offence other than one under s. 8, the proprietor is liable to the
penalty when the driver / horse-owner is unknown, cannot be found, or the penalty cannot be
recovered from him. -/
def stageS13ProprietorLiable (isS8Offence offenderUnavailableOrUnrecoverable : Bool) : Bool :=
  !isS8Offence && offenderUnavailableOrUnrecoverable

/-- Section 13 proviso: a liable proprietor who proves all four matters (no privity or knowledge,
no benefit, endeavour to find the offender, and all in his power to recover) becomes **eligible**
for discharge. The text says "the Magistrate **may** discharge": proof opens a discretion and
does not exonerate him automatically. -/
def stageS13ProprietorDischargePermitted (isS8Offence offenderUnavailableOrUnrecoverable
    noPrivity noBenefit endeavouredToFind didAllToRecover : Bool) : Bool :=
  stageS13ProprietorLiable isS8Offence offenderUnavailableOrUnrecoverable &&
    (noPrivity && noBenefit && endeavouredToFind && didAllToRecover)

/-- Section 13 outcome: the proprietor bears the penalty unless discharge is permitted **and** the
Magistrate exercises the discretion to discharge him. -/
def stageS13ProprietorBearsPenalty (isS8Offence offenderUnavailableOrUnrecoverable
    noPrivity noBenefit endeavouredToFind didAllToRecover magistrateDischarges : Bool) : Bool :=
  stageS13ProprietorLiable isS8Offence offenderUnavailableOrUnrecoverable &&
    !(stageS13ProprietorDischargePermitted isS8Offence offenderUnavailableOrUnrecoverable
        noPrivity noBenefit endeavouredToFind didAllToRecover && magistrateDischarges)

/-- Section 13: the proprietor is liable where the driver cannot be found, but not for a s. 8
offence, and not where the offender is available and the penalty recoverable. Proving all four
proviso matters makes discharge permissible, and he escapes only if the Magistrate then
discharges him; if the Magistrate declines, he still bears the penalty. Proving three is not
enough. -/
theorem stageS13_vicarious :
    stageS13ProprietorLiable false true = true ∧
    stageS13ProprietorLiable true true = false ∧
    stageS13ProprietorLiable false false = false ∧
    stageS13ProprietorDischargePermitted false true true true true true = true ∧
    stageS13ProprietorDischargePermitted false true true true true false = false ∧
    stageS13ProprietorBearsPenalty false true true true true true true = false ∧
    stageS13ProprietorBearsPenalty false true true true true true false = true ∧
    stageS13ProprietorBearsPenalty false true true true true false true = true := by
  decide +kernel

def stageS18Text : StatutoryText :=
  { act := "Stage-Carriages Act, 1861 (XVI of 1861)"
    citation := "Section 18"
    pdfFile := stagePdf
    pdfPage := 6
    verbatim := "for any term not exceeding two calendar months when the amount of penalty shall not exceed fifty rupees, and for any term not exceeding four calendar months when the amount shall not exceed one hundred rupees, and for any term not exceeding six calendar months in any other case, the commitment to be determinable in each of the cases aforesaid on payment of the amount." }

/-- Section 18: maximum commitment (calendar months) in default of distress, by penalty amount. -/
def stageS18MaxMonths (penaltyRs : Nat) : Nat :=
  if penaltyRs ≤ 50 then 2 else if penaltyRs ≤ 100 then 4 else 6

/-- Section 18: Rs. 50 → 2 months; Rs. 51 and Rs. 100 → 4 months; Rs. 101 and Rs. 500 → 6 months. -/
theorem stageS18_tiers :
    stageS18MaxMonths 50 = 2 ∧ stageS18MaxMonths 51 = 4 ∧ stageS18MaxMonths 100 = 4 ∧
    stageS18MaxMonths 101 = 6 ∧ stageS18MaxMonths 500 = 6 := by
  decide +kernel

/-- Section 18: the default ceiling never decreases as the penalty grows. -/
theorem stageS18_monotone {a b : Nat} (h : a ≤ b) : stageS18MaxMonths a ≤ stageS18MaxMonths b := by
  unfold stageS18MaxMonths
  by_cases hb50 : b ≤ 50
  · rw [if_pos (Nat.le_trans h hb50), if_pos hb50]; exact Nat.le_refl 2
  · rw [if_neg hb50]
    by_cases hb100 : b ≤ 100
    · rw [if_pos hb100]
      by_cases ha50 : a ≤ 50
      · rw [if_pos ha50]; decide
      · rw [if_neg ha50, if_pos (Nat.le_trans h hb100)]; exact Nat.le_refl 4
    · rw [if_neg hb100]
      by_cases ha50 : a ≤ 50
      · rw [if_pos ha50]; decide
      · rw [if_neg ha50]
        by_cases ha100 : a ≤ 100
        · rw [if_pos ha100]; decide
        · rw [if_neg ha100]; exact Nat.le_refl 6

def stageS20AText : StatutoryText :=
  { act := "Stage-Carriages Act, 1861 (XVI of 1861)"
    citation := "Sections 20A(3), 22 and 23"
    pdfFile := stagePdf
    pdfPage := 7
    verbatim := "(3) In making any rule under this section, the Provincial Government may direct that a breach thereof shall be punishable with fine which may extend to one hundred rupees. | 22. Extent of Act. This Act, as amended by subsequent Acts, extends to the whole of Pakistan; but it shall not apply to carriages ordinarily plying for hire within the limits of any municipality or cantonment or other place in which any law for the regulation of carriages is for the time being in force. 23. Power to Provincial Government to exempt. The Provincial Government may, by notifications in the official Gazette, exempt any carriages or class of carriages from all or any of the provisions of this Act." }

def stageIctRepealText : StatutoryText :=
  { act := "Stage-Carriages Act, 1861 (XVI of 1861)"
    citation := "Title footnote 2"
    pdfFile := stagePdf
    pdfPage := 3
    verbatim := "This Act has been repealed to the extent of Islamabad Capital Territory, see Ordinance: No. 27 of 1981, s. 4 and 3rd sch." }

/-- Section 20A(3): a rule breach may carry a fine of at most Rs. 100. -/
def stageS20ABand : SentenceBand := fineOnlyBand 100

/-- Extent: the Act does not reach (i) Islamabad Capital Territory, where it has been repealed
(title footnote 2: Ordinance XXVII of 1981, s. 4 and 3rd Sch.); (ii) carriages plying within a
municipality, cantonment or other place with its own carriage law in force (s. 22); or
(iii) carriages the Provincial Government has exempted by Gazette notification (s. 23). Because
s. 23 allows exemption "from all or any of the provisions", the caller sets
`exemptByProvincialGovtUnderSec23` when the exemption covers the provision in question. -/
def stageActApplies (inIslamabadCapitalTerritory withinRegulatedLocality
    exemptByProvincialGovtUnderSec23 : Bool) : Bool :=
  !inIslamabadCapitalTerritory && !withinRegulatedLocality && !exemptByProvincialGovtUnderSec23

/-- Sections 20A(3), 22 and 23 and the ICT repeal: a Rs. 100 rule fine is lawful and Rs. 101 is not; the Act applies outside ICT to a non-exempt carriage in an unregulated place, but not in ICT, not within a regulated locality, and not to a s. 23-exempted carriage. -/
theorem stage_rules_and_extent :
    sentenceLawful stageS20ABand 0 .simple 100 false = true ∧
    sentenceLawful stageS20ABand 0 .simple 101 false = false ∧
    stageActApplies false false false = true ∧
    stageActApplies true false false = false ∧
    stageActApplies false true false = false ∧
    stageActApplies false false true = false := by
  decide +kernel

/-! ## 8. Hackney-carriage Act, 1879 (XIV of 1879) -/

def hackS3Text : StatutoryText :=
  { act := "Hackney-carriage Act, 1879 (XIV of 1879)"
    citation := "Section 3"
    pdfFile := hackPdf
    pdfPage := 2
    verbatim := "3. Application of Act to municipalities. The Provincial Government concerned may, by notification in the official Gazette, apply this Act to any municipalities in the the Punjab or the District of Sylhet in East Pakistan." }

inductive HackneyArea where
  | punjabMunicipality
  | sylhetMunicipality
  | otherMunicipality
  deriving Repr

def hackIctRepealText : StatutoryText :=
  { act := "Hackney-carriage Act, 1879 (XIV of 1879)"
    citation := "Title footnote 1"
    pdfFile := hackPdf
    pdfPage := 2
    verbatim := "This Act has been repealed to the extent of Islamabad Capital Territory, see Ordinance No. XXVII of 1981, s. 4 and 3rd Sch." }

/-- Section 3 as printed: the Act may be applied to municipalities in the Punjab or the District
of Sylhet (now outside Pakistan); rules then bind only after Commissioner confirmation. (No
Islamabad Capital Territory area is modelled: the Act is repealed there, `hackIctRepealText`.) -/
def hackApplicable (a : HackneyArea) (notified : Bool) : Bool :=
  notified && (match a with | .otherMunicipality => false | _ => true)

/-- Section 3 as printed: a notified Punjab municipality is covered, another is not, and the obsolete Sylhet limb remains on the face of the text. -/
theorem hackS3_application :
    hackApplicable .punjabMunicipality true = true ∧
    hackApplicable .otherMunicipality true = false ∧
    hackApplicable .sylhetMunicipality true = true := by
  decide +kernel

def hackS5Text : StatutoryText :=
  { act := "Hackney-carriage Act, 1879 (XIV of 1879)"
    citation := "Section 5"
    pdfFile := hackPdf
    pdfPage := 3
    verbatim := "5. Power to extend operation of rule beyond limits of municipality or cantonment. The authority making any rules under this Act may with the sanction of the Commissioner extend their operation to any railway-station, or specified part of a road, not more than six miles from the local limits of the municipality" }

/-- Section 5: extension to a railway-station or road section not more than six miles
(10,560 yards) beyond municipal limits, with the Commissioner's sanction. -/
def hackS5ExtensionLawful (yardsBeyondLimits : Nat) (commissionerSanction : Bool) : Bool :=
  commissionerSanction && decide (yardsBeyondLimits ≤ 10560)

/-- Section 5: 10,560 yards (six miles) beyond the limits is lawful, 10,561 is not, and nothing is lawful without the Commissioner's sanction. -/
theorem hackS5_six_miles :
    hackS5ExtensionLawful 10560 true = true ∧ hackS5ExtensionLawful 10561 true = false ∧
    hackS5ExtensionLawful 100 false = false := by
  decide +kernel

def hackS7Text : StatutoryText :=
  { act := "Hackney-carriage Act, 1879 (XIV of 1879)"
    citation := "Sections 6(k), 7, 9, 10"
    pdfFile := hackPdf
    pdfPage := 4
    verbatim := "(k) limit the number of persons, and the weight of property, which may be conveyed by any such carriage; | 7. Penalty for breach of rules. Any person breaking any rule made under this Act shall be punished with fine which may extend to fifty rupees. | Any sum determined to be due or directed to be paid under this section shall be recoverable as if it were a fine. The decision of any Magistrate or Bench in any case under this section shall be final. | Any driver neglecting or refusing to comply with such requisition shall be punished with imprisonment for a term which may extend to one month, or with fine not exceeding fifty rupees, or with both." }

/-- Section 6(k) rule on passenger number: carrying more persons than the rule allows breaches
the rule (then punishable under s. 7). -/
def hackPassengerRuleBreached (ruleLimit carried : Nat) : Bool := decide (ruleLimit < carried)

/-- Section 7: rule breach — fine up to Rs. 50 only. -/
def hackS7Band : SentenceBand := fineOnlyBand 50

/-- Section 10: a driver refusing to drive the hirer to court — up to one month, or up to
Rs. 50, or both. -/
def hackS10Band : SentenceBand :=
  { unit := .months, maxTerm := 1, maxFine := some 50, description := .unstated,
    mode := .eitherOrBoth }

/-- Sections 6(k), 7, 10: carrying five under a four-person rule breaches it; a s. 7 fine caps at Rs. 50 with no imprisonment; s. 10 allows one month with Rs. 50 but not two months. -/
theorem hack_penalties :
    hackPassengerRuleBreached 4 5 = true ∧ hackPassengerRuleBreached 4 4 = false ∧
    sentenceLawful hackS7Band 0 .simple 50 false = true ∧
    sentenceLawful hackS7Band 0 .simple 51 false = false ∧
    sentenceLawful hackS7Band 1 .simple 0 false = false ∧
    sentenceLawful hackS10Band 1 .simple 50 false = true ∧
    sentenceLawful hackS10Band 2 .simple 0 false = false := by
  decide +kernel

/-! ## 9. Obstructions in Fairways Act, 1881 (XVI of 1881) -/

def fairS1Text : StatutoryText :=
  { act := "Obstructions in Fairways Act, 1881 (XVI of 1881)"
    citation := "Sections 1 (saving) and 2"
    pdfFile := fairPdf
    pdfPage := 2
    verbatim := "But nothing herein contained shall apply to vessels belonging to, or hired by a contract made on behalf of, the Government. | 2. Federal Government empowered to remove or destroy obstruction in fairway. Whenever, in any fairway leading to any port in Pakistan, any vessel is sunk, stranded or abandoned, or any fishing-stake, timber of other thing is placed or left, the Federal Government may, if in its opinion such thing is, or is likely to become, an obstruction or danger to navigation,-" }

/-- Sections 1–2: removal / destruction power over a thing in a fairway leading to a port, if
it is (or is likely to become) an obstruction or danger to navigation, but never over a
Government-owned or Government-hired vessel. -/
def fairRemovalPower (inFairwayToPort obstructionOrDanger governmentVessel : Bool) : Bool :=
  inFairwayToPort && obstructionOrDanger && !governmentVessel

/-- Sections 1–2: an obstruction in a fairway may be removed; not a Government vessel, and not a thing that is no obstruction or danger. -/
theorem fair_removal_power :
    fairRemovalPower true true false = true ∧ fairRemovalPower true true true = false ∧
    fairRemovalPower true false false = false := by
  decide +kernel

def fairS5Text : StatutoryText :=
  { act := "Obstructions in Fairways Act, 1881 (XVI of 1881)"
    citation := "Sections 4–6"
    pdfFile := fairPdf
    pdfPage := 3
    verbatim := "4. Notice of removal to be given by Federal Government. The Federal Government shall, whenever anything is removed under section 2, publish in the official Gazette a notification containing a description of such thing, and the time at which and the place from which the same was so removed. | 5. Things removed may, in certain cases, be sold. If, after publishing such notification, such thing is unclaimed, or if the person claiming the same fails to pay the amount due for the said expenses and any customs-duties or other charges properly incurred by the Federal Government in respect thereof, the Federal Government may sell such thing by public auction, if it is of a perishable nature, forthwith, and, if it is not of a perishable nature, at any time not less than six months after publishing such notification as aforesaid. | 6. Proceeds how applied. On realizing the proceeds of such sale, the amount due for expenses and charges as aforesaid, together with the expenses of the sale, shall be deducted therefrom, and the surplus (if any) shall be paid to the owner of the thing sold, or, if no such person appear and claim such surplus, shall be held in deposit for payment, without interest, to any person thereafter establishing his right to the same: Provided that he makes the claim within one year from the date of the sale." }

/-- Section 5: sale after the s. 4 notification, if the thing is unclaimed or the claimant fails
to pay; perishables forthwith, others not less than six calendar months after the notification. -/
def fairS5SaleLawful (notification sale : Date) (unclaimedOrUnpaid perishable : Bool) : Bool :=
  unclaimedOrUnpaid && notification.valid && sale.valid && notification.le sale &&
    (perishable || (notification.addMonths 6).le sale)

/-- Section 6: surplus = proceeds less expenses, charges and sale costs (floored at 0). -/
def fairS6Surplus (proceeds expensesAndCharges saleCosts : Nat) : Nat :=
  proceeds - (expensesAndCharges + saleCosts)

/-- Section 6 proviso: a claim to the deposited surplus within one year from the sale. -/
def fairS6ClaimTimely (sale claim : Date) : Bool :=
  sale.valid && claim.valid && sale.le claim && claim.le (sale.addMonths 12)

/-- Sections 5–6: a non-perishable thing notified on 10 January 2025 may be sold on 10 July 2025 but not on 9 July; a perishable thing at once; nothing may be sold while the owner has claimed and paid; the surplus on Rs. 1 lakh less Rs. 65,000 is Rs. 35,000; a claim on the sale anniversary is timely and the next day late. -/
theorem fair_sale_and_surplus :
    fairS5SaleLawful ⟨2025, 1, 10⟩ ⟨2025, 7, 10⟩ true false = true ∧
    fairS5SaleLawful ⟨2025, 1, 10⟩ ⟨2025, 7, 9⟩ true false = false ∧
    fairS5SaleLawful ⟨2025, 1, 10⟩ ⟨2025, 1, 10⟩ true true = true ∧
    fairS5SaleLawful ⟨2025, 1, 10⟩ ⟨2025, 9, 1⟩ false false = false ∧
    fairS6Surplus 100000 60000 5000 = 35000 ∧
    fairS6ClaimTimely ⟨2025, 3, 1⟩ ⟨2026, 3, 1⟩ = true ∧
    fairS6ClaimTimely ⟨2025, 3, 1⟩ ⟨2026, 3, 2⟩ = false := by
  decide +kernel

def fairS9Text : StatutoryText :=
  { act := "Obstructions in Fairways Act, 1881 (XVI of 1881)"
    citation := "Section 9"
    pdfFile := fairPdf
    pdfPage := 3
    verbatim := "9. Penalty for breach of such rules. Whoever is guilty of any act or omission in contravention of the rules made under section 8 may be tried for such offence in any district * * * in which he is found, and shall be punished with imprisonment for a term which may extend to six months, or with fine which may extend to five hundred rupees, or with both." }

def fairS9Band : SentenceBand :=
  { unit := .months, maxTerm := 6, maxFine := some 500, description := .unstated,
    mode := .eitherOrBoth }

/-- Section 9: 6 months with Rs. 500 is lawful; a Rs. 501 fine or 7 months is not. -/
theorem fairS9_band :
    sentenceLawful fairS9Band 6 .simple 500 false = true ∧
    sentenceLawful fairS9Band 0 .simple 501 false = false ∧
    sentenceLawful fairS9Band 7 .simple 0 false = false := by
  decide +kernel

def fairS13Text : StatutoryText :=
  { act := "Obstructions in Fairways Act, 1881 (XVI of 1881)"
    citation := "Section 13"
    pdfFile := fairPdf
    pdfPage := 4
    verbatim := "13. Application to fairways in inland waterways. All references in this Act to the Federal Government shall, in relation to fairways in inland waterways, be construed as references to the Provincial Government concerned." }

/-- Section 13: `true` = the Federal Government acts; `false` = the Provincial Government. -/
def fairFederalActs (inlandWaterway : Bool) : Bool := !inlandWaterway

/-- Section 13: the Provincial Government acts for inland fairways; the Federal Government otherwise. -/
theorem fairS13_inland : fairFederalActs true = false ∧ fairFederalActs false = true := by
  decide +kernel

/-! ## 10. Dangerous Cargoes Act, 1953 (V of 1953) -/

def dcS2Text : StatutoryText :=
  { act := "Dangerous Cargoes Act, 1953 (V of 1953)"
    citation := "Section 2(1)(b)"
    pdfFile := dcPdf
    pdfPage := 2
    verbatim := "(b) petroleum, as defined in clause (a) of section 2 of the Petroleum Act, 1934 (XXX of 1934), when the flashing point of such petroleum is below one hundred and fifty degrees Fahrenheit;" }

/-- Section 2(1)(b): petroleum is a dangerous cargo iff its flash point is **below** 150 °F
(whole degrees, may be negative). -/
def dcPetroleumDangerous (flashPointF : Int) : Bool := decide (flashPointF < 150)

/-- Section 2(1)(b): petroleum flashing at −45 °F or 149 °F is a dangerous cargo; at 150 °F it is not. -/
theorem dcS2_flash_point :
    dcPetroleumDangerous (-45) = true ∧ dcPetroleumDangerous 149 = true ∧
    dcPetroleumDangerous 150 = false := by
  decide +kernel

def dcS5Text : StatutoryText :=
  { act := "Dangerous Cargoes Act, 1953 (V of 1953)"
    citation := "Section 5"
    pdfFile := dcPdf
    pdfPage := 3
    verbatim := "5. Declaration of emergency.___ The existence of an emergency or apprehended emergency due to fire or explosion shall be declared by the Fortress Commander on the advice of the Chief of the Naval Staff." }

/-- Section 5: an emergency (or apprehended emergency) due to fire or explosion is declared by
the Fortress Commander on the Chief of the Naval Staff's advice. -/
def dcEmergencyDeclarationValid (byFortressCommander cnsAdvice fireOrExplosion : Bool) : Bool :=
  byFortressCommander && cnsAdvice && fireOrExplosion

/-- Section 5: a Fortress Commander's declaration on the Chief of the Naval Staff's advice is valid; without that advice it is not. -/
theorem dcS5_declaration :
    dcEmergencyDeclarationValid true true true = true ∧
    dcEmergencyDeclarationValid true false true = false := by
  decide +kernel

def dcS7Text : StatutoryText :=
  { act := "Dangerous Cargoes Act, 1953 (V of 1953)"
    citation := "Sections 7 and 8"
    pdfFile := dcPdf
    pdfPage := 4
    verbatim := "7. Delegation of powers by Chief of the Naval Staff.___ The Chief of the Naval Staff may, by notification in the official Gazette, delegate any power conferred on him by or under this Act to any officer subordinate to him and references in the Act to the said Chief of the Naval Staff shall include references to his delegate: provided that in time of peace such power shall be delegated only to the Commodore-in-Charge or Flag Officer Commanding, Karachi, as the case may be and in time of war to the officer of the Pakistan Navy, howsoever designated, who is for the time being incharge of the port. | 8. Powers of Deputy Conservator of a port.___ Without prejudice to any powers conferred upon him under this Act or by or under any law for the time being in force the Deputy Conservator of a port shall have power to order the master of any vessel in port other than a tanker___ (a) to place at his disposal such proportion, not exceeding three quarters, of the crew of the vessel as the Deputy Conservator requires for the purpose of preventing or extinguishing an outbreak of fire in the port; (b) to take such steps as he may direct to extinguish any fire in his vessel." }

inductive DcDelegate where
  | commodoreInCharge
  | flagOfficerCommandingKarachi
  | navalOfficerInChargeOfPort
  | otherSubordinate
  deriving Repr

/-- Section 7 proviso: in peace only to the Commodore-in-Charge or FOC Karachi; in war only to
the naval officer in charge of the port. -/
def dcDelegationLawful (wartime : Bool) (d : DcDelegate) : Bool :=
  if wartime then
    match d with | .navalOfficerInChargeOfPort => true | _ => false
  else
    match d with
    | .commodoreInCharge => true
    | .flagOfficerCommandingKarachi => true
    | _ => false

/-- Section 8(a): crew requisition from a non-tanker, at most three quarters of the crew
(`4 × requisitioned ≤ 3 × crew`, crew positive). -/
def dcCrewRequisitionLawful (isTanker : Bool) (crew requisitioned : Nat) : Bool :=
  !isTanker && decide (0 < crew) && decide (requisitioned ≤ crew) &&
    decide (4 * requisitioned ≤ 3 * crew)

/-- Sections 7–8: peacetime delegation to the Commodore-in-Charge is valid, to the port's naval officer it is not; wartime delegation to that officer is valid, to any other subordinate it is not; 7 of 10 (and 15 of 20) crew may be requisitioned, 8 of 10 may not, and none from a tanker. -/
theorem dc_delegation_and_crew :
    dcDelegationLawful false .commodoreInCharge = true ∧
    dcDelegationLawful false .navalOfficerInChargeOfPort = false ∧
    dcDelegationLawful true .navalOfficerInChargeOfPort = true ∧
    dcDelegationLawful true .otherSubordinate = false ∧
    dcCrewRequisitionLawful false 10 7 = true ∧ dcCrewRequisitionLawful false 10 8 = false ∧
    dcCrewRequisitionLawful false 20 15 = true ∧ dcCrewRequisitionLawful true 20 1 = false := by
  decide +kernel

def dcS9Text : StatutoryText :=
  { act := "Dangerous Cargoes Act, 1953 (V of 1953)"
    citation := "Sections 9 and 10"
    pdfFile := dcPdf
    pdfPage := 5
    verbatim := "9. Contravention of this Act.___ (1) Any contravention of or attempt to contravene, and any abetment of or attempt to abet the contravention of any provision of this Act, or the rules made thereunder or any order under this Act or the rules shall be punishable with imprisonment for a term which may extend to two years or with fine which may extend to five thousand rupees or with both. (2) For the purposes of this section failure to obey the provisions of any rule or order under this Act shall be construed as a contravention of the rule or order. | 10. Power to arrest without warrant.___ The police may arrest without warrant any person committing an offence under this Act." }

/-- Section 9(1): contravention, attempt, abetment or attempted abetment — up to 2 years, or up
to Rs. 5,000, or both. -/
def dcS9Band : SentenceBand :=
  { unit := .years, maxTerm := 2, maxFine := some 5000, description := .unstated,
    mode := .eitherOrBoth }

/-- Section 9: 2 years with Rs. 5,000 is lawful; 3 years or a Rs. 5,001 fine is not. -/
theorem dcS9_band :
    sentenceLawful dcS9Band 2 .rigorous 5000 false = true ∧
    sentenceLawful dcS9Band 3 .rigorous 0 false = false ∧
    sentenceLawful dcS9Band 0 .simple 5001 true = false := by
  decide +kernel

/-! ## 11. Tolls Act, 1851 (VIII of 1851) -/

def tollS1AText : StatutoryText :=
  { act := "Tolls Act, 1851 (VIII of 1851)"
    citation := "Sections 1A and 3"
    pdfFile := tollPdf
    pdfPage := 2
    verbatim := "1A. This Act extends to the Province of the Punjab and the Federal Government may, by notification in the official Gazette, extend it to any other Province. | 3. Their powers for recovery of toll. In case of non-payment of any such toll on demand, the officers appointed to collect the same may seize any of the carriages or animals on which it is chargeable, or any part of their burden of sufficient value to defray the toll; and, if any toll remains undischarged for twenty-four hours, with the cost arising from such seizure, the case shall be brought before the officer appointed to superintend the collection of the said toll, who may sell the property seized for discharge of the toll, and all expenses occasioned by such non-payment, seizure and sale, and cause any balance that may remain to be returned, on demand, to the owner of the property; and the said officer, on receipt of the property, shall forthwith issue a notice that, at noon of the next day, exclusive of Sunday, or any closed holiday, he will sell the property by auction:" }

/-- Section 1A: the Act runs in the Punjab and in any Province to which it is notified. -/
def tollActExtends (punjab notifiedExtension : Bool) : Bool := punjab || notifiedExtension

/-- Section 3 on an hour counter: the case goes to the superintending officer only once the toll
has remained undischarged for twenty-four hours after seizure. -/
def tollS3ReferralOpen (seizureHour nowHour : Nat) (discharged : Bool) : Bool :=
  !discharged && decide (seizureHour + 24 ≤ nowHour)

/-- Section 3: the auction day is the first day after the notice day that is neither a Sunday nor
a closed holiday (`closed d`), sale at noon. -/
def tollS3SaleDayValid (noticeDay saleDay : Nat) (closed : Nat → Bool) : Bool :=
  decide (noticeDay < saleDay) && !closed saleDay &&
    (List.range (saleDay - noticeDay - 1)).all (fun i => closed (noticeDay + 1 + i))

/-- Day `d` is a Sunday when `d % 7 = 0` (day 0 a Sunday); `holiday` adds closed holidays. -/
def sundayOr (holiday : Nat) (d : Nat) : Bool := d % 7 == 0 || d == holiday

/-- Section 3: notice on Saturday (day 6) — the sale is on Monday (day 8), not Sunday (day 7),
and not Tuesday (day 9); if Monday is a closed holiday, Tuesday. Referral needs a full 24 hours. -/
theorem tollS3_clocks :
    tollS3SaleDayValid 6 8 (sundayOr 100) = true ∧
    tollS3SaleDayValid 6 7 (sundayOr 100) = false ∧
    tollS3SaleDayValid 6 9 (sundayOr 100) = false ∧
    tollS3SaleDayValid 6 9 (sundayOr 8) = true ∧
    tollS3ReferralOpen 10 33 false = false ∧ tollS3ReferralOpen 10 34 false = true ∧
    tollActExtends true false = true ∧ tollActExtends false false = false := by
  decide +kernel

def tollS3ProvisoText : StatutoryText :=
  { act := "Tolls Act, 1851 (VIII of 1851)"
    citation := "Section 3, proviso"
    pdfFile := tollPdf
    pdfPage := 3
    verbatim := "Release of seized property on tender of dues. Provided that, if, at any time before the sale has actually begun, the person whose property has been seized shall tender the amount of all the expenses incurred, and of double the toll payable by him, the said officer shall forthwith release the property seized." }

/-- Section 3 proviso: release is compulsory if, before the sale has actually begun, the owner
tenders all expenses plus **double** the toll. -/
def tollReleaseRequired (saleBegun : Bool) (tendered expenses toll : Nat) : Bool :=
  !saleBegun && decide (expenses + 2 * toll ≤ tendered)

/-- Section 3 proviso: with Rs. 30 expenses and a Rs. 50 toll, a Rs. 130 tender compels release and Rs. 129 does not; once the sale has begun no tender compels release. -/
theorem tollS3_double_toll :
    tollReleaseRequired false 130 30 50 = true ∧ tollReleaseRequired false 129 30 50 = false ∧
    tollReleaseRequired true 1000 30 50 = false := by
  decide +kernel

def tollS4Text : StatutoryText :=
  { act := "Tolls Act, 1851 (VIII of 1851)"
    citation := "Section 4 and footnote 1"
    pdfFile := tollPdf
    pdfPage := 3
    verbatim := "of Police officers on duty, or of any person or property in their custody, but no other exemption from payment of the toll levied under this Act shall be allowed. | The words “of troops and military stores and equipages on their march or” rep. by the Indian Tolls (Army) Act, 1901 (2 of 1901), s. 8." }

/-- Toll-road users relevant to the exemption regimes. -/
inductive TollUser where
  | policeOnDuty
  | inPoliceCustody
  /-- An officer, soldier or airman of the Pakistan Army, the Pakistan Air Force or an Irregular
  Corps (Tolls (Army and Air Force) Act, 1901 s. 3(a)). -/
  | armyOrAirForceOrIrregularCorpsMember
  /-- A member of the Pakistan Navy: neither Tolls Act lists the Navy, so no exemption. -/
  | navyMember
  | prisonerUnderMilitaryEscort
  | militaryCarriageOnService
  | militaryCarriageReturningUnladen
  | canalBoatCarryingTroops
  | publicOfficerOther
  | privatePerson
  deriving Repr

/-- Tolls Act, 1851 s. 4: only police officers on duty and persons / property in their custody. -/
def toll1851Exempt : TollUser → Bool
  | .policeOnDuty => true
  | .inPoliceCustody => true
  | _ => false

def tollS6Text : StatutoryText :=
  { act := "Tolls Act, 1851 (VIII of 1851)"
    citation := "Section 6"
    pdfFile := tollPdf
    pdfPage := 3
    verbatim := "6. Penalty for offences under Act., Compensation to person aggrieved, Saving of his right to sue. Every person, other than the persons appointed to collect the tolls under this Act, who shall levy or demand any toll on any public road or bridge, or for passing through any bazar situated thereon, and also every person who shall unlawfully and extortionately demand, or take any other or higher toll than the lawful toll, or under colour of this Act seize or sell any property knowing such seizure or sale to be unlawful, or in any manner unlawfully extort money or any valuable thing from any person under colour of this Act, shall be liable on conviction before a Magistrate to imprisonment for any term not exceeding six calendar months, or to fine not exceeding two hundred rupees, any part of which fine may be awarded by the Magistrate to the person aggrieved;" }

/-- Section 6: up to six calendar months **or** a fine up to Rs. 200 — the section has no
"or both", so the two may not be combined. -/
def tollS6Band : SentenceBand :=
  { unit := .months, maxTerm := 6, maxFine := some 200, description := .unstated,
    mode := .eitherOnly }

/-- Section 6: compensation to the person aggrieved comes out of the fine (any part of it). -/
def tollS6AwardLawful (fine award : Nat) : Bool := decide (award ≤ fine)

/-- Section 6: six months alone or Rs. 200 alone is lawful; both together, or seven months, is not; compensation may not exceed the fine. -/
theorem tollS6_exclusive_band :
    sentenceLawful tollS6Band 6 .simple 0 false = true ∧
    sentenceLawful tollS6Band 0 .simple 200 false = true ∧
    sentenceLawful tollS6Band 6 .simple 200 false = false ∧
    sentenceLawful tollS6Band 7 .simple 0 false = false ∧
    tollS6AwardLawful 200 150 = true ∧ tollS6AwardLawful 200 201 = false := by
  decide +kernel

def tollS7Text : StatutoryText :=
  { act := "Tolls Act, 1851 (VIII of 1851)"
    citation := "Sections 7 and 9"
    pdfFile := tollPdf
    pdfPage := 3
    verbatim := "7. Exhibition of table of tolls, and statement of penalties. A table of the tolls authorized to be taken at any toll-gate or station shall be put up in a conspicuous place near such gate or station legibly written or printed in English words and figures, and also in those of the vernacular language of the district, to which shall be annexed, written or printed in like manner, a statement of the penalties for refusing to pay the tolls and for taking any un-lawful toll. | 9. Power to compound tolls. Any person entrusted with the management of the collection of tolls under this Act may in his discretion compound for any period not exceeding one year with any persons for a certain sum to be paid by such person for himself or for any vehicle or animal kept by him, in lieu of the rates of toll authorised to be levied under this Act." }

/-- Section 7: the table is posted conspicuously, in English and in the district vernacular,
with the statement of penalties annexed. -/
def tollS7TableCompliant (conspicuous inEnglish inVernacular penaltiesAnnexed : Bool) : Bool :=
  conspicuous && inEnglish && inVernacular && penaltiesAnnexed

/-- Section 9: a composition for 1 to 12 calendar months. -/
def tollS9CompositionLawful (months : Nat) : Bool := decide (0 < months) && decide (months ≤ 12)

/-- Sections 7 and 9: a table without the vernacular version is non-compliant; a full one complies; composition for 12 months is lawful and for 13 is not. -/
theorem tollS7_S9 :
    tollS7TableCompliant true true false true = false ∧
    tollS7TableCompliant true true true true = true ∧
    tollS9CompositionLawful 12 = true ∧ tollS9CompositionLawful 13 = false := by
  decide +kernel

/-! ## 12. Tolls (Army and Air Force) Act, 1901 (II of 1901) -/

def tollArmyS3Text : StatutoryText :=
  { act := "Tolls (Army and Air Force) Act, 1901 (II of 1901)"
    citation := "Section 3(a), opening"
    pdfFile := tollArmyPdf
    pdfPage := 3
    verbatim := "3. Exemptions from tolls. The following persons and property, namely:- (a) all officers, soldiers and airmen of- (i) the Pakistan Army and the | Pakistan Air Force, (ii) any Irregular Corps, or" }

def tollArmyS3fText : StatutoryText :=
  { act := "Tolls (Army and Air Force) Act, 1901 (II of 1901)"
    citation := "Section 3(f)"
    pdfFile := tollArmyPdf
    pdfPage := 4
    verbatim := "(f) all prisoners under military or air force escort," }

def tollArmyS3kText : StatutoryText :=
  { act := "Tolls (Army and Air Force) Act, 1901 (II of 1901)"
    citation := "Section 3(k), (i)–(iii) and proviso; Section 4(1)(a)"
    pdfFile := tollArmyPdf
    pdfPage := 5
    verbatim := "(k) all persons in charge of any carriage, horse or animal exempted under any of the foregoing clauses when accompanying the same under the circumstances mentioned in those clauses respectively, shall be exempted from payment of any tolls- (i) on embarking or disembarking, or on being shipped or landed, from or upon any landing-place, or (ii) in passing along or over any turnpike or other road or bridge, or | (iii) on being carried by means of any ferry, otherwise demandable by virtue of any Act, Ordinance, Regulation, order or direction of any legislature or other public authority in Pakistan: Provided that nothing in this section shall exempt any boats, barges or other vessels employed in conveying the said persons or property along any canal from payment of tolls in like manner as other boats, barges and vessels. | 4. Tolls on vessels transporting troops and baggage, etc., of troops embarked or disembarked.___ (1) No tolls shall be leviable by any local authority in respect of___ (a) any vessel employed by the Federal Government solely for the transport of troops, or" }

/-- Section 3 (summarised over the modelled users): officers, soldiers and airmen of the Army,
the Air Force and any Irregular Corps (s. 3(a); the Navy is not named); prisoners under escort;
carriages on, or returning unladen from, military service; but the canal-boat proviso keeps canal
vessels liable. -/
def toll1901Exempt : TollUser → Bool
  | .armyOrAirForceOrIrregularCorpsMember => true
  | .prisonerUnderMilitaryEscort => true
  | .militaryCarriageOnService => true
  | .militaryCarriageReturningUnladen => true
  | _ => false

/-- Combined regime: the 1901 Act exempts "notwithstanding" tolls "demandable by virtue of any
Act", and its s. 8 struck the troops limb out of the 1851 Act's s. 4; so a user is exempt if
either Act exempts him. -/
def tollExempt (u : TollUser) : Bool := toll1851Exempt u || toll1901Exempt u

/-- Police on duty are exempt under 1851 s. 4; Army, Air Force and Irregular Corps members only
under the 1901 Act; Navy members, other public officers and private persons are not exempt (1851
s. 4: "no other exemption"; 1901 s. 3(a) omits the Navy); a canal boat carrying troops stays
liable (1901 s. 3 proviso). -/
theorem toll_exemption_regimes :
    tollExempt .policeOnDuty = true ∧
    toll1851Exempt .armyOrAirForceOrIrregularCorpsMember = false ∧
    tollExempt .armyOrAirForceOrIrregularCorpsMember = true ∧
    tollExempt .navyMember = false ∧ tollExempt .prisonerUnderMilitaryEscort = true ∧
    tollExempt .militaryCarriageReturningUnladen = true ∧
    tollExempt .publicOfficerOther = false ∧ tollExempt .privatePerson = false ∧
    tollExempt .canalBoatCarryingTroops = false := by
  decide +kernel

def tollArmyS5Text : StatutoryText :=
  { act := "Tolls (Army and Air Force) Act, 1901 (II of 1901)"
    citation := "Sections 4(1)(c), 5 and 6(1)"
    pdfFile := tollArmyPdf
    pdfPage := 6
    verbatim := "(c) carriages belonging to the Federal Government or employed in military or air-force service embarking or disembarking at any port. | 5. Penalty. Any person who demands and receives any toll in contravention of the provisions of section 3 or section 4 shall be punishable with fine which may extend to fifty rupees. | 6. Compensation.___ (1) If any owner or lessee, or any Company, railway administration or local authority claims compensation for any loss alleged to have been incurred owing to the operation of this Act, the claim shall be submitted to the Federal Government." }

/-- Section 5: the offence needs both demanding **and** receiving a toll barred by s. 3 or 4. -/
def tollArmyS5Offence (demanded received barredByS3OrS4 : Bool) : Bool :=
  demanded && received && barredByS3OrS4

/-- Section 5: fine up to Rs. 50 only. -/
def tollArmyS5Band : SentenceBand := fineOnlyBand 50

/-- Section 5: demanding without receiving is no offence, demanding and receiving is; the fine caps at Rs. 50 with no imprisonment. -/
theorem tollArmy_penalty :
    tollArmyS5Offence true false true = false ∧ tollArmyS5Offence true true true = true ∧
    sentenceLawful tollArmyS5Band 0 .simple 50 false = true ∧
    sentenceLawful tollArmyS5Band 0 .simple 51 false = false ∧
    sentenceLawful tollArmyS5Band 1 .simple 0 false = false := by
  decide +kernel

/-- Cross-Act comparison: unlawful toll collection under the 1851 Act (s. 6) can carry six
months' imprisonment or Rs. 200, while demanding and receiving a toll from an exempt military
user under the 1901 Act (s. 5) carries at most a Rs. 50 fine. -/
theorem toll_penalty_comparison :
    sentenceLawful tollS6Band 6 .simple 0 false = true ∧
    sentenceLawful tollArmyS5Band 6 .simple 0 false = false ∧
    sentenceLawful tollS6Band 0 .simple 200 false = true ∧
    sentenceLawful tollArmyS5Band 0 .simple 200 false = false := by
  decide +kernel

end Statutes.TransportArmsAndCivicRegulation
