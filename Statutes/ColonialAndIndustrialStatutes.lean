import Statutes.Source

/-!
# Colonial, Policing, Industrial-Control, Special-Court, Maritime, and Social-Insurance Statutes

Formalizes exact statutory rules, age / detention / confinement bounds, notice, appeal, and
limitation clocks, governance and board rules, licensing / toll / due thresholds, and
offence / penalty ceilings across **12 foundational statutes**, each read directly from its
official primary-source PDF in `src-data/pdfs/`:

1. **Police Act, 1861 (V of 1861)** — *printed historical and territorially-scoped rules*
   (subject to `s. 46` territorial extension / deemed extension to the whole of Pakistan w.e.f.
   14 Oct 1955 per p. 3 fn. 2, and express repeal with savings by Police Order, 2002 Art. 185,
   with ICT commencement conditional under Art. 1(3)): subordinate-rank minor punishments
   (`s. 7`); resignation leave-or-two-months rule together with the printed footnote suspending
   the notice route while the Police (Resignation of Office) Ordinance, 1942 is in force
   (`s. 9`); one-month withdrawal notice for privately-funded additional police (`s. 13`);
   6-month unclaimed property window and CrPC `s. 525` prior-sale guard (`ss. 26–27`); penalty
   bands for `ss. 28, 29` (Act IV of 2017: up to 3 years **and** a fine of 0.1 million),
   `32, 34` (Rs. 50 **or** 8 days — no "or both"), `34A, 34B` (exact court-specified Rs. 25
   postal guilty-plea remittance + licence forwarding), `37` (8-day default imprisonment);
   3-month limitation with 1-month prior notice and the footnoted 1871 partial repeal (`s. 42`);
   and District Public Safety Commission size (including the `s. 48(2)` interim elected-only
   proviso), quorum / voting / term rules (`ss. 48, 55A, 56, 57`).
2. **Employees' Social Insurance Ordinance, 1962 (XXII of 1962)** — *printed historical rules*
   (subject to `s. 1(3)` Gazette notification of areas/classes/industries/dates and express
   repeal in its application to the Province of West Pakistan by the Provincial Employees'
   Social Security Ordinance, 1965 `s. 82`): casual-employment and confinement definitions;
   the overlapping disablement bands (`20%` is both "minor" and "partial" in `s. 2(8)` text);
   12-member Governing Body, 3-year term (`s. 5(3)`), quorum 5 and casting vote; attendance
   disqualification; contribution ceilings and wage-deduction bar (`≤ 1/3`, Rs. 20/day cap,
   Rs. 2/day deduction floor) and surcharges (`≤ 50%`, `≤ 20%`); sickness (`90`-day
   qualification, `91` days per any continuous `365`-day rolling window, 3-day waiting period),
   maternity (`180` days, 12 weeks, `≤ 6` before, no remunerated work / wages under `ss. 37,
   52(2)`), injury (`180` days, employer's first 3 days) benefits; death grants; survivors'
   pension exact rational shares with equal widow split and proportional reduction; medical
   care cost-sharing categories (`ss. 45(1)(c), 46(1)–(2)`); claims, review, appeal (30 days,
   Limitation Act `ss. 4, 5, 12`), offence (`3` months / Rs. 1,000), 6-month complaint clocks,
   `s. 71(1)` special tax; Schedule formulas and all 8 Wage Table rows.
3. **Tramways Act, 1886 (XI of 1886)** — third-party licences (`1–3` years after `3` years'
   opening); discontinuance (`3` months), removal (`2` months) and insolvency (`6` months)
   clocks; local-authority purchase windows (6 months after 21 years and every 7 years);
   rule-penalty and offence ceilings with per-day continuing fines (`ss. 25, 27–33`);
   48-hour seizure of a licensee's carriage (`s. 37`).
4. **Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)**
   — retrospective commencement; duplicated clause `(d)` / missing clause `(b)` in `s. 2`;
   `≤ 49%` exemption ceiling, assured foreign-investor exclusion, and 90-day share-dealing
   freeze (`s. 5`); 60-day company Board of Directors constitution (`s. 6A`); statutory Board
   of Management size (`≤ 9` members, `s. 7`); 10% payment-demand margin (`s. 9`);
   30-day debtor clock (`s. 18`); 3-month compensation (`s. 22`); bank rate + 2% minimum
   return (`s. 26`); penalty (`s. 29`); Schedule valuation (with the exactly-5-year gap).
5. **West Pakistan Control of Goondas Ordinance, 1959** — territorial extent; 2-month
   detention cap (`s. 8`); 3-year bond and restriction caps (`s. 14`); 30-day appeal under the
   Limitation Act (`s. 18`); punishment bands and whipping (`s. 21`) with the overlay of the
   Abolition of the Punishment of Whipping Act, 1996; `s. 5` cross-reference anomaly.
6. **North-West Frontier Constabulary Act, 1915 (XIII of 1915)** — 6-month deemed membership;
   more-heinous (`s. 8`) and less-heinous (`s. 9`) offence ceilings; minor and summary
   punishments (`s. 10`); 3-month resignation window (`s. 14`, Schedule); 3-month suit
   limitation with 1-month notice (`s. 17(3)`); Schedule 1/10 vacancy discharge bar.
7. **Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)** — 14-day challan,
   24-hour and 10-day custody, 30-day trial and 2-working-day adjournment clocks (`s. 13`);
   in-absentia trial safeguards and 60-day set-aside window; summary-trial threshold;
   witness-protection penalty (`s. 14(4)`); Supreme Appellate Court composition and 3 / 7 /
   30 / 30-day appellate clocks (`s. 17`); bail bar (`s. 19(3)`); contempt (`s. 26`).
8. **Essential Personnel (Registration) Ordinance, 1948 (X of 1948)** — strict `18 < age < 60`
   liability band (`s. 3`); 10-day certificate clock (`s. 5`); 2-month registration clock and
   Rs. 500 fine (`s. 6`) with the missing sub-section `(2)` and the age-18 explanation.
9. **Merchandise Marks Act, 1889 (IV of 1889)** — 3-month origin-marking lead time
   (`s. 5A`); exclusive first-offence band and escalated subsequent band (`ss. 6, 7`);
   30-day forfeiture appeal above Rs. 50 (`s. 9(3)`); Rs. 1,000 piece-goods stamping fine
   (`s. 12`); 3-year / 1-year-from-discovery limitation, whichever first expires (`s. 15`).
10. **Ferries Act, 1878 (XVII of 1878)** — Punjab / NWFP extent; 5-year auction leases
    (`s. 8`); 6-month cancellation and 1-month surrender notices (`ss. 10–11`); 2-mile
    private-ferry exclusion with the 3-mile through-plying exception (`s. 13`); penalty
    ceilings (`ss. 21–28`).
11. **Reformatory Schools Act, 1897 (VIII of 1897)** — youthful offender `< 15` (`< 16` in
    Sind); 3–7-year detention outside Sind (`s. 8` fn. 5); release on attaining 18 with
    `s. 12` pre-admission detention credit; licensing-out at `≥ 14` for 3-month renewable
    terms (`ss. 18–21`); `≥ 5`-member Committee / Board; 12-month parental bond (`s. 31`);
    abetment / prohibited-article penalties.
12. **Lighthouse Act, 1927 (XVII of 1927)** — one-month notice for local lighthouse changes;
    30-day light-dues validity and 30-day rate-order lag; 5-day seizure-to-sale clock; fine
    ceilings (Rs. 1,000; five times the sum evaded); `< 50`-ton exemption; 6-month refund bar.

Conventions. Every timeliness predicate enforces chronological order (`trigger ≤ action`)
and stays in the statute's own unit (whole calendar days, whole calendar months, or whole
years elapsed, unless sub-year precision is modeled explicitly as in EPR `s. 3(1)`); the only
unit conversions used are the exact ones (`1 year = 12 calendar months`, `1 week = 7 days` —
the latter is itself enacted by ESI Ordinance `s. 2(24)`). Under Limitation Act, 1908
`s. 12(1)–(2)` and General Clauses Act, 1897 `s. 9(1)`, counting `triggerDay + limit` already
excludes `triggerDay` itself (day 0), so `additionalExcludedDays` never re-counts the trigger
day. Sentencing bands (`SentenceBand`) test whole units of `termUnit` (so sub-unit terms
within a `"may extend to"` ceiling are also lawful in practice; `Police s. 29` uses `.months`
so sub-year terms such as 6 months are directly testable). Where a statute fixes no express
upper rupee ceiling on a fine, the band records `maxFineRs := none`; PPC `s. 63` (unlimited
but not excessive) then governs via General Clauses Act, 1897 `s. 25`. Where integer division
floors a fractional monetary quantity, the rounding convention is disclosed explicitly or
paired with an exact rational / half-paisa representation. Every formalized rule sits
immediately beneath its verbatim `StatutoryText`, and every public theorem is kernel-checked
with zero axioms.
-/

namespace Statutes.ColonialAndIndustrialStatutes

private def policePdf : String :=
  "pdfs/administratorb571970563ed3aed1a8f0398c5c6d239-d651014e6161.pdf"

private def esiPdf : String :=
  "pdfs/administratorc66d03456235d55a9e107ca30fd6f14e-48493d4c0832.pdf"

private def tramPdf : String :=
  "pdfs/administratorb97a44ef18ea4fa99439e19004c1f2bf-48cb349f003d.pdf"

private def hvoPdf : String :=
  "pdfs/administrator2fa5dc41b7e0669fb72e58fd50787218-0bcf7921f6a3.pdf"

private def goondaPdf : String :=
  "pdfs/administratord44eff11e5a5e05aff6a4b6d98e65aaf-a6d7ed7c1e4e.pdf"

private def nwfcPdf : String :=
  "pdfs/administrator1df90f20cebe025427367ba96a4f1b62-c0f28b31d0b2.pdf"

private def taaPdf : String :=
  "pdfs/administrator08daaa3b42611022ec49c811a6a6cbda-9ada7a8af928.pdf"

private def eprPdf : String :=
  "pdfs/administratorc076dfb6923d77c4a553eabd0b715938-dd59a6196945.pdf"

private def mmPdf : String :=
  "pdfs/administrator928b2c2ef45547f6fd72490e62757369-90f6c27d8e27.pdf"

private def ferryPdf : String :=
  "pdfs/administratord4052d132eb84f24c085f56fd91debee-fe678e2f5d22.pdf"

private def rsPdf : String :=
  "pdfs/administrator72c8d9d538a66742b84a728e1658ab73-df0327669bb7.pdf"

private def lhPdf : String :=
  "pdfs/administrator522b16a42c22b962dc086dc4fa150fea-20aea7eefb26.pdf"

/-- Abolition of the Punishment of Whipping Act, 1996 (overlay on the Goondas Ordinance). -/
private def wpPdf : String :=
  "pdfs/administratorb0f20899a54bf55feeef52b006436462-ac8e0f064b9e.pdf"

/-- Police Order, 2002 (repeal/savings and ICT commencement overlay on the Police Act, 1861). -/
private def policeOrderPdf : String :=
  "pdfs/administrator91032d4ee5bd880388b96d54d5540865-95d54d48fd6a.pdf"

/-- Provincial Employees' Social Security Ordinance, 1965 (West Pakistan repeal overlay on ESI 1962). -/
private def pessoPdf : String :=
  "pdfs/administratora522f8db17a8fa28b29b5444ded32b3c-ba513d9e7635.pdf"

/-- Limitation Act, 1908 (ss. 4, 12, 29(2) statutory limitation overlays). -/
private def limPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

/-! ## 0. Shared Zero-Axiom Boolean, Clock, Fraction, and Penalty Primitives

Modelling infrastructure only; every statutory rule below sits directly beneath its own
verbatim `StatutoryText`. -/

private theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem z_and_intro {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

private theorem z_and_false_right (a : Bool) : (a && false) = false := by
  cases a <;> rfl

private theorem z_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans ih (Nat.le_succ (a + b))

/-- An action at `action` after a statutory trigger at `trigger` is timely under an
inclusive clock of `limit` units iff `trigger ≤ action ≤ trigger + limit`. The chronological
lower bound stops any pre-trigger act from testing as timely. -/
def withinWindow (trigger action limit : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + limit)

/-- **Chronological lower bound:** an action strictly before its trigger is never timely. -/
theorem withinWindow_before_trigger {t a limit : Nat} (hlt : a < t) :
    withinWindow t a limit = false := by
  show (decide (t ≤ a) && decide (a ≤ t + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- **Inclusive clock boundary:** `trigger + limit` is the last timely unit;
`trigger + limit + 1` is late. -/
theorem withinWindow_boundary (t limit : Nat) :
    withinWindow t (t + limit) limit = true ∧
    withinWindow t (t + limit + 1) limit = false := by
  refine ⟨z_and_intro (decide_eq_true (z_le_add_right t limit))
            (decide_eq_true (Nat.le_refl (t + limit))), ?_⟩
  show (decide (t ≤ t + limit + 1) && decide (t + limit + 1 ≤ t + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (t + limit))), z_and_false_right]

/-- **Timeliness monotonicity:** acting earlier (while still on or after `trigger`)
preserves timeliness. -/
theorem withinWindow_earlier {t a₁ a₂ limit : Nat} (ht : t ≤ a₁) (hle : a₁ ≤ a₂)
    (h : withinWindow t a₂ limit = true) : withinWindow t a₁ limit = true :=
  z_and_intro (decide_eq_true ht)
    (decide_eq_true (Nat.le_trans hle (of_decide_eq_true (z_and_right h))))

/-- **Minimum-gap gate:** an action at `action` satisfies a statutory `"not less than
minGap"`, `"at least minGap before"`, or `"on the expiration of minGap"` requirement measured
from `trigger` iff `trigger + minGap ≤ action`. -/
def atLeastAfter (trigger action minGap : Nat) : Bool :=
  decide (trigger + minGap ≤ action)

/-- **Minimum-gap boundary:** `trigger + minGap` satisfies the gap; one unit earlier does not. -/
theorem atLeastAfter_boundary (t g : Nat) :
    atLeastAfter t (t + g) g = true ∧ atLeastAfter t (t + g + 1) g = true ∧
    (0 < g → atLeastAfter t (t + g - 1) g = false) := by
  refine ⟨decide_eq_true (Nat.le_refl (t + g)), decide_eq_true (Nat.le_succ (t + g)), ?_⟩
  intro hg
  apply decide_eq_false
  intro hle
  have hpos : 0 < t + g := Nat.lt_of_lt_of_le hg (Nat.le_add_left g t)
  have hlt : t + g - 1 < t + g := Nat.sub_lt hpos Nat.zero_lt_one
  exact Nat.lt_irrefl (t + g) (Nat.lt_of_le_of_lt hle hlt)

/-- **Minimum-gap monotonicity:** waiting longer preserves compliance. -/
theorem atLeastAfter_later {t a₁ a₂ g : Nat} (hle : a₁ ≤ a₂)
    (h : atLeastAfter t a₁ g = true) : atLeastAfter t a₂ g = true :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true h) hle)

/-- `part / whole ≤ num / den` (cross-multiplied, with positivity guards on both
denominators so that no `0`-member body or `0`-rupee base can pass vacuously). -/
def fractionAtMost (part whole num den : Nat) : Bool :=
  decide (0 < whole) && decide (0 < den) && decide (den * part ≤ num * whole)

/-- **Fraction guards:** a zero base never satisfies a fraction test. -/
theorem fractionAtMost_zero_whole (part num den : Nat) :
    fractionAtMost part 0 num den = false := rfl

/-- Description of imprisonment imposed. -/
inductive ImprisonmentKind where
  | simple
  | rigorous
  deriving DecidableEq, Repr

/-- Description of imprisonment required or permitted by an offence section. -/
inductive RequiredImprisonmentKind where
  | eitherDescription
  | simpleOnly
  | rigorousOnly
  deriving DecidableEq, Repr

/-- How imprisonment and fine combine under an offence section.
* `both`: conjunctive (`imprisonment AND fine`).
* `eitherOrBoth`: `imprisonment OR fine OR both`.
* `eitherOnly`: `imprisonment OR fine` without `"or with both"` (e.g. Police Act s. 34,
  Merchandise Marks Act ss. 6–7 for a first conviction).
* `imprisonmentOnly`, `fineOnly`. -/
inductive SentenceMode where
  | both
  | eitherOrBoth
  | eitherOnly
  | imprisonmentOnly
  | fineOnly
  deriving DecidableEq, Repr

/-- Unit in which a statute expresses an imprisonment term. Terms are compared only in the
statute's own unit (no calendar conversion). -/
inductive TermUnit where
  | days
  | months
  | years
  deriving DecidableEq, Repr

/-- Statutory sentencing band. `minTerm`/`maxTerm` are in `termUnit`; fines are in rupees.
`maxFineRs = none` records that the statute expresses no numeric upper ceiling (PPC s. 63
non-excessiveness governs via General Clauses Act, 1897 s. 25). -/
structure SentenceBand where
  termUnit      : TermUnit
  minTerm       : Nat
  maxTerm       : Nat
  minFineRs     : Nat
  maxFineRs     : Option Nat
  reqKind       : RequiredImprisonmentKind
  mode          : SentenceMode
  deriving DecidableEq, Repr

def kindAllowed (req : RequiredImprisonmentKind) (actual : ImprisonmentKind) : Bool :=
  match req with
  | .eitherDescription => true
  | .simpleOnly        => actual == .simple
  | .rigorousOnly      => actual == .rigorous

def termWithinBand (b : SentenceBand) (term : Nat) (kind : ImprisonmentKind) : Bool :=
  decide (0 < term) && decide (b.minTerm ≤ term) && decide (term ≤ b.maxTerm) &&
    kindAllowed b.reqKind kind

def fineWithinBand (b : SentenceBand) (fineRs : Nat) : Bool :=
  decide (0 < fineRs) && decide (b.minFineRs ≤ fineRs) &&
    match b.maxFineRs with
    | none       => true
    | some maxRs => decide (fineRs ≤ maxRs)

/-- Whether a concrete sentence `(term in b.termUnit, kind, fineRs)` falls within `b`.
A `0` entry signifies that that component is omitted. -/
def sentenceWithinBand (b : SentenceBand) (term : Nat) (kind : ImprisonmentKind)
    (fineRs : Nat) : Bool :=
  match b.mode with
  | .both =>
      termWithinBand b term kind && fineWithinBand b fineRs
  | .eitherOrBoth =>
      (termWithinBand b term kind && decide (fineRs = 0)) ||
      (decide (term = 0) && fineWithinBand b fineRs) ||
      (termWithinBand b term kind && fineWithinBand b fineRs)
  | .eitherOnly =>
      (termWithinBand b term kind && decide (fineRs = 0)) ||
      (decide (term = 0) && fineWithinBand b fineRs)
  | .imprisonmentOnly =>
      termWithinBand b term kind && decide (fineRs = 0)
  | .fineOnly =>
      decide (term = 0) && fineWithinBand b fineRs

/-- **Mode invariants:** a `fineOnly` band never admits positive imprisonment; a `both`
band rejects omitting either component; an `eitherOnly` band rejects combining positive
imprisonment with a positive fine. -/
theorem sentenceWithinBand_mode_guards (b : SentenceBand) (t f : Nat) (k : ImprisonmentKind)
    (ht : 0 < t) (hf : 0 < f) :
    (b.mode = .fineOnly → sentenceWithinBand b t k f = false) ∧
    (b.mode = .both → sentenceWithinBand b 0 k f = false ∧ sentenceWithinBand b t k 0 = false) ∧
    (b.mode = .eitherOnly → sentenceWithinBand b t k f = false) := by
  have ht0 : ¬ (t = 0) := fun h => Nat.lt_irrefl 0 (h ▸ ht)
  have hf0 : ¬ (f = 0) := fun h => Nat.lt_irrefl 0 (h ▸ hf)
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    dsimp only [sentenceWithinBand]
    rw [hm]
    show (decide (t = 0) && fineWithinBand b f) = false
    rw [decide_eq_false ht0]; rfl
  · intro hm
    refine ⟨?_, ?_⟩
    · dsimp only [sentenceWithinBand]
      rw [hm]
      show (termWithinBand b 0 k && fineWithinBand b f) = false
      dsimp only [termWithinBand]
      rfl
    · dsimp only [sentenceWithinBand]
      rw [hm]
      show (termWithinBand b t k && false) = false
      exact z_and_false_right _
  · intro hm
    dsimp only [sentenceWithinBand]
    rw [hm]
    show ((termWithinBand b t k && decide (f = 0)) ||
          (decide (t = 0) && fineWithinBand b f)) = false
    rw [decide_eq_false hf0, decide_eq_false ht0, z_and_false_right]; rfl

/-- Ceiling of a fine for a continuing offence: a base ceiling plus a per-day ceiling,
either "for every day after the first" (`afterFirstDay = true`, Tramways Act ss. 25, 27) or
"for every day during which" the default continues (`afterFirstDay = false`, Ferries Act
s. 26). `days` counts the days on which the offence was committed or continued. -/
def continuingFineCap (baseRs perDayRs days : Nat) (afterFirstDay : Bool) : Nat :=
  if afterFirstDay then baseRs + perDayRs * (days - 1) else baseRs + perDayRs * days

def limS4Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 4"
    pdfFile := limPdf
    pdfPage := 4
    verbatim := "4. Where Court is closed when period expires. Where the period of limitation prescribed for any suit, appeal or application expires on a day when the Court is closed, the suit, appeal or application may be instituted, preferred or made on the day that the Court re-opens." }

def limS12Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 12(1)-(2)"
    pdfFile := limPdf
    pdfPage := 7
    verbatim := "12. Exclusion of time in legal proceedings. (1) In computing the period of limitation prescribed for any suit, appeal or application, the day from which such period is to be reckoned shall be excluded. | (2) In computing the period of limitation prescribed for an appeal, an application for leave to appeal and an application for a review of judgment, the day on which the judgment complained of was pronounced, and the time requisite for obtaining a copy of the decree, sentence or order appealed from or sought to be reviewed, shall be excluded." }

def limS29Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 29(2)"
    pdfFile := limPdf
    pdfPage := 13
    verbatim := "(2) Where any special or local law prescribes for any suit, appeal or application a period of limitation different from the period prescribed therefor by the first schedule, the provisions of section 3 shall apply, as if such period were prescribed therefor in that schedule, and for the purpose of determining any period of limitation prescribed for any suit, appeal or application by any special or local law | (a) the provisions contained in section 4, sections 9 to 18, and section 22 shall apply only in so far as, and to the extent to which, they are not expressly excluded by such special or local law; and | (b) the remaining provisions of this Act shall not apply." }

/-- Limitation Act, 1908 computation for an appeal or application with a statutory limit of
`limitDays` calendar days from `triggerDay`:
* Under s. 12(1)–(2), `triggerDay` itself is already excluded by taking `triggerDay + limitDays`
  as the ordinary expiry day — do **not** include `triggerDay` again in `additionalExcludedDays`.
* `additionalExcludedDays` represents additional excluded days under s. 12(2)–(3) (e.g. time
  requisite for obtaining a copy of the order/judgment) or ss. 13–18.
* Under s. 4, where the computed expiry day `expiryDay = triggerDay + limitDays +
  additionalExcludedDays` falls on a day when the Court is closed and the Court reopens on
  `reopeningDay` (`reopeningDayIfClosed = some r` with `expiryDay < r`), filing on `r` is
  timely as of right without needing s. 5 condonation.
* `condoned` represents discretionary admission under s. 5 (only available where s. 5 applies;
  under s. 29(2)(b), s. 5 does NOT apply to a special law unless expressly made applicable). -/
def withinLimitationPeriod (triggerDay filingDay limitDays additionalExcludedDays : Nat)
    (reopeningDayIfClosed : Option Nat) (condoned : Bool) : Bool :=
  let expiryDay := triggerDay + limitDays + additionalExcludedDays
  decide (triggerDay ≤ filingDay) &&
    (decide (filingDay ≤ expiryDay) ||
     (match reopeningDayIfClosed with
      | some r => decide (expiryDay < r) && decide (filingDay = r)
      | none => false) ||
     condoned)

/-- **Limitation Act invariants:** pre-trigger filing is never timely; under s. 4, if the
Court is closed on expiry day and reopens on `r > expiryDay`, filing on `r` is timely without
s. 5 condonation, whereas filing on `r + 1` fails absent condonation. -/
theorem withinLimitationPeriod_invariants (t limit excl r : Nat)
    (hr : t + limit + excl < r) :
    (∀ f, f < t → withinLimitationPeriod t f limit excl (some r) true = false) ∧
    withinLimitationPeriod t r limit excl (some r) false = true ∧
    withinLimitationPeriod t (r + 1) limit excl (some r) false = false := by
  have htr : t ≤ r :=
    Nat.le_trans (z_le_add_right t limit)
      (Nat.le_trans (z_le_add_right (t + limit) excl) (Nat.le_of_lt hr))
  refine ⟨?_, ?_, ?_⟩
  · intro f hft
    dsimp only [withinLimitationPeriod]
    rw [decide_eq_false (Nat.not_le_of_gt hft)]; rfl
  · dsimp only [withinLimitationPeriod]
    rw [decide_eq_true htr, decide_eq_true hr, decide_eq_true rfl]
    cases decide (r ≤ t + limit + excl) <;> rfl
  · dsimp only [withinLimitationPeriod]
    have hnotle : ¬ (r + 1 ≤ t + limit + excl) :=
      Nat.not_le_of_gt (Nat.lt_trans hr (Nat.lt_succ_self r))
    have hneq : ¬ (r + 1 = r) :=
      fun h => Nat.lt_irrefl r (Eq.subst (motive := fun x => r < x) h (Nat.lt_succ_self r))
    rw [decide_eq_false hnotle, decide_eq_false hneq, z_and_false_right]
    cases decide (t ≤ r + 1) <;> rfl

/-! ## 1. Police Act, 1861 (Act No. V of 1861)

**Historical and territorial scope note:** The rules formalized below represent the printed
text of the Police Act, 1861 (as amended up to Act IV of 2017 in the Pakistan Code PDF).
Under `s. 46(1)` the Act did not operate of its own force without territorial extension, but
p. 3 fn. 2 records that it was deemed extended to the whole of Pakistan w.e.f. 14 October
1955 by the Central Laws (Statute Reform) Ordinance, 1960 (XXI of 1960). Subsequently,
**Police Order, 2002 (C.E.O. No. 22 of 2002) Art. 185** expressly repealed the Police Act,
1861 with savings for prior acts, liabilities, penalties, and pending proceedings, taking
effect at once except in the Islamabad Capital Territory where commencement was conditioned
on local governments assuming office (`Art. 1(3)`). Post-18th Amendment provincial police
legislation is outside these PDFs. -/

def policeP3ExtentText : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "p. 3 footnotes 1-2 (Police Order 2002 ICT note; 1955 deemed extension)"
    pdfFile := policePdf
    pdfPage := 3
    verbatim := "Section 1(3) of Police Order 2002 States that: It shall come into force at once Except in Islamabad Capital Terroritory where it shall come into force on the date of the Local government assume office in the said territory | This Act has been extended and shall be deemed to have been so extended to the whole of Pakistan on the 14th day of October, 1955, see the Central Laws (Statute Reform) Ordinance, 1960 (21 of 1960),s.3 and 2nd Sch." }

def policeS46Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 46(1)"
    pdfFile := policePdf
    pdfPage := 19
    verbatim := "46. Scope of Act.‑ (1) This Act shall not by its own operation take effect in any * province or place. But the Provincial Government by an order to by published in the official Gazette may extend the whole or any part of this Act to any * province or place, and the whole or such portion of this Act as shall be specified in such order shall thereupon take effect in such * province or place." }

def policeOrder2002CommencementText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. No. 22 of 2002)"
    citation := "Art. 1(2)-(3) (commencement overlay on Police Act, 1861)"
    pdfFile := policeOrderPdf
    pdfPage := 10
    verbatim := "(2) It extends to the whole of Pakistan. | (3) It shall come into force at once except in the Islamabad Capital Territory where it shall come into force on the date the local governments assume office in the said territory." }

def policeOrder2002RepealText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. No. 22 of 2002)"
    citation := "Art. 185(1)-(2) (express repeal of Police Act, 1861 with savings)"
    pdfFile := policeOrderPdf
    pdfPage := 65
    verbatim := "185. Repeal and savings.—(1) The Police Act, 1861, (V of 1861), hereinafter referred to as the said Act, is hereby repealed: | (2) Notwithstanding the repeal of the said Act, the repeal shall not— | (c) affect any penalty, forfeiture or punishment incurred or inflicted in respect of any act or offence committed against the said Act; | (e) affect any proceeding pending in any court or before any authority under the said Act, and any such proceeding and any appeal or revision arising out of such proceeding shall be continued, instituted or disposed of, as if the said Act had not been repealed." }

/-- Statutory applicability overlay for the Police Act, 1861 across `s. 46` / Ord. XXI of 1960
and Police Order, 2002 Arts. 1(3) & 185: operative only where extended (including the 14 Oct
1955 deemed Pakistan-wide extension), and after 14 August 2002 displaced by Police Order, 2002
Art. 185 — except (i) in ICT prior to local governments assuming office (`Art. 1(3)`), or
(ii) for saved pre-repeal rights, penalties, and pending proceedings (`Art. 185(2)`). -/
def policeAct1861Operative (territoriallyExtended postPoliceOrder2002
    inICT ictLocalGovAssumedOffice savedPreRepealCase : Bool) : Bool :=
  territoriallyExtended &&
    (!postPoliceOrder2002 ||
     (inICT && !ictLocalGovAssumedOffice) ||
     savedPreRepealCase)

theorem police_historical_scope_and_repeal :
    policeAct1861Operative false false false false false = false ∧
    policeAct1861Operative true false false false false = true ∧
    policeAct1861Operative true true false false false = false ∧
    policeAct1861Operative true true true false false = true ∧
    policeAct1861Operative true true true true false = false ∧
    policeAct1861Operative true true false false true = true := by
  decide +kernel

def policeMonthText : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 1 (definitions of month and subordinate ranks)"
    pdfFile := policePdf
    pdfPage := 4
    verbatim := "the word \" month \" shall mean a calendar month: | References to the subordinate ranks of a police‑force shall be construed as references to members of that force below the rank of Deputy Superintendent." }

/-- Police ranks relevant to the s. 7 / s. 35 rules, in ascending order. -/
inductive PoliceRank where
  | constable
  | headConstable
  | assistantSubInspector
  | subInspector
  | inspector
  | deputySuperintendent
  | superintendentOrAbove
  deriving DecidableEq, Repr

/-- Section 1: "subordinate ranks" are ranks below Deputy Superintendent. -/
def policeSubordinateRank : PoliceRank → Bool
  | .deputySuperintendent => false
  | .superintendentOrAbove => false
  | _ => true

def policeS7Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 7 (as substituted by Act VIII of 1895)"
    pdfFile := policePdf
    pdfPage := 7
    verbatim := "or may award any one or more of the following punishments to any police‑officer of the subordinate ranks who shall discharge his duty in a careless or negligent manner, or who by any act of his own shall render himself unfit for the discharge thereof, namely:‑ | (a) fine to any amount not exceeding one month's pay ; | (b) confinement to quarters for a term not exceeding fifteen days, with or without punishment drill, extra guard, fatigue or other duty ; | (c) deprivation of good‑conduct pay ; | (d) removal from any office of distinction or special emolument." }

/-- Section 7: a departmental fine (in rupees) and a confinement-to-quarters term (in days)
awarded to a careless or negligent officer are lawful only for a subordinate-rank officer, with
the fine `≤` one month's pay and the confinement `≤ 15` days. -/
def policeS7AwardLawful (rank : PoliceRank) (monthPayRs fineRs confinementDays : Nat) : Bool :=
  policeSubordinateRank rank && decide (fineRs ≤ monthPayRs) && decide (confinementDays ≤ 15)

/-- **Section 7 boundaries:** a full month's pay and 15 days' confinement are the ceilings;
one rupee more or a 16th day is unlawful, and no s. 7 award reaches a Deputy Superintendent. -/
theorem policeS7_boundaries :
    policeS7AwardLawful .constable 30000 30000 15 = true ∧
    policeS7AwardLawful .constable 30000 30001 15 = false ∧
    policeS7AwardLawful .inspector 60000 0 16 = false ∧
    policeS7AwardLawful .deputySuperintendent 90000 1 1 = false := by
  decide +kernel

def policeS9Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 9 and footnote 1"
    pdfFile := policePdf
    pdfPage := 8
    verbatim := "No police‑officer shall be at liberty to withdraw himself from the duties of his office, unless expressly allowed to do so by the District Superintendent or by some other officer authorized to grant such permission, or, without the leave of the District Superintendent, to resign his office, unless he shall have given to his superior officer notice in writing, for a period of not less than two months, of his intention to resign. | The words in brackets shall be deemed to have been omitted for so long as the police (Resignaiton of office) Ordinance, 1942 (11 of 1942) remains in force." }

/-- Section 9 with the printed footnote: a resignation is lawful with the District
Superintendent's leave; otherwise only by written notice of `≥ 2` (calendar) months, and the
notice route is deemed omitted while the Police (Resignation of Office) Ordinance, 1942 is in
force. Months are calendar months (s. 1). -/
def policeResignationLawful (leaveOfDS ord1942InForce : Bool)
    (noticeMonth resignMonth : Nat) : Bool :=
  leaveOfDS || (!ord1942InForce && atLeastAfter noticeMonth resignMonth 2)

/-- **Section 9:** with leave a resignation is always lawful; without leave the two-month
notice suffices only while the 1942 Ordinance is not in force. -/
theorem policeResignation_rules (n r : Nat) :
    policeResignationLawful true true n r = true ∧
    policeResignationLawful false true n r = false ∧
    policeResignationLawful false false n (n + 2) = true ∧
    policeResignationLawful false false (n + 1) (n + 2) = false := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show atLeastAfter n (n + 2) 2 = true
    exact decide_eq_true (Nat.le_refl (n + 2))
  · show atLeastAfter (n + 1) (n + 2) 2 = false
    apply decide_eq_false
    intro h
    have h' : n + 1 + 2 ≤ n + 1 + 1 := h
    exact Nat.not_succ_le_self (n + 1 + 1) h'

def policeS13Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 13(2) proviso (as substituted by C.E.O. 7 of 2001)"
    pdfFile := policePdf
    pdfPage := 8
    verbatim := "Provided that it shall be lawful for the person making the application, on giving one month’s notice in writing to the District Superintendent, to require that the police officers so deputed shall be withdrawn; and such person shall be relieved from the cost of such additional force from expiration of such notice." }

/-- Section 13(2) proviso: the applicant ceases to bear the cost of additional police from
the expiration of one month's written notice (modelled at whole calendar-month granularity;
elapsed months since `noticeMonth`). -/
def policeS13CostRelieved (noticeMonth currentMonth : Nat) : Bool :=
  atLeastAfter noticeMonth currentMonth 1

theorem policeS13_one_month (n : Nat) :
    policeS13CostRelieved n (n + 1) = true ∧ policeS13CostRelieved n n = false := by
  refine ⟨decide_eq_true (Nat.le_refl (n + 1)), ?_⟩
  exact decide_eq_false (Nat.not_succ_le_self n)

def policeS26Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 26(1)"
    pdfFile := policePdf
    pdfPage := 10
    verbatim := "may detain the property and issue a proclamation, specifying the articles of which it consists, and requiring any person who has any claim thereto to appear and establish his right to the same within six months from the date of such proclamation." }

/-- Section 26(1): timeliness check for a claimant to appear and establish his right to
detained unclaimed property within six calendar months from the proclamation (and not before
it). Note that `s. 26(1)` requires the claimant to *appear and establish his right*, not
merely send an unsubstantiated written claim. -/
def policeS26ClaimTimely (proclamationMonth claimMonth : Nat) : Bool :=
  withinWindow proclamationMonth claimMonth 6

def policeS27Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "ss. 26(2), 27(1)"
    pdfFile := policePdf
    pdfPage := 11
    verbatim := "(2) The provisions of section 525 of the Code of Criminal Procedure, 1898 (Act V of 1898), shall be applicable to property referred to in this section. | 27. Confiscation of property if no claimant appears.__(1) If no person shall within the period allowed claim such property, or the proceeds thereof, if sold, it may, if not already sold under sub‑section (2) of the last preceding section, be sold under the orders of the District Public Safety Commission." }

/-- Section 27(1): sale under the Commission's orders is open only once the s. 26 six-month
period has run out with no claimant having appeared/claimed, AND only if the property has
**not already been sold** under `s. 26(2)` (CrPC `s. 525`, e.g. perishable property or small
value). -/
def policeS27SaleOpen (proclamationMonth currentMonth : Nat)
    (claimMade notAlreadySoldUnderSec26 : Bool) : Bool :=
  !claimMade && notAlreadySoldUnderSec26 && decide (proclamationMonth + 6 < currentMonth)

/-- **Sections 26–27 interlock:** the sixth month after proclamation is the last month in which
a claim is timely; Commission-ordered sale opens only after it, with no claim and provided the
property was not already sold under `s. 26(2)` / CrPC `s. 525`. -/
theorem policeS26_S27_interlock (p : Nat) :
    policeS26ClaimTimely p (p + 6) = true ∧ policeS27SaleOpen p (p + 6) false true = false ∧
    policeS26ClaimTimely p (p + 7) = false ∧ policeS27SaleOpen p (p + 7) false true = true ∧
    policeS27SaleOpen p (p + 7) true true = false ∧
    policeS27SaleOpen p (p + 7) false false = false := by
  refine ⟨(withinWindow_boundary p 6).1, ?_, (withinWindow_boundary p 6).2, ?_, rfl, rfl⟩
  · show (!false && true && decide (p + 6 < p + 6)) = false
    rw [decide_eq_false (Nat.lt_irrefl (p + 6))]; rfl
  · show (!false && true && decide (p + 6 < p + 7)) = true
    rw [decide_eq_true (Nat.lt_succ_self (p + 6))]; rfl

def policeS28Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 28"
    pdfFile := policePdf
    pdfPage := 11
    verbatim := "Every person, having ceased to be an enrolled police­officer under this Act, who shall not forthwith deliver up his certificate, and the clothing, accoutrements, appointments and other necessaries which shall have been supplied to him for the execution of his duty, shall be liable, on conviction before a Magistrate, to a penalty not exceeding two hundred rupees, or to imprisonment with or without hard labour, for a period not exceeding six months, or to both." }

/-- Section 28 band: `≤ 6` months (with or without hard labour) or `≤ Rs. 200` or both. -/
def policeS28Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 6, minFineRs := 0, maxFineRs := some 200,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

def policeS29Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 29 (as amended by Act VIII of 1895 and Act IV of 2017) and footnotes 6, 8"
    pdfFile := policePdf
    pdfPage := 11
    verbatim := "Every police‑officer who shall be guilty of any violation of duty or wilful breach or neglect of any rule or regulation or lawful order made by competent authority, or who shall withdraw from the duties of his office without permission, or without having given previous notice for the period of two months | shall be liable, on conviction before a Magistrate, to imprisonment for a term which may extend to three years and with 0.1 million fine. | The words in brackets shall be deemed to have been omitted for so long as the Police (Resignation of Office) Ordinance, 1942 (11 of 1942) remains in force. | Subs. by Act IVof 2017 s.3 (2)." }

/-- Section 29 (Act IV of 2017 text): imprisonment `≤ 3` years (= `36` calendar months,
allowing sub-year terms such as 6 months; shorter day-level terms are also lawful in practice)
**and** a fine. The words "with 0.1 million fine" carry no "may extend to", so the fine is
modelled as exactly Rs. 100,000 (both floor and ceiling); the conjunctive "and" makes both
components mandatory. -/
def policeS29Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 3 * 12, minFineRs := 100000,
    maxFineRs := some 100000, reqKind := .eitherDescription, mode := .both }

/-- **Section 29 as amended in 2017:** 6 months or 36 months (3 years) plus Rs. 100,000 is
within the band; a fine without imprisonment, imprisonment without the fine, 37 months, or a
different fine amount is not. (The "3 months' pay / 3 months" ceilings of the pre-2017 text
are no longer in the printed section.) -/
theorem policeS29_band :
    sentenceWithinBand policeS29Band 6 .rigorous 100000 = true ∧
    sentenceWithinBand policeS29Band 36 .rigorous 100000 = true ∧
    sentenceWithinBand policeS29Band 0 .rigorous 100000 = false ∧
    sentenceWithinBand policeS29Band 12 .simple 0 = false ∧
    sentenceWithinBand policeS29Band 37 .rigorous 100000 = false ∧
    sentenceWithinBand policeS29Band 12 .simple 50000 = false := by
  decide +kernel

def policeS32Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 32"
    pdfFile := policePdf
    pdfPage := 12
    verbatim := "Every person opposing or not obeying the orders issued under section 30, 30A or section 31 or violating the conditions of any license granted by the District Superintendent or Assistant District Superintendent of Police for the use of music, or for the conduct of assemblies and processions, shall be liable, on conviction before a Magistrate, to a fine not exceeding two hundred rupees." }

/-- Section 32 band: fine only, `≤ Rs. 200`. -/
def policeS32Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 200,
    reqKind := .eitherDescription, mode := .fineOnly }

def policeS34Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 34 (opening paragraph)"
    pdfFile := policePdf
    pdfPage := 15
    verbatim := "shall, on conviction before a Magistrate, be liable to a fine not exceeding fifty rupees, or to imprisonment with or without hard labour not exceeding eight days ; and it shall be lawful for any police‑officer to take into custody, without a warrant, any person who within his view commits any of such offences, namely:__" }

/-- Section 34 band (in days): fine `≤ Rs. 50` **or** imprisonment `≤ 8` days — the section
says "or" without "or to both", so the band is exclusive. -/
def policeS34Band : SentenceBand :=
  { termUnit := .days, minTerm := 0, maxTerm := 8, minFineRs := 0, maxFineRs := some 50,
    reqKind := .eitherDescription, mode := .eitherOnly }

/-- **Section 34 exclusivity:** Rs. 50 alone or 8 days alone are lawful; combining them, or a
9th day, or Rs. 51, is not. Contrast s. 28, which adds "or to both". -/
theorem policeS34_exclusive :
    sentenceWithinBand policeS34Band 0 .simple 50 = true ∧
    sentenceWithinBand policeS34Band 8 .rigorous 0 = true ∧
    sentenceWithinBand policeS34Band 8 .rigorous 50 = false ∧
    sentenceWithinBand policeS34Band 9 .simple 0 = false ∧
    sentenceWithinBand policeS34Band 0 .simple 51 = false ∧
    sentenceWithinBand policeS28Band 6 .rigorous 200 = true := by
  decide +kernel

def policeS34ABText : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "ss. 34A, 34B(1)-(3) (inserted by C.E.O. 7 of 2001)"
    pdfFile := policePdf
    pdfPage := 16
    verbatim := "Whoever contravenes any rule or order made under section 33A or abets the commission of any such offence shall be pubnished with fine which may extent to two hundred rupees. | (b) may, by a specified date prior to the hearing of the charge, plead guilty to the charge by registered letter and remit to the Court such sum not exceeding twenty­five rupees as the Court may specify. | (2) The accused person shall, if he pleads guilty to the charge, forward his licence, if any, to the Court with a letter containing his plea in order that the conviction may be endorsed on the licence. | (3) Where an accused person pleads guilty and remits the sum specified and has complied with the provisions of sub­section (2), no further proceedings in respect of the offence shall be taken against him, nor shall be liable to be disqualified for holding or obtaining a licence by reason of his having pleaded guilty." }

/-- Section 34A band: fine only, `≤ Rs. 200`. -/
def policeS34ABand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 200,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 34B(1)(b), (2), (3): summary postal guilty-plea disposal bars further proceedings
iff: (1) the Court-specified sum is positive and `≤ Rs. 25` (per p. 16 verbatim text: "not
exceeding twenty-five rupees"), (2) the accused remits the exact specified sum
(`remittedRs = specifiedRs`), (3) the plea is sent by registered letter (`byRegisteredLetter`),
(4) it arrives on or before the specified date prior to the hearing
(`pleaDay ≤ specifiedDay < hearingDay`), and (5) if the accused holds a licence (`holdsLicence`),
he forwards it with the plea letter for endorsement (`licenceForwarded`, `s. 34B(2)–(3)`). -/
def policeS34BRemittanceValid (specifiedRs remittedRs pleaDay specifiedDay hearingDay : Nat)
    (byRegisteredLetter holdsLicence licenceForwarded : Bool) : Bool :=
  decide (0 < specifiedRs) && decide (specifiedRs ≤ 25) &&
    decide (remittedRs = specifiedRs) && byRegisteredLetter &&
    decide (pleaDay ≤ specifiedDay) && decide (specifiedDay < hearingDay) &&
    (!holdsLicence || licenceForwarded)

theorem policeS34B_boundaries :
    policeS34BRemittanceValid 25 25 10 12 15 true false false = true ∧
    policeS34BRemittanceValid 25 25 10 12 15 true true true = true ∧
    policeS34BRemittanceValid 25 25 10 12 15 true true false = false ∧
    policeS34BRemittanceValid 25 20 10 12 15 true false false = false ∧
    policeS34BRemittanceValid 25 25 10 12 15 false false false = false ∧
    policeS34BRemittanceValid 26 26 10 12 15 true false false = false ∧
    policeS34BRemittanceValid 25 25 13 12 15 true false false = false ∧
    policeS34BRemittanceValid 25 25 10 15 15 true false false = false := by
  decide +kernel

def policeS37Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 37 proviso"
    pdfFile := policePdf
    pdfPage := 17
    verbatim := "Provided that, notwithstanding anything contained in section 65 of the first‑mentioned Code, any person sentenced to fine under section 34 of this Act may be imprisoned in default of payment of such fine for any period not exceeding eight days." }

/-- Section 37 proviso: default imprisonment for an unpaid s. 34 fine is capped at 8 days
(displacing the PPC s. 65 one-fourth rule). -/
def policeS37DefaultLawful (defaultDays : Nat) : Bool := decide (defaultDays ≤ 8)

theorem policeS37_cap : policeS37DefaultLawful 8 = true ∧ policeS37DefaultLawful 9 = false := by
  decide +kernel

def policeS42Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 42 and footnote 4"
    pdfFile := policePdf
    pdfPage := 17
    verbatim := "Limitation of actions. All actions and prosecutions against any person, which may be lawfully brought for anything done or intended to be done under the provisions of this Act, or under the general police‑powers hereby given shall be commenced within three months after the act complained of shall have been committed, and not otherwise ; | and notice in writing of such action and of the cause thereof shall be given to the defendant, or to the District Superintendent or an Assistant District Superintendent of the district in which the act was committed, one month at least before the commencement of the action. | So much of s. 42 (the portion printed in italics) as relates to the limitation of suit was rep. by the Indian Limitation Act, 1871 (9 of 1871)." }

def policeS42ProvisoText : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 42 proviso"
    pdfFile := policePdf
    pdfPage := 18
    verbatim := "Proviso. Provided always that no action shall in any case lie where such officers shall have been prosecuted criminally for the same act." }

/-- Section 42 as printed (months are calendar months, s. 1): an action is commenced in time
iff within three months after the act, preceded by written notice given after the act and at
least one month before commencement; and no action lies where the officer has already been
prosecuted criminally for the same act. The printed footnote records that the portion
relating to the limitation of *suits* was repealed by the Indian Limitation Act, 1871, so for
civil suits the three-month clock is governed by the general limitation law, not this
predicate; the predicate is the literal printed text. -/
def policeS42ActionMaintainable (actMonth noticeMonth commenceMonth : Nat)
    (prosecutedCriminally : Bool) : Bool :=
  !prosecutedCriminally && withinWindow actMonth commenceMonth 3 &&
    decide (actMonth ≤ noticeMonth) && atLeastAfter noticeMonth commenceMonth 1

/-- **Section 42 clocks:** notice in month 1 and commencement in month 3 after an act in
month 0 is in time; commencing in month 4 is late; commencing in the notice month is
premature; a prior criminal prosecution bars the action outright. -/
theorem policeS42_clocks :
    policeS42ActionMaintainable 0 1 3 false = true ∧
    policeS42ActionMaintainable 0 1 4 false = false ∧
    policeS42ActionMaintainable 0 2 2 false = false ∧
    policeS42ActionMaintainable 0 1 3 true = false := by
  decide +kernel

def policeS48Text : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "s. 48(1), (2) & provisos, (4), (5) (inserted by C.E.O. 7 of 2001)"
    pdfFile := policePdf
    pdfPage := 20
    verbatim := "establish a District Public Safety Commission consisting of eight, ten or twelve members depending upon the size of the district. | (2) Half of the members of the District Public Safety Commission shall be elected by the Zila Council | Provided that, as far as practicable, one­third of both the elected and independent members of the District Public Safety Commission shall be women: | Provided further that until the appointment of independent members, the members elected by the Zila Council shall constitute the District Pubic Safety Commission. | (4) The tenure of the District Public Safety Commission shall, unless dissolved earlier under sub­ section (5), be three years: | by a resolution passed by two­thirds majority of its total membership, recommend the dissolution of the District Public Safety Commission to the Provincial Government which shall, within fifteen days, decide either to retain the District Public Safety Commission or dissolve it | within forty­five days from such decision" }

/-- Section 48(1)–(2) and second proviso: a District Public Safety Commission has a notified
size of 8, 10 or 12 members, of whom half are elected by the Zila Council and half are
appointed independent members; under the express second proviso, until independent members
are appointed (`independentsPending = true`), the elected half alone validly constitutes the
Commission (e.g. 4 elected members for an 8-member Commission). The first proviso further
directs that, *as far as practicable*, one-third of both elected and independent members
shall be women (a best-efforts directive rather than a hard invalidity condition). -/
def dpscCompositionValid (statutorySize elected independent : Nat)
    (independentsPending : Bool) : Bool :=
  (decide (statutorySize = 8) || decide (statutorySize = 10) || decide (statutorySize = 12)) &&
    decide (2 * elected = statutorySize) &&
    (if independentsPending then decide (independent = 0)
     else decide (2 * independent = statutorySize))

/-- Section 48(5): a dissolution recommendation needs at least two-thirds of the Zila
Council's total membership (with `votesFor ≤ councilTotal` and `0 < councilTotal`). -/
def dpscDissolutionResolutionPasses (votesFor councilTotal : Nat) : Bool :=
  decide (0 < councilTotal) && decide (votesFor ≤ councilTotal) &&
    decide (2 * councilTotal ≤ 3 * votesFor)

/-- Section 48(5): the Provincial Government decides within 15 days of the recommendation and,
if it dissolves, reconstitutes within 45 days of that decision. -/
def dpscDissolutionTimely (recommendationDay decisionDay reconstitutionDay : Nat) : Bool :=
  withinWindow recommendationDay decisionDay 15 && withinWindow decisionDay reconstitutionDay 45

theorem dpsc_s48_rules :
    dpscCompositionValid 12 6 6 false = true ∧
    dpscCompositionValid 8 4 0 true = true ∧
    dpscCompositionValid 8 4 0 false = false ∧
    dpscCompositionValid 9 4 5 false = false ∧
    dpscCompositionValid 10 6 4 false = false ∧
    dpscDissolutionResolutionPasses 40 60 = true ∧
    dpscDissolutionResolutionPasses 39 60 = false ∧
    dpscDissolutionResolutionPasses 61 60 = false ∧
    dpscDissolutionTimely 0 15 60 = true ∧ dpscDissolutionTimely 0 16 60 = false ∧
    dpscDissolutionTimely 0 15 61 = false := by
  decide +kernel

def policeS55AText : StatutoryText :=
  { act := "Police Act, 1861 (V of 1861)"
    citation := "ss. 55A(4)-(5), 56(1), 57(i)"
    pdfFile := policePdf
    pdfPage := 25
    verbatim := "(4) Quorum for the District Public Safety Commission shall be two­thirds of its total membership. | (5) The decision of the District Public Safety Commission shall be taken by a simple majority. | 56. Terms of members of the Commissions. ­ (1) The term of the independent members of the District and Capital City District Public Safety Commission shall be four years: | Provided that no independent member shall be appointed for a second term. | (i) fails to attend three consecutive meetings of the District Public Safety Commission without any reasonable cause." }

/-- Section 55A(4): quorum is two-thirds of the Commission's total membership (with
`present ≤ total` and `0 < total`). -/
def dpscQuorum (present total : Nat) : Bool :=
  decide (0 < total) && decide (present ≤ total) && decide (2 * total ≤ 3 * present)

/-- Section 55A(4)–(5): a Commission decision passes in a quorate meeting by a simple
majority of votes cast (guarded by `votesFor + votesAgainst ≤ present ≤ total`). -/
def dpscDecisionPasses (present total votesFor votesAgainst : Nat) : Bool :=
  dpscQuorum present total && decide (votesFor + votesAgainst ≤ present) &&
    decide (votesAgainst < votesFor)

/-- Section 56(1): an independent member may be appointed only for a first term (of four
years). -/
def dpscIndependentAppointable (priorTerms : Nat) : Bool := decide (priorTerms = 0)

/-- Section 57(i): three consecutive unexcused absences ground removal. -/
def dpscRemovableForAbsence (consecutiveUnexcusedAbsences : Nat) : Bool :=
  decide (3 ≤ consecutiveUnexcusedAbsences)

/-- **DPSC governance:** with 12 members 8 form a quorum and 7 (or impossible 13) do not;
with 10 members 7 form a quorum and 6 do not; a simple majority passes only in a quorate
meeting with bounded ballots; no second term; removal at the third consecutive absence. -/
theorem dpsc_governance :
    dpscQuorum 8 12 = true ∧ dpscQuorum 7 12 = false ∧ dpscQuorum 13 12 = false ∧
    dpscQuorum 7 10 = true ∧ dpscQuorum 6 10 = false ∧ dpscQuorum 0 0 = false ∧
    dpscDecisionPasses 8 12 5 3 = true ∧ dpscDecisionPasses 8 12 4 4 = false ∧
    dpscDecisionPasses 7 12 5 2 = false ∧ dpscDecisionPasses 8 12 5 4 = false ∧
    dpscIndependentAppointable 0 = true ∧ dpscIndependentAppointable 1 = false ∧
    dpscRemovableForAbsence 3 = true ∧ dpscRemovableForAbsence 2 = false := by
  decide +kernel

/-! ## 2. Employees' Social Insurance Ordinance, 1962 (Ordinance No. XXII of 1962)

**Historical and repeal scope note:** The rules formalized below represent the printed
statutory text of the Employees' Social Insurance Ordinance, 1962 (XXII of 1962). Under
`s. 1(3)`, although the Ordinance came into force at once, it applies **only** to such areas,
classes of persons, industries or establishments, and from such date or dates, as the Federal
Government specifies by notification in the official Gazette. Moreover, **s. 82 of the
Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)** expressly
repealed the 1962 Ordinance *"in its application to the Province of West Pakistan"*. -/

def esiS1ApplicationText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 1(2)-(3) (territorial extent and notification-conditioned application)"
    pdfFile := esiPdf
    pdfPage := 6
    verbatim := "(2) It extends to the whole of Pakistan. | (3) It shall come into force at once, but apply only to such areas, classes of persons, industries or establishments, and from such date or dates, as the Federal Government may, by notification in the official Gazette, specify in this behalf." }

def pesso1965RepealText : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "s. 82 (express repeal of ESI Ordinance, 1962 in West Pakistan)"
    pdfFile := pessoPdf
    pdfPage := 32
    verbatim := "82. Repeal.- The Employees’ Social Insurance Ordinance, 1962 (XXII of 1962), in its application to the Province of West Pakistan, is hereby repealed." }

/-- Statutory scope overlay for ESI Ordinance, 1962: applies only to an area, class of
persons, industry/establishment, and date notified under `s. 1(3)`, and NOT in the former
Province of West Pakistan after repeal by PESSO 1965 `s. 82`. -/
def esiOrdinanceApplies (notifiedUnderSec1_3 inWestPakistanAfterPesso1965 : Bool) : Bool :=
  notifiedUnderSec1_3 && !inWestPakistanAfterPesso1965

theorem esi_historical_scope_and_repeal :
    esiOrdinanceApplies false false = false ∧
    esiOrdinanceApplies true false = true ∧
    esiOrdinanceApplies true true = false := by
  decide +kernel

def esiDefsText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 2(3), (4)"
    pdfFile := esiPdf
    pdfPage := 6
    verbatim := "(3) “casual employment” means employment (other than employment in construction work) which is not in the course of employer's ordinary trade or business and is normally expected to last less than three days; | (4) “confinement” means labour resulting in the issue of a living child, or labour after twentysix weeks of pregnancy resulting in the issue of a child whether alive or dead;" }

def esiWeekText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 2(24)"
    pdfFile := esiPdf
    pdfPage := 8
    verbatim := "(24) “week” means a period of seven days beginning with a specific weekly holiday." }

/-- Section 2(3): casual employment (outside construction work and outside the employer's
ordinary trade) is employment normally expected to last fewer than three days. -/
def esiCasualEmployment (constructionWork inOrdinaryTrade : Bool) (expectedDays : Nat) : Bool :=
  !constructionWork && !inOrdinaryTrade && decide (expectedDays < 3)

/-- Section 2(4) with s. 2(24) (a week is seven days): labour is a "confinement" if it issues
a living child, or if it occurs after 26 weeks (`> 182` days) of pregnancy, whether the child
is alive or dead. -/
def esiConfinement (livingChild : Bool) (pregnancyDays : Nat) : Bool :=
  livingChild || decide (26 * 7 < pregnancyDays)

theorem esi_definitions :
    esiCasualEmployment false false 2 = true ∧ esiCasualEmployment false false 3 = false ∧
    esiCasualEmployment true false 1 = false ∧
    esiConfinement false 183 = true ∧ esiConfinement false 182 = false ∧
    esiConfinement true 150 = true := by
  decide +kernel

def esiDisablementText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 2(8)"
    pdfFile := esiPdf
    pdfPage := 7
    verbatim := "disablement shall be “minor” where the loss of earning capacity ranges from five percent. to twenty percent and “partial” where the loss of earning capacity ranges from twenty percent to sixty six percent and “total” where the loss of earning capacity is in excess of sixty six percent.;" }

/-- Section 2(8) bands, read literally on whole percentages of lost earning capacity:
minor `5–20`, partial `20–66`, total `> 66`. -/
def esiMinorDisablement (lossPct : Nat) : Bool := decide (5 ≤ lossPct) && decide (lossPct ≤ 20)
def esiPartialDisablement (lossPct : Nat) : Bool := decide (20 ≤ lossPct) && decide (lossPct ≤ 66)
def esiTotalDisablement (lossPct : Nat) : Bool := decide (66 < lossPct)

/-- **Section 2(8) drafting anomaly:** both ranges include twenty percent, so on the literal
text of `s. 2(8)` a 20% loss is simultaneously labelled "minor" and "partial"; 66% is partial
and 67% total; a loss below 5% falls in no band at all. Note that this definitional overlap
in `s. 2(8)` does **not** by itself establish simultaneous double payment of both pension
(`s. 41`) and gratuity (`s. 42`), since `s. 42(2)` grants gratuity only upon termination of a
disablement pension when disablement drops to minor. -/
theorem esi_disablement_band_overlap :
    esiMinorDisablement 20 = true ∧ esiPartialDisablement 20 = true ∧
    esiPartialDisablement 66 = true ∧ esiTotalDisablement 66 = false ∧
    esiTotalDisablement 67 = true ∧
    esiMinorDisablement 4 = false ∧ esiPartialDisablement 4 = false ∧
    esiTotalDisablement 4 = false := by
  decide +kernel

def esiGoverningBodyText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "ss. 5(1), (3), 7(2)-(3)"
    pdfFile := esiPdf
    pdfPage := 9
    verbatim := "(a) a person who is, or has been, or is qualified to be, a Judge of the High Court, and he shall be the Chairman of the Governing Body; | (b) two persons to represent the | (c) one person to represent the Government of East Pakistan, and one to represent the Government of West Pakistan; | (d) four persons to represent the employers; | (e) two persons to represent insured persons; and | (f) Chairman, Medical Advisory Council, ex-officio. | a member of the Governing Body shall hold office for three years from the date on which his appointment is notified under sub-section (1). | (2) To constitute a quorum at a meeting of the Governing Body, the number of members present shall be five. | (3) Each member shall have one vote, and, in the event of equality of votes, the Chairman shall have a second or casting vote." }

/-- Section 5(1) seats: chairman-judge (a), Federal (b), the two provincial Governments as
printed (c, still naming East and West Pakistan), employers (d), insured persons (e), and the
Medical Advisory Council Chairman ex officio (f). -/
structure EsiGoverningBody where
  judgeChairman      : Nat
  federalReps        : Nat
  provincialReps     : Nat
  employerReps       : Nat
  insuredReps        : Nat
  macChairmanExOfficio : Nat
  deriving DecidableEq, Repr

def EsiGoverningBody.total (g : EsiGoverningBody) : Nat :=
  g.judgeChairman + g.federalReps + g.provincialReps + g.employerReps + g.insuredReps +
    g.macChairmanExOfficio

/-- The Governing Body exactly as enumerated in s. 5(1): `1 + 2 + 2 + 4 + 2 + 1 = 12`. -/
def esiStatutoryBody : EsiGoverningBody :=
  { judgeChairman := 1, federalReps := 2, provincialReps := 2, employerReps := 4,
    insuredReps := 2, macChairmanExOfficio := 1 }

/-- Section 5(3): statutory term of a Governing Body member is three years from the date of
notification of appointment (subject to other provisions such as s. 17 disqualification or
removal). -/
def esiGbTermYears : Nat := 3

def esiGbMemberWithinTerm (notifiedYear currentYear : Nat) : Bool :=
  withinWindow notifiedYear currentYear esiGbTermYears

/-- Section 7(2): five members present (up to the 12-member statutory total) constitute a
quorum. -/
def esiGbQuorum (present : Nat) : Bool :=
  decide (5 ≤ present) && decide (present ≤ esiStatutoryBody.total)

/-- Section 7(2)–(3): a Governing Body resolution passes only in a quorate meeting
(`5 ≤ present ≤ 12`), with first votes bounded by members present
(`forVotes + againstVotes ≤ present`); each member has one vote, and on equality the
Chairman's second (casting) vote decides. -/
def esiGbResolutionPasses (present forVotes againstVotes : Nat) (chairmanCastsFor : Bool) :
    Bool :=
  esiGbQuorum present && decide (forVotes + againstVotes ≤ present) &&
    (decide (againstVotes < forVotes) || (decide (forVotes = againstVotes) && chairmanCastsFor))

/-- **Governing Body arithmetic:** 12 seats; 3-year term (`s. 5(3)`); employers (4) outnumber
insured persons (2) two to one; 5–12 members form a quorum (4 or 13 do not); votes cannot
exceed attendance; a tie turns on the Chairman's casting vote. -/
theorem esi_governing_body :
    esiStatutoryBody.total = 12 ∧
    esiStatutoryBody.employerReps = 2 * esiStatutoryBody.insuredReps ∧
    esiGbMemberWithinTerm 1962 1965 = true ∧ esiGbMemberWithinTerm 1962 1966 = false ∧
    esiGbQuorum 5 = true ∧ esiGbQuorum 4 = false ∧ esiGbQuorum 13 = false ∧
    esiGbResolutionPasses 6 3 3 true = true ∧ esiGbResolutionPasses 6 3 3 false = false ∧
    esiGbResolutionPasses 7 4 3 false = true ∧
    esiGbResolutionPasses 4 3 1 false = false ∧
    esiGbResolutionPasses 5 4 3 false = false := by
  decide +kernel

def esiDisqualificationText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 17(1)(i), (2)(c)"
    pdfFile := esiPdf
    pdfPage := 12
    verbatim := "(i) has failed to attend more than one-third of the number of meetings of the Governing Body or the Medical Advisory Council, as the case may be, held during any year. | (c) has absented himself from three consecutive meetings of the Governing Body or of the Medical Advisory Council, as the case may be, without the leave of the" }

/-- Section 17(1)(i): automatic disqualification where meetings missed in a year (bounded by
meetings held: `missed ≤ held`) exceed one-third of meetings held (`3 * missed > held`). -/
def esiAttendanceDisqualified (missed held : Nat) : Bool :=
  decide (missed ≤ held) && decide (held < 3 * missed)

/-- Section 17(2)(c): removable for three consecutive absences without leave. -/
def esiRemovableForAbsence (consecutiveWithoutLeave : Nat) : Bool :=
  decide (3 ≤ consecutiveWithoutLeave)

/-- **Exactly one-third is not "more than one-third":** missing 4 of 12 meetings keeps the
seat; missing 5 forfeits it; impossible counts (`missed > held`) are rejected. -/
theorem esi_attendance_thresholds :
    esiAttendanceDisqualified 4 12 = false ∧ esiAttendanceDisqualified 5 12 = true ∧
    esiAttendanceDisqualified 13 12 = false ∧
    esiRemovableForAbsence 3 = true ∧ esiRemovableForAbsence 2 = false := by
  decide +kernel

def esiContributionText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 21(2) proviso, (4)"
    pdfFile := esiPdf
    pdfPage := 13
    verbatim := "Provided that the amount of the employee's contribution shall in no case exceed one-third of the whole amount of contribution. | (a) no contribution shall be payable on wages in excess of rupees twenty per day ; | (b) no deduction on account of employee's contribution shall be made from wages which are less than rupees two per day." }

/-- Section 21(4)(a): wages (in paisa per day) on which contribution is payable are capped at
Rs. 20 = 2,000 paisa per day. Section 21(4) is "subject to" s. 72(2), under which the Federal
Government may enhance or reduce these wage limits by notification; the figures modelled are
the printed statutory ones. -/
def esiContributoryWagePaisa (dailyWagePaisa : Nat) : Nat := min dailyWagePaisa 2000

/-- Section 21(2) proviso and 21(4)(b) statutory deduction and ceiling test: an employee's
contribution deduction satisfies the printed statutory bounds iff (1) it does not exceed
one-third of the whole contribution (`3 * employeeDeduction ≤ wholeContribution`), and
(2) no deduction from wages is made where daily wages are below Rs. 2 (200 paisa). Actual
contribution rates are fixed by rules under `s. 21(1)` and wage thresholds in `s. 21(4)` are
subject to Federal Government variation under `s. 72(2)`. -/
def esiEmployeeDeductionCeilingLawful (dailyWagePaisa employeeDeduction wholeContribution : Nat) :
    Bool :=
  decide (3 * employeeDeduction ≤ wholeContribution) &&
    (decide (200 ≤ dailyWagePaisa) || decide (employeeDeduction = 0))

theorem esi_contribution_limits :
    esiContributoryWagePaisa 3500 = 2000 ∧ esiContributoryWagePaisa 1500 = 1500 ∧
    esiEmployeeDeductionCeilingLawful 1000 10 30 = true ∧
    esiEmployeeDeductionCeilingLawful 1000 11 30 = false ∧
    esiEmployeeDeductionCeilingLawful 199 1 30 = false ∧
    esiEmployeeDeductionCeilingLawful 199 0 30 = true ∧
    esiEmployeeDeductionCeilingLawful 200 1 30 = true := by
  decide +kernel

/-- **Section 21(4)(a) cap is idempotent and never exceeds the wage or Rs. 20.** -/
theorem esiContributoryWage_le (w : Nat) :
    esiContributoryWagePaisa w ≤ w ∧
    esiContributoryWagePaisa w ≤ 2000 ∧
    esiContributoryWagePaisa (esiContributoryWagePaisa w) = esiContributoryWagePaisa w := by
  refine ⟨Statutes.z_min_le_left w 2000, Statutes.z_min_le_right w 2000, ?_⟩
  dsimp only [esiContributoryWagePaisa]
  have hle : min w 2000 ≤ 2000 := Statutes.z_min_le_right w 2000
  rw [@Nat.min_def (min w 2000) 2000, if_pos hle]

def esiSurchargeText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 24(1)"
    pdfFile := esiPdf
    pdfPage := 14
    verbatim := "(1) If any employer fails to pay his contribution on the due date, it shall be increased by such percentage or amount may be prescribed but in no case such increase shall exceed fifty percent of the amount of contribution due." }

def esiRefundText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "ss. 26 second proviso, 27, 28"
    pdfFile := esiPdf
    pdfPage := 15
    verbatim := "Provided further that contributions shall not be returned except on application made within six months of the date on which they were paid. | the Director-General may by order in writing, subject to rules, increase the employer's rate of contribution, provided that such increase shall not exceed twenty percent of the contribution otherwise payable. | The claim of the Institution for unpaid contributions shall be extinguished after five years following the financial year within which the liability for contributions was determined." }

/-- Section 24(1): late-payment increase `≤ 50%` of the contribution due. -/
def esiLateIncreaseLawful (increase due : Nat) : Bool := decide (2 * increase ≤ due)

/-- Section 27: safety-default increase `≤ 20%` of the contribution otherwise payable. -/
def esiSafetyIncreaseLawful (increase base : Nat) : Bool := decide (5 * increase ≤ base)

/-- Section 26 second proviso: a refund application is admissible within six months of
payment. -/
def esiRefundApplicationTimely (paidMonth applicationMonth : Nat) : Bool :=
  withinWindow paidMonth applicationMonth 6

/-- Section 28: a claim for unpaid contributions survives through the five financial years
following the financial year in which liability was determined, and is extinguished after
them. -/
def esiContributionClaimAlive (determinationFY currentFY : Nat) : Bool :=
  decide (determinationFY ≤ currentFY) && decide (currentFY ≤ determinationFY + 5)

theorem esi_surcharges_and_clocks :
    esiLateIncreaseLawful 50 100 = true ∧ esiLateIncreaseLawful 51 100 = false ∧
    esiSafetyIncreaseLawful 20 100 = true ∧ esiSafetyIncreaseLawful 21 100 = false ∧
    esiRefundApplicationTimely 0 6 = true ∧ esiRefundApplicationTimely 0 7 = false ∧
    esiContributionClaimAlive 2020 2025 = true ∧ esiContributionClaimAlive 2020 2026 = false := by
  decide +kernel

def esiSicknessText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 36"
    pdfFile := esiPdf
    pdfPage := 17
    verbatim := "if during the six calendar months immediately preceding the date on which his incapacity for work was so certified, contributions in respect of him were paid or payable for not less than ninety days. | (2) Sickness benefit shall be paid throughout the period of sickness of an insured person but for not more than ninety-one days in any continuous period of three hundred and sixty-five days: | Provided that no sickness benefit shall be paid for the first three days of sickness, unless it is sickness following, within fifteen days, another sickness for which sickness benefit was paid." }

/-- Section 36(1): qualifying condition (`≥ 90` contribution days in the preceding six
calendar months). -/
def esiSicknessQualified (contributionDaysPrev6Months : Nat) : Bool :=
  decide (90 ≤ contributionDaysPrev6Months)

/-- Section 36(2) and proviso (**single 365-day rolling-window bound**): benefit days payable
for a certified sickness spell of `spellDays` days falling within a single continuous
365-day window (`spellDays ≤ 365`), given `alreadyPaidInWindow` benefit days already paid
in that active continuous 365-day period. Returns `none` whenever `365 < spellDays`, because
`s. 36(2)` caps payment at 91 days *"in any continuous period of three hundred and sixty-five
days"*, NOT per fixed spell — a multi-year spell crossing disjoint 365-day windows can
lawfully accrue more than 91 total days across windows. Waiting days: the first three days
are unpaid unless the spell follows within 15 days another sickness for which sickness
benefit was paid. For days on which the employer pays wages, see the statutory tension
between `s. 52(2)` and Schedule para. `(7)` below. -/
def esiSicknessPayableDaysSingleWindow (qualifiedContribDays spellDays alreadyPaidInWindow
    gapDays : Nat) (linkedToPaidSpell : Bool) : Option Nat :=
  if 365 < spellDays then none
  else if esiSicknessQualified qualifiedContribDays then
    let gross := if linkedToPaidSpell && decide (gapDays ≤ 15) then spellDays else spellDays - 3
    some (min gross (91 - alreadyPaidInWindow))
  else some 0

/-- **Sickness-benefit arithmetic (single 365-day window):** a fresh 10-day spell yields 7
paid days; a spell starting 15 days after a paid spell pays from day one, but 16 days after
does not; the 91-day rolling-window cap binds within a `≤ 365`-day spell; a `400`-day spell
exceeds one 365-day window (`none`); 89 contribution days disqualify. -/
theorem esi_sickness_benefit :
    esiSicknessPayableDaysSingleWindow 90 10 0 0 false = some 7 ∧
    esiSicknessPayableDaysSingleWindow 90 10 0 15 true = some 10 ∧
    esiSicknessPayableDaysSingleWindow 90 10 0 16 true = some 7 ∧
    esiSicknessPayableDaysSingleWindow 90 120 0 0 false = some 91 ∧
    esiSicknessPayableDaysSingleWindow 90 30 85 0 false = some 6 ∧
    esiSicknessPayableDaysSingleWindow 90 400 0 0 false = none ∧
    esiSicknessPayableDaysSingleWindow 89 30 0 0 false = some 0 := by
  decide +kernel

def esiMaternityText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "ss. 37, 38"
    pdfFile := esiPdf
    pdfPage := 17
    verbatim := "if contributions in respect of her were paid or payable for not less than one hundred and eighty days during the twelve calendar months immediately preceding the date from which she claims the benefit, and such benefit shall be paid for all days on which she does not work for remuneration during a period of twelve weeks, of which not more than six weeks shall precede the expected date of confinement. | shall be entitled to a death grant equal to the daily rate of sickness benefit multiplied by thirty, but in no case less than fifty rupees." }

def esiS52_2Text : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 52(2) (no benefit for days on which wages are received)"
    pdfFile := esiPdf
    pdfPage := 21
    verbatim := "(2) No person shall be entitled to sickness benefit or maternity benefit or injury benefit for any day for which he receives wages." }

/-- Section 37 with s. 2(24) (**period-bounds check only**): eligibility (`≥ 180`
contribution days in the preceding 12 calendar months) and a benefit window of at most 12
weeks (84 days) of which at most 6 weeks (42 days) precede the expected confinement. Does
not by itself establish payability on a given day (see `esiMaternityDayPayable`). -/
def esiMaternityPeriodLawful (contribDays12Months daysBefore daysAfter : Nat) : Bool :=
  decide (180 ≤ contribDays12Months) && decide (daysBefore ≤ 6 * 7) &&
    decide (daysBefore + daysAfter ≤ 12 * 7)

/-- Sections 37 and 52(2) (**day-payability check**): maternity benefit is payable for a day
within a lawful 12-week / 6-week maternity period ONLY if the woman does **not** work for
remuneration on that day (`s. 37`: `!workedForRemuneration`) and does **not** receive wages
for that day (`s. 52(2)`: `!receivedWages`). Note that Schedule para. `(7)` (which reduces
rather than bars benefit when wages are paid) refers only to sickness and injury benefit,
not maternity benefit, creating a statutory tension with `s. 52(2)` for sickness/injury
benefit while leaving maternity benefit unambiguously barred on wage/work days. -/
def esiMaternityDayPayable (contribDays12Months daysBefore daysAfter : Nat)
    (workedForRemuneration receivedWages : Bool) : Bool :=
  esiMaternityPeriodLawful contribDays12Months daysBefore daysAfter &&
    !workedForRemuneration && !receivedWages

/-- Section 38 (and identically s. 44 for injury benefit): death grant = 30 × the daily
benefit rate, never below Rs. 50 (amounts in paisa). -/
def esiDeathGrantPaisa (dailyRatePaisa : Nat) : Nat := max (30 * dailyRatePaisa) 5000

theorem esi_maternity_and_death_grant :
    esiMaternityPeriodLawful 180 42 42 = true ∧ esiMaternityPeriodLawful 180 43 41 = false ∧
    esiMaternityPeriodLawful 180 20 65 = false ∧ esiMaternityPeriodLawful 179 0 84 = false ∧
    esiMaternityDayPayable 180 42 42 false false = true ∧
    esiMaternityDayPayable 180 42 42 true false = false ∧
    esiMaternityDayPayable 180 42 42 false true = false ∧
    esiDeathGrantPaisa 75 = 5000 ∧ esiDeathGrantPaisa 1000 = 30000 := by
  decide +kernel

def esiDeathGrantInjuryText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 44"
    pdfFile := esiPdf
    pdfPage := 19
    verbatim := "shall be entitled to a death grant equal to the daily rate of injury benefit multiplied by thirty, but in no case less than fifty rupees." }

/-- **The death-grant floor binds below Rs. 1.67/day:** for any daily rate the grant is at
least Rs. 50 and at least thirty days' benefit. -/
theorem esiDeathGrant_floor (r : Nat) :
    5000 ≤ esiDeathGrantPaisa r ∧ 30 * r ≤ esiDeathGrantPaisa r :=
  ⟨Statutes.z_le_max_right (30 * r) 5000, Statutes.z_le_max_left (30 * r) 5000⟩

def esiInjuryText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "ss. 40, 41(2) proviso"
    pdfFile := esiPdf
    pdfPage := 18
    verbatim := "40. Injury benefit.—An insured person shall be entitled to receive injury benefit at the rate specified in the Schedule in respect of any day on which, as a result of an employment injury, he is incapable of work, but for not more than one hundred and eighty days, except for the first three days including the day on which the inquiry was received, for which days the employer shall pay to the insured person full wages. | Provided that if a disablement pension has been paid for five years, it shall be payable for life." }

/-- Section 40: of `incapacityDays` days of injury incapacity, the employer pays full wages
for the first three, and injury benefit is payable for the remaining days up to 180. (The
print reads "the day on which the inquiry was received" where "injury" is evidently meant.
**Disclosed modeling choice:** reading the 180-day ceiling as 180 injury-benefit days *after*
the employer's three full-wage days — rather than 177 benefit days inside a 180-day total
incapacity cap — is an explicit modeling choice; if wages are also received on later days,
`s. 52(2)` and Schedule para. `(7)` are in textual tension.) -/
def esiEmployerWageDays (incapacityDays : Nat) : Nat := min incapacityDays 3
def esiInjuryBenefitDays (incapacityDays : Nat) : Nat := min (incapacityDays - 3) 180

/-- Section 41(2) proviso: a disablement pension paid for five years becomes payable for
life. -/
def esiPensionForLife (yearsPaid : Nat) : Bool := decide (5 ≤ yearsPaid)

theorem esi_injury_benefit :
    esiEmployerWageDays 2 = 2 ∧ esiInjuryBenefitDays 2 = 0 ∧
    esiEmployerWageDays 10 = 3 ∧ esiInjuryBenefitDays 10 = 7 ∧
    esiInjuryBenefitDays 400 = 180 ∧
    esiPensionForLife 5 = true ∧ esiPensionForLife 4 = false := by
  decide +kernel

def esiDependantDefText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 2(6) (definition of dependant)"
    pdfFile := esiPdf
    pdfPage := 7
    verbatim := "(6) “dependant” means the wife or a needy invalid husband and any of the unmarried children under the age of sixteen years dependant upon the insured person or the recipient of a disablement pension;" }

def esiSurvivorsText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 43(1)-(2)"
    pdfFile := esiPdf
    pdfPage := 18
    verbatim := "(a) to the widow during life, an amount equal to three-fifths of the full rate of total disablement pension provided in paragraph 8(a) of the Schedule and where there are two or more widows, the amount of pension shall be divided equally between them; | (b) to each dependent child an amount equal to one-fifth of the full rate of total disablement pension provided in paragraph 8(a) of the Schedule: | Provided that if the child is a full orphan the amount shall be two-fifths of such full rate. | (2) In case the deceased person does not leave a widow, a survivors' pension shall be payable for life to a dependant father or mother equal to one-fifth of the full rate of the total disablement pension | exceeds the full rate of disablement pension the share of each of the survivors shall be reduced proportionately so that the total amount payable to them does not exceed the amount of the said full rate." }

def esiSurvivorsEndText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 43(3)"
    pdfFile := esiPdf
    pdfPage := 19
    verbatim := "(3) Survivors' pension shall be payable upon the death of the insured person and shall be terminated upon the death of the dependant child or parent or widow, upon the widow's marriage, or upon the child having attained the age of sixteen years, as the case may be." }

/-- Eligible surviving dependants of an insured person dying of employment injury (`ss. 2(6), 43`). -/
structure EsiSurvivors where
  widows           : Nat
  children         : Nat
  orphanChildren   : Nat
  dependentParents : Nat
  deriving DecidableEq, Repr

/-- Section 43(1)–(2): **category aggregate** entitlement in fifths of the full rate — the
widow category takes 3/5 in aggregate (divided equally among `s.widows`), each non-orphan
dependent child takes 1/5, each full orphan takes 2/5, and dependent parents take 1/5 each
only where no widow is left. -/
def esiSurvivorFifths (s : EsiSurvivors) : Nat :=
  (if 0 < s.widows then 3 else 0) + s.children + 2 * s.orphanChildren +
    (if s.widows = 0 then s.dependentParents else 0)

/-- Section 43(1)(a), (2) proviso: exact rational share `(numerator, denominator)` of the
full rate payable to **each individual widow**, separating the 3/5 category aggregate from
equal division among `s.widows` widows and applying proportional reduction when total fifths
exceed 5 (e.g. 2 widows with no children → `3 / (2 * 5) = 3/10` each). -/
def esiWidowShareFrac (s : EsiSurvivors) : Nat × Nat :=
  if s.widows = 0 then (0, 1)
  else (3, s.widows * max (esiSurvivorFifths s) 5)

/-- Section 43(1)(b), (2) proviso: exact rational share `(numerator, denominator)` of the
full rate payable to **each individual dependent child** (1/5, or 2/5 if full orphan, scaled
proportionately when total fifths exceed 5). -/
def esiChildShareFrac (s : EsiSurvivors) (fullOrphan : Bool) : Nat × Nat :=
  (if fullOrphan then 2 else 1, max (esiSurvivorFifths s) 5)

/-- Section 43(2) & proviso: exact rational share `(numerator, denominator)` of the full rate
payable to **each dependent parent** (only if `s.widows = 0`). -/
def esiParentShareFrac (s : EsiSurvivors) : Nat × Nat :=
  if s.widows = 0 then (1, max (esiSurvivorFifths s) 5) else (0, 1)

/-- Convert an exact rational share `(num, den)` to integer paisa (explicitly floor-divided
when `den` does not divide `num * fullRatePaisa`; use the `*ShareFrac` functions for exact
unrounded shares). -/
def esiApplyShareFloor (frac : Nat × Nat) (fullRatePaisa : Nat) : Nat :=
  frac.1 * fullRatePaisa / frac.2

/-- Sections 2(6) and 43(3): a child's survivors' pension continues iff the child is alive,
unmarried, dependent on the deceased, and under age 16. -/
def esiChildPensionContinues (alive unmarried dependentOnDeceased : Bool)
    (childAgeYears : Nat) : Bool :=
  alive && unmarried && dependentOnDeceased && decide (childAgeYears < 16)

/-- Section 43(3): a widow's survivors' pension continues iff she is alive and has not
remarried. -/
def esiWidowPensionContinues (alive remarried : Bool) : Bool := alive && !remarried

/-- **Survivors' arithmetic:** 2 widows alone share 3/5 equally (`3/10` each = `1800/6000`
paisa); widow + 3 children (`6/5`) reduce proportionately to `3/6` + `3 × 1/6` of Rs. 60 =
Rs. 60; parents take only where no widow survives; child pension stops on death, marriage,
loss of dependency, or attaining 16; widow pension stops on death or remarriage. -/
theorem esi_survivors :
    esiSurvivorFifths ⟨1, 2, 0, 0⟩ = 5 ∧
    esiSurvivorFifths ⟨1, 3, 0, 2⟩ = 6 ∧
    esiSurvivorFifths ⟨0, 0, 1, 2⟩ = 4 ∧
    esiWidowShareFrac ⟨2, 0, 0, 0⟩ = (3, 10) ∧
    esiApplyShareFloor (esiWidowShareFrac ⟨2, 0, 0, 0⟩) 6000 = 1800 ∧
    esiApplyShareFloor (esiWidowShareFrac ⟨1, 3, 0, 2⟩) 6000 = 3000 ∧
    esiApplyShareFloor (esiChildShareFrac ⟨1, 3, 0, 2⟩ false) 6000 = 1000 ∧
    esiApplyShareFloor (esiWidowShareFrac ⟨1, 3, 0, 2⟩) 6000 +
      3 * esiApplyShareFloor (esiChildShareFrac ⟨1, 3, 0, 2⟩ false) 6000 = 6000 ∧
    esiParentShareFrac ⟨1, 0, 0, 1⟩ = (0, 1) ∧
    esiParentShareFrac ⟨0, 0, 1, 2⟩ = (1, 5) ∧
    esiChildPensionContinues true true true 15 = true ∧
    esiChildPensionContinues true true true 16 = false ∧
    esiChildPensionContinues true false true 10 = false ∧
    esiChildPensionContinues false true true 10 = false ∧
    esiWidowPensionContinues true false = true ∧
    esiWidowPensionContinues true true = false ∧
    esiWidowPensionContinues false false = false := by
  decide +kernel

def esiMedicalCareText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "ss. 45(1)(c), (2), 46(1)-(2)"
    pdfFile := esiPdf
    pdfPage := 19
    verbatim := "45. Medical care in case of employment injury.___(1) When medical care is required as a result of an employment injury,__ | (c) the provisions of section 46 in so far as they relate to sharing of cost shall not apply. | (in case the loss of his earning capacity is at least fifty percent. of the average rate of his earning in the usual occupation) | and in the case of a disablement pension being received by the insured person for six months after the termination of the pension. | 46. Content of medical care.___ (1) Medical care shall include— | (a) general practitioner care, including domiciliary visiting; | (b) specialist care in hospitals for in-patients and out-patients and such specialist care as may be available outside hospitals; | (c) essential pharmaceutical supplies as prescribed by medical or other qualified practitioners; | (d) hospitalisation where necessary, including cases of pregnancy and confinement; | (e) prenatal, confinement and post-natal care, either by medical practitioners or by qualified midwives. | (2) Regulations may provide that the beneficiary shall be required to share the costs of medical care referred to in clauses (a) and (c) of sub-section (1), and of medical care referred to in clause (b) of that sub-section if it is provided outside hospitals but in no case the beneficiary's share of such costs shall be more than one-fifth." }

/-- Categories of medical care enumerated in `s. 46(1)`. -/
inductive EsiMedicalCareKind where
  | generalPractitioner
  | specialistOutsideHospital
  | specialistInHospital
  | essentialPharmaceuticals
  | hospitalisation
  | maternityCare
  deriving DecidableEq, Repr

/-- Sections 45(1)(c) and 46(2): beneficiary cost-sharing may be imposed ONLY for GP care
(`46(1)(a)`), essential pharmaceuticals (`46(1)(c)`), and specialist care **outside**
hospitals (`46(1)(b)`), and NEVER for hospitalisation (`46(1)(d)`), hospital in-patient /
out-patient specialist care, maternity care (`46(1)(e)`), or ANY employment-injury care
(`45(1)(c)`). -/
def esiCostSharePermittedCategory (k : EsiMedicalCareKind) (employmentInjuryCare : Bool) : Bool :=
  !employmentInjuryCare &&
    match k with
    | .generalPractitioner => true
    | .essentialPharmaceuticals => true
    | .specialistOutsideHospital => true
    | .specialistInHospital => false
    | .hospitalisation => false
    | .maternityCare => false

/-- Sections 45(1)(c) and 46(2): a beneficiary cost-share `share` out of `cost` is lawful
iff either `share = 0`, or cost-sharing is provided by regulations (`regulated`), the care
category permits cost-sharing (excluding hospitalisation, in-hospital specialist care,
maternity care, and all employment-injury care), and `share ≤ 1/5` of `cost`. -/
def esiCostShareLawful (k : EsiMedicalCareKind) (employmentInjuryCare regulated : Bool)
    (share cost : Nat) : Bool :=
  decide (share = 0) ||
    (regulated && esiCostSharePermittedCategory k employmentInjuryCare &&
      decide (5 * share ≤ cost))

/-- Section 45(2): a disablement pensioner is within the medical-care entitlement only if the
loss of earning capacity is at least 50%, and then also for six months after the pension
terminates. -/
def esiPensionerMedicalCare (lossPct : Nat) (pensionRunning : Bool)
    (terminationMonth currentMonth : Nat) : Bool :=
  decide (50 ≤ lossPct) &&
    (pensionRunning || withinWindow terminationMonth currentMonth 6)

theorem esi_medical_care :
    esiCostShareLawful .generalPractitioner false true 20 100 = true ∧
    esiCostShareLawful .generalPractitioner false true 21 100 = false ∧
    esiCostShareLawful .essentialPharmaceuticals false true 20 100 = true ∧
    esiCostShareLawful .specialistOutsideHospital false true 20 100 = true ∧
    esiCostShareLawful .hospitalisation false true 1 100 = false ∧
    esiCostShareLawful .specialistInHospital false true 1 100 = false ∧
    esiCostShareLawful .generalPractitioner true true 1 100 = false ∧
    esiCostShareLawful .generalPractitioner false false 1 100 = false ∧
    esiCostShareLawful .hospitalisation true false 0 100 = true ∧
    esiPensionerMedicalCare 50 false 10 16 = true ∧
    esiPensionerMedicalCare 50 false 10 17 = false ∧
    esiPensionerMedicalCare 49 true 0 0 = false := by
  decide +kernel

def esiClaimsText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "s. 49(2)"
    pdfFile := esiPdf
    pdfPage := 20
    verbatim := "(2) No claim for any benefit under this Ordinance shall be payable, unless it is duly preferred within six months, or in the case of disablement pension, survivors' pension and disablement gratuity, within twelve months of its accruing due, and every claim not so preferred shall be deemed to have been extinguished." }

/-- Benefits for the s. 49(2) claim clock. -/
inductive EsiBenefit where
  | sickness
  | maternity
  | injury
  | deathGrant
  | disablementPension
  | survivorsPension
  | disablementGratuity
  deriving DecidableEq, Repr

/-- Section 49(2): 12 months for the two pensions and the gratuity, otherwise 6 months. -/
def esiClaimLimitMonths : EsiBenefit → Nat
  | .disablementPension => 12
  | .survivorsPension => 12
  | .disablementGratuity => 12
  | _ => 6

def esiClaimPreferredInTime (b : EsiBenefit) (dueMonth claimMonth : Nat) : Bool :=
  withinWindow dueMonth claimMonth (esiClaimLimitMonths b)

theorem esi_claim_clock :
    esiClaimPreferredInTime .sickness 0 6 = true ∧
    esiClaimPreferredInTime .sickness 0 7 = false ∧
    esiClaimPreferredInTime .survivorsPension 0 12 = true ∧
    esiClaimPreferredInTime .disablementGratuity 0 13 = false := by
  decide +kernel

def esiReviewCourtText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "ss. 58(2) proviso, 60(2)-(4)"
    pdfFile := esiPdf
    pdfPage := 22
    verbatim := "Provided that no decision shall be so reviewed after six months from the date on which it is given. | (2) An insurance court shall consist of three members to be appointed by the appropriate Government. | (4) All decisions of an insurance court shall be taken by majority." }

/-- Section 58(2) proviso: review of a decision on new facts is barred after six months. -/
def esiReviewTimely (decisionMonth reviewMonth : Nat) : Bool :=
  withinWindow decisionMonth reviewMonth 6

/-- Section 60(2), (4): a three-member insurance court decides by majority. -/
def esiInsuranceCourtDecides (membersConcurring : Nat) : Bool :=
  decide (2 * membersConcurring > 3) && decide (membersConcurring ≤ 3)

def esiAppealText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "ss. 63(5), 65"
    pdfFile := esiPdf
    pdfPage := 23
    verbatim := "forthwith try such person for such contempt and sentence him to a fine not exceeding fifty rupees. | (1) Save as expressly provided in this section, no appeal shall lie from an order of an insurance court. | (2) An appeal shall lie to the High Court from an order of an insurance court if it involves a substantial question of law. | (3) The period of limitation for an appeal under this section shall be thirty days. | (4) The provisions of sections 5 and 12 of the Limitation Act, 1908, shall apply to appeals under this section." }

/-- Section 65: an appeal to the High Court lies only on a substantial question of law and,
under s. 65(3)–(4) read with Limitation Act, 1908 ss. 4, 5, 12, 29(2)(a), within 30 calendar
days from `orderDay`. Counting `orderDay + 30` already excludes `orderDay` itself under
Limitation Act s. 12(1)–(2), so `additionalExcludedDays` counts ONLY additional exclusions
(such as time requisite for obtaining a copy under s. 12(2)). Under Limitation Act s. 4
(applicable via s. 29(2)(a)), if the expiry day falls when the Court is closed
(`reopeningDayIfClosed = some r`), filing on the reopening day `r` is timely without s. 5
condonation; `condoned` captures discretionary extension under s. 5 (`s. 65(4)`). -/
def esiAppealCompetent (substantialQuestionOfLaw : Bool)
    (orderDay filingDay additionalExcludedDays : Nat)
    (reopeningDayIfClosed : Option Nat) (condoned : Bool) : Bool :=
  substantialQuestionOfLaw &&
    withinLimitationPeriod orderDay filingDay 30 additionalExcludedDays reopeningDayIfClosed
      condoned

/-- Section 63(5): contempt of an insurance court is punishable only with fine `≤ Rs. 50`. -/
def esiContemptBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 50,
    reqKind := .eitherDescription, mode := .fineOnly }

theorem esi_review_court_appeal :
    esiReviewTimely 0 6 = true ∧ esiReviewTimely 0 7 = false ∧
    esiInsuranceCourtDecides 2 = true ∧ esiInsuranceCourtDecides 1 = false ∧
    esiAppealCompetent true 0 30 0 none false = true ∧
    esiAppealCompetent true 0 31 0 none false = false ∧
    esiAppealCompetent true 0 35 5 none false = true ∧
    esiAppealCompetent true 0 32 0 (some 32) false = true ∧
    esiAppealCompetent true 0 33 0 (some 32) false = false ∧
    esiAppealCompetent true 0 90 0 none true = true ∧
    esiAppealCompetent false 0 1 0 none true = false ∧
    sentenceWithinBand esiContemptBand 0 .simple 50 = true ∧
    sentenceWithinBand esiContemptBand 1 .simple 0 = false := by
  decide +kernel

def esiOffenceText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "ss. 67(1), 68, 71(1)"
    pdfFile := esiPdf
    pdfPage := 24
    verbatim := "he shall be punished with imprisonment which may extend to three months or with fine not exceeding one thousand rupees or with both. | (1) No prosecution under this Ordinance shall be instituted except with the previous sanction of the Director-General or of an officer authorized by him in writing in this behalf. | (2) No court inferior to that of a Magistrate of the first class shall try any offence under this Ordinance. | (3) No court shall take cognizance of any offence under this Ordinance except on a complaint made in writing within six months of the date on which the offence is discovered. | shall in such area or establishment levy a tax equal to two percent of the total wages paid by the employer." }

/-- Section 67 band: `≤ 3` months or `≤ Rs. 1,000` or both. -/
def esiOffenceBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 3, minFineRs := 0, maxFineRs := some 1000,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 68: cognizance needs prior sanction, a first-class (or higher) court, and a
written complaint within six months of discovery (months). -/
def esiCognizanceValid (sanctioned firstClassOrHigher writtenComplaint : Bool)
    (discoveryMonth complaintMonth : Nat) : Bool :=
  sanctioned && firstClassOrHigher && writtenComplaint &&
    withinWindow discoveryMonth complaintMonth 6

/-- Section 71(1): exact 2% special tax on an exempted area or establishment represented in
hundredths of the wage unit (`2 * totalWages / 100` exact rational `(2 * totalWages, 100)`),
together with the floor-truncated integer-unit version `esiSpecialTaxFloor`. -/
def esiSpecialTaxExact (totalWages : Nat) : Nat × Nat := (2 * totalWages, 100)
def esiSpecialTaxFloor (totalWages : Nat) : Nat := 2 * totalWages / 100

theorem esi_offences :
    sentenceWithinBand esiOffenceBand 3 .rigorous 1000 = true ∧
    sentenceWithinBand esiOffenceBand 4 .simple 0 = false ∧
    sentenceWithinBand esiOffenceBand 0 .simple 1001 = false ∧
    esiCognizanceValid true true true 0 6 = true ∧
    esiCognizanceValid true true true 0 7 = false ∧
    esiCognizanceValid false true true 0 1 = false ∧
    esiSpecialTaxExact 105 = (210, 100) ∧
    esiSpecialTaxFloor 1000000 = 20000 := by
  decide +kernel

def esiScheduleText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "Schedule paras. (4) proviso, (5)-(8), (10)"
    pdfFile := esiPdf
    pdfPage := 29
    verbatim := "Provided that in no case shall the daily rate of maternity benefit be less than Re. 1.12. | (5) Sickness benefit, maternity benefit and injury benefit shall be payable for seven days per week. | (6) Sickness benefit and injury benefit payable to an insured person without dependents shall be reduced by half during any period during which he is undergoing medical or other treatment as an in-patient in a hospital or similar institution. | (7) If an insured person entitled to sickness benefit or injury benefit in respect of a period of incapacity for work receives wages from his employer in respect of that period, the rate of sickness benefit or injury benefit shall be reduced, if necessary, to that amount which, if added to the wages paid, would reach a total not exceeding his average daily wage. | (8) (a) The monthly rate of disablement pension in case of total disablement shall be equal to the daily rate of injury benefit multiplied by thirty; | (b) the monthly rate aforesaid shall be increased by 50 percent. Where as a result of the disablement, the pensioner requires constant attendance. | (10) The amount of disablement gratuity shall be equal to six times the monthly rate of the disablement pension referred to in paragraph (8) (a) above." }

def esiTableText : StatutoryText :=
  { act := "Employees' Social Insurance Ordinance, 1962 (XXII of 1962)"
    citation := "Schedule, The Table (all 8 wage classes)"
    pdfFile := esiPdf
    pdfPage := 30
    verbatim := "1. Insured persons whose average daily wages are below Rs. 2.00. 0.75 0.94 | 2. Insured persons whose average daily wages are Rs. 2 and above but below Rs. 3.00. 1.25 1.50 | 3. Insured persons whose average daily wages are Rs. 3 and above but below Rs. 4.00. 1.75 2.12 | 4. Insured persons whose average daily wages are Rs. 4 and above but below Rs. 6.00. 2.50 3.00 | 5. Insured persons whose average daily wages are Rs. 6 and above but below Rs. 8.00. 3.50 4.25 | 6. Insured persons whose average daily wages are Rs. 8 and above but below Rs. 12.00. 5.00 6.00 | 7. Insured persons whose average daily wages are Rs.12 and above but below Rs. 16.00. 7.00 8.44 | 8. Insured persons whose average daily wages are Rs. 16 and above. 10.00 12.00" }

/-- The Table: daily rates (paisa) of sickness/maternity benefit and of injury benefit by
average daily wage (paisa), for all eight wage classes verbatim above. -/
def esiTableRates (avgDailyWagePaisa : Nat) : Nat × Nat :=
  if avgDailyWagePaisa < 200 then (75, 94)
  else if avgDailyWagePaisa < 300 then (125, 150)
  else if avgDailyWagePaisa < 400 then (175, 212)
  else if avgDailyWagePaisa < 600 then (250, 300)
  else if avgDailyWagePaisa < 800 then (350, 425)
  else if avgDailyWagePaisa < 1200 then (500, 600)
  else if avgDailyWagePaisa < 1600 then (700, 844)
  else (1000, 1200)

/-- Schedule para. (4) proviso: the daily maternity rate is never below Re. 1.12. -/
def esiMaternityDailyPaisa (avgDailyWagePaisa : Nat) : Nat :=
  max (esiTableRates avgDailyWagePaisa).1 112

/-- Schedule para. (6): exact daily sickness or injury benefit rate expressed in
**half-paisa** (`1 paisa = 2 half-paisa`), avoiding per-day integer truncation for odd-paisa
classes such as class 1 (`75` paisa → `75` half-paisa = `37.5` paisa/day, so 2 in-patient
days yield exact `150` half-paisa = `75` paisa). -/
def esiInPatientRateHalfPaisa (ratePaisa : Nat) (hasDependants inPatient : Bool) : Nat :=
  if inPatient && !hasDependants then ratePaisa else 2 * ratePaisa

/-- Schedule para. (6): total benefit across `days` days in exact half-paisa, and its
integer-paisa floor at final payout (avoiding premature per-day truncation). -/
def esiInPatientTotalHalfPaisa (days ratePaisa : Nat) (hasDependants inPatient : Bool) : Nat :=
  days * esiInPatientRateHalfPaisa ratePaisa hasDependants inPatient

def esiInPatientTotalPaisaFloor (days ratePaisa : Nat) (hasDependants inPatient : Bool) : Nat :=
  esiInPatientTotalHalfPaisa days ratePaisa hasDependants inPatient / 2

/-- Schedule para. (8): the monthly total-disablement pension is `30 ×` the daily injury
rate, plus 50% where constant attendance is required. Because `base = 30 * r` is always
even, `base / 2` is exact with zero remainder for every wage class. -/
def esiTotalPensionPaisa (avgDailyWagePaisa : Nat) (constantAttendance : Bool) : Nat :=
  let base := 30 * (esiTableRates avgDailyWagePaisa).2
  if constantAttendance then base + base / 2 else base

/-- Schedule para. (10): disablement gratuity = 6 × the para. (8)(a) monthly rate. -/
def esiGratuityPaisa (avgDailyWagePaisa : Nat) : Nat :=
  6 * esiTotalPensionPaisa avgDailyWagePaisa false

/-- **Schedule anomaly and exact half-paisa arithmetic:** the Re. 1.12 maternity floor lifts
only wage class 1 (whose tabular rate is Re. 0.75); from class 2 (Rs. 1.25) upwards the table
already exceeds it. For a class-1 in-patient without dependants (`75` paisa/day), the exact
halved rate is `37.5` paisa/day (`75` half-paisa), so 2 days yield exact `75` paisa (not
`74`). Top-class total-disablement pension is Rs. 360/month, Rs. 540 with constant
attendance, and the gratuity Rs. 2,160. -/
theorem esi_schedule_rates :
    esiTableRates 199 = (75, 94) ∧ esiTableRates 200 = (125, 150) ∧
    esiTableRates 1600 = (1000, 1200) ∧
    esiMaternityDailyPaisa 150 = 112 ∧ esiMaternityDailyPaisa 250 = 125 ∧
    esiInPatientRateHalfPaisa 75 false true = 75 ∧
    esiInPatientTotalPaisaFloor 2 75 false true = 75 ∧
    esiInPatientTotalPaisaFloor 1 1000 false true = 500 ∧
    esiInPatientTotalPaisaFloor 1 1000 true true = 1000 ∧
    esiTotalPensionPaisa 2000 false = 36000 ∧ esiTotalPensionPaisa 2000 true = 54000 ∧
    esiGratuityPaisa 2000 = 216000 := by
  decide +kernel

/-! ## 3. Tramways Act, 1886 (Act No. XI of 1886) -/

def tramS17Text : StatutoryText :=
  { act := "Tramways Act, 1886 (XI of 1886)"
    citation := "s. 17(a)"
    pdfFile := tramPdf
    pdfPage := 13
    verbatim := "17. Grant to third parties of licenses to use tramway in certain events. If, at any time after a tramway or part of a tramway has been for three years opened for public traffic in a circle, the local authority of the circle represents in writing to the | that the public is deprived of the full benefit of the tramway or of the part thereof, | may, if after considering any statement which the promoter or lessee or both may desire to make, and after such further enquiry as it deems necessary, it is satisfied as to the truth of the representation, grant a license to any person to use the tramway | (a) the license shall be for a period not less than one year or more than three years from the date of the license, but the | may in its discretion renew it;" }

/-- Section 17: a third-party licence may be granted only if:
(1) the tramway (or part) has been opened for public traffic for at least three years
    (`monthsOpen ≥ 36`),
(2) the local authority of the circle represents in writing that the public is deprived of
    the full benefit of the tramway (`localAuthorityWrittenRep`),
(3) the Government has considered any statement the promoter or lessee (or both) desired to
    make and held such further enquiry as it deemed necessary (`govConsideredSubmissionsAndEnquired`),
(4) the Government is satisfied of the truth of the representation (`govSatisfied`), and
(5) the licence term is `1–3` years (renewable at the Government's discretion). -/
def tramLicenceGrantable (monthsOpen termYears : Nat)
    (localAuthorityWrittenRep govConsideredSubmissionsAndEnquired govSatisfied : Bool) : Bool :=
  decide (3 * 12 ≤ monthsOpen) && localAuthorityWrittenRep &&
    govConsideredSubmissionsAndEnquired && govSatisfied &&
    decide (1 ≤ termYears) && decide (termYears ≤ 3)

theorem tram_licence_rules :
    tramLicenceGrantable 36 1 true true true = true ∧
    tramLicenceGrantable 35 3 true true true = false ∧
    tramLicenceGrantable 36 2 false true true = false ∧
    tramLicenceGrantable 36 2 true false true = false ∧
    tramLicenceGrantable 36 2 true true false = false ∧
    tramLicenceGrantable 120 4 true true true = false ∧
    tramLicenceGrantable 120 0 true true true = false := by
  decide +kernel

def tramS19S20Text : StatutoryText :=
  { act := "Tramways Act, 1886 (XI of 1886)"
    citation := "ss. 19, 20(1), (4)"
    pdfFile := tramPdf
    pdfPage := 14
    verbatim := "that the working of the tramway, or any part thereof, has been a practically discontinued, for the space of three months, without a reason sufficient, in the opinion of the | (1) Where a notification has been published under section 19, the road-authority may, at any time after the expiration of two months from the date of the notification, remove the tramway or part of the tramway of which the working has been so discontinued | (4) If the promoter does not pay the amount so certified within one month after the delivery to him of the certificate or of a copy thereof, the road-authority may, without any previous notice to the promoter" }

/-- Section 19: the discontinuance trigger (three months' practical discontinuance without
sufficient reason). -/
def tramDiscontinuanceTrigger (monthsDiscontinued : Nat) (sufficientReason : Bool) : Bool :=
  !sufficientReason && decide (3 ≤ monthsDiscontinued)

/-- Section 20(1): removal is open only after two months from the s. 19 notification. -/
def tramRemovalOpenAfterS19 (notificationMonth currentMonth : Nat) : Bool :=
  decide (notificationMonth + 2 < currentMonth)

/-- Section 20(4): sale of unused materials opens once the certified cost is unpaid one month
after delivery of the certificate. -/
def tramMaterialSaleOpen (deliveryMonth currentMonth : Nat) (paid : Bool) : Bool :=
  !paid && decide (deliveryMonth + 1 < currentMonth)

def tramS21Text : StatutoryText :=
  { act := "Tramways Act, 1886 (XI of 1886)"
    citation := "s. 21(1)-(2)"
    pdfFile := tramPdf
    pdfPage := 15
    verbatim := "declare, by notification in the official Gazette, that the powers of the promoter shall, at the expiration of six months from the publication of the notification, be at an end; | (2) Where a notification has been published under sub-section (1), the road-authority may, at any time after the expiration of six months from the date thereof, remove the tramway" }

/-- Section 21: on insolvency, the promoter's powers end, and removal opens, only after six
months from the notification. -/
def tramInsolvencyRemovalOpen (notificationMonth currentMonth : Nat) : Bool :=
  decide (notificationMonth + 6 < currentMonth)

theorem tram_discontinuance_clocks :
    tramDiscontinuanceTrigger 3 false = true ∧ tramDiscontinuanceTrigger 2 false = false ∧
    tramDiscontinuanceTrigger 12 true = false ∧
    tramRemovalOpenAfterS19 0 2 = false ∧ tramRemovalOpenAfterS19 0 3 = true ∧
    tramMaterialSaleOpen 0 1 false = false ∧ tramMaterialSaleOpen 0 2 false = true ∧
    tramInsolvencyRemovalOpen 0 6 = false ∧ tramInsolvencyRemovalOpen 0 7 = true := by
  decide +kernel

def tramS22Text : StatutoryText :=
  { act := "Tramways Act, 1886 (XI of 1886)"
    citation := "s. 22(1)"
    pdfFile := tramPdf
    pdfPage := 15
    verbatim := "(a) within such limits of time as may be specified in this behalf in the order, or | (b) if a time was not specified in the order, then within six months after the expiration of a period of twenty one years from the date of the order, and within six months after the expiration of every subsequent period of seven years, or | (c) within two months after the publication of a notification under section 19 or within six months after the publication of a notification under section 21, by notice in writing, require the promoter to sell to the local authority his undertaking" }

/-- Section 22(1)(b), measured in calendar months from the date of the order
(`1 year = 12 months`): a purchase requisition is in time iff made within six months after the
expiry of 21 years, or of 21 + 7k years for some `k`. -/
def tramDefaultPurchaseWindow (monthsSinceOrder : Nat) : Bool :=
  decide (21 * 12 ≤ monthsSinceOrder) &&
    decide ((monthsSinceOrder - 21 * 12) % (7 * 12) ≤ 6)

/-- Section 22(1): the purchase requisition is timely under clause (a) (order-specified
window), (b) (default 21/7-year windows when the order specifies none), or (c) (two months
after a s. 19 notification or six months after a s. 21 notification). -/
def tramPurchaseRequisitionTimely (orderWindowSpecified inOrderWindow : Bool)
    (monthsSinceOrder : Nat) (s19Month s21Month : Option Nat) (currentMonth : Nat) : Bool :=
  (orderWindowSpecified && inOrderWindow) ||
  (!orderWindowSpecified && tramDefaultPurchaseWindow monthsSinceOrder) ||
  (match s19Month with
    | some m => withinWindow m currentMonth 2
    | none => false) ||
  (match s21Month with
    | some m => withinWindow m currentMonth 6
    | none => false)

/-- **The 21/7-year purchase windows:** open from year 21 to 21y 6m, closed in years 22–27,
reopened at year 28 (21 + 7) to 28y 6m, and again at year 35. -/
theorem tram_purchase_windows :
    tramDefaultPurchaseWindow 251 = false ∧ tramDefaultPurchaseWindow 252 = true ∧
    tramDefaultPurchaseWindow 258 = true ∧ tramDefaultPurchaseWindow 259 = false ∧
    tramDefaultPurchaseWindow 300 = false ∧ tramDefaultPurchaseWindow 336 = true ∧
    tramDefaultPurchaseWindow 342 = true ∧ tramDefaultPurchaseWindow 343 = false ∧
    tramDefaultPurchaseWindow 420 = true ∧
    tramPurchaseRequisitionTimely true false 252 none none 0 = false ∧
    tramPurchaseRequisitionTimely false false 100 (some 50) none 52 = true ∧
    tramPurchaseRequisitionTimely false false 100 (some 50) none 53 = false ∧
    tramPurchaseRequisitionTimely false false 100 none (some 50) 56 = true := by
  decide +kernel

def tramS23Text : StatutoryText :=
  { act := "Tramways Act, 1886 (XI of 1886)"
    citation := "s. 23(3)"
    pdfFile := tramPdf
    pdfPage := 16
    verbatim := "that the lessee has practically discontinued the working of the tramway leased, or of any part thereof, for the space of one month without a reason sufficient, in the opinion of the" }

/-- Section 23(3): the implied re-entry condition in a local-authority lease is triggered by one
month's unjustified discontinuance (contrast the three months of s. 19 for promoters). -/
def tramLeaseReentryTrigger (monthsDiscontinued : Nat) (sufficientReason : Bool) : Bool :=
  !sufficientReason && decide (1 ≤ monthsDiscontinued)

theorem tram_lessee_stricter_than_promoter :
    tramLeaseReentryTrigger 1 false = true ∧ tramDiscontinuanceTrigger 1 false = false := by
  decide +kernel

def tramS25Text : StatutoryText :=
  { act := "Tramways Act, 1886 (XI of 1886)"
    citation := "s. 25"
    pdfFile := tramPdf
    pdfPage := 18
    verbatim := "The authority making any rule under section 24 may direct that a breach of it shall be punishable with fine which may extend,— | to two hundred rupees, and, | (b) if that authority is a local authority or a promoter or lessee, to twenty rupees; | to fifty rupees, and, | (d) if that authority is a local authority or a promoter or lessee, to five rupees, for every day after the first during which the breach continues." }

/-- Rule-making authorities under s. 24. -/
inductive TramRuleAuthority where
  | government
  | localAuthority
  | promoterOrLessee
  deriving DecidableEq, Repr

/-- Section 25: the ceiling for breach of a rule continuing over `days` days: Government
rules Rs. 200 + Rs. 50 per day after the first; local-authority or promoter/lessee rules
Rs. 20 + Rs. 5 per day after the first. -/
def tramRuleBreachCap (a : TramRuleAuthority) (days : Nat) : Nat :=
  match a with
  | .government => continuingFineCap 200 50 days true
  | _ => continuingFineCap 20 5 days true

def tramS26S27Text : StatutoryText :=
  { act := "Tramways Act, 1886 (XI of 1886)"
    citation := "ss. 26(3), 27, 28"
    pdfFile := tramPdf
    pdfPage := 19
    verbatim := "(3) There shall be published with the draft a notice specifying a date, not earlier than the expiration of one month after the date of publication, at or after which the draft will be taken into consideration. | be punished with fine which may extend to two hundred rupees, and in the case of a continuing offence to a further fine which may extend to fifty rupees for every day after the first during which the offence continues to be committed. | or injures or destroys any mark made for the purpose of setting out the line of the tramway, he shall be punished with fine which may extend to fifty rupees." }

/-- Section 26(3): the consideration date for a draft rule must fall after the expiry of one
month from publication. -/
def tramDraftConsiderationDateValid (publicationMonth considerationMonth : Nat) : Bool :=
  atLeastAfter publicationMonth considerationMonth 1

def tramS29to33Text : StatutoryText :=
  { act := "Tramways Act, 1886 (XI of 1886)"
    citation := "ss. 29-33"
    pdfFile := tramPdf
    pdfPage := 20
    verbatim := "Court of Civil Judicature) be punished with fine which may extend to one hundred rupees. | flange-wheels or other wheels suitable to run on the rail of the tramway, he shall be punished with a fine which may extend to two hundred rupees. | he shall be punished with fine which may extend to ten rupees. | without giving the notice required by section 16, he shall be punished with fine which may extend to fifty rupees. | gives a false account when he is called upon to give an account under that section, he shall be punished with fine which may extend to fifty rupees." }

/-- Offences under ss. 27–33. -/
inductive TramOffence where
  | s27PromoterNonCompliance
  | s28ObstructingPromoter
  | s29InterferingWithTramway
  | s30FlangeWheelCarriage
  | s31TollEvasion
  | s32DangerousGoodsNoNotice
  | s33LicenseeFalseAccount
  deriving DecidableEq, Repr

/-- Fine-only ceiling (rupees) for each offence; for s. 27 a continuing offence adds Rs. 50
for every day after the first. -/
def tramOffenceCap (o : TramOffence) (days : Nat) : Nat :=
  match o with
  | .s27PromoterNonCompliance => continuingFineCap 200 50 days true
  | .s28ObstructingPromoter => 50
  | .s29InterferingWithTramway => 100
  | .s30FlangeWheelCarriage => 200
  | .s31TollEvasion => 10
  | .s32DangerousGoodsNoNotice => 50
  | .s33LicenseeFalseAccount => 50

/-- **Tramways penalty ceilings:** a Government-rule breach lasting 3 days is capped at
Rs. 300; a local rule at Rs. 30; a 10-day s. 27 default at Rs. 650; toll evasion at Rs. 10.
No offence in ss. 27–33 carries imprisonment. -/
theorem tram_penalty_ceilings :
    tramRuleBreachCap .government 1 = 200 ∧ tramRuleBreachCap .government 3 = 300 ∧
    tramRuleBreachCap .localAuthority 3 = 30 ∧ tramRuleBreachCap .promoterOrLessee 1 = 20 ∧
    tramOffenceCap .s27PromoterNonCompliance 10 = 650 ∧
    tramOffenceCap .s31TollEvasion 1 = 10 ∧ tramOffenceCap .s29InterferingWithTramway 5 = 100 ∧
    tramDraftConsiderationDateValid 0 1 = true ∧ tramDraftConsiderationDateValid 0 0 = false := by
  decide +kernel

def tramS37Text : StatutoryText :=
  { act := "Tramways Act, 1886 (XI of 1886)"
    citation := "s. 37(2)"
    pdfFile := tramPdf
    pdfPage := 22
    verbatim := "(2) When a licensee has failed to pay on demand the tolls due from him, the promoter or lessee to whom the tolls are due may seize any carriage or other moveable property of the licensee on the tramway or on premises connected therewith, and detain the same for forty-eight hours unless the tolls are sooner paid." }

/-- Section 37(2): self-help detention of a licensee's carriage is lawful only for at most 48
hours from seizure and only while the tolls remain unpaid. -/
def tramDetentionLawful (seizureHour currentHour : Nat) (tollsPaid : Bool) : Bool :=
  !tollsPaid && withinWindow seizureHour currentHour 48

theorem tram_detention_48h :
    tramDetentionLawful 0 48 false = true ∧ tramDetentionLawful 0 49 false = false ∧
    tramDetentionLawful 0 1 true = false := by
  decide +kernel

/-! ## 4. Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973) -/

def hvoS1Text : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "printed enactment date; s. 1(2)-(3)"
    pdfFile := hvoPdf
    pdfPage := 3
    verbatim := "15th September 1973 | (2) It extends to the whole of Pakistan. | (3) It shall come into force at once and shall be deemed to have taken effect on the second day of September, 1973." }

/-- Section 1(3): the Act operates retrospectively from 2 September 1973, thirteen days before
its printed enactment/assent date of 15 September 1973 on p. 3. Days are counted within
September 1973. -/
def hvoDeemedCommencementDay : Nat := 2
def hvoAssentDay : Nat := 15

theorem hvo_retrospective : hvoAssentDay - hvoDeemedCommencementDay = 13 := by decide +kernel

def hvoDefsText : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "s. 2(a), (c), (d), (d), (e)"
    pdfFile := hvoPdf
    pdfPage := 3
    verbatim := "(a) “bank rate” means the bank rate determined and made public under the provisions of the State Bank of Pakistan Act, 1956 (XXXIII of 1956); | (c) “Board” means a Board of Management set up under section 7; | (d) “corporation” means a corporation wholly owned by Government to which an establishment is transferred under section 13; | (d) “creditor” means any person to whom a managed establishment owes any amount of money; | (e) “debtor” means a person who owes any amount of money to a managed establishment;" }

/-- The clause letters of s. 2 as printed on p. 3 (`(a)`, `(c)`, duplicate `(d)`, `(e)`). -/
def hvoS2PrintedClauses : List Char := ['a', 'c', 'd', 'd', 'e']

/-- **Section 2 numbering anomaly:** on p. 3, clause `(b)` is missing, clause `(d)` appears
twice, and clause `(e)` follows for "debtor". -/
theorem hvo_s2_numbering_anomaly :
    hvoS2PrintedClauses.contains 'b' = false ∧
    hvoS2PrintedClauses.count 'd' = 2 ∧
    hvoS2PrintedClauses.contains 'e' = true := by
  decide +kernel

def hvoS5Text : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "s. 5(1) provisos & Explanation, (2)"
    pdfFile := hvoPdf
    pdfPage := 5
    verbatim := "Provided that no order shall be made under this section for the acquisition of the shares held in an establishment by an institution owned or controlled by Federal Government including the National Investment Trust and the Investment Corporation of Pakistan or the shares held by a foreign investor: | exempt from acquisition shareholdings of shareholders up to such maximum amount, not exceeding in the aggregate forty-nine per cent of the paid-up share capital of the company, as may be specified in the notification. | Explanation.—In this sub-section and section 31 “foreign investor means a person, other than a citizen of Pakistan, who has made investment in Pakistan and to whom— | (a) the Federal Government has given an assurance that he will have the right to repatriate from Pakistan the amount of his investment or the income arising therefrom or both such amount and such income; or | (b) the Federal Government has not given such assurance, but whom it has assured that, in the event of compulsory acquisition of the shares held in an establishment by the shareholders, he will not be treated less favourably than an investor to whom such assurance had been given. | no dealings or business relating to such shares shall be transacted on any stock exchange and no transfer of such shares shall be registered in the share register of the company for a period of ninety days from the date of such order or such shorter period as may be notified by Government." }

/-- Section 5(1) Explanation: a person is a protected "foreign investor" ONLY if he is NOT a
citizen of Pakistan, has made investment in Pakistan, and holds one of the two specified
Federal Government assurances (repatriation assurance under cl. (a), or non-less-favourable
treatment assurance under cl. (b)). -/
def hvoIsForeignInvestor (pakistanCitizen madeInvestmentInPakistan
    hasRepatriationAssurance hasNonLessFavourableAssurance : Bool) : Bool :=
  !pakistanCitizen && madeInvestmentInPakistan &&
    (hasRepatriationAssurance || hasNonLessFavourableAssurance)

/-- Shareholder categories under the s. 5(1) first proviso (where `foreignInvestor` means a
person satisfying `hvoIsForeignInvestor` under the Explanation, i.e., holding a specified
Federal assurance). -/
inductive HvoHolder where
  | federalInstitution
  | foreignInvestor
  | otherShareholder
  deriving DecidableEq, Repr

/-- Section 5(1) first proviso: shares of Federal institutions (NIT, ICP, ...) and of
qualified foreign investors (`hvoIsForeignInvestor`) are immune from acquisition. -/
def hvoAcquirable : HvoHolder → Bool
  | .otherShareholder => true
  | _ => false

/-- Section 5(1) second proviso: an exemption notification is lawful iff the exempted
shareholdings in aggregate do not exceed 49% of paid-up capital. -/
def hvoExemptionLawful (exemptedAggregate paidUpCapital : Nat) : Bool :=
  decide (0 < paidUpCapital) && decide (100 * exemptedAggregate ≤ 49 * paidUpCapital)

/-- Section 5(2): share dealings and transfer registration are frozen for 90 days (or any
shorter notified period) *"from the date of such order"*. Consistent with General Clauses
Act, 1897 `s. 9(1)` ("from" excludes the start day), the 90-day freeze runs through
`orderDay + 90` inclusive (so day 90 is still frozen, and dealings unfreeze on day 91). -/
def hvoDealingFrozen (orderDay currentDay : Nat) (notifiedShorterPeriod : Option Nat) : Bool :=
  let p := match notifiedShorterPeriod with
    | some d => min d 90
    | none => 90
  withinWindow orderDay currentDay p

theorem hvo_s5_rules :
    hvoIsForeignInvestor false true true false = true ∧
    hvoIsForeignInvestor false true false true = true ∧
    hvoIsForeignInvestor false true false false = false ∧
    hvoIsForeignInvestor true true true true = false ∧
    hvoAcquirable .foreignInvestor = false ∧ hvoAcquirable .otherShareholder = true ∧
    hvoExemptionLawful 49 100 = true ∧ hvoExemptionLawful 50 100 = false ∧
    hvoDealingFrozen 0 90 none = true ∧ hvoDealingFrozen 0 91 none = false ∧
    hvoDealingFrozen 0 30 (some 30) = true ∧ hvoDealingFrozen 0 31 (some 30) = false ∧
    hvoDealingFrozen 0 90 (some 120) = true ∧ hvoDealingFrozen 0 91 (some 120) = false := by
  decide +kernel

def hvoS6AText : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "s. 6A(2) (company Board of Directors — distinct from s. 7 Board of Management)"
    pdfFile := hvoPdf
    pdfPage := 7
    verbatim := "the board of directors of such establishment shall be constituted within a period of sixty days from the date of the order." }

/-- Section 6A(2): constitution of a managed company's **Board of Directors** (Managing
Director plus specified directors under `s. 6A(1)`) within 60 days of a `s. 6A(1)` order.
Distinct from the statutory **Board of Management** set up under `s. 7`. -/
def hvoBoardConstitutedInTime (orderDay constitutionDay : Nat) : Bool :=
  withinWindow orderDay constitutionDay 60

def hvoS7Text : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "s. 7(2), (4) (statutory Board of Management — distinct from s. 6A Board of Directors)"
    pdfFile := hvoPdf
    pdfPage := 8
    verbatim := "(2) A Board shall consist of a Chairman and such number of members, not exceeding nine, as the Federal Government may appoint. | (4) The Chairman and members of a Board shall hold office during the pleasure of the Federal Government on such terms and conditions as it may determine." }

/-- Section 7(2): a statutory **Board of Management** (distinct from a company's `s. 6A`
Board of Directors) consists of a Chairman plus at most nine members (at most ten persons). -/
def hvoBoardSizeLawful (hasChairman : Bool) (members : Nat) : Bool :=
  hasChairman && decide (members ≤ 9)

def hvoS9S11Text : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "ss. 9(2) proviso, 11"
    pdfFile := hvoPdf
    pdfPage := 9
    verbatim := "Provided that the aggregate amount of payment so demanded of the Managing Directors in any year shall not exceed by more than ten per cent the amount of the estimated expenditure of the Board in that year. | a record of the proceedings of such meetings shall be forwarded to the Federal Government not later than fifteen days of the meeting." }

/-- Section 9(2) proviso: aggregate annual demands may not exceed estimated expenditure by
more than 10%. -/
def hvoDemandLawful (aggregateDemand estimatedExpenditure : Nat) : Bool :=
  decide (10 * aggregateDemand ≤ 11 * estimatedExpenditure)

/-- Section 11: the general-meeting record goes to the Federal Government within 15 days. -/
def hvoMeetingRecordTimely (meetingDay forwardDay : Nat) : Bool :=
  withinWindow meetingDay forwardDay 15

theorem hvo_board_rules :
    hvoBoardConstitutedInTime 0 60 = true ∧ hvoBoardConstitutedInTime 0 61 = false ∧
    hvoBoardSizeLawful true 9 = true ∧ hvoBoardSizeLawful true 10 = false ∧
    hvoBoardSizeLawful false 3 = false ∧
    hvoDemandLawful 110 100 = true ∧ hvoDemandLawful 111 100 = false ∧
    hvoMeetingRecordTimely 0 15 = true ∧ hvoMeetingRecordTimely 0 16 = false := by
  decide +kernel

def hvoS14S15Text : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "s. 15 Explanation; s. 14 footnote 1"
    pdfFile := hvoPdf
    pdfPage := 10
    verbatim := "Explanation.—For the purposes of this section and section 26 the Federal Government shall be deemed to have a majority portion of the shares in a company carrying controlling voting rights or the controlling proprietary interest in an establishment if the aggregate face value of the shares or proprietary interests in such establishment owned by the Federal Government and by an institution owned or controlled by the Federal Government exceeds fifty per cent of the total voting rights in the issued and paid up share capital of the company or fifty per cent of the proprietary interests of that establishment. | The words “within a period of ninety days” omitted by the Hydrogenated Vegetable Oil Industry (Control and Development) (Amdt.) Act, 1975 (10 of 1975)," }

/-- Section 15 Explanation (also governing `s. 26`): the Federal Government is deemed to hold
a "majority portion" of shares carrying controlling voting rights or a controlling proprietary
interest iff the **aggregate face value** of shares/proprietary interests owned by the Federal
Government and Federal-owned/controlled institutions strictly exceeds 50% of the total voting
rights in the issued and paid-up share capital or 50% of the proprietary interests. Exactly
half is not a majority. Section 14 has, since 1975, no time limit for paying compensation
("within a period of ninety days" omitted). -/
def hvoFederalMajority (federalAggregateFaceValue totalVotingOrProprietary : Nat) : Bool :=
  decide (0 < totalVotingOrProprietary) &&
    decide (totalVotingOrProprietary < 2 * federalAggregateFaceValue)

def hvoS18Text : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "s. 18(1)"
    pdfFile := hvoPdf
    pdfPage := 11
    verbatim := "call upon a debtor to pay to the Federal Government, or to the managed establishment specified in such notice, the amount of money due from him to the establishment, within a period of thirty-days commencing from the date of receipt of such notice by the debtor." }

/-- Section 18(1): the debtor's 30 days run from receipt (not issue) of the notice; IDBP-style
recovery under s. 18(2) opens on default. -/
def hvoDebtorDefaulted (receiptDay currentDay : Nat) (paid : Bool) : Bool :=
  !paid && decide (receiptDay + 30 < currentDay)

def hvoS22Text : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "s. 22(2)"
    pdfFile := hvoPdf
    pdfPage := 12
    verbatim := "the corporation may terminate his employment by giving him compensation equivalent to his remuneration for three months or, if his contract of service provides for a shorter notice for termination of employment, for the period so provided." }

/-- Section 22(2): termination compensation is `monthlyRemuneration × min(3, contractual
notice months)` when the contract fixes a shorter notice, else three months. -/
def hvoTerminationCompensation (monthlyRemuneration : Nat) (contractNoticeMonths : Option Nat) :
    Nat :=
  match contractNoticeMonths with
  | some m => monthlyRemuneration * min m 3
  | none => monthlyRemuneration * 3

def hvoS26Text : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "s. 26(1)"
    pdfFile := hvoPdf
    pdfPage := 13
    verbatim := "it shall, on behalf of such establishment, guarantee to the shareholders or proprietors of such establishment a minimum annual rate of return equivalent to two per. cent, above the bank rate." }

/-- Section 26(1): where management is taken over without a Federal majority, the
guaranteed minimum annual return is bank rate + 2% (basis points). -/
def hvoMinimumReturnBp (federalMajority : Bool) (bankRateBp : Nat) : Option Nat :=
  if federalMajority then none else some (bankRateBp + 200)

theorem hvo_majority_and_return :
    hvoFederalMajority 50 100 = false ∧ hvoFederalMajority 51 100 = true ∧
    hvoDebtorDefaulted 0 30 false = false ∧ hvoDebtorDefaulted 0 31 false = true ∧
    hvoTerminationCompensation 1000 none = 3000 ∧
    hvoTerminationCompensation 1000 (some 1) = 1000 ∧
    hvoTerminationCompensation 1000 (some 6) = 3000 ∧
    hvoMinimumReturnBp false 1000 = some 1200 ∧ hvoMinimumReturnBp true 1000 = none := by
  decide +kernel

def hvoS29Text : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "s. 29"
    pdfFile := hvoPdf
    pdfPage := 14
    verbatim := "29. Penalties.—Whoever contravenes any of the provisions of section 17 or section 24 shall be punishable with imprisonment for a term which may extend to two years, or with fine, or with both." }

/-- Section 29 band: `≤ 2` years, or fine (no express ceiling), or both. -/
def hvoS29Band : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 2, minFineRs := 0, maxFineRs := none,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

def hvoS33Text : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "s. 33 proviso"
    pdfFile := hvoPdf
    pdfPage := 15
    verbatim := "Provided that no such power shall be exercised after the expiry of one year from the commencement of this Act." }

/-- Section 33 proviso: removal-of-difficulties orders are barred after one year from
commencement (months from the deemed commencement of 2 September 1973). -/
def hvoDifficultyOrderLawful (monthsFromCommencement : Nat) : Bool :=
  decide (monthsFromCommencement ≤ 12)

theorem hvo_penalty_and_sunset :
    sentenceWithinBand hvoS29Band 2 .rigorous 1000000 = true ∧
    sentenceWithinBand hvoS29Band 3 .simple 0 = false ∧
    hvoDifficultyOrderLawful 12 = true ∧ hvoDifficultyOrderLawful 13 = false := by
  decide +kernel

def hvoScheduleText : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "Schedule paras. 1-3, 4(b)"
    pdfFile := hvoPdf
    pdfPage := 16
    verbatim := "(a) in the case of shares not quoted on any of the stock exchanges, at the Break Up Value; and | (b) in the case of shares quoted on any of the stock exchanges, at the Break-up Value or the Market Value, whichever is less. | (a) in the case of an establishment which has been in commercial production for less than 5 years, at the Net Worth Value of the proprietary interests of such establishment; and | (b) in the case of an establishment which has been in commercial production for more than 5 years, at the Net Worth Value or the Times Value of the proprietary interests, whichever is less, of such establishment. | Government Bonds redeemable at any time at the option of the Federal Government within a period of fifteen years and carrying, with effect from the date of acquisition, a rate of interest one per cent above the bank rate | (b) “Market Value” shall mean the average value of the shares of a company as quoted on the stock exchange nearest to the Head Office of the company on closing on the six working days prior to the date of order of acquisition of such shares under the Act, or, if, on the date of such order, dealings or business relating to such shares is prohibited under the Act, the six days prior to the date on which the dealings or Business is so prohibited;" }

def hvoTimesValueText : StatutoryText :=
  { act := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973 (LXV of 1973)"
    citation := "Schedule para. 4(d)"
    pdfFile := hvoPdf
    pdfPage := 17
    verbatim := "where such establishment has been in commercial production for a period of not less than 5 years and shall be determined by multiplying the average net profits of the last 3 completed years on account of such an establishment by the figure 7;" }

/-- Schedule para. 1: share compensation is Break-up Value, or the lesser of Break-up and
Market Value for quoted shares. -/
def hvoShareCompensation (quoted : Bool) (breakUp market : Nat) : Nat :=
  if quoted then min breakUp market else breakUp

/-- Schedule para. 4(b): Market Value is the average closing quotation **on the stock exchange
nearest to the Head Office of the company** on the six working days prior to the acquisition
order (or, if dealings are prohibited on that date under the Act, the six days prior to the
date dealings were prohibited). Exact rational representation `(sum, 6)`, paired with
floor-divided integer `hvoMarketValueFloor`. -/
def hvoMarketValueExact (closing : List Nat) : Option (Nat × Nat) :=
  if closing.length = 6 then some (closing.foldl (· + ·) 0, 6) else none

def hvoMarketValueFloor (closing : List Nat) : Option Nat :=
  if closing.length = 6 then some (closing.foldl (· + ·) 0 / 6) else none

/-- Schedule para. 4(d): Times Value = `7 × (p1 + p2 + p3) / 3` (average net profits of the
last 3 completed years multiplied by 7). `hvoTimesValueExact` preserves the exact rational
`(7 * (p1 + p2 + p3), 3)`; `hvoTimesValueFloor` multiplies by 7 **before** dividing by 3 to
avoid premature inner-division truncation, and explicitly floors any remaining fractional
unit. -/
def hvoTimesValueExact (p1 p2 p3 : Nat) : Nat × Nat := (7 * (p1 + p2 + p3), 3)
def hvoTimesValueFloor (p1 p2 p3 : Nat) : Nat := 7 * (p1 + p2 + p3) / 3

/-- Schedule para. 2, read literally on months of commercial production: under 60 months
Net Worth Value; over 60 months the lesser of Net Worth and Times Value; at exactly 60 months
(five years) neither clause applies (`none`), although para. 4(d) defines Times Value for
"not less than 5 years". -/
def hvoProprietaryCompensation (monthsInProduction nwv times : Nat) : Option Nat :=
  if monthsInProduction < 5 * 12 then some nwv
  else if 5 * 12 < monthsInProduction then some (min nwv times)
  else none

/-- Schedule para. 3: compensation bonds carry bank rate + 1% (basis points) and are
redeemable within fifteen years. -/
def hvoBondRateBp (bankRateBp : Nat) : Nat := bankRateBp + 100
def hvoBondRedemptionLawful (yearsFromAcquisition : Nat) : Bool := decide (yearsFromAcquisition ≤ 15)

/-- **Schedule valuation:** quoted shares take the lesser value; Times Value of profits
10/20/30 is 140, and for 10/10/11 exact `(217, 3)` floors to 72 (avoiding the premature
inner-division error `7 * (31 / 3) = 70`); at exactly five years of production para. 2
prescribes no basis (the "less than" / "more than" gap). -/
theorem hvo_schedule_valuation :
    hvoShareCompensation true 120 100 = 100 ∧ hvoShareCompensation false 120 100 = 120 ∧
    hvoMarketValueExact [10, 11, 12, 13, 14, 12] = some (72, 6) ∧
    hvoMarketValueFloor [10, 11, 12, 13, 14, 12] = some 12 ∧
    hvoMarketValueFloor [10, 11] = none ∧
    hvoTimesValueExact 10 20 30 = (420, 3) ∧
    hvoTimesValueFloor 10 20 30 = 140 ∧
    hvoTimesValueExact 10 10 11 = (217, 3) ∧
    hvoTimesValueFloor 10 10 11 = 72 ∧
    hvoProprietaryCompensation 59 500 140 = some 500 ∧
    hvoProprietaryCompensation 60 500 140 = none ∧
    hvoProprietaryCompensation 61 500 140 = some 140 ∧
    hvoBondRateBp 1000 = 1100 ∧ hvoBondRedemptionLawful 15 = true ∧
    hvoBondRedemptionLawful 16 = false := by
  decide +kernel

/-! ## 5. West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ordinance No. XXXV of 1959) -/

def goondaExtentText : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "s. 1(2) (as substituted by W.P. Ord. XI of 1968)"
    pdfFile := goondaPdf
    pdfPage := 3
    verbatim := "(2) It shall extend to the whole of the Province of West Pakistan, except the Tribal Areas." }

/-- Section 1(2): territorial scope — the former Province of West Pakistan, excluding the Tribal
Areas. (After the 1970 dissolution of One Unit the Ordinance continues, if at all, as a
provincial law of the successor Provinces; that devolution is outside this PDF and is not
modelled.) -/
def goondaOrdinanceExtends (inFormerWestPakistan inTribalArea : Bool) : Bool :=
  inFormerWestPakistan && !inTribalArea

def goondaS5Text : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "s. 5(1)(a)-(b)"
    pdfFile := goondaPdf
    pdfPage := 4
    verbatim := "(i) the person complained against resides, or | (ii) the acts mentioned in clauses (a) to (l) of section 13 are alleged to have been committed, within the local limits of its jurisdiction; and | (b) the officer in charge of the police-station within the jurisdiction whereof such place as aforesaid lies, or in areas which are not within the jurisdiction of any police-station, the Extra Assistant Commissioner within whose jurisdiction such place lies or any other officer authorised in this behalf by the District Magistrate, lays information with the Tribunal under sub-section (2)." }

def goondaS13Part1Text : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "s. 13(a)-(j) (as substituted by W.P. Ord. XI of 1968)"
    pdfFile := goondaPdf
    pdfPage := 6
    verbatim := "(a) keeps or manages a drinking or gambling den or a place where opium or other intoxicating drugs are smoked or otherwise consumed, or makes a livelihood out of such den or place by acting as a tout or otherwise howsoever; or | (b) engages in the illicit manufacture or sale of liquor or opium or other intoxicating drugs; or | (c) keeps or manages a brothel as defined in the West Pakistan Suppression of Prostitution Ordinance, 1961, or is a tout of prostitutes, or lives, wholly or in part, on the earnings of prostitutes; or | (d) frequents, for immoral purposes, houses or localities inhabited by prostitutes; or | (e) frequents resorts of vice such as drinking or gambling dens, or places where opium or other intoxicating drugs are smoked or otherwise consumed; or | (f) makes fraudulent collection in the name of charity; or | (g) is frequently drunk and disorderly in public; or | (h) is in the habit of using obscene or abusive language in public; or | (i) corrupts persons under eighteen years of age by initiating them into vices such as drinking or gambling or immoral behaviour; or | (j) annoys or molests persons, particularly women or persons under eighteen years of age; or" }

def goondaS13Part2Text : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "s. 13(k)-(z) (as substituted by W.P. Ord. XI of 1968)"
    pdfFile := goondaPdf
    pdfPage := 7
    verbatim := "(k) does obscene acts such as willful exposure of his person in public; or | (l) insults the modesty of women by using foul language or making indecent sounds or gestures, or by exposure of his person or the person of any other individual or of any object or otherwise howsoever; or | (m) behaves riotously in public by entering into affrays, or otherwise howsoever; or | (n) causes fear or alarm to the public or any section or member thereof, by issuing threats, verbally or in writing, or by making, publishing or circulating false statements, rumors or reports; or | (o) indulges in criminal intimidation as defined in section 503 of the Pakistan Penal Code; or | (p) makes a livelihood, or extorts money or other property or seeks any concession or favor from any one, by any form of intimidation; or | (q) defies the law generally and endangers public peace; or | (r) habitually moves, carries, takes or sends, by any means whatsoever, any goods without the payment of any tax, duty or fee imposed by law or in contravention of any lawful order; or | (s) habitually receives or deals in property which he knows or has reason to believe to be stolen property as defined in section 410 of the Pakistan Penal Code; or | (t) habitually kidnaps, abducts or seduces women persons of un-sound mind or minors within the meaning of section 360, 361, 362 or 366-A of the Pakistan Penal Code; or | (u) publishes, distributes, circulates, sells or offers for sale any obscene book or picture or other objects; or | (v) habitually indulges in unnatural carnal inter-course; or | (w) habitually counterfeits or habitually and intentionally utters counterfeit coins; or | (x) is by habit a forger; or | (y) makes a livelihood by cheating, fraud, black-marketing (that is to say, engaging in transactions involving the transfer, sale or movement of goods in contravention of any lawful order controlling such transfer, sale or movement), acting as an intermediary between bribe-givers and corrupt officials or persons in public life, or by any other corrupt or dishonest means; or | (z) abets the commission of any of the acts mentioned in the aforesaid clauses or breach of any order made under this Ordinance, or harbours a goonda, not being the wife or the husband of such goonda;" }

/-- Number of clauses of s. 13 reached by the s. 5(1)(a)(ii) **place-of-acts venue limb**
(`(a)` to `(l)`), against the 26 substantive clauses `(a)` to `(z)` of s. 13 as substituted
in 1968. -/
def goondaS5ReachedClauses : Nat := 12
def goondaS13Clauses : Nat := 26

/-- **Section 5 cross-reference anomaly (venue limb only):** after the 1968 substitution of
s. 13 (clauses `(a)`–`(z)`), the *place-of-acts* venue limb `s. 5(1)(a)(ii)` still cites only
clauses `(a)`–`(l)`, omitting 14 clauses (`(m)`–`(z)`). Those 14 clauses remain in force and
cognizable through the *residence* venue limb `s. 5(1)(a)(i)`; under BOTH venue limbs,
cognizance additionally requires signed information laid by a competent officer under
`s. 5(1)(b)`. -/
theorem goonda_s5_cross_reference_gap : goondaS13Clauses - goondaS5ReachedClauses = 14 := by
  decide +kernel

def goondaS8Text : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "s. 8(1)-(2) & proviso"
    pdfFile := goondaPdf
    pdfPage := 5
    verbatim := "8. Appearance before Tribunal. (1) The Tribunal may, when the person complained against appears before it, take from him a bond, with or without sureties, for his appearance during the inquiry or when called upon, as the case may be, and may also, having regard to the nature of the information laid against him, require him to furnish a bond, with one or more sureties, in such sum as the Tribunal may think fit, to be of good behaviour until the conclusion of the inquiry and may direct that he be detained in custody until such bond is executed, or in default of execution, until the inquiry is concluded. | (2) The Tribunal may, for reasons to be recorded, instead of taking a bond for the appearance of the person complained against, order his detention till the conclusion of the inquiry in such prison as it thinks suitable: | Provided that such detention shall not exceed two months unless his case has been referred to the Commissioner and the latter has agreed to such detention." }

/-- Section 8(2) and proviso: detention in lieu of an appearance bond requires:
(1) the inquiry is still pending (`inquiryStillPending = true`, because detention is
    expressly *"till the conclusion of the inquiry"* — the Commissioner's agreement lifts
    only the two-month ceiling and NEVER authorizes post-inquiry detention),
(2) reasons are recorded by the Tribunal (`reasonsRecorded = true`), and
(3) either `detentionMonths ≤ 2` or the case has been referred to and agreed by the
    Commissioner (`referredAndAgreed`).
Note: detention in default of executing a bond required under `s. 8(1)` is a distinct route
(also bounded by *"until the inquiry is concluded"*). -/
def goondaInquiryDetentionLawful (detentionMonths : Nat)
    (inquiryStillPending reasonsRecorded referredAndAgreed : Bool) : Bool :=
  inquiryStillPending && reasonsRecorded &&
    (decide (detentionMonths ≤ 2) || referredAndAgreed)

def goondaS14Text : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "s. 14(1)(a)"
    pdfFile := goondaPdf
    pdfPage := 8
    verbatim := "(a) it may require him to furnish a bond, with one or more sureties, for such period not exceeding three years and in such amount as may be specified, to be of good behaviour, provided that, where he is a minor, the bond executed by a surety or sureties only may be accepted;" }

def goondaS14RestrictionText : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "s. 14(2)"
    pdfFile := goondaPdf
    pdfPage := 9
    verbatim := "(2) No order under clause (d) or clause (e) of sub-section (1) shall be made operative for a period exceeding three years and without hearing the goonda in respect thereof." }

/-- Section 14(1)(a): a good-behaviour bond lasts at most three years (36 months) and MUST
be backed by one or more sureties (`1 ≤ sureties`). An adult principal must execute the bond
himself (`principalExecuted = true`); only for a minor may a bond executed by a surety or
sureties alone (`principalExecuted = false`) be accepted. -/
def goondaBondLawful (periodMonths sureties : Nat)
    (isMinor principalExecuted : Bool) : Bool :=
  decide (periodMonths ≤ 3 * 12) && decide (1 ≤ sureties) &&
    (principalExecuted || isMinor)

/-- Section 14(2): a restriction / reporting / externment (cl. (d)) or place-ban (cl. (e))
order may run at most three years and only after hearing the goonda. (The printed prohibition
reads "for a period exceeding three years *and* without hearing", which in prohibitory
drafting establishes two independent cumulative requirements: `≤ 3` years AND prior hearing.) -/
def goondaRestrictionOrderLawful (periodMonths : Nat) (heard : Bool) : Bool :=
  heard && decide (periodMonths ≤ 3 * 12)

theorem goonda_detention_bond_restriction :
    goondaInquiryDetentionLawful 2 true true false = true ∧
    goondaInquiryDetentionLawful 3 true true false = false ∧
    goondaInquiryDetentionLawful 5 true true true = true ∧
    goondaInquiryDetentionLawful 1 false true true = false ∧
    goondaInquiryDetentionLawful 1 true false false = false ∧
    goondaBondLawful 36 1 false true = true ∧
    goondaBondLawful 36 0 false true = false ∧
    goondaBondLawful 37 1 false true = false ∧
    goondaBondLawful 12 1 false false = false ∧
    goondaBondLawful 12 1 true false = true ∧
    goondaBondLawful 12 0 true false = false ∧
    goondaRestrictionOrderLawful 36 true = true ∧ goondaRestrictionOrderLawful 36 false = false ∧
    goondaRestrictionOrderLawful 37 true = false := by
  decide +kernel

def goondaS18Text : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "s. 18(1)-(2)"
    pdfFile := goondaPdf
    pdfPage := 10
    verbatim := "(1) An appeal from an order made by a Tribunal under section 4, section 8, section 13, section 14 or section 16, shall lie to the Commissioner of the Division in which the Tribunal exercises its jurisdictions. | (2) The provisions of the Limitation Act, 1908 (IX of 1908), shall apply to an appeal under sub-section (1): | Provided that the period of limitation for an appeal shall be thirty days from the date of the order." }

/-- Sections of the Ordinance under which a Tribunal's order is appealable (s. 18(1)). -/
def goondaAppealableSection (s : Nat) : Bool :=
  decide (s = 4) || decide (s = 8) || decide (s = 13) || decide (s = 14) || decide (s = 16)

/-- Section 18(1)–(2): an appeal to the Commissioner lies from an order under ss. 4, 8, 13,
14, 16 within 30 calendar days from `orderDay`. Because the Limitation Act, 1908 applies in
full: `orderDay + 30` already excludes `orderDay` under s. 12(1)–(2) (do not double-count it
in `additionalExcludedDays`), `additionalExcludedDays` models copy time etc. under s. 12(2),
`reopeningDayIfClosed` models s. 4 (timely on reopening day without s. 5 condonation), and
`condoned` models s. 5 condonation. -/
def goondaAppealTimely (section_ orderDay filingDay additionalExcludedDays : Nat)
    (reopeningDayIfClosed : Option Nat) (condoned : Bool) : Bool :=
  goondaAppealableSection section_ &&
    withinLimitationPeriod orderDay filingDay 30 additionalExcludedDays reopeningDayIfClosed
      condoned

theorem goonda_appeal_clock :
    goondaAppealTimely 13 0 30 0 none false = true ∧
    goondaAppealTimely 13 0 31 0 none false = false ∧
    goondaAppealTimely 14 0 33 3 none false = true ∧
    goondaAppealTimely 14 0 32 0 (some 32) false = true ∧
    goondaAppealTimely 14 0 33 0 (some 32) false = false ∧
    goondaAppealTimely 14 0 60 0 none true = true ∧
    goondaAppealTimely 17 0 1 0 none false = false := by
  decide +kernel

def goondaS21Text : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "ss. 21, 22"
    pdfFile := goondaPdf
    pdfPage := 11
    verbatim := "21. Punishment. (1) Whoever contravenes any order made under clause (d) or clause (e) of sub-section (1) of section 14, shall be punished with imprisonment of either description which may extend to two years, or with fine, or with both. | (2) Whoever contravenes any order made or disobeys any direction given under this Ordinance shall be punished with imprisonment of either description which may extend to one year or with fine or with both. | (3) Whoever contravenes any order made or disobeys any direction given under this Ordinance may be punished with whipping in addition to any other punishment to which he may be liable under this section. | every offence punishable under this Ordinance, shall, be cognizable and non-bailable." }

/-- Section 21(1): breach of a cl. (d)/(e) restriction order — `≤ 2` years of either
description, or fine (no express ceiling), or both. -/
def goondaS21_1Band : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 2, minFineRs := 0, maxFineRs := none,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 21(2): any other contravention — `≤ 1` year, or fine, or both. -/
def goondaS21_2Band : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 1, minFineRs := 0, maxFineRs := none,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

def goondaWhippingOverlayText : StatutoryText :=
  { act := "Abolition of the Punishment of Whipping Act, 1996 (VII of 1996)"
    citation := "s. 3 & proviso (overlay on Goondas Ordinance s. 21(3), s. 21-A and First Schedule)"
    pdfFile := wpPdf
    pdfPage := 2
    verbatim := "3. Abolition of punishment of whipping.-Except in cases where the punishment of whipping is provided for as hadd, the sentence of whipping provided under any law, rule or regulation for the time being in force shall stand abolished: | Provided that where, on the commencement of this Act, the sentence of whipping awarded by any Court or Tribunal has not been executed, such sentence of whipping shall stand remitted." }

/-- Overlay of s. 3 of the 1996 Act: whipping under s. 21(3) or the First Schedule is not
provided for as hadd, and so stands abolished; under the proviso, any unexecuted non-hadd
whipping sentence awarded prior to commencement also stands remitted. -/
def goondaWhippingAvailable (providedAsHadd : Bool) : Bool := providedAsHadd

def goondaUnexecutedWhippingRemitted (providedAsHadd unexecutedAtCommencement : Bool) : Bool :=
  !providedAsHadd && unexecutedAtCommencement

/-- **Sections 21–22 with the 1996 overlay:** a 2-year term plus a fine is within s. 21(1) but
exceeds s. 21(2); whipping under s. 21(3), not being hadd, is abolished prospectively and any
unexecuted pre-commencement non-hadd whipping sentence stands remitted. -/
theorem goonda_punishment :
    sentenceWithinBand goondaS21_1Band 2 .rigorous 5000 = true ∧
    sentenceWithinBand goondaS21_2Band 2 .rigorous 0 = false ∧
    sentenceWithinBand goondaS21_2Band 1 .simple 0 = true ∧
    goondaWhippingAvailable false = false ∧
    goondaUnexecutedWhippingRemitted false true = true ∧
    goondaUnexecutedWhippingRemitted true true = false := by
  decide +kernel

def goondaScheduleText : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "s. 21-A; First Schedule Part I (Chapter VIII entries)"
    pdfFile := goondaPdf
    pdfPage := 13
    verbatim := "1. Sections 143, 144, 151 and 153. Two years’ rigorous imprisonment. | 2. Section 153-A. Five years’ rigorous imprisonment and whipping. | 3. Sections 157 and 158. Three years’ rigorous imprisonment." }

def goondaGamblingScheduleText : StatutoryText :=
  { act := "West Pakistan Control of Goondas Ordinance, 1959 (W.P. Ord. XXXV of 1959)"
    citation := "First Schedule Part II, entry 3"
    pdfFile := goondaPdf
    pdfPage := 15
    verbatim := "1. Sections 4, 5 and 6 One years’ rigorous imprisonment for the first, and two years’ rigorous imprisonment for any subsequent offence." }

/-- Selected s. 21-A First Schedule entries (enhanced maxima for a declared goonda). -/
inductive GoondaScheduleEntry where
  | ppc143_144_151_153
  | ppc153A
  | ppc157_158
  | gamblingFirst
  | gamblingSubsequent
  deriving DecidableEq, Repr

/-- Section 21-A enhanced maximum: rigorous-imprisonment years and whether whipping is
printed. -/
def goondaEnhancedMax : GoondaScheduleEntry → Nat × Bool
  | .ppc143_144_151_153 => (2, false)
  | .ppc153A => (5, true)
  | .ppc157_158 => (3, false)
  | .gamblingFirst => (1, false)
  | .gamblingSubsequent => (2, false)

/-- The s. 21-A maximum after the 1996 overlay: the RI ceiling survives; the whipping
component does not (not hadd). -/
def goondaEnhancedMaxAfter1996 (e : GoondaScheduleEntry) : Nat × Bool :=
  ((goondaEnhancedMax e).1, (goondaEnhancedMax e).2 && goondaWhippingAvailable false)

theorem goonda_schedule_after_1996 :
    goondaEnhancedMax .ppc153A = (5, true) ∧ goondaEnhancedMaxAfter1996 .ppc153A = (5, false) ∧
    goondaEnhancedMax .gamblingSubsequent = (2, false) ∧
    (goondaEnhancedMax .gamblingFirst).1 < (goondaEnhancedMax .gamblingSubsequent).1 := by
  decide +kernel

/-! ## 6. North-West Frontier Constabulary Act, 1915 (Act No. XIII of 1915) -/

def nwfcMemberText : StatutoryText :=
  { act := "North-West Frontier Constabulary Act, 1915 (XIII of 1915)"
    citation := "s. 2(a) & proviso"
    pdfFile := nwfcPdf
    pdfPage := 3
    verbatim := "(a) “member of the Constabulary” means a person other than a person appointed by the Federal Government who, at the commencement of this Act, is serving in the Frontier Constabulary, or who, after the commencement of this Act, has been appointed to the Frontier Constabulary under this Act and has signed a recruiting-roll on which the conditions of service contained in the Schedule are set forth: | Provided that every person who has for the space of six months been in the receipt of pay as a member of the Frontier Constabulary and been borne on the rolls of the Frontier Constabulary shall be deemed to be a member of the Constabulary, notwithstanding that he has not signed the said recruiting-roll:" }

/-- Section 2(a) and proviso: a "member of the Constabulary" is a person **other than** a
person appointed by the Federal Government who satisfies any of:
* Limb 1: serving in the Frontier Constabulary at the commencement of the Act (no
  recruiting-roll signature or 6-month pay receipt required);
* Limb 2: after commencement, appointed to the Frontier Constabulary under the Act AND
  having signed the recruiting-roll; or
* Proviso (deemed membership): having for at least 6 months been in receipt of pay as a
  member of the Frontier Constabulary and borne on its rolls (notwithstanding not having
  signed the recruiting-roll).
A post-commencement signatory who was never appointed under the Act (and does not meet the
6-month pay-and-rolls proviso) is NOT a member. -/
def nwfcIsMember (appointedByFederalGov servingAtCommencement appointedUnderAct
    signedRoll borneOnRolls : Bool) (monthsOnPay : Nat) : Bool :=
  !appointedByFederalGov &&
    (servingAtCommencement ||
     (appointedUnderAct && signedRoll) ||
     (borneOnRolls && decide (6 ≤ monthsOnPay)))

theorem nwfc_deemed_membership :
    nwfcIsMember false true false false false 0 = true ∧
    nwfcIsMember false false true true false 0 = true ∧
    nwfcIsMember false false false true false 0 = false ∧
    nwfcIsMember false false true false true 6 = true ∧
    nwfcIsMember false false true false true 5 = false ∧
    nwfcIsMember false false false false false 24 = false ∧
    nwfcIsMember true true true true true 12 = false := by
  decide +kernel

def nwfcS8Text : StatutoryText :=
  { act := "North-West Frontier Constabulary Act, 1915 (XIII of 1915)"
    citation := "s. 8(1) penalty, (2)-(4)"
    pdfFile := nwfcPdf
    pdfPage := 6
    verbatim := "shall be punishable with imprisonment for life or for a term of not less than seven years, or with imprisonment for a term which may extend to fourteen years, or with fine which may extend to three months' pay, or with fine to that extent in addition to such sentence of transportation or imprisonment, as the case may be, as may be passed upon him under this section. | (2) If any member of the Constabulary while on active service with a force beyond the limits of Pakistan, is charged with committing any offence described in clause (c), clause (d), or clause (f), of sub-section (1), or the offence of culpable homicide amounting to murder, he may be summarily tired for such offence by the Political Officer accompanying the force, sitting with two other officers appointed by the Political Officer for this purpose. | (3) Every officer appointed under sub-section (2) shall be either - | (a) an officer of the Pakistan Army, other than a junior commissioned officer, or, | (b) a civil officer, of gazetted rank, or, | (c) a person appointed under section 5 | Provided that, if circumstances permit, not less than once such officer shall be a Constabulary Officer appointed under section 5. | (4) If one or both of the officers sitting with the Political Officer concur with him in finding the accused guilty, and the Political Officer so directs, the accused shall be forthwith shot to death." }

/-- Sentences open under s. 8(1). `termYears` is a fixed term of imprisonment. -/
inductive NwfcS8Sentence where
  | life (fineMonthsPay : Nat)
  | term (termYears fineMonthsPay : Nat)
  | fineOnly (fineMonthsPay : Nat)
  deriving DecidableEq, Repr

/-- Section 8(1) as printed after the 1981 substitution of "imprisonment" for
"transportation": life, or a term of not less than seven years, or a term up to fourteen years,
or a fine up to three months' pay alone or in addition. -/
def nwfcS8SentenceLawful : NwfcS8Sentence → Bool
  | .life f => decide (f ≤ 3)
  | .term t f => decide (0 < t) && (decide (7 ≤ t) || decide (t ≤ 14)) && decide (f ≤ 3)
  | .fineOnly f => decide (0 < f) && decide (f ≤ 3)

/-- **Section 8(1) drafting anomaly:** once "transportation" became "imprisonment", the two
term limbs ("not less than seven years" and "may extend to fourteen years") together admit
every positive term — e.g. 20 years — so the 14-year figure caps nothing; the trailing words
"sentence of transportation" survive unamended. -/
theorem nwfcS8_every_term_admitted (t : Nat) (ht : 0 < t) :
    nwfcS8SentenceLawful (.term t 0) = true := by
  show (decide (0 < t) && (decide (7 ≤ t) || decide (t ≤ 14)) && decide (0 ≤ 3)) = true
  rw [decide_eq_true ht, decide_eq_true (Nat.zero_le 3)]
  by_cases h7 : 7 ≤ t
  · rw [decide_eq_true h7]; rfl
  · have h14 : t ≤ 14 := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge h7)) (by decide)
    rw [decide_eq_false h7, decide_eq_true h14]; rfl

/-- Charge categories for `s. 8(2)` summary capital jurisdiction. Only `s. 8(1)(c)`, `(d)`,
`(f)`, and culpable homicide amounting to murder qualify; mutiny (`(a)`), assault (`(b)`),
and other `s. 8(1)` offences do NOT qualify. -/
inductive NwfcS8Charge where
  | s8_1a_mutiny
  | s8_1b_assaultSuperior
  | s8_1c_abandonPost
  | s8_1d_assistEnemy
  | s8_1e_disobeyCommand
  | s8_1f_desertion
  | s8_1g_to_l_other
  | culpableHomicideAmountingToMurder
  deriving DecidableEq, Repr

def nwfcSummaryEligibleCharge : NwfcS8Charge → Bool
  | .s8_1c_abandonPost => true
  | .s8_1d_assistEnemy => true
  | .s8_1f_desertion => true
  | .culpableHomicideAmountingToMurder => true
  | _ => false

/-- Panel officer qualifications under `s. 8(3)(a)–(c)`. -/
inductive NwfcPanelOfficerKind where
  | pakistanArmyCommissionedOfficer
  | gazettedCivilOfficer
  | section5ConstabularyOfficer
  | unqualifiedOrJco
  deriving DecidableEq, Repr

def nwfcPanelOfficerQualified : NwfcPanelOfficerKind → Bool
  | .unqualifiedOrJco => false
  | _ => true

/-- Section 8(2)–(4): summary trial and death sentence by shooting is within statutory
jurisdiction ONLY when ALL statutory preconditions hold:
(1) the accused is a member of the Constabulary on **active service** with a force **beyond
    the limits of Pakistan**;
(2) the charge is under `s. 8(1)(c)`, `(d)`, `(f)`, or culpable homicide amounting to murder
    (NOT `s. 8(1)(a)` mutiny or any domestic / non-active-service charge);
(3) the trial is before the Political Officer accompanying the force, sitting with two
    appointed officers each qualified under `s. 8(3)(a)–(c)` (with at least one `s. 5`
    Constabulary Officer if circumstances permit); and
(4) the Political Officer finds the accused guilty, at least one of the two appointed
    officers concurs (`1 ≤ concurringOfficers ≤ 2`), and the Political Officer directs
    execution. -/
def nwfcSummaryDeathSentence (isMember onActiveService beyondLimitsOfPakistan : Bool)
    (charge : NwfcS8Charge) (poAccompanyingForce : Bool)
    (officer1 officer2 : NwfcPanelOfficerKind) (circumstancesPermitS5Officer : Bool)
    (poFindsGuilty : Bool) (concurringOfficers : Nat) (poDirects : Bool) : Bool :=
  isMember && onActiveService && beyondLimitsOfPakistan &&
    nwfcSummaryEligibleCharge charge && poAccompanyingForce &&
    nwfcPanelOfficerQualified officer1 && nwfcPanelOfficerQualified officer2 &&
    (!circumstancesPermitS5Officer ||
      officer1 == .section5ConstabularyOfficer || officer2 == .section5ConstabularyOfficer) &&
    poFindsGuilty && decide (1 ≤ concurringOfficers) && decide (concurringOfficers ≤ 2) &&
    poDirects

theorem nwfc_s8_rules :
    nwfcS8SentenceLawful (.term 20 3) = true ∧ nwfcS8SentenceLawful (.term 5 4) = false ∧
    nwfcS8SentenceLawful (.life 0) = true ∧ nwfcS8SentenceLawful (.fineOnly 3) = true ∧
    nwfcS8SentenceLawful (.fineOnly 0) = false ∧
    nwfcSummaryDeathSentence true true true .s8_1c_abandonPost true
      .section5ConstabularyOfficer .pakistanArmyCommissionedOfficer true true 1 true = true ∧
    nwfcSummaryDeathSentence true true true .culpableHomicideAmountingToMurder true
      .gazettedCivilOfficer .pakistanArmyCommissionedOfficer false true 2 true = true ∧
    nwfcSummaryDeathSentence true true false .s8_1c_abandonPost true
      .section5ConstabularyOfficer .pakistanArmyCommissionedOfficer true true 1 true = false ∧
    nwfcSummaryDeathSentence true false true .s8_1f_desertion true
      .section5ConstabularyOfficer .pakistanArmyCommissionedOfficer true true 1 true = false ∧
    nwfcSummaryDeathSentence true true true .s8_1a_mutiny true
      .section5ConstabularyOfficer .pakistanArmyCommissionedOfficer true true 2 true = false ∧
    nwfcSummaryDeathSentence true true true .s8_1d_assistEnemy true
      .section5ConstabularyOfficer .unqualifiedOrJco true true 1 true = false ∧
    nwfcSummaryDeathSentence true true true .s8_1d_assistEnemy true
      .gazettedCivilOfficer .pakistanArmyCommissionedOfficer true true 1 true = false ∧
    nwfcSummaryDeathSentence true true true .s8_1c_abandonPost true
      .section5ConstabularyOfficer .pakistanArmyCommissionedOfficer true true 0 true = false ∧
    nwfcSummaryDeathSentence true true true .s8_1c_abandonPost true
      .section5ConstabularyOfficer .pakistanArmyCommissionedOfficer true true 2 false = false := by
  decide +kernel

def nwfcS9S10Text : StatutoryText :=
  { act := "North-West Frontier Constabulary Act, 1915 (XIII of 1915)"
    citation := "ss. 9, 10(1)(b)-(d), 10(2)"
    pdfFile := nwfcPdf
    pdfPage := 8
    verbatim := "shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to three months’ pay, or with both. | (b) fine to any amount not exceeding one month's pay and allowances ; | (c) confinement to quarters for a term not exceeding one month ; | (d) confinement in the quarter-guard for not more than twenty-eight days with or without punishment-drill or extra guard, fatigue or other duty ; and | (2) The Commandant or the District Constabulary Officer, or an officer not being below the rank of Subedar, commanding a separate detachment or an outpost, or in temporary command at the headquarters of a district during the absence of the Commandant and the District Constabulary Officer may, without a formal trial, award to any member of the Constabulary who is subject to his authority any of the following punishments for the commission of any petty offence against discipline which is not otherwise provided for in this Act, or which is not of a sufficiently serious nature to call for a prosecution before a Criminal Court, that is to say,(a) confinement for not more than seven days in the quarter-guard or such other place as may be considered suitable, with forfeiture of all pay and allowances during its continuance ; and | (b) punishment-drill, or extra guard, fatigue or other duty, for not more than thirty days, with or without confinement to quarters." }

/-- Section 9 band (less heinous offences) given the member's monthly pay: `≤ 1` year, or a
fine `≤ 3` months' pay, or both. -/
def nwfcS9Band (monthlyPayRs : Nat) : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 1, minFineRs := 0,
    maxFineRs := some (3 * monthlyPayRs), reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 10(1): a minor punishment awarded by the Commandant / District Constabulary
Officer (fine in rupees against monthly pay and allowances; confinement to quarters in calendar
months; quarter-guard in days). -/
def nwfcS10_1Lawful (monthlyPayAndAllowancesRs fineRs quartersMonths quarterGuardDays : Nat) :
    Bool :=
  decide (fineRs ≤ monthlyPayAndAllowancesRs) && decide (quartersMonths ≤ 1) &&
    decide (quarterGuardDays ≤ 28)

/-- Officer command posture for `s. 10(2)` summary disciplinary punishment without formal
trial. Subedar rank *alone* without separate detachment/outpost command or temporary district
HQ command during absence of Commandant and DCO does NOT confer authority. -/
inductive NwfcS10_2Authority where
  | commandantOrDco
  | subedarOrAboveCommandingDetachmentOrOutpost
  | subedarOrAboveTempHqCommandInAbsence
  | otherOfficer
  deriving DecidableEq, Repr

/-- Section 10(2): summary disciplinary award without formal trial requires:
(1) competent command authority under `s. 10(2)` (not mere Subedar rank without command),
(2) the punished member is subject to that officer's authority (`subordinateSubjectToAuthority`),
(3) the act is a qualifying petty offence against discipline (`eligiblePettyOffence`), and
(4) quarter-guard `≤ 7` days and punishment-drill / extra duty `≤ 30` days. -/
def nwfcS10_2Lawful (authority : NwfcS10_2Authority)
    (subordinateSubjectToAuthority eligiblePettyOffence : Bool)
    (quarterGuardDays drillDays : Nat) : Bool :=
  (authority != .otherOfficer) && subordinateSubjectToAuthority && eligiblePettyOffence &&
    decide (quarterGuardDays ≤ 7) && decide (drillDays ≤ 30)

theorem nwfc_s9_s10 :
    sentenceWithinBand (nwfcS9Band 20000) 1 .rigorous 60000 = true ∧
    sentenceWithinBand (nwfcS9Band 20000) 1 .rigorous 60001 = false ∧
    sentenceWithinBand (nwfcS9Band 20000) 2 .simple 0 = false ∧
    nwfcS10_1Lawful 25000 25000 1 28 = true ∧ nwfcS10_1Lawful 25000 25001 0 0 = false ∧
    nwfcS10_1Lawful 25000 0 0 29 = false ∧
    nwfcS10_2Lawful .commandantOrDco true true 7 30 = true ∧
    nwfcS10_2Lawful .subedarOrAboveCommandingDetachmentOrOutpost true true 7 30 = true ∧
    nwfcS10_2Lawful .subedarOrAboveTempHqCommandInAbsence true true 7 30 = true ∧
    nwfcS10_2Lawful .otherOfficer true true 1 1 = false ∧
    nwfcS10_2Lawful .commandantOrDco false true 1 1 = false ∧
    nwfcS10_2Lawful .commandantOrDco true false 1 1 = false ∧
    nwfcS10_2Lawful .commandantOrDco true true 8 0 = false := by
  decide +kernel

def nwfcS14Text : StatutoryText :=
  { act := "North-West Frontier Constabulary Act, 1915 (XIII of 1915)"
    citation := "s. 14(a)"
    pdfFile := nwfcPdf
    pdfPage := 9
    verbatim := "(a) resign his appointment during the term of his engagement, except before the expiration of the first three months of his service ; or," }

def nwfcScheduleText : StatutoryText :=
  { act := "North-West Frontier Constabulary Act, 1915 (XIII of 1915)"
    citation := "Schedule (Conditions of Service)"
    pdfFile := nwfcPdf
    pdfPage := 12
    verbatim := "AFTER you have served for such periods as the Federal Government may have prescribed in this behalf in the Frontier Constabulary maintained under the North-West Frontier Constabulary Act, 1915, you may, at any time, when not on active service, apply for your discharge, | you will be granted your discharge after three months from the date of your application, unless your discharge would cause the vacancies in the Frontier Constabulary to exceed one-tenth of the sanctioned strength, in which case you shall be bound to remain until this objection is waived by competent authority or removed. | But when on active service you shall have no claim to a discharge, | Provided that, if you wish to withdraw from the Frontier Constabulary, you may resign at any time before the expiration of the first three months of your service, | Provided, also, that the Commandant or the District Constabulary Officer may, if he thinks fit, allow you to resign at any time on your giving three months' notice of your wish to do so." }

/-- Section 14(a) and Schedule provisos (early resignation / withdrawal): resignation as of
right is open ONLY before the first three months of service expire (first proviso);
thereafter (before completing the prescribed period of service) early resignation is purely
**discretionary** ("may, if he thinks fit, allow") with the Commandant's or DCO's permission
on three months' notice (second proviso). Contrast `nwfcDischargeDue` after completing
prescribed service. -/
def nwfcResignationLawful (monthsOfService : Nat) (commandantOrDcoPermits : Bool)
    (noticeMonth resignMonth : Nat) : Bool :=
  decide (monthsOfService < 3) ||
    (commandantOrDcoPermits && atLeastAfter noticeMonth resignMonth 3)

/-- Schedule (discharge as of right after completing prescribed service — distinct from
discretionary 3-month-notice early release under `nwfcResignationLawful`): discharge is due
three months after application iff (1) the member has completed the prescribed period of
service (`completedPrescribedService`), (2) is not on active service (`!onActiveService`),
(3) three months have elapsed since application, and (4) either vacancies after discharge do
not exceed one-tenth of sanctioned strength (`0 < sanctionedStrength && 10 * vacanciesAfter ≤
sanctionedStrength`) OR the competent authority waives that vacancy objection
(`competentAuthorityWaivesVacancyObjection`). -/
def nwfcDischargeDue (completedPrescribedService onActiveService : Bool)
    (applicationMonth currentMonth vacanciesAfter sanctionedStrength : Nat)
    (competentAuthorityWaivesVacancyObjection : Bool) : Bool :=
  completedPrescribedService && !onActiveService &&
    atLeastAfter applicationMonth currentMonth 3 &&
    ((decide (0 < sanctionedStrength) && decide (10 * vacanciesAfter ≤ sanctionedStrength)) ||
      competentAuthorityWaivesVacancyObjection)

theorem nwfc_resignation_discharge :
    nwfcResignationLawful 2 false 0 0 = true ∧ nwfcResignationLawful 3 false 0 10 = false ∧
    nwfcResignationLawful 30 true 0 3 = true ∧ nwfcResignationLawful 30 true 0 2 = false ∧
    nwfcDischargeDue true false 0 3 100 1000 false = true ∧
    nwfcDischargeDue false false 0 3 100 1000 false = false ∧
    nwfcDischargeDue true false 0 3 101 1000 false = false ∧
    nwfcDischargeDue true false 0 3 101 1000 true = true ∧
    nwfcDischargeDue true false 0 2 0 1000 false = false ∧
    nwfcDischargeDue true true 0 12 0 1000 true = false := by
  decide +kernel

def nwfcS17Text : StatutoryText :=
  { act := "North-West Frontier Constabulary Act, 1915 (XIII of 1915)"
    citation := "s. 17(3)"
    pdfFile := nwfcPdf
    pdfPage := 10
    verbatim := "shall be commenced within three months after the act complained of was committed and not otherwise ; and notice in writing of such suit or proceeding and of the cause thereof shall be given to the defendant or his superior officer one month at least before the commencement of the suit or proceeding." }

/-- Section 17(3): suits and proceedings (civil or criminal) within three months after the
act, after written notice given at least one month before commencement. -/
def nwfcSuitMaintainable (actMonth noticeMonth commenceMonth : Nat) : Bool :=
  withinWindow actMonth commenceMonth 3 && decide (actMonth ≤ noticeMonth) &&
    atLeastAfter noticeMonth commenceMonth 1

theorem nwfc_suit_clock :
    nwfcSuitMaintainable 0 2 3 = true ∧ nwfcSuitMaintainable 0 3 3 = false ∧
    nwfcSuitMaintainable 0 1 4 = false := by
  decide +kernel

/-! ## 7. Terrorist Affected Areas (Special Courts) Act, 1992 (Act No. X of 1992)

**Statutory scope and constitutional history note:** Under `ss. 2(f), 3, 6, 9`, a Special
Court under this Act exercises jurisdiction ONLY over **scheduled offences committed in a
notified terrorist-affected area / zone** (or transferred under `s. 10`). Note also that
**Article 212B of the Constitution** (inserted by the Constitution (Twelfth Amendment) Act,
1991 w.e.f. 27 July 1991 for Special Courts and Supreme Appellate Courts) stood **repealed
w.e.f. 26 July 1994** under Act XIV of 1991 `s. 1(3)`; this note records the repeal of
Art. 212B without claiming whole-Act repeal of Act X of 1992, which remains printed in the
Pakistan Code PDF. -/

def taaScopeText : StatutoryText :=
  { act := "Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)"
    citation := "s. 2(f)-(h) (scheduled offence and notified terrorist-affected area scope)"
    pdfFile := taaPdf
    pdfPage := 3
    verbatim := "(f) “Schedule offence” means an offence specified in the Schedule being an offence committed in a terrorist affected area; | (g) “Special Court” means a Special Court established under section 6; | (h) “terrorist affected area” means an area declared as a terrorist affected area under section 3;" }

def taaS7Text : StatutoryText :=
  { act := "Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)"
    citation := "ss. 6(1), 7"
    pdfFile := taaPdf
    pdfPage := 6
    verbatim := "6. Establishment of Special Courts.—(1) For the purpose of providing for speedy trial of scheduled offences committed in a zone, the Government may establish, by notification, a Special Court in relation to such zone__ | A Special Court shall consist of a Judge, being a person who is, or has been, or is qualified for appointment as, a Judge of a High Court and is appointed by the Government after consultation with the Chief Justice of the High Court." }

/-- Section 7: appointment of a Special Court Judge. -/
def taaJudgeAppointable (isOrWasOrQualifiedHCJudge consultedChiefJustice : Bool) : Bool :=
  isOrWasOrQualifiedHCJudge && consultedChiefJustice

def taaS13Text : StatutoryText :=
  { act := "Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)"
    citation := "s. 13(1), (4)-(5), (7)-(8)"
    pdfFile := taaPdf
    pdfPage := 8
    verbatim := "forward directly to the Special Court a report under section 173 of the Code within fourteen days in respect of a case triable by such court; | Provided that the Special Court may extend the time within which such report is to be forwarded in a case where good reasons are shown | (4) In cases triable by a Special Court, orders for detention of an accused in police custody under section 167 of the Code shall be obtained from the Special Court Concerned which shall record reasons for authorising or refusing such detention: Provided that, where an accused cannot within twenty-four hours be produced before the Special Court, a temporary order for police custody no exceeding twenty-four hours may be obtained from the nearest Magistrate for the purpose of producing the accused before the Special Court within that period. | (5) Where, in a case triable by the Special Court, an accused has been released from police custody under section 169 of the Code, or has been remanded to judicial custody, the Special Court may, on good grounds being shown by a Public Prosecutor or Law Officer of the Government, for reasons to be recorded in writing, make an order for placing him in police custody for a period not exceeding ten days for the purpose of further investigation in the case. | (7) On taking cognizance of a case, the Special Court shall proceed with the trial from day to day and shall decide the case within thirty days. | (8) A Special Court shall not adjourn any trial for any purpose unless such adjournment is, in its opinion, necessary in the interest of justice and no adjournment shall, in any case, be granted for more than two working days." }

/-- Section 13(1): the s. 173 report is due within 14 days, or by the extended date the Court
fixes on good reasons shown. (**Explicit modeling interpretation:** s. 13(1) does not specify
the starting event of the 14-day clock; `registrationDay` models FIR registration as day 0.) -/
def taaChallanTimely (registrationDay reportDay : Nat) (extendedDeadline : Option Nat) : Bool :=
  match extendedDeadline with
  | some d => decide (registrationDay ≤ reportDay) && decide (reportDay ≤ d)
  | none => withinWindow registrationDay reportDay 14

/-- Section 13(4) proviso (exceptional nearest-Magistrate temporary custody route): distinct
from ordinary CrPC s. 167 police-custody orders obtained from the Special Court (with reasons
recorded). Lawful ONLY when (1) the accused cannot within 24 hours be produced before the
Special Court, (2) the order is obtained from the nearest Magistrate, (3) it is for the
purpose of producing the accused before the Special Court within that period, and (4) the
custody duration is `1–24` hours. -/
def taaMagistrateTempCustodyLawful (cannotProduceBeforeSpecialCourtIn24h
    byNearestMagistrate forProductionPurpose : Bool) (hours : Nat) : Bool :=
  cannotProduceBeforeSpecialCourtIn24h && byNearestMagistrate && forProductionPurpose &&
    decide (0 < hours) && decide (hours ≤ 24)

/-- Qualifying prior custody status for the exceptional `s. 13(5)` 10-day remand route.
Ordinary initial detention under `s. 13(4)` / CrPC `s. 167` does **not** qualify and cannot
borrow the exceptional 10-day `s. 13(5)` power. -/
inductive TaaPriorCustodyStatus where
  | ordinaryInitialDetention
  | releasedUnderSec169
  | remandedToJudicialCustody
  deriving DecidableEq, Repr

/-- Section 13(5) (exceptional further police-custody remand up to 10 days): lawful ONLY when
(1) the accused was previously released under CrPC s. 169 or remanded to judicial custody
    (NOT ordinary initial detention!),
(2) good grounds are shown by a Public Prosecutor or Law Officer of the Government,
(3) the Special Court records reasons in writing,
(4) the remand is for the purpose of further investigation in the case, and
(5) the duration is `1–10` days. -/
def taaFurtherPoliceCustodyLawful (priorStatus : TaaPriorCustodyStatus)
    (goodGroundsByProsecutorOrLawOfficer reasonsRecordedInWriting
     forFurtherInvestigation : Bool) (days : Nat) : Bool :=
  (priorStatus == .releasedUnderSec169 || priorStatus == .remandedToJudicialCustody) &&
    goodGroundsByProsecutorOrLawOfficer && reasonsRecordedInWriting &&
    forFurtherInvestigation && decide (0 < days) && decide (days ≤ 10)

/-- An adjournment granted during a Special Court trial (`s. 13(8)`). -/
structure TaaAdjournment where
  workingDays                 : Nat
  necessaryInInterestOfJustice : Bool
  deriving DecidableEq, Repr

/-- Section 13(7)–(8): day-to-day trial decided within 30 days of cognizance; NO adjournment
for any purpose unless the Court considers it necessary in the interest of justice AND it
does not exceed 2 working days. -/
def taaTrialPaceLawful (cognizanceDay decisionDay : Nat)
    (adjournments : List TaaAdjournment) : Bool :=
  withinWindow cognizanceDay decisionDay 30 &&
    adjournments.all (fun a => a.necessaryInInterestOfJustice && decide (a.workingDays ≤ 2))

theorem taa_s13_clocks :
    taaChallanTimely 0 14 none = true ∧ taaChallanTimely 0 15 none = false ∧
    taaChallanTimely 0 20 (some 21) = true ∧
    taaMagistrateTempCustodyLawful true true true 24 = true ∧
    taaMagistrateTempCustodyLawful false true true 12 = false ∧
    taaMagistrateTempCustodyLawful true true false 12 = false ∧
    taaMagistrateTempCustodyLawful true true true 25 = false ∧
    taaFurtherPoliceCustodyLawful .remandedToJudicialCustody true true true 10 = true ∧
    taaFurtherPoliceCustodyLawful .releasedUnderSec169 true true true 5 = true ∧
    taaFurtherPoliceCustodyLawful .ordinaryInitialDetention true true true 5 = false ∧
    taaFurtherPoliceCustodyLawful .remandedToJudicialCustody false true true 5 = false ∧
    taaFurtherPoliceCustodyLawful .remandedToJudicialCustody true false true 5 = false ∧
    taaFurtherPoliceCustodyLawful .remandedToJudicialCustody true true false 5 = false ∧
    taaFurtherPoliceCustodyLawful .remandedToJudicialCustody true true true 11 = false ∧
    taaTrialPaceLawful 0 30 [⟨2, true⟩, ⟨1, true⟩, ⟨2, true⟩] = true ∧
    taaTrialPaceLawful 0 20 [⟨1, false⟩] = false ∧
    taaTrialPaceLawful 0 31 [] = false ∧
    taaTrialPaceLawful 0 20 [⟨3, true⟩] = false := by
  decide +kernel

def taaAbsentiaText : StatutoryText :=
  { act := "Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)"
    citation := "s. 13(10) provisos, (11)-(13)"
    pdfFile := taaPdf
    pdfPage := 9
    verbatim := "which proceedings shall be completed by the Special Court within seven days, and until the proclamation has been published in at least three national daily newspapers out of which one shall be in Urdu language | Provided further that the Special Court shall proceed with the trial after taking necessary steps to appoint an advocate to defend the accused person who is not before the Court. | (11) the advocate appointed under the second proviso to sub-section (10) shall be a person selected by the Special Court for the purpose and he shall be engaged at the expense of the Government and a notice of his appointment shall be published by the Special court in the newspapers referred to in the first proviso to that sub-section. | (12) If, within sixty days from the date of his conviction, any person tried under sub-section (10) appears voluntarily, or is apprehended and brought before the Special Court, and proves to its satisfaction that he did not abscond or conceal himself for the purpose of avoiding the proceeding against him, the Special Court shall set aside his conviction | Provided that, the Special Court may exercise its powers under this sub-section in a case in which a person as aforesaid appears before it after the expiration of the said period and satisfies it that he was prevented from appearing within the said period by circumstances beyond his control. | (13) Where a scheduled offence is punishable with imprisonment for a term not exceeding three years, or with fine, or with both, | it shall be lawful for a Special Court to pass a sentence of rigorous imprisonment for a term not exceeding two year:" }

/-- Section 13(10) provisos and (11): trial in absentia for deliberate absence requires:
(1) a s. 87 proclamation completed within 7 days and published in at least 3 national dailies
    (at least one in Urdu), AND
(2) appointment of a defence advocate selected by the Special Court at Government expense
    with notice of the appointment published in those newspapers. -/
def taaAbsentiaProclamationValid (proclamationDays nationalDailies urduDailies : Nat)
    (advocateAppointedAtGovExpense appointmentNoticePublished : Bool) : Bool :=
  decide (proclamationDays ≤ 7) && decide (3 ≤ nationalDailies) && decide (1 ≤ urduDailies) &&
    decide (urduDailies ≤ nationalDailies) &&
    advocateAppointedAtGovExpense && appointmentNoticePublished

/-- Section 13(12) and proviso: distinguishes **mandatory** in-time set-aside (`≤ 60` days:
*"shall set aside"*) from **discretionary** late set-aside (`> 60` days: *"may exercise its
powers"*, requiring both circumstances beyond control AND the Special Court exercising its
discretion `courtExercisesDiscretion`). -/
def taaAbsentiaConvictionSetAside (convictionDay appearanceDay : Nat)
    (provesNoAbsconding preventedBeyondControl courtExercisesDiscretion : Bool) : Bool :=
  provesNoAbsconding && decide (convictionDay ≤ appearanceDay) &&
    (decide (appearanceDay ≤ convictionDay + 60) ||
     (preventedBeyondControl && courtExercisesDiscretion))

/-- Section 13(13): summary trial is open for a scheduled offence with maximum `≤ 3` years,
and a summary sentence is capped at 2 years' RI. -/
def taaSummaryTrialOpen (offenceMaxYears : Nat) (transferredPendingCase : Bool) : Bool :=
  decide (offenceMaxYears ≤ 3) && !transferredPendingCase

def taaSummarySentenceLawful (riYears : Nat) : Bool := decide (riYears ≤ 2)

theorem taa_absentia_and_summary :
    taaAbsentiaProclamationValid 7 3 1 true true = true ∧
    taaAbsentiaProclamationValid 7 3 1 false true = false ∧
    taaAbsentiaProclamationValid 7 3 1 true false = false ∧
    taaAbsentiaProclamationValid 8 3 1 true true = false ∧
    taaAbsentiaProclamationValid 7 3 0 true true = false ∧
    taaAbsentiaProclamationValid 7 2 1 true true = false ∧
    taaAbsentiaConvictionSetAside 0 60 true false false = true ∧
    taaAbsentiaConvictionSetAside 0 61 true false false = false ∧
    taaAbsentiaConvictionSetAside 0 61 true true false = false ∧
    taaAbsentiaConvictionSetAside 0 400 true true true = true ∧
    taaAbsentiaConvictionSetAside 0 10 false false true = false ∧
    taaSummaryTrialOpen 3 false = true ∧ taaSummaryTrialOpen 4 false = false ∧
    taaSummaryTrialOpen 2 true = false ∧
    taaSummarySentenceLawful 2 = true ∧ taaSummarySentenceLawful 3 = false := by
  decide +kernel

def taaS14Text : StatutoryText :=
  { act := "Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)"
    citation := "s. 14(4)"
    pdfFile := taaPdf
    pdfPage := 10
    verbatim := "(4) Any person who contravenes any direction issued under sub-section (2) shall be punishable with rigorous imprisonment for a term of three years and with fine which may extend to ten thousand rupees." }

/-- Section 14(4): "rigorous imprisonment for a term of three years" (a fixed term — no "may
extend to") **and** fine `≤ Rs. 10,000`. -/
def taaS14Band : SentenceBand :=
  { termUnit := .years, minTerm := 3, maxTerm := 3, minFineRs := 0, maxFineRs := some 10000,
    reqKind := .rigorousOnly, mode := .both }

theorem taa_s14_fixed_term :
    sentenceWithinBand taaS14Band 3 .rigorous 10000 = true ∧
    sentenceWithinBand taaS14Band 2 .rigorous 10000 = false ∧
    sentenceWithinBand taaS14Band 3 .simple 1000 = false ∧
    sentenceWithinBand taaS14Band 3 .rigorous 0 = false ∧
    sentenceWithinBand taaS14Band 3 .rigorous 10001 = false := by
  decide +kernel

def taaS17CompositionText : StatutoryText :=
  { act := "Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)"
    citation := "s. 17(1)(a)"
    pdfFile := taaPdf
    pdfPage := 10
    verbatim := "(a) a Chairman, being a Judge of the Supreme Court to be nominated by the government after consultation with the Chief Justice of Pakistan: and" }

def taaS17Text : StatutoryText :=
  { act := "Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)"
    citation := "s. 17(1)(b), (3)-(6)"
    pdfFile := taaPdf
    pdfPage := 11
    verbatim := "(b) two Judges of the High Courts to be nominated by the Government after consultation with the Chief Justice of the High Court concerned. | the record of the trial shall be transmitted to the Supreme Appellate Court within three days of the decision. | (4) An appeal under sub-section (1) shall be preferred by a person sentenced by the Special Court to the Supreme Appellate Court within seven days of the passing of the sentence. | present to the Supreme Appellate Court an appeal against the order of acquittal or a sentence passed by a Special Court within thirty days of such order. | (6) An appeal under this section shall be heard and decided by the Supreme Appellate Court within thirty days." }

/-- Section 17(1): a Supreme Appellate Court bench is one Supreme Court Judge (Chairman) and
two High Court Judges. -/
def taaSacCompositionValid (supremeCourtJudges highCourtJudges : Nat) : Bool :=
  decide (supremeCourtJudges = 1) && decide (highCourtJudges = 2)

/-- Who appeals under s. 17. -/
inductive TaaAppellant where
  | convict
  | stateLawOfficer
  deriving DecidableEq, Repr

/-- Section 17(4)–(5) (**plain statutory clock**): a convict has 7 days from sentence; the
Attorney-General or Advocate-General has 30 days from the order. -/
def taaAppealLimitDays : TaaAppellant → Nat
  | .convict => 7
  | .stateLawOfficer => 30

def taaAppealTimely (a : TaaAppellant) (orderDay filingDay : Nat) : Bool :=
  withinWindow orderDay filingDay (taaAppealLimitDays a)

/-- Section 17(4)–(5) with **Limitation Act, 1908 `s. 29(2)(a)` overlay**: because Act X of
1992 is a special law that does not expressly exclude Limitation Act `s. 4` or `ss. 9–18`,
`s. 4` (court closed on expiry day → timely on reopening day) and `ss. 9–18` (including
`s. 12` exclusions, noting `s. 17(3)` provides free judgment copies on pronouncement day)
apply via `s. 29(2)(a)`, while `s. 5` condonation is excluded by `s. 29(2)(b)` (`false`). -/
def taaAppealTimelyWithLimitationOverlay (a : TaaAppellant)
    (orderDay filingDay additionalExcludedDays : Nat)
    (reopeningDayIfClosed : Option Nat) : Bool :=
  withinLimitationPeriod orderDay filingDay (taaAppealLimitDays a) additionalExcludedDays
    reopeningDayIfClosed false

/-- Section 17(3), (6): record transmitted within 3 days of decision; appeal heard and
decided within 30 days. (**Explicit modeling interpretation:** s. 17(6) does not name the
starting day of the 30-day disposal clock; `filingDay` is modelled here as day 0.) -/
def taaAppellateTimetableMet (decisionDay recordDay filingDay disposalDay : Nat) : Bool :=
  withinWindow decisionDay recordDay 3 && withinWindow filingDay disposalDay 30

/-- **Appellate asymmetry and Limitation Act `s. 29(2)(a)` overlay:** the convict's 7-day
window is less than a quarter of the State's 30-day window; under `s. 29(2)(a)` a closed
Court on day 7 makes reopening day 9 timely without `s. 5`. -/
theorem taa_appeal_clocks :
    taaSacCompositionValid 1 2 = true ∧ taaSacCompositionValid 0 3 = false ∧
    taaAppealTimely .convict 0 7 = true ∧ taaAppealTimely .convict 0 8 = false ∧
    taaAppealTimelyWithLimitationOverlay .convict 0 9 0 (some 9) = true ∧
    taaAppealTimelyWithLimitationOverlay .convict 0 10 0 (some 9) = false ∧
    taaAppealTimely .stateLawOfficer 0 30 = true ∧
    taaAppealTimely .stateLawOfficer 0 31 = false ∧
    taaAppellateTimetableMet 0 3 5 35 = true ∧ taaAppellateTimetableMet 0 4 5 35 = false ∧
    taaJudgeAppointable true true = true ∧ taaJudgeAppointable true false = false := by
  decide +kernel

def taaBailText : StatutoryText :=
  { act := "Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)"
    citation := "s. 19(3) and proviso (opening)"
    pdfFile := taaPdf
    pdfPage := 11
    verbatim := "no Court other than the Special Court shall have the power or jurisdiction to grant bail to an accused person in a case triable by a Special Court: | Provided that the Special Court shall not release the accused on bail if there are reasonable grounds for believing that he has been guilty of the offence for which he has been charged, nor shall" }

def taaBailNoticeText : StatutoryText :=
  { act := "Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)"
    citation := "s. 19(3) proviso (conclusion)"
    pdfFile := taaPdf
    pdfPage := 12
    verbatim := "an accused person be so released unless the prosecution has been given notice to show cause why he should not be so released." }

/-- Section 19(3): bail in a case triable by a Special Court may be granted only by the
Special Court, never where there are reasonable grounds for believing guilt, and only after
show-cause notice to the prosecution. -/
def taaBailGrantable (bySpecialCourt reasonableGroundsOfGuilt prosecutionNoticed : Bool) : Bool :=
  bySpecialCourt && !reasonableGroundsOfGuilt && prosecutionNoticed

theorem taa_bail :
    taaBailGrantable true false true = true ∧ taaBailGrantable false false true = false ∧
    taaBailGrantable true true true = false ∧ taaBailGrantable true false false = false := by
  decide +kernel

def taaContemptText : StatutoryText :=
  { act := "Terrorist Affected Areas (Special Courts) Act, 1992 (X of 1992)"
    citation := "s. 26"
    pdfFile := taaPdf
    pdfPage := 13
    verbatim := "26. Contempt of Court.—A Court shall have the power to punish with rigorous imprisonment for a term which may extend to one year and with fine any person who__" }

/-- Section 26: contempt of a Special Court or Supreme Appellate Court — RI `≤ 1` year **and**
fine (no express ceiling). -/
def taaContemptBand : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 1, minFineRs := 0, maxFineRs := none,
    reqKind := .rigorousOnly, mode := .both }

theorem taa_contempt :
    sentenceWithinBand taaContemptBand 1 .rigorous 1000 = true ∧
    sentenceWithinBand taaContemptBand 1 .rigorous 0 = false ∧
    sentenceWithinBand taaContemptBand 1 .simple 1000 = false := by
  decide +kernel

/-! ## 8. Essential Personnel (Registration) Ordinance, 1948 (Ordinance No. X of 1948) -/

def eprS3Text : StatutoryText :=
  { act := "Essential Personnel (Registration) Ordinance, 1948 (X of 1948)"
    citation := "s. 3(1), (4) (as substituted by Ord. XXXIII of 1960)"
    pdfFile := eprPdf
    pdfPage := 3
    verbatim := "(1) All essential personnel over the age of 18 and under the age of 60 years, residing in Pakistan, and not being employees of the Federal or any Provincial Government, shall be liable to register themselves at an Employment Exchange. | (4) Every person registered under this Ordinance shall notify any change of address, acquisition of new skills and change in employment status, at once to the Employment Exchange where he is registered." }

/-- Section 3(1): liability to register — essential personnel strictly *"over the age of 18
and under the age of 60 years"*, residing in Pakistan, and not Government employees. Modelled
at sub-year precision `(ageYears, extraDays)` (with `extraDays < 366`) so a person aged
18 years and 6 months (`(18, 180)`) IS liable (`true`), while the exact 18th birthday
`(18, 0)` is strictly not yet "over 18" (reflecting the literal tension with the s. 6
Explanation *"attains the age of eighteen years"*), and age `(60, 0)` is no longer under 60. -/
def eprLiableToRegister (essential residentInPakistan governmentEmployee : Bool)
    (ageYears extraDays : Nat) : Bool :=
  essential && residentInPakistan && !governmentEmployee &&
    decide (extraDays < 366) &&
    (decide (18 < ageYears) || (decide (ageYears = 18) && decide (0 < extraDays))) &&
    decide (ageYears < 60)

def eprS5Text : StatutoryText :=
  { act := "Essential Personnel (Registration) Ordinance, 1948 (X of 1948)"
    citation := "s. 5(1), (3)"
    pdfFile := eprPdf
    pdfPage := 3
    verbatim := "(1) The Employment Exchange to which application is made shall issue within 10 days of the receipt of the application a registration certificate in the form prescribed in Schedule IV. | (3) When the application is received by post the registration certificate shall be issued within 10 days by registered (acknowledgment due) post to the applicant." }

/-- Section 5(1), (3): the certificate issues within 10 days of receipt of the application. -/
def eprCertificateTimely (receiptDay issueDay : Nat) : Bool := withinWindow receiptDay issueDay 10

def eprS6Text : StatutoryText :=
  { act := "Essential Personnel (Registration) Ordinance, 1948 (X of 1948)"
    citation := "s. 6(1), Explanation, (3)"
    pdfFile := eprPdf
    pdfPage := 4
    verbatim := "fails without sufficient cause to apply for registration within two months of that profession, occupation or employment being so specified and any person who otherwise contravenes the provision of section 3, shall be punishable with fine not exceeding five hundred rupees. | (i) enters Pakistan with the intention of permanent residence therein and is within the age‑limits mentioned in sub‑section (1) of section 3, or | (ii) attains the age of eighteen years, or | to any person who, with the intention of exercising or following such profession, occupation or employment, becomes qualified so to do and is within the said age‑limits, as if for the date of specification the date of entry or attainment of that age or qualification, as the case may be, were substituted. | (3) No Court shall take cognizance of the offence except on complaint lodged by or made on the authority of the" }

/-- Section 6(1) (registration-failure limb) with the Explanation: applies to a person within
the s. 3(1) age limits normally exercising/following a Schedule I occupation (or entering
Pakistan with permanent-residence intention, attaining age 18, or becoming qualified with
intention to follow such occupation). The offence is committed once the two-month clock from
`triggerMonth` has expired (`triggerMonth + 2 < currentMonth`) without sufficient cause AND
without an application made **within** the two-month window (`applicationMonth` must fall in
`[triggerMonth, triggerMonth + 2]` — a late application in month 3 does NOT cure the
completed failure offence!). -/
def eprFailureOffence (triggerMonth currentMonth : Nat)
    (applicationMonth : Option Nat) (sufficientCause : Bool) : Bool :=
  let appliedInTime := match applicationMonth with
    | some m => withinWindow triggerMonth m 2
    | none => false
  !appliedInTime && !sufficientCause && decide (triggerMonth + 2 < currentMonth)

/-- Section 6(1) second limb: *"and any person who otherwise contravenes the provision of
section 3"* (e.g. a registrant failing under s. 3(4) to notify a change of address, new
skills, or employment status at once, or an employer/institution contravening s. 3(2)–(3)). -/
def eprOtherS3ContraventionOffence (contravenedSec3 : Bool) : Bool := contravenedSec3

/-- Section 6(1) band: fine only, `≤ Rs. 500`. -/
def eprS6Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 500,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- The sub-section labels of s. 6 as printed (the 1948 renumbering left a `(3)` with no `(2)`). -/
def eprS6PrintedSubsections : List Nat := [1, 3]

/-- **Section 3 / s. 6 sub-year age, late-application offence, and numbering gap:** 18y 6m
(`(18, 180)`) IS liable while exact 18th birthday `(18, 0)` is strictly not yet "over 18"
(the exact-birthday tension with the s. 6 Explanation); applying late in month 3 does NOT
avoid the s. 6(1) failure offence; s. 6 has no sub-section (2). -/
theorem epr_rules :
    eprLiableToRegister true true false 18 0 = false ∧
    eprLiableToRegister true true false 18 180 = true ∧
    eprLiableToRegister true true false 59 364 = true ∧
    eprLiableToRegister true true false 60 0 = false ∧
    eprLiableToRegister true true true 30 0 = false ∧
    eprCertificateTimely 0 10 = true ∧ eprCertificateTimely 0 11 = false ∧
    eprFailureOffence 0 2 none false = false ∧
    eprFailureOffence 0 3 none false = true ∧
    eprFailureOffence 0 3 (some 3) false = true ∧
    eprFailureOffence 0 3 (some 2) false = false ∧
    eprFailureOffence 0 3 none true = false ∧
    eprOtherS3ContraventionOffence true = true ∧
    sentenceWithinBand eprS6Band 0 .simple 500 = true ∧
    sentenceWithinBand eprS6Band 1 .simple 0 = false ∧
    eprS6PrintedSubsections.contains 2 = false := by
  decide +kernel

/-! ## 9. Merchandise Marks Act, 1889 (Act No. IV of 1889) -/

def mmS4Text : StatutoryText :=
  { act := "Merchandise Marks Act, 1889 (IV of 1889)"
    citation := "s. 4(3)"
    pdfFile := mmPdf
    pdfPage := 4
    verbatim := "(3) A trade description which denotes or implies that there are contained in any goods to which it is applied more yards, feet or inches than there are contained therein standard yards, standard feet or standard inches is a false trade description." }

/-- Section 4(3): a length description overstating the true standard length (both in the same
unit) is a false trade description; understatement is not caught by this sub-section. -/
def mmLengthDescriptionFalse (describedLength trueStandardLength : Nat) : Bool :=
  decide (trueStandardLength < describedLength)

def mmS5AText : StatutoryText :=
  { act := "Merchandise Marks Act, 1889 (IV of 1889)"
    citation := "s. 5A(1) (inserted by Ord. XIV of 1980)"
    pdfFile := mmPdf
    pdfPage := 5
    verbatim := "shall, from such date as may be appointed by the notification not being less than three months from its issue, have applied to them an indication of the country or place in which they were made or produced, or of the name and address of the manufacturer or the person for whom the goods were manufactured." }

/-- Section 5A(1): the appointed date for compulsory origin-marking must be at least three
months after the notification issues. -/
def mmOriginMarkingDateValid (issueMonth appointedMonth : Nat) : Bool :=
  atLeastAfter issueMonth appointedMonth 3

theorem mm_s4_s5A :
    mmLengthDescriptionFalse 41 40 = true ∧ mmLengthDescriptionFalse 40 40 = false ∧
    mmLengthDescriptionFalse 39 40 = false ∧
    mmOriginMarkingDateValid 0 3 = true ∧ mmOriginMarkingDateValid 0 2 = false := by
  decide +kernel

def mmS6S7Text : StatutoryText :=
  { act := "Merchandise Marks Act, 1889 (IV of 1889)"
    citation := "ss. 6, 7"
    pdfFile := mmPdf
    pdfPage := 6
    verbatim := "and unless he proves that he acted without intent to defraud, be punished with imprisonment for a term which may extend to three months or with fine which may extend to two hundred rupees, and in the case of a second or subsequent conviction with imprisonment which may extend to one year, or with fine, or with both. | be punished with imprisonment for a term which may extend to three months, or with fine which may extend to two hundred rupees, and in case of a second or subsequent conviction with imprisonment which may extend to one year, or with fine, or with both." }

/-- Sections 6–7, first conviction: `≤ 3` months **or** `≤ Rs. 200` (no "or with both"). -/
def mmFirstConvictionBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 3, minFineRs := 0, maxFineRs := some 200,
    reqKind := .eitherDescription, mode := .eitherOnly }

/-- Sections 6–7, second or subsequent conviction: `≤ 1` year, or fine with no express
ceiling, or both. -/
def mmSubsequentConvictionBand : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 1, minFineRs := 0, maxFineRs := none,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Applicable ss. 6–7 band by number of prior convictions. -/
def mmBand (priorConvictions : Nat) : SentenceBand :=
  if priorConvictions = 0 then mmFirstConvictionBand else mmSubsequentConvictionBand

/-- **Escalation and exclusivity:** a first offender may get 3 months or Rs. 200 but not both;
a repeat offender may get one year together with an uncapped fine. -/
theorem mm_s6_s7_bands :
    sentenceWithinBand (mmBand 0) 3 .simple 0 = true ∧
    sentenceWithinBand (mmBand 0) 0 .simple 200 = true ∧
    sentenceWithinBand (mmBand 0) 3 .simple 200 = false ∧
    sentenceWithinBand (mmBand 0) 0 .simple 201 = false ∧
    sentenceWithinBand (mmBand 1) 1 .rigorous 50000 = true ∧
    sentenceWithinBand (mmBand 2) 2 .rigorous 0 = false := by
  decide +kernel

def mmS9Text : StatutoryText :=
  { act := "Merchandise Marks Act, 1889 (IV of 1889)"
    citation := "s. 9(2)-(3)"
    pdfFile := mmPdf
    pdfPage := 7
    verbatim := "(2) When a forfeiture is directed on a conviction, and an appeal lies against the conviction, an appeal shall lie against the forfeiture also | (3) When a forfeiture is directed on an acquittal and the goods or things to which the direction relates are of value exceeding fifty rupees, an appeal against the forfeiture may be preferred, within thirty days from the date of the direction," }

/-- Section 9(2)–(3) (**plain statutory clock**): an appeal against a forfeiture lies with
the appeal against conviction; a forfeiture on acquittal is appealable only where the goods
exceed Rs. 50 in value and within 30 days of the direction. -/
def mmForfeitureAppealCompetent (onAcquittal convictionAppealable : Bool)
    (valueRs directionDay filingDay : Nat) : Bool :=
  if onAcquittal then decide (50 < valueRs) && withinWindow directionDay filingDay 30
  else convictionAppealable

/-- Section 9(3) with **Limitation Act, 1908 `s. 29(2)(a)` overlay**: because the Act is a
special law that does not expressly exclude Limitation Act `s. 4` or `ss. 9–18`, `s. 4`
(reopening day if Court closed on expiry) and `ss. 9–18` (e.g. `s. 12(2)` copy time) apply
via `s. 29(2)(a)`, while `s. 5` condonation is excluded by `s. 29(2)(b)` (`false`). -/
def mmForfeitureAppealCompetentWithLimitationOverlay (onAcquittal convictionAppealable : Bool)
    (valueRs directionDay filingDay additionalExcludedDays : Nat)
    (reopeningDayIfClosed : Option Nat) : Bool :=
  if onAcquittal then
    decide (50 < valueRs) &&
      withinLimitationPeriod directionDay filingDay 30 additionalExcludedDays
        reopeningDayIfClosed false
  else convictionAppealable

def mmS12S15Text : StatutoryText :=
  { act := "Merchandise Marks Act, 1889 (IV of 1889)"
    citation := "ss. 12(2), 15"
    pdfFile := mmPdf
    pdfPage := 8
    verbatim := "every such piece, and everything used for the packing or removal thereof, shall be forfeited to Government, and such person shall be punished with fine which may extend to one thousand rupees. | No such prosecution as is mentioned in the last foregoing section shall be commenced after the expiration of three years next after the commission of the offence, or one year after the first discovery thereof by the prosecutor, whichever expiration first happens" }

/-- Section 12(2): removing unstamped piece-goods — fine only, `≤ Rs. 1,000` (plus
forfeiture of the pieces and packing). -/
def mmS12Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 1000,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 15, measured in calendar months (`1 year = 12 months`): the last month for
commencing a s. 14 prosecution is the earlier of commission + 36 and first discovery + 12.
(Being a criminal-prosecution limitation rather than a suit/appeal/application, it falls
outside Limitation Act `s. 29(2)`, though General Clauses Act `s. 10` addresses closed-court
last days.) -/
def mmProsecutionDeadline (commissionMonth discoveryMonth : Nat) : Nat :=
  min (commissionMonth + 3 * 12) (discoveryMonth + 12)

/-- Section 15: a prosecution is in time iff chronological order holds
(`commissionMonth ≤ discoveryMonth ≤ commenceMonth`, rejecting prosecutions before
discovery!) and `commenceMonth` is by the s. 15 deadline. -/
def mmProsecutionTimely (commissionMonth discoveryMonth commenceMonth : Nat) : Bool :=
  decide (commissionMonth ≤ discoveryMonth) && decide (discoveryMonth ≤ commenceMonth) &&
    decide (commenceMonth ≤ mmProsecutionDeadline commissionMonth discoveryMonth)

/-- **Section 15 is an absolute three-year long-stop:** however late the discovery, no
prosecution can be commenced more than 36 months after the offence. -/
theorem mmProsecutionDeadline_longstop (c d : Nat) :
    mmProsecutionDeadline c d ≤ c + 3 * 12 ∧ mmProsecutionDeadline c d ≤ d + 12 :=
  ⟨Statutes.z_min_le_left (c + 3 * 12) (d + 12), Statutes.z_min_le_right (c + 3 * 12) (d + 12)⟩

theorem mm_forfeiture_limitation :
    mmForfeitureAppealCompetent true false 51 0 30 = true ∧
    mmForfeitureAppealCompetent true false 50 0 1 = false ∧
    mmForfeitureAppealCompetent true false 51 0 31 = false ∧
    mmForfeitureAppealCompetentWithLimitationOverlay true false 51 0 32 0 (some 32) = true ∧
    mmForfeitureAppealCompetentWithLimitationOverlay true false 51 0 33 0 (some 32) = false ∧
    mmForfeitureAppealCompetent false true 10 0 90 = true ∧
    sentenceWithinBand mmS12Band 0 .simple 1000 = true ∧
    sentenceWithinBand mmS12Band 0 .simple 1001 = false ∧
    mmProsecutionTimely 0 0 12 = true ∧ mmProsecutionTimely 0 0 13 = false ∧
    mmProsecutionTimely 0 30 36 = true ∧ mmProsecutionTimely 0 30 37 = false ∧
    mmProsecutionTimely 0 10 22 = true ∧ mmProsecutionTimely 0 10 23 = false ∧
    mmProsecutionTimely 0 10 5 = false := by
  decide +kernel

def mmS22Text : StatutoryText :=
  { act := "Merchandise Marks Act, 1889 (IV of 1889)"
    citation := "s. 22"
    pdfFile := mmPdf
    pdfPage := 10
    verbatim := "22. Punishment of abetment in Pakistan of acts done out of Pakistan. If any person, being within Pakistan, abets the commission, without Pakistan, of any Act which, if committed in | Pakistan, would, under this Act, or under any section of that part of Chapter XVIII of the Pakistan Penal Code (XLV of 1860) which relates to trade, property and other. marks, be an offence, he may be tried for such abetment in any place in Pakistan in which he may be found, and be punished therefor with the punishment to which he would be liable if he had himself committed in that place the act which he abetted." }

/-- Principal offence abetted under `s. 22`: false trade-description offences (`ss. 6–7`,
with prior-conviction escalation), unstamped piece-goods removal (`s. 12(2)`, fine-only
`≤ Rs. 1,000` plus forfeiture), or a trade/property-mark offence under Chapter XVIII of the
Pakistan Penal Code (carrying that PPC section's actual sentencing band). -/
inductive MmAbettedOffence where
  | s6OrS7FalseTradeDescription (priorConvictions : Nat)
  | s12_2UnstampedPieceGoods
  | ppcChapterXVIII (principalBand : SentenceBand)
  deriving DecidableEq, Repr

/-- Section 22: abetment within Pakistan of an act done outside Pakistan carries the **actual
sentencing band of the principal abetted offence** as if committed at the place of trial —
NOT unconditionally the `s. 6/7` recidivist band! -/
def mmAbetmentBand : MmAbettedOffence → SentenceBand
  | .s6OrS7FalseTradeDescription priorConvictions => mmBand priorConvictions
  | .s12_2UnstampedPieceGoods => mmS12Band
  | .ppcChapterXVIII principalBand => principalBand

/-- **Section 22 fidelity:** abetting `s. 12(2)` carries only the `s. 12(2)` fine-only band
(`≤ Rs. 1,000`, never imprisonment); abetting `s. 6/7` tracks the first/subsequent band;
abetting any PPC Ch. XVIII mark offence carries that principal offence's exact band. -/
theorem mm_s22_abetment_carries_principal_band (ppcBand : SentenceBand) :
    mmAbetmentBand .s12_2UnstampedPieceGoods = mmS12Band ∧
    sentenceWithinBand (mmAbetmentBand .s12_2UnstampedPieceGoods) 1 .simple 0 = false ∧
    sentenceWithinBand (mmAbetmentBand .s12_2UnstampedPieceGoods) 0 .simple 1000 = true ∧
    mmAbetmentBand (.s6OrS7FalseTradeDescription 0) = mmFirstConvictionBand ∧
    mmAbetmentBand (.s6OrS7FalseTradeDescription 1) = mmSubsequentConvictionBand ∧
    mmAbetmentBand (.ppcChapterXVIII ppcBand) = ppcBand := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 10. Ferries Act, 1878 (Act No. XVII of 1878) -/

def ferryExtentText : StatutoryText :=
  { act := "Ferries Act, 1878 (XVII of 1878)"
    citation := "s. 1 (Local extent)"
    pdfFile := ferryPdf
    pdfPage := 3
    verbatim := "Local extent. It extends only to the Punjab and the North-West Frontier Province." }

/-- Provinces for the extent rule. -/
inductive Province where
  | punjab
  | sindh
  | khyberPakhtunkhwa
  | balochistan
  | islamabadCapitalTerritory
  deriving DecidableEq, Repr

/-- Section 1: the Act extends only to the Punjab and the (then) North-West Frontier Province. -/
def ferryActExtends : Province → Bool
  | .punjab => true
  | .khyberPakhtunkhwa => true
  | _ => false

def ferryLeaseText : StatutoryText :=
  { act := "Ferries Act, 1878 (XVII of 1878)"
    citation := "ss. 8, 10, 11"
    pdfFile := ferryPdf
    pdfPage := 5
    verbatim := "The tolls of any public ferry may, from time to time be let by public auction for a term not exceeding five years with the approval of the 4 Commissioner, or by public auction, or otherwise than by public auction, for any term with the previous sanction of the | may cancel the lease of the tolls of any public ferry on the expiration of six months’ notice in writing to the lessee of its intention to cancel such lease. | The lessee of the tolls of a public ferry may surrender his lease on the expiration of one month’s notice in writing to the" }

/-- Section 8: a toll lease is lawful by public auction for `≤ 5` years with the
Commissioner's approval, or for any term (auction or otherwise) with the appropriate
Government's previous sanction. -/
def ferryLeaseLawful (publicAuction commissionerApproved governmentSanctioned : Bool)
    (termYears : Nat) : Bool :=
  governmentSanctioned || (publicAuction && commissionerApproved && decide (termYears ≤ 5))

/-- Section 10: Government cancellation takes effect on the expiry of six months' notice. -/
def ferryCancellationEffective (noticeMonth cancelMonth : Nat) : Bool :=
  atLeastAfter noticeMonth cancelMonth 6

/-- Section 11: surrender by the lessee on the expiry of one month's notice (plus the
compensation directed). -/
def ferrySurrenderEffective (noticeMonth surrenderMonth : Nat) (compensationPaid : Bool) : Bool :=
  compensationPaid && atLeastAfter noticeMonth surrenderMonth 1

theorem ferry_lease_rules :
    ferryActExtends .punjab = true ∧ ferryActExtends .sindh = false ∧
    ferryLeaseLawful true true false 5 = true ∧ ferryLeaseLawful true true false 6 = false ∧
    ferryLeaseLawful false false true 10 = true ∧
    ferryCancellationEffective 0 6 = true ∧ ferryCancellationEffective 0 5 = false ∧
    ferrySurrenderEffective 0 1 true = true ∧ ferrySurrenderEffective 0 1 false = false := by
  decide +kernel

def ferryS13Text : StatutoryText :=
  { act := "Ferries Act, 1878 (XVII of 1878)"
    citation := "s. 13 and first proviso"
    pdfFile := ferryPdf
    pdfPage := 6
    verbatim := "Except with the sanction of the Magistrate of the district or of such other officer as the appropriate Government may, from time to time, appoint in this behalf, by name or in virtue of his office, no person shall establish, maintain or work a ferry to or from any point within a distance of two miles from the limits of a public ferry: | Provided that, in the case of any specified public ferry, the | may, by notification in the official Gazette, reduce or increase the said distance of two miles to such extent as it thinks fit:" }

def ferryS13ProvisoText : StatutoryText :=
  { act := "Ferries Act, 1878 (XVII of 1878)"
    citation := "s. 13 second proviso"
    pdfFile := ferryPdf
    pdfPage := 7
    verbatim := "Provided also that nothing hereinbefore contained shall prevent persons plying between two places, one of which is without, and one within, the said limits, when the distance between such two places is not less than three miles, or apply to boats which do not ply for hire, or which the" }

/-- Section 13 (distances in yards; `1 mile = 1,760 yards`): a private ferry plying between
two endpoints at distances `endpoint1DistYards` and `endpoint2DistYards` from a public
ferry's limits (with distance `routeDistanceYards` between the two endpoints) is lawful iff:
* sanctioned by the District Magistrate or another officer appointed by the appropriate
  Government in this behalf by name or in virtue of office (`sanctioned`), OR
* the boats do not ply for hire (`notForHire`) or are expressly exempted (`exempted`), OR
* BOTH endpoints lie strictly outside the prohibited zone (2 miles = 3,520 yards unless
  varied by notification), OR
* under the second proviso, **one endpoint is inside and the other endpoint is outside** the
  zone (`e1Inside != e2Inside`) AND the distance between the two places is at least 3 miles
  (`5,280` yards). Plying between two places BOTH inside the zone (even `≥ 3` miles apart)
  is NOT protected by the second proviso! -/
def ferryPrivatePlyLawful (sanctioned notForHire exempted : Bool)
    (notifiedZoneYards : Option Nat)
    (endpoint1DistYards endpoint2DistYards routeDistanceYards : Nat) : Bool :=
  let zone := match notifiedZoneYards with
    | some z => z
    | none => 2 * 1760
  let e1Inside := decide (endpoint1DistYards ≤ zone)
  let e2Inside := decide (endpoint2DistYards ≤ zone)
  sanctioned || notForHire || exempted || (!e1Inside && !e2Inside) ||
    ((e1Inside != e2Inside) && decide (3 * 1760 ≤ routeDistanceYards))

/-- **The two-mile zone and one-inside/one-outside three-mile proviso:** both endpoints
outside (`3521, 4000`) is lawful; an endpoint at `3520` inside with the other outside at
`5280` yards route distance is protected; two endpoints BOTH inside the zone (`3000, 3000`)
even `5280` yards apart are NOT protected; a notified one-mile zone frees points at `2640`. -/
theorem ferry_two_mile_zone :
    ferryPrivatePlyLawful false false false none 3520 3520 1000 = false ∧
    ferryPrivatePlyLawful false false false none 3521 4000 1000 = true ∧
    ferryPrivatePlyLawful false false false none 100 5380 5280 = true ∧
    ferryPrivatePlyLawful false false false none 100 5379 5279 = false ∧
    ferryPrivatePlyLawful false false false none 3000 3000 5280 = false ∧
    ferryPrivatePlyLawful false false false (some 1760) 2640 3000 1000 = true ∧
    ferryPrivatePlyLawful false true false none 0 0 100 = true ∧
    ferryPrivatePlyLawful true false false none 0 0 100 = true := by
  decide +kernel

def ferryPenaltyText : StatutoryText :=
  { act := "Ferries Act, 1878 (XVII of 1878)"
    citation := "ss. 20-25"
    pdfFile := ferryPdf
    pdfPage := 8
    verbatim := "20. Tolls. The tolls charged at such ferries shall not exceed the highest rates for the time being fixed under section 15 for similar public ferries. | shall the punished with fine which may extend to fifty rupees. | shall be punished with fine which may extend to one hundred rupees. | Every person breaking any rule made under section 12 or section 19 shall be punished with imprisonment for a term which may extend to six months, or with fine which may extend to two hundred rupees, or with both. | When any lessee of the tolls of a public ferry makes default in the payment of the rent payable in respect of such tolls, or has been convicted of an offence under section 23, or, having been convicted of an offence under section 21 or section 22, is again convicted of an offence under either of those sections, the Magistrate of the district may, with the sanction of the | shall be punished with fine which may extend to fifty rupees." }

/-- Section 20: a private ferry's toll may not exceed the highest public-ferry rate for
similar ferries. -/
def ferryPrivateTollLawful (tollPaisa highestPublicRatePaisa : Nat) : Bool :=
  decide (tollPaisa ≤ highestPublicRatePaisa)

/-- Section 23 band: `≤ 6` months, or `≤ Rs. 200`, or both. -/
def ferryS23Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 6, minFineRs := 0, maxFineRs := some 200,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 24: the District Magistrate may cancel the lease, with the Commissioner's
sanction, on rent default, on any s. 23 conviction, or on a second s. 21/22 conviction. -/
def ferryLeaseCancellableS24 (commissionerSanction rentDefault : Bool)
    (s23Convictions s21or22Convictions : Nat) : Bool :=
  commissionerSanction &&
    (rentDefault || decide (1 ≤ s23Convictions) || decide (2 ≤ s21or22Convictions))

def ferryS26S28Text : StatutoryText :=
  { act := "Ferries Act, 1878 (XVII of 1878)"
    citation := "ss. 26, 28"
    pdfFile := ferryPdf
    pdfPage := 9
    verbatim := "Whoever establishes, maintains or works a ferry in contravention of the provisions of section 13 shall be punished with fine which may extend to five hundred rupees, and with a further fine which may extend to one hundred rupees for every day during which the ferry is maintained or worked in contravention of those provisions. | shall be punished with imprisonment for a term which may extend to three months, or with fine which may extend to five hundred rupees, or with both;" }

/-- Section 26: ceiling for a private ferry worked in the zone on `days` days — Rs. 500 plus
Rs. 100 for **every** day of contravention (not "after the first", contrast Tramways s. 27). -/
def ferryS26Cap (days : Nat) : Nat := continuingFineCap 500 100 days false

/-- Section 28 band: rash navigation damaging a public ferry — `≤ 3` months, `≤ Rs. 500`, or
both. -/
def ferryS28Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 3, minFineRs := 0, maxFineRs := some 500,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Offences under ss. 21, 22, 25: fine-only ceilings. -/
def ferryFineOnlyCap (section_ : Nat) : Option Nat :=
  if section_ = 21 then some 50 else if section_ = 22 then some 100
  else if section_ = 25 then some 50 else none

/-- **Ferries penalties:** a 3-day zone contravention is capped at Rs. 800 (Tramways-style
"after the first" counting would give Rs. 700); repeat ss. 21/22 convictions trigger
cancellation only with the Commissioner's sanction. -/
theorem ferry_penalties :
    ferryS26Cap 3 = 800 ∧ continuingFineCap 500 100 3 true = 700 ∧
    ferryFineOnlyCap 22 = some 100 ∧ ferryFineOnlyCap 25 = some 50 ∧
    sentenceWithinBand ferryS23Band 6 .simple 200 = true ∧
    sentenceWithinBand ferryS28Band 4 .simple 0 = false ∧
    sentenceWithinBand ferryS28Band 3 .rigorous 500 = true ∧
    ferryPrivateTollLawful 100 100 = true ∧ ferryPrivateTollLawful 101 100 = false ∧
    ferryLeaseCancellableS24 true false 0 2 = true ∧
    ferryLeaseCancellableS24 true false 0 1 = false ∧
    ferryLeaseCancellableS24 false true 1 2 = false := by
  decide +kernel

/-! ## 11. Reformatory Schools Act, 1897 (Act No. VIII of 1897) -/

def rsDefinitionText : StatutoryText :=
  { act := "Reformatory Schools Act, 1897 (VIII of 1897)"
    citation := "s. 4(a) and footnote 1"
    pdfFile := rsPdf
    pdfPage := 4
    verbatim := "“youthful offender” means any boy who has been convicted of any offence punishable with | or imprisonment and who, at the time of such conviction, was under the age of fifteen years: | In Sind the age-limit has been raised to 16: see the Bombay, Children Act, 1924 (Born. 13 of 1924). s. 4." }

/-- Section 4(a) with the printed Sind footnote: a youthful offender is a boy convicted of an
offence punishable with imprisonment who was under 15 at conviction (under 16 in Sind). -/
def rsYouthfulOffender (isBoy imprisonable inSindh : Bool) (ageAtConviction : Nat) : Bool :=
  isBoy && imprisonable && decide (ageAtConviction < (if inSindh then 16 else 15))

def rsS8Text : StatutoryText :=
  { act := "Reformatory Schools Act, 1897 (VIII of 1897)"
    citation := "s. 8(1) and footnote 5 (Sind duration amendment)"
    pdfFile := rsPdf
    pdfPage := 5
    verbatim := "that, instead of undergoing his sentence, he shall be sent to such a school, and be there detained for a period which shall be not less than 5 three or more than seven years. | This part of the section has been amended in Sind by the Bombay Children Act, 1924, (Bom. 13 of 1924), s. 4." }

/-- Section 8(1) with footnote 5: outside Sind (`inSindh = false`), the detention period
ordered must be `3–7` years; in Sind (`inSindh = true`), fn. 5 records that this part was
amended by the Bombay Children Act, 1924 (`Bom. 13 of 1924, s. 4`), so we do NOT generalize
the 3–7-year band to Sind (`none`). -/
def rsDetentionPeriodLawful (inSindh : Bool) (years : Nat) : Option Bool :=
  if inSindh then none else some (decide (3 ≤ years) && decide (years ≤ 7))

def rsS12Text : StatutoryText :=
  { act := "Reformatory Schools Act, 1897 (VIII of 1897)"
    citation := "s. 12 proviso (credit for pre-admission detention)"
    pdfFile := rsPdf
    pdfPage := 6
    verbatim := "should he be sent to a Reformatory School, then the period of detention previously undergone shall be treated as detention in a Reformatory School." }

def rsS13Text : StatutoryText :=
  { act := "Reformatory Schools Act, 1897 (VIII of 1897)"
    citation := "ss. 13(2), 14(a)-(b) & proviso"
    pdfFile := rsPdf
    pdfPage := 7
    verbatim := "(2) No person shall be detained in a Reformatory School after he has been found by the | to have attained the age of eighteen years. | 14. Discharge removal by order of Government. The Provincial Government may at any time order Discharge or any youthful offender(a) to be discharged from a Reformatory School; | Provided that the whole period of his detention in a Reformatory School shall not be increased by such removal." }

/-- Sections 8(1), 12, 13(2), 14: **maximum** remaining years in the Reformatory School for a
boy admitted at `ageAtAdmission` on an order of `orderedYears`, crediting
`creditedPreAdmissionYears` previously undergone awaiting accommodation (`s. 12` proviso):
capped by the remaining ordered period (`orderedYears - creditedPreAdmissionYears`) and by
attaining age 18 (`18 - ageAtAdmission`, once so found by the Provincial Government under
`s. 13(2)`). Actual time served may be shorter via early discharge under `s. 14(a)` or
apprenticeship under `s. 22(2)`. -/
def rsMaxYearsInSchool (ageAtAdmission orderedYears creditedPreAdmissionYears : Nat) : Nat :=
  min (orderedYears - creditedPreAdmissionYears) (18 - ageAtAdmission)

/-- **The age-18 ceiling and s. 12 credit truncate orders:** a boy admitted at 14 on a
seven-year order has at most four years in school; one admitted at 10 with 1 year credited
pre-admission detention has at most six; the 3–7-year band applies outside Sind (`none` in
Sind per fn. 5). -/
theorem rs_detention :
    rsYouthfulOffender true true false 14 = true ∧ rsYouthfulOffender true true false 15 = false ∧
    rsYouthfulOffender true true true 15 = true ∧ rsYouthfulOffender false true false 12 = false ∧
    rsDetentionPeriodLawful false 3 = some true ∧ rsDetentionPeriodLawful false 2 = some false ∧
    rsDetentionPeriodLawful false 8 = some false ∧ rsDetentionPeriodLawful true 5 = none ∧
    rsMaxYearsInSchool 14 7 0 = 4 ∧ rsMaxYearsInSchool 10 7 0 = 7 ∧
    rsMaxYearsInSchool 10 7 1 = 6 := by
  decide +kernel

/-- **Sections 12 and 13(2) in general:** maximum time in school never exceeds the remaining
ordered period (after s. 12 credit), nor pushes age past eighteen. -/
theorem rsMaxYearsInSchool_bounds (a y c : Nat) (ha : a ≤ 18) :
    rsMaxYearsInSchool a y c ≤ y - c ∧ a + rsMaxYearsInSchool a y c ≤ 18 := by
  refine ⟨Statutes.z_min_le_left (y - c) (18 - a), ?_⟩
  have h1 : rsMaxYearsInSchool a y c ≤ 18 - a := Statutes.z_min_le_right (y - c) (18 - a)
  have h2 : a + rsMaxYearsInSchool a y c ≤ a + (18 - a) := Nat.add_le_add_left h1 a
  rw [Nat.add_comm a (18 - a), Statutes.z_sub_add_cancel ha] at h2
  exact h2

def rsS17S18Text : StatutoryText :=
  { act := "Reformatory Schools Act, 1897 (VIII of 1897)"
    citation := "ss. 17(2), 18-21"
    pdfFile := rsPdf
    pdfPage := 8
    verbatim := "(2) Every Committee and every Board so appointed must consist of not less than five persons | permit any youthful offender sent to a Reformatory School, who has attained the age of fourteen years, to live under the charge of any trustworthy and respectable person named in the license, | (2) The license shall be in force for three months and no longer but may, at any time and from time to time until the expiration of the period for which the youthful offender has been directed to be detained, be renewed for three months at a time. | 19. Cancellation of license. The license shall be cancelled at the desire of the employer named in the license. | 20. Determination of license. If during the term of the license the employer named therein dies, or ceases from business or to employ labour, or the period for which the youthful offender has been directed to be detained in the Reformatory School expires, the license shall thereupon cease and determine. | 21. Cancellation of license in case of ill-treatment. If it appears to the Superintendent that the employer of license in has ill-treated the youthful offender, or has not adequately provided for his lodging and maintenance, the Superintendent may cancel the license." }

/-- Section 17(2): a Committee of Visitors or Board of Management has at least five members. -/
def rsBodySizeLawful (members : Nat) : Bool := decide (5 ≤ members)

/-- Sections 18–21: a licence to an employer of labour is in force iff:
(1) the youthful offender has attained age 14 (`14 ≤ ageYears`),
(2) the Committee sanctioned it (`committeeSanction`),
(3) at most three months have elapsed since issue or last renewal,
(4) the directed detention period has not expired (`currentMonth ≤ detentionEndMonth`),
(5) under `s. 20`, the named employer is still alive (`employerAlive`) and has not ceased
    from business or employing labour (`employerContinuesBusiness`), and
(6) the licence has not been cancelled under `s. 19` (employer's desire) or `s. 21`
    (Superintendent cancellation for ill-treatment / inadequate lodging & maintenance)
    (`!cancelledUnderSec19Or21`). -/
def rsLicenceInForce (ageYears : Nat) (committeeSanction : Bool)
    (issueOrRenewalMonth currentMonth detentionEndMonth : Nat)
    (employerAlive employerContinuesBusiness cancelledUnderSec19Or21 : Bool) : Bool :=
  decide (14 ≤ ageYears) && committeeSanction &&
    withinWindow issueOrRenewalMonth currentMonth 3 && decide (currentMonth ≤ detentionEndMonth) &&
    employerAlive && employerContinuesBusiness && !cancelledUnderSec19Or21

theorem rs_licensing :
    rsBodySizeLawful 5 = true ∧ rsBodySizeLawful 4 = false ∧
    rsLicenceInForce 14 true 0 3 24 true true false = true ∧
    rsLicenceInForce 13 true 0 1 24 true true false = false ∧
    rsLicenceInForce 15 true 0 4 24 true true false = false ∧
    rsLicenceInForce 15 false 0 1 24 true true false = false ∧
    rsLicenceInForce 16 true 24 25 24 true true false = false ∧
    rsLicenceInForce 15 true 0 1 24 false true false = false ∧
    rsLicenceInForce 15 true 0 1 24 true false false = false ∧
    rsLicenceInForce 15 true 0 1 24 true true true = false := by
  decide +kernel

def rsS23Text : StatutoryText :=
  { act := "Reformatory Schools Act, 1897 (VIII of 1897)"
    citation := "s. 23(1)-(2)"
    pdfFile := rsPdf
    pdfPage := 9
    verbatim := "shall, at least once in every month— | (2) If any member of a Committee of Visitors so appointed fails or neglects, during a period of six consecutive months, to visit the school and assist in the discharge of the duties aforesaid, he shall cease to be a member of such Committee." }

/-- Section 23(2): a visitor ceases to be a member on six consecutive months of neglect. -/
def rsVisitorCeases (consecutiveMonthsNeglected : Nat) : Bool :=
  decide (6 ≤ consecutiveMonthsNeglected)

def rsOffenceText : StatutoryText :=
  { act := "Reformatory Schools Act, 1897 (VIII of 1897)"
    citation := "ss. 27, 28"
    pdfFile := rsPdf
    pdfPage := 10
    verbatim := "and whoever abets any offence made punishable under this section, shall, on conviction before a Magistrate, be liable to imprisonment for a term not exceeding six months, or to fine not exceeding two hundred rupees, or to both. | Whoever abets an escape, or an attempt to escape on the part of a youthful offender from a Reformatory School, or from the employer of such youthful offender, shall be punishable with imprisonment for a term which may extend to six months, or with fine not exceeding two hundred rupees, or with both." }

/-- Sections 27–28: prohibited articles, unauthorised communication, and abetment of escape —
`≤ 6` months, or `≤ Rs. 200`, or both. -/
def rsOffenceBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 6, minFineRs := 0, maxFineRs := some 200,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

def rsS31Text : StatutoryText :=
  { act := "Reformatory Schools Act, 1897 (VIII of 1897)"
    citation := "s. 31(1)(b), (2), (3)"
    pdfFile := rsPdf
    pdfPage := 11
    verbatim := "to be responsible for the good behaviour of the youthful offender for any period not exceeding twelve months. | (2) For the purposes of this section the term “youthful offender” shall include a girl. | (3) The powers conferred on the Court by this section shall be exercised only by Courts empowered by or under section 8." }

/-- Section 31(1)–(3) read with s. 4(a) (including the Sind age-16 footnote): delivery to a
parent / guardian / nearest adult relative on a good-behaviour bond of at most 12 months.
"Youthful offender" includes a girl (`s. 31(2)`), follows the `s. 4(a)` age limit (`< 15`
outside Sind, `< 16` in Sind), and may be exercised ONLY by a Court empowered by or under
`s. 8` (`courtEmpoweredUnderSec8`, `s. 31(3)`; non-empowered courts must submit the
proceedings to the District Magistrate under `s. 31(4)`). -/
def rsS31BondLawful (isBoyOrGirl imprisonable inSindh courtEmpoweredUnderSec8 : Bool)
    (ageAtConviction bondMonths : Nat) : Bool :=
  isBoyOrGirl && imprisonable && courtEmpoweredUnderSec8 &&
    decide (ageAtConviction < (if inSindh then 16 else 15)) &&
    decide (bondMonths ≤ 12)

theorem rs_visitors_offences_bonds :
    rsVisitorCeases 6 = true ∧ rsVisitorCeases 5 = false ∧
    sentenceWithinBand rsOffenceBand 6 .simple 200 = true ∧
    sentenceWithinBand rsOffenceBand 7 .simple 0 = false ∧
    rsS31BondLawful true true false true 14 12 = true ∧
    rsS31BondLawful true true false true 15 12 = false ∧
    rsS31BondLawful true true true true 15 12 = true ∧
    rsS31BondLawful true true true true 16 12 = false ∧
    rsS31BondLawful true true false false 14 12 = false ∧
    rsS31BondLawful true true false true 14 13 = false := by
  decide +kernel

/-! ## 12. Lighthouse Act, 1927 (Act No. XVII of 1927) -/

def lhS7Text : StatutoryText :=
  { act := "Lighthouse Act, 1927 (XVII of 1927)"
    citation := "s. 7(1)-(2)"
    pdfFile := lhPdf
    pdfPage := 5
    verbatim := "(a) to remove or discontinue or to refrain from moving or discontinuing any lighthouse under its superintendence and management or to make or refrain from making any variation in the character or mode of use of any such lighthouse, or | (b) to erect, place or maintain, or to refrain from erecting, placing or maintaining, any lighthouse within the local limits within which the local lighthouse authority exercises its powers. | (2) A local lighthouse authority shall not erect, place, remove or discontinue any lighthouse or vary the character or mode of use of any lighthouse, unless it has given to the Federal Government at least one month's notice in writing of its intention so to do:" }

def lhS7ProvisoText : StatutoryText :=
  { act := "Lighthouse Act, 1927 (XVII of 1927)"
    citation := "s. 7(2) proviso"
    pdfFile := lhPdf
    pdfPage := 6
    verbatim := "Provided that, in cases of emergency, a local lighthouse authority may take such action as it deems necessary and shall give immediate notice of the same to the Federal Government and, so far as is possible, to all shipping approaching or in the vicinity of the lighthouse." }

/-- Section 7(1)–(2) and proviso:
* In an emergency (`emergency = true`), the local lighthouse authority may act immediately
  provided it gives immediate notice BOTH to the Federal Government (`immediateNoticeToFedGov`)
  AND, so far as possible, to all shipping approaching or in the vicinity of the lighthouse
  (`!shippingWarningPossible || immediateNoticeToShipping`).
* In a non-emergency (`emergency = false`), a change requires BOTH that no Federal Government
  direction to refrain under `s. 7(1)` prohibits it (`!prohibitedByFedDirection`) AND at least
  one month's prior written notice to the Federal Government (`atLeastAfter noticeMonth actionMonth 1`). -/
def lhLocalChangeLawful (emergency immediateNoticeToFedGov shippingWarningPossible
    immediateNoticeToShipping prohibitedByFedDirection : Bool)
    (noticeMonth actionMonth : Nat) : Bool :=
  if emergency then
    immediateNoticeToFedGov && (!shippingWarningPossible || immediateNoticeToShipping)
  else
    !prohibitedByFedDirection && atLeastAfter noticeMonth actionMonth 1

def lhS10Text : StatutoryText :=
  { act := "Lighthouse Act, 1927 (XVII of 1927)"
    citation := "s. 10(2) proviso, (3)"
    pdfFile := lhPdf
    pdfPage := 7
    verbatim := "Provided that, if light‑dues have been paid in accordance with the provisions of this Act in respect of any ship, no further dues shall become payable in respect of that ship for a period of thirty days from the date on which the dues so paid became payable. | (3) An order under sub‑section (1) imposing, abolishing or varying light‑dues shall not take effect till the expiration of thirty days from the day on which the order was notified in the" }

/-- Section 10(2) proviso: light-dues are payable on an arrival or departure unless dues paid
became payable within the preceding thirty days. Following General Clauses Act, 1897 s. 9
("from" excludes the first day), the thirty days are the days after `lastDueDay`. -/
def lhDuesPayable (lastPaidDueDay : Option Nat) (movementDay : Nat) : Bool :=
  match lastPaidDueDay with
  | none => true
  | some d => decide (d + 30 < movementDay)

/-- Section 10(3): a rate order takes effect only after thirty days from notification (day of
notification excluded). -/
def lhRateOrderInEffect (notifiedDay currentDay : Nat) : Bool := decide (notifiedDay + 30 < currentDay)

theorem lh_dues_validity :
    lhDuesPayable none 0 = true ∧ lhDuesPayable (some 0) 30 = false ∧
    lhDuesPayable (some 0) 31 = true ∧
    lhRateOrderInEffect 0 30 = false ∧ lhRateOrderInEffect 0 31 = true ∧
    lhLocalChangeLawful false false false false false 0 1 = true ∧
    lhLocalChangeLawful false false false false true 0 1 = false ∧
    lhLocalChangeLawful false false false false false 0 0 = false ∧
    lhLocalChangeLawful true true true true false 0 0 = true ∧
    lhLocalChangeLawful true true true false false 0 0 = false ∧
    lhLocalChangeLawful true true false false false 0 0 = true ∧
    lhLocalChangeLawful true false true true false 0 0 = false := by
  decide +kernel

def lhRecoveryText : StatutoryText :=
  { act := "Lighthouse Act, 1927 (XVII of 1927)"
    citation := "ss. 12(3), 13, 14"
    pdfFile := lhPdf
    pdfPage := 8
    verbatim := "be punishable with fine which may extend to one thousand rupees. | may seize the ship and the tackle, apparel and furniture belonging thereto, or any part thereof, and detain the same until the amount of the dues or expenses together with the costs of the seizure and detention, is paid. | (2) If any part of such dues, expenses or costs remains unpaid after the expiry of five days following the date of the seizure, | shall not grant the port‑clearance until the amount of all light‑dues, expenses and costs payable in respect of the ship under this Act and of any fines imposed thereunder has been paid, or until security for the payment thereof has been given to his satisfaction." }

/-- Section 12(3): refusing to produce papers or satisfy the Collector as to tonnage — fine
only, `≤ Rs. 1,000` (registered ships), besides measurement expenses. -/
def lhS12Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 1000,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 13: a seized ship may be sold only once dues remain unpaid after the expiry of
five days following the seizure (seizure day excluded). -/
def lhSaleOpen (seizureDay currentDay : Nat) (fullyPaid : Bool) : Bool :=
  !fullyPaid && decide (seizureDay + 5 < currentDay)

/-- Section 14: port-clearance is grantable only when all dues, expenses, costs and fines are
paid, OR security for their payment has been given **to the satisfaction of the clearance
officer** (`securitySatisfactoryToOfficer`; merely tendering security does not suffice). -/
def lhPortClearanceGrantable (allPaid securityGiven securitySatisfactoryToOfficer : Bool) : Bool :=
  allPaid || (securityGiven && securitySatisfactoryToOfficer)

def lhS17to19Text : StatutoryText :=
  { act := "Lighthouse Act, 1927 (XVII of 1927)"
    citation := "ss. 17(1), 18, 19"
    pdfFile := lhPdf
    pdfPage := 9
    verbatim := "be punishable with fine which may extend to five times the amount of the sum payable. | (a) any ship belonging to | or to a foreign Prince or State and not carrying cargo or passengers for freight or fares; and | (b) any ship of a tonnage of less than fifty tons; | and the Federal Government may, by notification in the official Gazette, exempt any other ships, or classes of ships or ships performing specified voyages from such payment either wholly or to such extent only as may be specified in the notification. | Where light‑dues have been paid in respect of any ship in excess of the amount payable under this Act, no claim to refund of such excess payment shall be admissible, unless it is made within six months from the date of each payment." }

/-- Section 17(1): the fine for evading light-dues, expenses or costs is capped at five times
the sum payable. -/
def lhEvasionFineCap (sumPayableRs : Nat) : Nat := 5 * sumPayableRs

/-- Notified exemption status under the closing clause of `s. 18` for the specific ship and
voyage in question: distinguishes no applicable notification (including a notification for a
different voyage), a **partial** notified reduction (e.g. 10% reduction — NOT full
exemption!), and a **whole** exemption covering this ship/class/voyage. -/
inductive LhNotifiedExemption where
  | none
  | partialForThisVoyage
  | wholeForThisVoyage
  deriving DecidableEq, Repr

/-- Section 18: ships **wholly** exempt from light-dues on the voyage — Government or
foreign-State ships not carrying cargo or passengers for freight or fares, ships under 50
tons, or ships covered by a whole notified exemption for the relevant voyage (`partial`
reductions or notifications for other voyages do NOT confer full exemption). -/
def lhShipWhollyExempt (stateOwned carriesForFreight : Bool) (tonnage : Nat)
    (notified : LhNotifiedExemption) : Bool :=
  (stateOwned && !carriesForFreight) || decide (tonnage < 50) ||
    (notified == .wholeForThisVoyage)

/-- Section 19: a refund claim for an excess payment is admissible only within six months of
that payment. -/
def lhRefundAdmissible (paymentMonth claimMonth : Nat) : Bool :=
  withinWindow paymentMonth claimMonth 6

/-- **Lighthouse dues enforcement:** sale opens on day 6 after seizure; security must be to
the clearance officer's satisfaction; a Rs. 2,000 evasion carries at most Rs. 10,000; a
49-ton ship is wholly exempt and a 50-ton ship is not; a partial notified reduction does NOT
confer whole exemption; a State ship carrying freight pays; refunds close after six months. -/
theorem lh_enforcement :
    lhSaleOpen 0 5 false = false ∧ lhSaleOpen 0 6 false = true ∧ lhSaleOpen 0 6 true = false ∧
    lhPortClearanceGrantable false true true = true ∧
    lhPortClearanceGrantable false true false = false ∧
    lhPortClearanceGrantable false false false = false ∧
    sentenceWithinBand lhS12Band 0 .simple 1000 = true ∧
    sentenceWithinBand lhS12Band 0 .simple 1001 = false ∧
    lhEvasionFineCap 2000 = 10000 ∧
    lhShipWhollyExempt false true 49 .none = true ∧
    lhShipWhollyExempt false true 50 .none = false ∧
    lhShipWhollyExempt false true 50 .partialForThisVoyage = false ∧
    lhShipWhollyExempt false true 50 .wholeForThisVoyage = true ∧
    lhShipWhollyExempt true true 500 .none = false ∧
    lhShipWhollyExempt true false 500 .none = true ∧
    lhRefundAdmissible 0 6 = true ∧ lhRefundAdmissible 0 7 = false := by
  decide +kernel

end Statutes.ColonialAndIndustrialStatutes
