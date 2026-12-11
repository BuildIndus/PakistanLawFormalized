import Statutes.Source

/-! # Federal military, defence command, and paramilitary defence statutes

Formalization of exact statutory court-martial compositions, officer quorums, service-year
prerequisites, voting supermajorities, punishment ceilings, summary-trial caps, custody and
investigation clocks, trial limitation periods and post-separation bars, review and appeal
clocks, service-chief tenure rules, and command structures across **seven core federal
military and paramilitary defence statutes**, verified directly against the official
primary-source PDFs in `src-data/pdfs/`:

1. **Pakistan Army Act, 1952 (XXXIX of 1952)** (updated through Act LXII of 2023, Act XXXIII
   of 2024, and Act XXXIII of 2025) — COAS concurrently CDF 5-year tenure, 5-year
   reappointment/extension, and retirement-age exemption (ss. 8A–8C); Commander of the
   National Strategic Command 3-year tenure, 3-year reappointment/extension, and retirement-age
   exemption (ss. 8D–8F); abolition of CJCSC w.e.f. 27 November 2025 (s. 8G); minimum age 18
   and citizenship/non-dual-national rule (s. 10); 3-month deemed enrolment (s. 13); compulsory
   retention up to age 60 (s. 18 proviso); 2-year / 5-year post-service political-activity ban
   (s. 26B) and 5-year conflict-of-interest ban with Rs. 500,000 fine cap (s. 55A); 28-day
   summary minor punishment ceiling barred for NCO and above (s. 23(2)); general punishment
   scale (25-year imprisonment, 100-stripe whipping, 6-month total detention, 3-month
   active-service pay forfeiture, s. 60); custody clocks (24-hour charge account s. 51(2),
   48-hour investigation excluding public holidays s. 74, 8-day special delay report s. 75,
   30-day absence inquiry s. 78); four court-martial kinds (GCM, DCM, FGCM, SCM, s. 80),
   exact compositions and caps (ss. 84–89, 97–101, 127); 3-year trial limitation, 3-year
   exemplary-service bar, and 6-month post-separation bar with the s. 59 civil-offence
   asymmetry (ss. 91–92); challenges (≥ 1/2, s. 104(3)) and voting rules (absolute majority,
   equality in favour of accused, ≥ 2/3 GCM death, unanimous FGCM death, s. 105); once-only
   revision quorum (s. 126); Court of Appeals for Hadd (60 days, s. 133A) and other cases
   (40 days from earlier of announcement or promulgation, Brigadier/Major General presiding
   tiers, enhancement power, s. 133B); 3-month military-custody proviso and active-service
   field-confinement proviso (s. 136); and 4-month suspended-sentence review / 3-month
   fresh-sentence activation (ss. 149–150).
2. **Pakistan Air Force Act, 1953 (VI of 1953)** (updated through Act XXXIV of 2024 and
   Act XXXIV of 2025) — CAS 5-year tenure, 5-year reappointment/extension, retirement-age
   exemption, omission of ss. 10D–10F, and dangling CJCSC cross-references in s. 4(xa) and
   s. 18 second proviso; 3-month deemed enrolment (s. 15); punishment scale with 2-year
   (24-month) detention ceiling (s. 73) and a 1/2 monthly cap on ONLY the deduction classes
   enumerated in s. 94 (ss. 90(d)–(g), (i) and 91(e), (g)–(i); not e.g. absence without leave
   under ss. 90(a)/91(a); disapplied on a sentence of dismissal); airmen summary
   punishments with the internal 45-day single detention vs 42-day conjoint arithmetic
   inversion (ss. 82, 84); officer/WO summary punishments below Wing Commander (s. 86) and
   the printed "Chief of the Army Staff" anomaly in s. 89(b); 48-hour charge account
   (s. 50(b)), 48-hour investigation excluding Sundays and public holidays (s. 102(3)), 8-day
   delay report (s. 103), 30-day absence board (s. 106); three court-martial kinds (no SCM,
   s. 108), compositions, Judge Advocate illness dissolution, senior member as President,
   DCM 2-year/40-stripe caps, and 2/3 GCM / unanimous FGCM death rules (ss. 113–118, 126,
   128, 130); 3-year limitation (excluding enemy territory) and 6-month post-separation bar
   with s. 71 civil-offence asymmetry (ss. 120–121); 60-day Hadd appeal (s. 162A) vs 30-day
   promulgation-triggered non-Hadd appeal with guilty-plea bar and no enhancement power
   (s. 162B); 3-month Air Force custody proviso and active-service field-confinement proviso
   (s. 165); and 4-month / 3-month suspension rules (ss. 185–186).
3. **Pakistan Navy Ordinance, 1961 (XXXV of 1961)** (updated through Act XXXV of 2024 and
   Act XXXV of 2025) — CNS 5-year tenure, 5-year reappointment/extension, retirement-age
   exemption, omission of ss. 14D–14F, and dangling CJCSC cross-references in s. 4(iva) and
   s. 15 second proviso; 3-month deemed enrolment (s. 13) and 5% branch-strength release bar
   (s. 18); short imprisonment (≤ 2 years), 6-month detention cap, and a 1/2 monthly cap on
   all deductions other than those under s. 82(a)–(b), with no dismissal carve-out (ss. 4,
   81(4), 82–83); 48-hour charge account (s. 60(b)), 48-hour close-arrest production
   excluding journey time (s. 90(2)), and 8-day close-arrest report to CNS (s. 90(3)); four
   naval tribunals (GCM, DCM, SGCM, CO/other summary, s. 95); bounded court-martial sizes
   (GCM 5–9, DCM 3–7, SGCM 3–5), uniform ≥ 3-year commission and ≥ Lieutenant floors,
   anti-single-ship and at-most-1-junior-officer rules, President/JA dissolution (ss. 96–101);
   DCM trial of officers ≤ Lieutenant (1-year seniority cap) and CPO/sailor (2-year short
   imprisonment, s. 97(2)); CO summary trial 3-month cap (s. 102) and CNS summary trial of
   ≤ Lieutenant 6-month seniority cap (s. 103); symmetric 3-year / 6-month limitation carve-outs
   including espionage (ss. 105–106); 2/3 GCM / unanimous SGCM death voting (s. 111);
   once-only revision (s. 133); Court of Appeals with no printed day-count and mandatory
   pre-prejudice hearing (s. 138A); 3-month naval custody proviso and active-service
   confinement proviso (s. 143); and 4-month / 3-month suspension rules (ss. 160–161).
4. **Defense Forces of Pakistan Act, 2026 (Act XLVII of 2026)** — retrospective commencement
   and savings backdated to 13 November 2025 (ss. 1(2), 8); overriding effect and the printed
   `"Pakistan Navy Ordinance, 1967"` citation typo (s. 2); Defense Forces Headquarters and
   CDF operational command/control and principal military advisor role (s. 3); CDF
   service-administration and retirement-relaxation power excluding Article 243 appointees
   (s. 4(2)); rule-making, instructions, and sunset-free Presidential removal of difficulties
   (ss. 5–7).
5. **Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)** (read with P.O. No. 19
   of 1972) — Federal vesting override (P.O. 19/1972 Art. 2) and CSA 1973 override (s. 1(3));
   6-month deemed membership (s. 2(g) proviso); s. 13 offence caps (14 years RI / 7 years RI /
   Rs. 500 property threshold, plus marginal-heading mismatch) and s. 14 cap (1 year / 3
   months' pay); departmental punishment ladder (DG 2 years RI, Commandant 1 year, delegate
   30 days RI, petty summary 7 days, s. 15); 3-month suit limitation with ≥ 1-month prior
   written notice (s. 15B(3)); 90-day deemed dismissal (s. 16); 10-mile border prosecution
   sanction zone (s. 19); First Class Magistrate powers, 6-month summary magisterial trial cap
   (lower than departmental caps!), and 30-day appeal to DG (s. 20); 2-month discharge notice
   (First Schedule) and 3-year deputation term (Second Schedule).
6. **Frontier Corps Ordinance, 1959 (XXVI of 1959)** — immediate deemed membership from
   enrolment (s. 2(g) proviso); 27 listed units in First Schedule (14 NWFP + 13 Baluchistan);
   more heinous offences (death/14 yrs for mutiny, life/≥ 7/≤ 14 yrs/3 months' pay fine, death
   beyond Pakistan proviso, s. 8(1)); 3-officer summary capital tribunal (Political Officer +
   2 appointed officers; ≥ 1 sitting officer must concur in the Political Officer's GUILTY
   finding, while whether death should be passed and carried out by shooting forthwith is the
   Political Officer's decision, s. 8(2)–(4)); less heinous offences (1 year / 3 months' pay,
   s. 9); summary punishments (IG 2 years RI, Commandant 1 year, un-capped Commandant
   delegation, s. 10); discretionary dismissal and quarter-guard confinement of non-dismissed
   members with NO printed term limit (s. 11(1)–(2)); the standalone 1-month Court-directed
   FC-custody proviso and the active-service field-confinement proviso (s. 18(2) — a proviso
   threshold, not a ceiling on FC service custody); 3-month suit limitation with ≥ 1-month
   notice (s. 16(3)); custody clocks (junior arrest for mutiny/murder only, 48 hours excluding
   public holidays, 8-day IG report, s. 23); and 3-month discharge notice subject to 1/10
   vacancy cap (Second Schedule).
7. **Pakistan Coast Guards Act, 1973 (XVIII of 1973)** — subjection to Pakistan Army Act,
   1952 and DG vested with GCM-convening powers (s. 8); 90-day deemed dismissal (s. 9);
   standalone place-of-imprisonment rule for terms ≤ 1 month (prison if dismissed, quarterguard
   if not, s. 11 — not a ceiling on service custody, since s. 8 applies the Army Act and with
   it the s. 136 3-month military-custody proviso); 30-day appeal to higher officer and
   30-day revision from DG to Federal Government (s. 13); Army operational placement preserving
   Coast Guards Act subjection (s. 16); and 3-month discharge notice subject to 1/10 vacancy
   cap (Second Schedule).

Every formalized rule sits immediately below its verbatim `StatutoryText`. Every public theorem
is kernel-checked with zero axioms. -/

namespace Statutes.MilitaryAndDefence

private def armyPdf : String :=
  "pdfs/administrator5a436c410d7fc88fc27dae7b864c6f63-bdd63e47b8c5.pdf"

private def pafPdf : String :=
  "pdfs/administrator973bdfd1c7fcfb826b64bcfbb18894eb-11edc4032404.pdf"

private def navyPdf : String :=
  "pdfs/administratore88935957ac2a06680301db2f6179d9f-4d3fca2f572d.pdf"

private def dfPdf : String :=
  "pdfs/administrator2b924ab2dc373198b63926dc7f889215-16fb718f2a64.pdf"

private def rangersPdf : String :=
  "pdfs/administrator6d62130e00f3a1f4ac4d664bed390292-b1b0366ff424.pdf"

private def fcPdf : String :=
  "pdfs/administrator13634dcdfceb08ae1d073e1cada63431-3e76d2bc2ba8.pdf"

private def cgPdf : String :=
  "pdfs/administrator9eb9167a64e55d690c7b0334cf1a9502-af75b3192c40.pdf"

/-! ## 0. Shared constructive helpers, clocks, and voting predicates -/

/-- A simple calendar date `(year, month, day)`. -/
structure CalendarDate where
  year  : Nat
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr

/-- Years to months. -/
def yearsToMonths (y : Nat) : Nat := 12 * y

/-- A step taken on `action` is within `window` units (days, hours, or months) of a trigger on
`trigger`, enforcing the chronological lower bound `trigger ≤ action`. -/
def withinWindow (window trigger action : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + window)

/-- Exact integer test for an **absolute majority** (`votesFor > total / 2`, equivalently
`2 * votesFor > total`, i.e., `total < 2 * votesFor`). The guard `votesFor ≤ total` rejects
impossible inputs in which more votes are cast than there are members entitled to vote. -/
def isAbsoluteMajority (votesFor total : Nat) : Bool :=
  decide (0 < total) && decide (votesFor ≤ total) && decide (total < 2 * votesFor)

/-- Exact integer test for **one-half or more** (`2 * votesFor ≥ total`), used across all
three defence services for allowing an accused's challenge/objection to a court-martial member.
The guard `votesFor ≤ total` rejects impossible inputs (more votes than voting officers). -/
def isAtLeastHalf (votesFor total : Nat) : Bool :=
  decide (0 < total) && decide (votesFor ≤ total) && decide (total ≤ 2 * votesFor)

/-- Exact integer test for **at least two-thirds** (`3 * votesFor ≥ 2 * total`), used across
all three defence services for a death sentence by a General Court-Martial. The guard
`votesFor ≤ total` rejects impossible inputs (e.g. `10` concurring votes on a `5`-member
court). -/
def isAtLeastTwoThirds (votesFor total : Nat) : Bool :=
  decide (0 < total) && decide (votesFor ≤ total) && decide (2 * total ≤ 3 * votesFor)

/-- Exact integer test for **unanimous concurrence** (`votesFor = total` with `0 < total`),
used for a death sentence by a Field General / Summary General Court-Martial. The equality
itself already excludes `votesFor > total`. -/
def isUnanimous (votesFor total : Nat) : Bool :=
  decide (0 < total) && decide (votesFor = total)

private theorem z_and_eq_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem z_and_eq_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem z_of_decide_eq_true {p : Prop} [Decidable p] (h : decide p = true) : p := by
  by_cases hp : p
  · exact hp
  · rw [decide_eq_false hp] at h
    exact Bool.noConfusion h

/-- Constructive zero-axiom helper: `withinWindow` fails strictly before trigger. -/
theorem withinWindow_before_trigger (window trigger action : Nat) (h : action < trigger) :
    withinWindow window trigger action = false := by
  dsimp only [withinWindow]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

/-- Constructive zero-axiom helper: `withinWindow` succeeds on the exact last unit. -/
theorem withinWindow_on_deadline (window trigger : Nat) :
    withinWindow window trigger (trigger + window) = true := by
  dsimp only [withinWindow]
  rw [decide_eq_true (Nat.le_add_right trigger window), decide_eq_true (Nat.le_refl _)]
  rfl

/-- Constructive zero-axiom helper: `withinWindow` fails one unit past the deadline. -/
theorem withinWindow_after_deadline (window trigger : Nat) :
    withinWindow window trigger (trigger + window + 1) = false := by
  dsimp only [withinWindow]
  rw [decide_eq_false (Nat.not_succ_le_self (trigger + window))]
  exact Bool.and_false _

/-- Exact equality of votes (`2 * votesFor = total`) fails an absolute majority (so on finding
or sentence it resolves in favour of the accused), yet suffices for an accused's challenge
(`≥ 1/2`). -/
theorem tie_fails_majority_but_allows_challenge (half : Nat) (h : 0 < half) :
    isAbsoluteMajority half (2 * half) = false ∧
    isAtLeastHalf half (2 * half) = true := by
  dsimp only [isAbsoluteMajority, isAtLeastHalf]
  have h2 : 0 < 2 * half := by
    cases half with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => exact Nat.zero_lt_succ _
  have hle : half ≤ 2 * half := by
    have h12 : 1 * half ≤ 2 * half := Nat.mul_le_mul_right half (Nat.le_succ 1)
    rw [Nat.one_mul] at h12
    exact h12
  rw [decide_eq_true h2, decide_eq_true hle, decide_eq_false (Nat.lt_irrefl (2 * half)),
      decide_eq_true (Nat.le_refl (2 * half))]
  exact ⟨rfl, rfl⟩

/-- Unanimity always implies at least two-thirds, for EVERY vote count and panel size (the
hypothesis itself forces `0 < total` and `votesFor = total`). -/
theorem unanimous_implies_twoThirds (votesFor total : Nat)
    (h : isUnanimous votesFor total = true) : isAtLeastTwoThirds votesFor total = true := by
  dsimp only [isUnanimous] at h
  have hpos : 0 < total := z_of_decide_eq_true (z_and_eq_true_left h)
  have heq : votesFor = total := z_of_decide_eq_true (z_and_eq_true_right h)
  dsimp only [isAtLeastTwoThirds]
  have hle : 2 * total ≤ 3 * votesFor := by
    rw [heq]
    exact Nat.mul_le_mul_right total (Nat.le_succ 2)
  rw [decide_eq_true hpos, decide_eq_true (Nat.le_of_eq heq), decide_eq_true hle]
  rfl

/-- **No voting predicate accepts more votes than members:** whenever `total < votesFor`
(an impossible tally such as `10` votes on a `5`-member court), the absolute-majority,
one-half, two-thirds, and unanimity tests ALL fail. -/
theorem voting_predicates_reject_impossible_tallies (votesFor total : Nat)
    (h : total < votesFor) :
    isAbsoluteMajority votesFor total = false ∧
    isAtLeastHalf votesFor total = false ∧
    isAtLeastTwoThirds votesFor total = false ∧
    isUnanimous votesFor total = false := by
  dsimp only [isAbsoluteMajority, isAtLeastHalf, isAtLeastTwoThirds, isUnanimous]
  rw [decide_eq_false (Nat.not_le_of_gt h), decide_eq_false (Nat.ne_of_gt h)]
  cases decide (0 < total) <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 1. Pakistan Army Act, 1952 (XXXIX of 1952) -/

/-! ### 1.1 Command tenures, retirement exemptions, and CJCSC abolition (Chapter 1A) -/

def armyS8ACoasCdfText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 8A(1), proviso & Explanations I–II (subs. Act XXXIII of 2024; Act XXXIII of 2025)"
    pdfFile := armyPdf
    pdfPage := 16
    verbatim := "8A. Appointment of the Chief of the Army Staff concurrently the Chief of the Defense Forces.__ (1) The President shall, on the advice of the Prime Minister, appoint a General as the Chief of the Army Staff concurrently the Chief of the Defense Forces, for a tenure of five (05) years : | Provided that for the first appointment of the Chief of the Army Staff concurrently the Chief of the Defense Forces under paragraph (a) of clause (4) of Article 243 of the Constitution of Islamic Republic of Pakistan, the tenure under this section shall commence from the date of notification of the said office. | Explanation I.__ On issuance of notification of the first appointment of the Chief of the Army Staff concurrently the Chief of the Defense Forces under this sub-section, the existing tenure of the incumbent Chief of the Army Staff shall be deemed to have recommenced from the date of such notification. | Explanation II.__ The provisions of sub-section shall mutatis mutandis apply where a General is promoted as a Field Marshal." }

/-- s. 8A(1): initial statutory tenure of the COAS concurrently CDF (5 years). The PDF prints
the words `five (05)` as a substitution made by Act XXXIII of 2024 (footnote 8, p. 16); it does
not print the figure they replaced. -/
def armyCoasCdfTenureYears : Nat := 5

def armyS8BReappointText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 8B(1) (subs. Act XXXIII of 2024; Act XXXIII of 2025)"
    pdfFile := armyPdf
    pdfPage := 17
    verbatim := "8B. Reappointment and/or extension of the Chief of the Army Staff concurrently the Chief of the Defense Forces.— (1) Notwithstanding anything contained in this Act or any other law for the time being in force, the President, on the advice of the Prime Minister, may reappoint the Chief of the Army Staff concurrently the Chief of the Defense Forces for additional tenure of five (05) years, *, and/or extend the tenure(s) of the Chief of the Army Staff concurrently the Chief of the Defense Forces up to five (05) years, on such terms and conditions, as may be determined by the President, on the advice of the Prime Minister, in the national security interest or exigencies, from time to time ;" }

/-- s. 8B(1): additional reappointment tenure and maximum extension ceiling for COAS/CDF. -/
def armyCoasCdfReappointmentYears : Nat := 5
def armyCoasCdfMaxExtensionYears : Nat := 5

def armyS8CRetirementText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 8C (subs. Act XXXIII of 2024; Act XXXIII of 2025)"
    pdfFile := armyPdf
    pdfPage := 17
    verbatim := "8C. Retirement age and service limits of the Chief of the Army Staff concurrently the Chief of the Defense Forces.— The retirement age and service limits prescribed for a General, under the Rules and Regulations made under this Act, shall not be applicable to the Chief of the Army Staff concurrently the Chief of the Defense Forces, during his tenure of appointment, re-appointment, and/or extension. Throughout such tenure, the Chief of the Army Staff concurrently the Chief of the Defense Forces shall continue to serve as a General in the Pakistan Army ;" }

/-- s. 8C: ordinary retirement age and service limits of a General do not apply to the COAS/CDF
during tenure of appointment, reappointment, or extension. -/
def armyCoasCdfGeneralLimitsApply (inTenure : Bool) : Bool := !inTenure

def armyS8DTo8FCnscText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Sections 8D(1), 8E(1), and 8F (ins. Act XXXIII of 2025)"
    pdfFile := armyPdf
    pdfPage := 17
    verbatim := "8D. Appointment of the Commander of the National Strategic Command.__ (1) The Prime Minister may, on the recommendation of the Chief of the Army Staff concurrently the Chief of the Defense Forces, appoint the Commander of the National Strategic Command, from amongst Generals in the Pakistan Army, for a tenure of three (03) years. | 8E. Reappointment and/or extension of the Commander of the National Strategic Command.__ (1) Notwithstanding anything contained in this Act or any other law for the time being in force, the Prime Minister may, on the recommendation of the Chief of the Army Staff concurrently the Chief of the Defense Forces, reappoint the Commander of the National Strategic Command for additional tenure of three (03) years and/or extend the tenure(s) of the Commander of the National Strategic Command up to three (03) years, on such terms and conditions, as may be determined by the Prime Minister, in the national security interest or exigencies, from time to time. | 8F. Retirement age, service limits of the Commander of the National Strategic Command.__ The retirement age, service limits and removal prescribed for a General, under this Act and the rules and regulations made hereunder, shall not be applicable to the Commander of the National Strategic Command, during his tenure of appointment, reappointment, or extension." }

/-- ss. 8D–8E: initial tenure, additional reappointment tenure, and max extension ceiling of the
Commander of the National Strategic Command (3 years each). -/
def armyCnscTenureYears : Nat := 3
def armyCnscReappointmentYears : Nat := 3
def armyCnscMaxExtensionYears : Nat := 3

def armyS8GAbolishCjcscText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 8G (ins. Act XXXIII of 2025)"
    pdfFile := armyPdf
    pdfPage := 18
    verbatim := "8G. Abolishment of the Office of the Chairman, Joint Chiefs of Staff Committee.__ Notwithstanding anything contained in this Act, the office of the Chairman, Joint Chiefs of Staff Committee shall stand abolished with effect from the twenty-seventh day of November two thousand and twenty-five." }

/-- s. 8G: statutory abolition date of the office of the Chairman, Joint Chiefs of Staff
Committee (27 November 2025). -/
def armyCjcscAbolitionDate : CalendarDate := { year := 2025, month := 11, day := 27 }

/-- **Army Chapter 1A tenure hierarchy:** COAS/CDF holds a 5-year base tenure (with 5-year
reappointment and/or extension), strictly longer than the 3-year tenure of the Commander of
the National Strategic Command; General retirement/service limits are suspended during tenure. -/
theorem army_chapter1a_tenures :
    armyCnscTenureYears = 3 ∧
    armyCoasCdfTenureYears = 5 ∧
    armyCnscTenureYears < armyCoasCdfTenureYears ∧
    armyCoasCdfReappointmentYears = armyCoasCdfMaxExtensionYears ∧
    armyCnscReappointmentYears = armyCnscMaxExtensionYears ∧
    armyCoasCdfGeneralLimitsApply true = false ∧
    armyCjcscAbolitionDate = { year := 2025, month := 11, day := 27 } := by
  decide +kernel

/-! ### 1.2 Commissioning age, deemed enrolment, compulsory retention, and post-service bans -/

def armyS10EligibilityText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 10 (subs. Act LXII of 2023)"
    pdfFile := armyPdf
    pdfPage := 18
    verbatim := "10. Ineligibility for commissioning or attestation.__ A person who is not a citizen of Pakistan or a dual national or under the age of eighteen years shall not be granted commission or attestation in the Pakistan Army." }

def armyMinCommissionAgeYears : Nat := 18

/-- s. 10: eligibility gate for commission or attestation in the Pakistan Army. -/
def armyEligibleForCommissionOrAttestation
    (isPakistaniCitizen isDualNational : Bool) (ageYears : Nat) : Bool :=
  isPakistaniCitizen && !isDualNational && decide (armyMinCommissionAgeYears ≤ ageYears)

/-- s. 10: a non-citizen, a dual national, or a person aged 17 is barred; a sole Pakistani
citizen aged 18 is eligible. -/
theorem army_s10_commission_eligibility :
    armyEligibleForCommissionOrAttestation false false 25 = false ∧
    armyEligibleForCommissionOrAttestation true true 25 = false ∧
    armyEligibleForCommissionOrAttestation true false 17 = false ∧
    armyEligibleForCommissionOrAttestation true false 18 = true := by
  decide +kernel

def armyS13DeemedEnrolmentText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 13"
    pdfFile := armyPdf
    pdfPage := 18
    verbatim := "13. Presumption of validity of enrolment in certain cases. Every person who has for the space of three months been in receipt of military pay as a person enrolled under this Act and been borne on the rolls of any corps or unit of the Pakistan Army shall be deemed to have been duly enrolled and shall not be entitled to claim his discharge on the ground of any irregularity or illegality in his enrolment or on any other ground whatsoever," }

/-- s. 13: months of pay receipt and roll-bearing that establish deemed due enrolment. -/
def armyDeemedEnrolmentMonths : Nat := 3

def armyS18RetentionText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 18, proviso (subs. Act LXII of 2023; Act XXXIII of 2025)"
    pdfFile := armyPdf
    pdfPage := 19
    verbatim := "Provided that owing to exigencies, extraordinary circumstances, or if war is imminent or existing, the Federal Government may retain compulsorily in service upto sixty years of age any person with the recommendations of the Chief of the Army Staff concurrently the Chief of the Defense Forces and as prescribed in this Act or the rules, regulations or instructions made and issued thereunder." }

/-- s. 18 proviso: maximum compulsory retention age (60 years). -/
def armyCompulsoryRetentionMaxAgeYears : Nat := 60

def armyCanCompulsorilyRetain (exigencyOrWar hasCoasRec : Bool) (ageYears : Nat) : Bool :=
  exigencyOrWar && hasCoasRec && decide (ageYears ≤ armyCompulsoryRetentionMaxAgeYears)

theorem army_s18_compulsory_retention_boundary :
    armyCanCompulsorilyRetain true true 60 = true ∧
    armyCanCompulsorilyRetain true true 61 = false ∧
    armyCanCompulsorilyRetain true false 55 = false ∧
    armyCanCompulsorilyRetain false true 55 = false := by
  decide +kernel

def armyS26BPoliticalActivityText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 26B(1)–(3) (ins. Act LXII of 2023)"
    pdfFile := armyPdf
    pdfPage := 23
    verbatim := "26B. Political activity.— (1) Any person, who is or has been subject to this Act, shall not engage in political activity of any kind within a period of two years from the date of his retirement, release, resignation, discharge, removal or dismissal from the service. | (2) A person, who is or has been subject to this Act and has remained posted, employed, seconded, tasked or otherwise attached on sensitive duties, as prescribed under this Act, shall not take part in political activity of any kind, during a period of five years from the date of his retirement, release, resignation, discharge, removal or dismissal from the service. | (3) Whoever violates sub-sections (1) or (2) of this section shall, on conviction by the court constituted under this Act, be punished with rigorous imprisonment for a term, which may extend to two years." }

def armyPoliticalBanStandardYears : Nat := 2
def armyPoliticalBanSensitiveYears : Nat := 5
def armyPoliticalBanMaxImprisonmentYears : Nat := 2

/-- s. 26B: post-service political-activity cooling-off period in years. -/
def armyPoliticalCoolingOffYears (sensitiveDuties : Bool) : Nat :=
  if sensitiveDuties then armyPoliticalBanSensitiveYears else armyPoliticalBanStandardYears

def armyS55AConflictText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 55A(1), opening words (ins. Act LXII of 2023; Act XXXIII of 2025)"
    pdfFile := armyPdf
    pdfPage := 31
    verbatim := "55A. Conflict of interest.— (1) A personnel who is or has been subject to this Act during the preceding five years, shall not directly or indirectly enter into employment, consultation or other" }

def armyS55AConflictPenaltyText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 55A(1) proviso & (2)"
    pdfFile := armyPdf
    pdfPage := 32
    verbatim := "Provided that sub-section (1) shall not apply to any such employment, consultation or engagement, made after seeking prior approval from the Chief of the Army Staff concurrently the Chief of the Defense Forces, or any officer duly empowered by him, in the manner prescribed. | (2) Any person who contravenes the provision of sub-section (1) shall be guilty of an offence under this Act and may be punished with imprisonment for a term which may extend to two years or with fine not exceeding five hundred thousand rupees or with both." }

def armyConflictOfInterestYears : Nat := 5
def armyConflictMaxImprisonmentYears : Nat := 2
def armyConflictMaxFineRupees : Nat := 500000

/-- ss. 26B & 55A: sensitive-duty political cooling-off and conflict-of-interest cooling-off
both last 5 years (strictly exceeding the 2-year standard political cooling-off). -/
theorem army_post_service_cooling_off_rules :
    armyPoliticalCoolingOffYears false = 2 ∧
    armyPoliticalCoolingOffYears true = 5 ∧
    armyConflictOfInterestYears = 5 ∧
    armyPoliticalCoolingOffYears false < armyPoliticalCoolingOffYears true ∧
    armyConflictMaxFineRupees = 500000 := by
  decide +kernel

/-! ### 1.3 Summary minor punishments (s. 23) and general punishment scale (s. 60) -/

def armyS23MinorPunishmentsText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 23(2), provisos (a)–(b)"
    pdfFile := armyPdf
    pdfPage := 21
    verbatim := "(2) Detention, or rigorous imprisonment in military custody, and, in the case of persons subject to this Act on active service, any prescribed field punishment may be specified as minor punishments: | Provided that__ | (a) the term of such detention, rigorous imprisonment or field punishment shall not exceed twenty-eight days, and | (b) such detention, rigorous imprisonment or field punishment shall not be awarded to any person who is of or above the rank of non-commissioned officer, or who, when he committed the offence in respect of which it is awarded, was of or above such rank." }

/-- s. 23(2)(a): 28-day ceiling for summary detention, rigorous imprisonment in military
custody, or field punishment without court-martial. -/
def armyMinorPunishmentMaxDays : Nat := 28

/-- Army rank classes relevant to summary punishment and court-martial jurisdiction. -/
inductive ArmyRankClass where
  | belowNco
  | nco
  | warrantOfficer
  | jco
  | officer
  deriving DecidableEq, Repr

def ArmyRankClass.isNcoOrAbove : ArmyRankClass → Bool
  | .belowNco => false
  | _ => true

def ArmyRankClass.isOfficerJcoOrWo : ArmyRankClass → Bool
  | .officer | .jco | .warrantOfficer => true
  | _ => false

/-- s. 23(2): whether custodial/field minor punishment of `days` days may be awarded without
court-martial. Proviso (b) bars the award if the person was of or above NCO rank EITHER at
the time of award OR at the time of committing the offence, and field punishment requires
active service. -/
def armyMinorCustodialLawful
    (rankAtAward rankAtOffence : ArmyRankClass) (isFieldPunishment onActiveService : Bool)
    (days : Nat) : Bool :=
  !rankAtAward.isNcoOrAbove &&
  !rankAtOffence.isNcoOrAbove &&
  (!isFieldPunishment || onActiveService) &&
  decide (days ≤ armyMinorPunishmentMaxDays)

/-- s. 23(2): 28 days is the exact ceiling; 29 days fails; prior NCO rank at offence bars the
award even after subsequent reduction below NCO; field punishment requires active service. -/
theorem army_s23_minor_punishment_gates :
    armyMinorCustodialLawful .belowNco .belowNco false false 28 = true ∧
    armyMinorCustodialLawful .belowNco .belowNco false false 29 = false ∧
    armyMinorCustodialLawful .belowNco .nco false false 7 = false ∧
    armyMinorCustodialLawful .nco .belowNco false false 7 = false ∧
    armyMinorCustodialLawful .belowNco .belowNco true false 14 = false ∧
    armyMinorCustodialLawful .belowNco .belowNco true true 28 = true := by
  decide +kernel

def armyS60ScaleText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 60(c), (cc), (e), and (j)(iv)"
    pdfFile := armyPdf
    pdfPage := 35
    verbatim := "imprisonment for any term not exceeding Twenty-five years; | (cc) whipping not exceeding one hundred stripes;; | (e) in the case of persons other than officers, junior commissioned officers or warrant officers, detention for a period not exceeding six months; | (iv) for an offence committed on active service, forfeiture of pay and allowances for a period commencing on the day of the sentence and not exceeding three months ;" }

def armyS60Proviso3Text : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 60, provisos (3)–(4)"
    pdfFile := armyPdf
    pdfPage := 36
    verbatim := "(3) an offender under this Act shall not be subject to detention for more than six months whether under one or more sentences ; and | (4) a person shall not be sentenced to stoning to death, amputation of hand, foot or both, whipping or simple imprisonment except in respect of an offence of which he is convicted under an Islamic law." }

def armyMaxTermImprisonmentYears : Nat := 25
def armyMaxWhippingStripes : Nat := 100
def armyMaxDetentionMonths : Nat := 6
def armyMaxActivePayForfeitureMonths : Nat := 3

/-- s. 60(e) & proviso (3): detention is barred for officers, JCOs, and WOs, and cumulative
detention across one or more sentences cannot exceed 6 months. -/
def armyDetentionLawful (rank : ArmyRankClass) (totalDetentionMonths : Nat) : Bool :=
  !rank.isOfficerJcoOrWo && decide (totalDetentionMonths ≤ armyMaxDetentionMonths)

theorem army_s60_detention_and_ceilings :
    armyMaxTermImprisonmentYears = 25 ∧
    armyMaxWhippingStripes = 100 ∧
    armyMaxDetentionMonths = 6 ∧
    armyMaxActivePayForfeitureMonths = 3 ∧
    armyDetentionLawful .nco 6 = true ∧
    armyDetentionLawful .nco 7 = false ∧
    armyDetentionLawful .warrantOfficer 1 = false := by
  decide +kernel

/-! ### 1.4 Arrest, custody, delay-report, and absence-inquiry clocks (ss. 51, 74, 75, 78) -/

def armyS51ChargeAccountText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 51(2)"
    pdfFile := armyPdf
    pdfPage := 31
    verbatim := "(2) having committed a person to custody, fails without reasonable cause to deliver at the time of such committal, or as soon as practicable, and in any case within twenty-four hours thereafter, to the officer or other person into whose custody the person arrested is committed, an account in writing signed by himself of the offence with which the person so committed is charged;" }

/-- s. 51(2): maximum hours to deliver a signed written account of the offence on committal. -/
def armyChargeAccountMaxHours : Nat := 24

def armyS74And75CustodyText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Sections 74 (with proviso) and 75"
    pdfFile := armyPdf
    pdfPage := 40
    verbatim := "74. Duty of Commanding Officer in regard to person in custody. Every commanding officer shall take care that a person under his command when charged with an offence is not detained in custody for more then forty-eight hours after the committal of such person into custody is reported to him, without the charge being, investigated, unless investigation within that period seems to him to be impracticable having due regard to the public service. | Provided that in reckoning the period of forty-eight hours all public holidays shall be excluded. | 75. Interval between committal and Court martial. In every case where any such person as is mentioned in section 73 and as is not on active service remains in custody for a longer period than eight days, without a court martial for his trial being ordered to assemble, a special report giving reasons for the delay shall be made by his commanding officer in the manner prescribed and a similar report shall be forwarded at intervals of eight days until a court martial is assembled or such person is released from custody." }

def armyInvestigationMaxHours : Nat := 48
def armyDelayReportIntervalDays : Nat := 8

/-- s. 75: a special delay report is required whenever a person NOT on active service remains
in custody for longer than 8 days (`> 8`) without a court-martial ordered to assemble. -/
def armyDelayReportRequired (onActiveService : Bool) (custodyDays : Nat) : Bool :=
  !onActiveService && decide (armyDelayReportIntervalDays < custodyDays)

def armyS78AbsenceText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 78(1)–(3) (subs. Act 51 of 1976)"
    pdfFile := armyPdf
    pdfPage := 41
    verbatim := "78. Inquiry into absence of person subject to the Act.__ (1) When any person subject to this Act has been absent from his duty without due authority for a period of thirty days a Court of inquiry shall, as soon as practicable, be assembled | (2) If the person declared absent does not afterwards surrender, or is not apprehended, he shall, for the purposes of this Act, be deemed to be a deserter. | (3) Notwithstanding anything contained in sub-section (1), a person who, after enrolment, fails to report to the corps or unit to which he is required to report within thirty days of the date on which he was required to so report, the commanding officer of the corps or unit shall declare such failure and enter in the court martial book of the corps or unit, as the case may be, a record of the declaration;" }

/-- s. 78(1) & (3): unauthorized absence / post-enrolment failure-to-report period triggering
a court of inquiry or declaration of deemed desertion (30 days; reduced from 60 days in 1976). -/
def armyAbsenceInquiryDays : Nat := 30

theorem army_custody_and_absence_clocks :
    armyChargeAccountMaxHours = 24 ∧
    armyInvestigationMaxHours = 48 ∧
    armyDelayReportIntervalDays = 8 ∧
    armyAbsenceInquiryDays = 30 ∧
    armyDelayReportRequired false 8 = false ∧
    armyDelayReportRequired false 9 = true ∧
    armyDelayReportRequired true 30 = false := by
  decide +kernel

/-! ### 1.5 Court-martial kinds, compositions, jurisdiction, and sentence ceilings -/

def armyS80KindsText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 80"
    pdfFile := armyPdf
    pdfPage := 42
    verbatim := "80. Kinds of courts martial. For the purposes of this Act, there shall be four kinds of courts martial, that is to say,__ (1) general courts martial; (2) district courts martial; (3) field general courts martial; and (4) summary courts martial." }

/-- The four kinds of Army courts-martial under s. 80. -/
inductive ArmyCourtMartialKind where
  | general
  | district
  | fieldGeneral
  | summary
  deriving DecidableEq, Repr

def armyCourtMartialKindsCount : Nat := 4

def armyS84To89CompositionText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Sections 84(b), 85, 86, 87, 88(1)–(2), and 89(1)"
    pdfFile := armyPdf
    pdfPage := 43
    verbatim := "(b) on active service, an officer commanding a portion of the Pakistan Army, not below the rank of brigadier, | 85. Composition of general court martial. A general court martial shall consist of not less than five officers each of whom has held a commission for not less than three whole years and of whom not less than four are of a rank not below that of captain. | 86. Composition of district court martial. A district court martial shall consist of not less than three officers each of whom has held a commission for a continuous period of not less than two years. | 87. Composition of field general court martial. A field general court martial shall consist of not less than three officers. | 88. Summary courts martial.__ (1) A summary court martial may be held by the commanding officer of any corps or unit or any detachment thereof. (2) At every summary court martial, the officer holding the trial shall alone constitute the court, but the proceedings shall be attended throughout by two officers, or two junior Commissioned officers, or one officer and one junior commissioned officer, who shall not as such be sworn or affirmed. | 89. Dissolution of courts martial.__ (1) If a court martial after the commencement of a trial is reduced below the smallest number of officers of which it is by this Act required to consist, it shall be dissolved." }

def armyGcmMinOfficers : Nat := 5
def armyGcmMinCommissionYears : Nat := 3
def armyGcmMinCaptains : Nat := 4
def armyDcmMinOfficers : Nat := 3
def armyDcmMinCommissionYears : Nat := 2
def armyFgcmMinOfficers : Nat := 3
def armyScmCourtOfficers : Nat := 1
def armyScmAttendingOfficersOrJcos : Nat := 2

/-- Minimum constituting officers required for each Army court-martial kind (ss. 85–88). -/
def armyMinOfficers : ArmyCourtMartialKind → Nat
  | .general      => armyGcmMinOfficers
  | .district     => armyDcmMinOfficers
  | .fieldGeneral => armyFgcmMinOfficers
  | .summary      => armyScmCourtOfficers

/-- s. 85: composition validity of an Army General Court-Martial. -/
def armyGcmValid (officers minCommYears captainsOrAbove : Nat) : Bool :=
  decide (armyGcmMinOfficers ≤ officers) &&
  decide (armyGcmMinCommissionYears ≤ minCommYears) &&
  decide (armyGcmMinCaptains ≤ captainsOrAbove) &&
  decide (captainsOrAbove ≤ officers)

/-- s. 86: composition validity of an Army District Court-Martial. -/
def armyDcmValid (officers minContinuousCommYears : Nat) : Bool :=
  decide (armyDcmMinOfficers ≤ officers) &&
  decide (armyDcmMinCommissionYears ≤ minContinuousCommYears)

/-- s. 87: composition validity of an Army Field General Court-Martial (no statutory
commission-year prerequisite printed). -/
def armyFgcmValid (officers : Nat) : Bool :=
  decide (armyFgcmMinOfficers ≤ officers)

/-- s. 88(2): a Summary Court-Martial has 1 constituting officer plus exactly 2 unsworn
attending officers/JCOs (2 officers, 2 JCOs, or 1 officer + 1 JCO). -/
def armyScmAttendanceValid (attendingOfficers attendingJcos : Nat) : Bool :=
  decide (attendingOfficers + attendingJcos = armyScmAttendingOfficersOrJcos)

/-- s. 89(1): reduction below the statutory minimum dissolves the court-martial. -/
def armyMustDissolveForShortage (k : ArmyCourtMartialKind) (remaining : Nat) : Bool :=
  decide (remaining < armyMinOfficers k)

theorem army_court_martial_composition_gates :
    armyGcmValid 5 3 4 = true ∧
    armyGcmValid 4 3 4 = false ∧
    armyGcmValid 5 2 4 = false ∧
    armyGcmValid 5 3 3 = false ∧
    armyDcmValid 3 2 = true ∧
    armyDcmValid 3 1 = false ∧
    armyFgcmValid 3 = true ∧
    armyFgcmValid 2 = false ∧
    armyScmAttendanceValid 1 1 = true ∧
    armyScmAttendanceValid 1 0 = false ∧
    armyMustDissolveForShortage .general 4 = true ∧
    armyMustDissolveForShortage .general 5 = false := by
  decide +kernel

def armyS97To100JurisdictionText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Sections 97, 98, 99 (with proviso), and 100"
    pdfFile := armyPdf
    pdfPage := 45
    verbatim := "97. Powers of general and field general courts martial. A general or field general court martial shall have power to try any person subject to this Act for any offence made punishable therein, and to pass any sentence authorised by this Act. | 98. Power of district courts martial. A district court martial shall have power to try any person subject to this Act, except an officer, junior commissioned officer or warrant officer, for any offence made punishable therein, and to pass any sentence authorised by this Act other than a sentence of stoning to death or death or amputation of hand, foot or both or imprisonment for a term exceeding two years or whipping exceeding forty stripes. | 99. Offences triable by summary court martial. A summary court martial may try any offence punishable under any of the provisions of this Act other than an offence liable to hadd under any Islamic law: | Provided that when there is no grave reason for immediate action and reference can without detriment to discipline be made to the officer empowered to convene a district court martial, or on active service a field general court martial, for the trial of the alleged offender, an officer holding a summary court martial shall not try without such reference any of the following offences, namely:__ | (a) any offence punishable under sections 24, 31 and 59; or | (b) any offence against the officer holding the court. | 100. Persons triable by summary court martial. A summary court martial may try any person subject to this Act and under the command of the officer holding the court, except an officer, junior commissioned officer or warrant officer." }

def armyS101ScmSentenceText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 101 (with proviso)"
    pdfFile := armyPdf
    pdfPage := 46
    verbatim := "101. Sentence awardable by summary court martial. A summary court martial may pass any sentence which may be passed under this Act, except a sentence of stoning to death or death or amputation of hand, foot or both or imprisonment for a term exceeding one year or whipping exceeding twenty stripes: | Provided that if the officer holding the summary court martial is below the rank of Major, he shall not award whipping or imprisonment for a term exceeding three months." }

def armyS127ScmApprovalText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 127 (with proviso)"
    pdfFile := armyPdf
    pdfPage := 52
    verbatim := "127. Finding and sentence of a summary court martial. The finding and sentence of a summary court martial shall not require to be confirmed, but may be carried out forthwith: | Provided that if the officer holding the trial is of less than five years’ service, he shall not, except on active service, carry into effect any sentence until it has received the approval of an officer having power to convene a district court martial." }

def armyDcmMaxImprisonmentMonths : Nat := yearsToMonths 2
def armyDcmMaxWhippingStripes : Nat := 40
def armyScmMajorMaxImprisonmentMonths : Nat := yearsToMonths 1
def armyScmMajorMaxWhippingStripes : Nat := 20
def armyScmBelowMajorMaxImprisonmentMonths : Nat := 3
def armyScmBelowMajorMaxWhippingStripes : Nat := 0
def armyScmDirectExecutionMinServiceYears : Nat := 5

/-- ss. 97–100: whether an Army court-martial has personal jurisdiction over `rank` (and, for
SCM, excludes hadd offences). These are NECESSARY conditions only. **Unmodeled statutory
preconditions for a Summary Court-Martial:**
- s. 100 additionally requires the accused to be "under the command of the officer holding
  the court";
- the s. 99 proviso bars the officer holding an SCM from trying, without reference to the
  officer empowered to convene a district court-martial (or, on active service, a field
  general court-martial), any offence punishable under ss. 24, 31 and 59 or any offence
  against the officer holding the court — unless there is grave reason for immediate action
  or the reference cannot be made without detriment to discipline. -/
def armyCanTryPerson (k : ArmyCourtMartialKind) (rank : ArmyRankClass) (isHadd : Bool) : Bool :=
  match k with
  | .general | .fieldGeneral => true
  | .district => !rank.isOfficerJcoOrWo
  | .summary => !rank.isOfficerJcoOrWo && !isHadd

/-- s. 101: maximum imprisonment (in months) and maximum whipping (in stripes) awardable by an
Army Summary Court-Martial depending on whether the holding officer is of or above Major. -/
def armyScmMaxImprisonmentMonths (holdingOfficerAtLeastMajor : Bool) : Nat :=
  if holdingOfficerAtLeastMajor then armyScmMajorMaxImprisonmentMonths
  else armyScmBelowMajorMaxImprisonmentMonths

def armyScmMaxWhippingStripes (holdingOfficerAtLeastMajor : Bool) : Nat :=
  if holdingOfficerAtLeastMajor then armyScmMajorMaxWhippingStripes
  else armyScmBelowMajorMaxWhippingStripes

/-- s. 127 proviso: whether an SCM sentence requires prior approval of a DCM-convening officer
before being carried into effect. -/
def armyScmNeedsDcmApproval (holdingOfficerServiceYears : Nat) (onActiveService : Bool) : Bool :=
  !onActiveService && decide (holdingOfficerServiceYears < armyScmDirectExecutionMinServiceYears)

theorem army_dcm_and_scm_sentence_ladders :
    armyScmBelowMajorMaxImprisonmentMonths = 3 ∧
    armyScmMajorMaxImprisonmentMonths = 12 ∧
    armyDcmMaxImprisonmentMonths = 24 ∧
    armyScmBelowMajorMaxImprisonmentMonths < armyScmMajorMaxImprisonmentMonths ∧
    armyScmMajorMaxImprisonmentMonths < armyDcmMaxImprisonmentMonths ∧
    armyScmBelowMajorMaxWhippingStripes = 0 ∧
    armyScmMajorMaxWhippingStripes = 20 ∧
    armyDcmMaxWhippingStripes = 40 ∧
    armyCanTryPerson .district .warrantOfficer false = false ∧
    armyCanTryPerson .summary .nco true = false ∧
    armyScmNeedsDcmApproval 4 false = true ∧
    armyScmNeedsDcmApproval 4 true = false ∧
    armyScmNeedsDcmApproval 5 false = false := by
  decide +kernel

/-! ### 1.6 Limitation of trials & post-separation bar (ss. 91–92) -/

def armyS91And92LimitationText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Sections 91(1)–(2) and 92(2) with proviso (subs. Act LXII of 2023)"
    pdfFile := armyPdf
    pdfPage := 44
    verbatim := "91. Period of limitation for trial.__ (1) No trial by court martial of any person who is or has been subject to this Act for any offence, other than an offence of desertion or fraudulent enrolment or any of the offences mentioned in section 26A, 26B, 31, 40, 55A, 55B, 55C or 59, shall be commenced after the expiration of three years from the date of such offence, and no such trial for an offence of desertion, other than desertion on active service or of fraudulent enrolment shall be commenced if the person in question, not being an officer, has subsequently to the commission of the offence, served continuously in an exemplary manner for not less than three years with any portion of the Pakistan regular forces. | (2) In the computation of the period of three years specified in sub-section (1) any time spent by the person in question as a prisoner of war, or in evading arrest; shall be excluded. | (2) No such person shall be tried for an offence, unless his trial commences within six months after he had ceased to be subject to this Act : | Provided that nothing contained in this section shall apply to the trial of any such person for an offence or desertion, fraudulent enrolment or for any of the offences mentioned in section 26A, 26B, 31, 40, 55A, 55B or 55C or shall affect the jurisdiction of a criminal court to try any offence triable by such court as well as by court martial." }

def armyTrialLimitationYears : Nat := 3
def armyExemplaryServiceBarYears : Nat := 3
def armyPostSeparationMaxMonths : Nat := 6

/-- Categories of Army offences for ss. 91–92 limitation analysis. -/
inductive ArmyLimitationOffence where
  | desertionActiveService
  | desertionNotActiveService
  | fraudulentEnrolment
  | exemptSpecialSection  -- ss. 26A, 26B, 31, 40, 55A, 55B, 55C
  | civilOffenceS59       -- s. 59: exempted in s. 91(1) but NOT in s. 92(2) proviso!
  | ordinaryOffence
  deriving DecidableEq, Repr

/-- s. 91(1): whether an offence is exempted from the general 3-year trial limitation. -/
def armyExemptFromThreeYearBar : ArmyLimitationOffence → Bool
  | .ordinaryOffence => false
  | _ => true

/-- s. 92(2) proviso: whether an offence is exempted from the 6-month post-separation trial bar.
Crucially, s. 59 (civil offences) is printed in s. 91(1)'s exemption list but omitted from
s. 92(2) proviso's exemption list. -/
def armyExemptFromSixMonthBar : ArmyLimitationOffence → Bool
  | .ordinaryOffence | .civilOffenceS59 => false
  | _ => true

/-- s. 91(1)–(2): whether a court-martial trial is timely under s. 91 (measuring net elapsed
months after subtracting POW/evasion periods; also applying the 3-year continuous exemplary
service bar for non-officers on non-active-service desertion or fraudulent enrolment). -/
def armyTimelyUnderS91
    (off : ArmyLimitationOffence) (isOfficer : Bool)
    (netElapsedMonths exemplaryMonths : Nat) : Bool :=
  let exemplaryBarred :=
    !isOfficer &&
    (off == .desertionNotActiveService || off == .fraudulentEnrolment) &&
    decide (yearsToMonths armyExemplaryServiceBarYears ≤ exemplaryMonths)
  if exemplaryBarred then false
  else if armyExemptFromThreeYearBar off then true
  else decide (netElapsedMonths ≤ yearsToMonths armyTrialLimitationYears)

/-- s. 92(2): whether trial of a person who has ceased to be subject to the Act is timely under
the 6-month post-separation rule. -/
def armyTimelyUnderS92 (off : ArmyLimitationOffence) (monthsSinceSeparation : Nat) : Bool :=
  if armyExemptFromSixMonthBar off then true
  else decide (monthsSinceSeparation ≤ armyPostSeparationMaxMonths)

/-- **Army s. 91(1) vs s. 92(2) civil-offence asymmetry & exemplary-service bar:**
section 59 (civil offences) is exempted from the 3-year bar in s. 91(1) yet NOT exempted from
the 6-month post-separation bar in s. 92(2) proviso; meanwhile 3 years (36 months) of
exemplary service bars trial of a non-officer for non-active-service desertion, but never bars
trial of an officer or for desertion on active service. -/
theorem army_limitation_asymmetry_and_exemplary_bar :
    armyExemptFromThreeYearBar .civilOffenceS59 = true ∧
    armyExemptFromSixMonthBar .civilOffenceS59 = false ∧
    armyTimelyUnderS91 .civilOffenceS59 false 60 0 = true ∧
    armyTimelyUnderS92 .civilOffenceS59 7 = false ∧
    armyTimelyUnderS92 .civilOffenceS59 6 = true ∧
    armyTimelyUnderS91 .desertionNotActiveService false 12 36 = false ∧
    armyTimelyUnderS91 .desertionNotActiveService true 12 36 = true ∧
    armyTimelyUnderS91 .desertionActiveService false 12 36 = true := by
  decide +kernel

/-! ### 1.7 Challenges, voting supermajorities, revision, appeals, and suspension -/

def armyS104And105VotingText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Sections 104(3) and 105(1) with first proviso"
    pdfFile := armyPdf
    pdfPage := 46
    verbatim := "(3) If the objection is allowed by one half or more of the votes of the officers entitled to vote, the objection shall be allowed and the member objected to shall retire | 105. Voting of members.__ (1) Every decision of a court martial shall be passed by an absolute majority of votes; and where there is an equality of votes, as to either finding or sentence, the decision shall be in favour of the accused : | Provided that no sentence of death shall be passed without the concurrence, in the case of a general court martial of at least two-thirds of the members and, in the case of a field general court martial of all the members, of the court :" }

def armyS105Sub2CastingVoteText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 105(2)"
    pdfFile := armyPdf
    pdfPage := 47
    verbatim := "(2) In matters other than a challenge or the finding or sentence, the president shall have a second or casting vote." }

/-- s. 105(1) proviso 1: whether `votesForDeath` out of `totalMembers` suffices to pass a
sentence of death in an Army court-martial (`≥ 2/3` on GCM, unanimous on FGCM, impossible on
DCM/SCM). Impossible tallies with `votesForDeath > totalMembers` never pass (the shared voting
predicates require `votesFor ≤ total`). -/
def armyDeathVotePasses (k : ArmyCourtMartialKind) (votesForDeath totalMembers : Nat) : Bool :=
  match k with
  | .general      => decide (armyGcmMinOfficers ≤ totalMembers) &&
                     isAtLeastTwoThirds votesForDeath totalMembers
  | .fieldGeneral => decide (armyFgcmMinOfficers ≤ totalMembers) &&
                     isUnanimous votesForDeath totalMembers
  | .district | .summary => false

/-- On a minimum 5-member Army GCM, death requires 4 votes (3 fails because `3 * 3 = 9 < 10`);
on a minimum 3-member FGCM, death requires all 3 votes (2 of 3 fails). An impossible tally of
10 votes on a 5-member GCM (or 4 on a 3-member FGCM) is rejected. -/
theorem army_death_voting_thresholds :
    armyDeathVotePasses .general 3 5 = false ∧
    armyDeathVotePasses .general 4 5 = true ∧
    armyDeathVotePasses .general 5 5 = true ∧
    armyDeathVotePasses .general 10 5 = false ∧
    armyDeathVotePasses .fieldGeneral 2 3 = false ∧
    armyDeathVotePasses .fieldGeneral 3 3 = true ∧
    armyDeathVotePasses .fieldGeneral 4 3 = false ∧
    armyDeathVotePasses .district 3 3 = false ∧
    armyDeathVotePasses .summary 1 1 = false := by
  decide +kernel

def armyS126RevisionText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 126(1) and (3)"
    pdfFile := armyPdf
    pdfPage := 52
    verbatim := "126. Revision of finding and sentence.__ (1) Any finding or sentence of a court martial which requires confirmation may be once revised by order of the confirming officer or convening authority, and, on such revision, the court, if so directed by him, may take additional evidence. | (3) In case of such unavoidable absence, the cause thereof shall be duly recorded in the proceedings and the court shall proceed with the revision, provided that, if a general court martial, it still consists of five officers or, if a field general or district court martial, of three officers." }

def armyMaxRevisionCount : Nat := 1

def armyS133AAnd133BAppealsText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Sections 133A(1)–(2) and 133B(1)"
    pdfFile := armyPdf
    pdfPage := 55
    verbatim := "133A. Court of Appeals for Hadd cases.__ (1) Any person to whom a court martial has awarded a sentence of hadd under an Islamic law may, within sixty days from the date of the sentence, prefer an appeal against the finding and sentence of the court martial to a Court of Appeals consisting of the Chief of the Army Staff concurrently the Chief of the Defense Forces or an officer, being a Muslim, designated by him in this behalf, | (2) No sentence awarded by a court martial as hadd under an Islamic law shall be executed unless it is confirmed by the Court of Appeals for Hadd cases. | 133B. Court of Appeals for other cases.__ (1) Any person to whom a court-martial has awarded a sentence of death, imprisonment for life, imprisonment exceeding three months, or dismissal from the service after the commencement of the Pakistan Army (Amendment) Act, 1992, may, within forty days from the date of announcement of finding or sentence or promulgation thereof, whichever is earlier, prefer an appeal against the finding or sentence to a Court of Appeals consisting of the Chief of the Army Staff concurrently the Chief of the Defense Forces or one or more officers designated by him in this behalf, presided by an officer not below the rank of Brigadier in the case of General Court-Martial or Field General Court-Martial or District Court-Martial or Summary Court-Martial convened or confirmed or countersigned by an officer of the rank of Brigadier or below as the case may be, and one or more officers, presided by an officer not below the rank of Major General in other cases," }

def armyS133BEnhancementText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 133B(2)(f)"
    pdfFile := armyPdf
    pdfPage := 56
    verbatim := "(f) remit the whole or any part of the punishment or reduce or enhance the punishment or commute the punishment for any less punishment or punishments mentioned in this Act." }

def armyHaddAppealDays : Nat := 60
def armyNonHaddAppealDays : Nat := 40
def armyAppealMinImprisonmentExclMonths : Nat := 3
def armyAppealCanEnhance : Bool := true

/-- s. 133B(1): trigger day is the EARLIER of announcement day or promulgation day. -/
def armyNonHaddAppealTimely (announcementDay promulgationDay filingDay : Nat) : Bool :=
  withinWindow armyNonHaddAppealDays (min announcementDay promulgationDay) filingDay

/-- s. 133B(1): appealable non-Hadd sentence threshold (`death`, `life`, `imprisonment > 3
months`, or `dismissal`). -/
def armyNonHaddAppealable (death life dismissal : Bool) (imprisonmentMonths : Nat) : Bool :=
  death || life || dismissal || decide (armyAppealMinImprisonmentExclMonths < imprisonmentMonths)

theorem army_s133_appeal_clocks_and_thresholds :
    armyHaddAppealDays = 60 ∧
    armyNonHaddAppealDays = 40 ∧
    armyNonHaddAppealable false false false 3 = false ∧
    armyNonHaddAppealable false false false 4 = true ∧
    armyNonHaddAppealTimely 10 20 50 = true ∧
    armyNonHaddAppealTimely 10 20 51 = false ∧
    armyNonHaddAppealTimely 10 20 9 = false := by
  decide +kernel

def armyS136CustodyExecText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 136, first and second provisos"
    pdfFile := armyPdf
    pdfPage := 57
    verbatim := "Provided that in the case of a sentence of * imprisonment for a period not exceeding three months, the confirming officer, or in the case of a sentence which does not require confirmation, the court, may direct that the sentence shall be carried out in military custody: | Provided further that, on active service, a sentence of * imprisonment may be carried out by confinement in such place as the officer commanding the forces in the field may, from time to time, appoint." }

/-- s. 136 first proviso: a sentence of imprisonment "for a period not exceeding three months"
may be directed (by the confirming officer or, where no confirmation is required, by the court)
to be carried out in military custody instead of a civil prison. This is the threshold of that
proviso, not an exhaustive limit on non-prison confinement: the **second proviso** separately
provides that "on active service" a sentence of imprisonment may be carried out by confinement
"in such place as the officer commanding the forces in the field may, from time to time,
appoint", with no term limit printed (not modeled as a predicate). -/
def armyMilitaryCustodyImprisonmentMaxMonths : Nat := 3

def armyS149And150SuspensionText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 149(1)"
    pdfFile := armyPdf
    pdfPage := 59
    verbatim := "149. Periodical review of suspended sentence.__ (1) Where a sentence has been suspended, the case may at any time and shall, at intervals of not more than four months be reconsidered by the authority or officer specified in section 144 or by an officer not below the rank of field officer duly authorised in this behalf by the authority or officer specified in section 144." }

def armyS150FurtherSentenceText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 150(b)–(c)"
    pdfFile := armyPdf
    pdfPage := 60
    verbatim := "(b) if the further sentence is for a period of three months or more and is not suspended under this Act, the offender shall also be committed to prison or military custody on the unexpired portion of the previous sentence, but both sentences shall run concurrently; and | (c) if the further sentence is for a period of less than three months and is not suspended under this Act, the offender shall be committed on that sentence only, and the previous sentence shall, subject to any order which may be passed under section 148 or 149 continue to be suspended." }

def armySuspendedReviewMaxMonths : Nat := 4
def armySuspendedReactivationMinMonths : Nat := 3

/-- s. 150: whether a further unsuspended sentence activates committal on the previous suspended
sentence (concurrently). -/
def armyFurtherSentenceActivatesPrior (furtherSuspended : Bool) (furtherMonths : Nat) : Bool :=
  !furtherSuspended && decide (armySuspendedReactivationMinMonths ≤ furtherMonths)

theorem army_suspension_and_custody_thresholds :
    armyMilitaryCustodyImprisonmentMaxMonths = 3 ∧
    armySuspendedReviewMaxMonths = 4 ∧
    armyFurtherSentenceActivatesPrior false 3 = true ∧
    armyFurtherSentenceActivatesPrior false 2 = false ∧
    armyFurtherSentenceActivatesPrior true 12 = false := by
  decide +kernel


/-! ## 2. Pakistan Air Force Act, 1953 (VI of 1953) -/

/-! ### 2.1 CAS tenure, retirement exemption, and dangling CJCSC cross-references -/

def pafS10ATo10CTenureText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Sections 10A(1), 10B(1), and 10C (subs. Act XXXIV of 2024; Act XXXIV of 2025)"
    pdfFile := pafPdf
    pdfPage := 18
    verbatim := "10A. Appointment of the Chief of the Air Staff.—(1) The President shall, on the advice of the Prime Minister, appoint an Air Chief Marshall as the Chief of the Air Staff, for a tenure of five (05) years. | 10B. Reappointment and/or extension of the Chief of the Air Staff.—(1) Notwithstanding anything contained in this Act or any other law for the time being in force, the President, on the advice of the Prime Minister, may re-appoint the Chief of the Air Staff for additional tenure of five (05) years, ** and/or extend the tenure(s) of the Chief of the Air Staff upto five (05) years, on such terms and conditions, as maybe determined by the President, on the advice of the Prime Minister, in the national security interest or exigencies, from time to time. | 10C. Retirement age and service limits of the Chief of the Air Staff.__ The retirement age and service limits prescribed for an Air Chief Marshal, under the Rules and Regulations made under this Act, shall not be applicable to the Chief of the Air Staff, during his tenure of appointment, re-appointment and/or extension." }

def pafCasTenureYears : Nat := 5
def pafCasReappointmentYears : Nat := 5
def pafCasMaxExtensionYears : Nat := 5
def pafCjcscSectionsOmitted : Bool := true

def pafS4DanglingCjcscText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 4(xa) (ins. Act II of 2020; unamended after Act XXXIV of 2025 omitted s. 10D)"
    pdfFile := pafPdf
    pdfPage := 14
    verbatim := "(xa) “Chairman, Joint Chiefs of Staff Committee” means an officer who has been appointed as the Chairman, Joint Chiefs of Staff Committee, by the President, in accordance with Article 243 of the Constitution of the Islamic Republic of Pakistan, read with section 10D;" }

def pafS18DanglingProvisoText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 18, provisos (ins. Act II of 2020; unamended after Act XXXIV of 2025 omitted ss. 10D–10F)"
    pdfFile := pafPdf
    pdfPage := 20
    verbatim := "Provided that the appointment, reappointment, extension and tenure of the Chief of the Air Staff shall be determined in accordance with sections 10A, 10B and 10C: | Provided further that the appointment, reappointment or extension, and tenure of the Chairman,Joint Chiefs of Staff Committee shall be determined in accordance with sections 10D, 10E and 10F." }

/-- Sections 10D–10F were omitted by Act XXXIV of 2025, yet s. 4(xa) and s. 18 second proviso
still reference them in the official printed text. -/
def pafHasDanglingCjcscReference : Bool := true

def pafS15DeemedEnrolmentText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 15"
    pdfFile := pafPdf
    pdfPage := 19
    verbatim := "15. Validity of enrolment. Every person who has for the space of three months been in receipt of pay as a person enrolled under this Act and been borne on the rolls of any unit shall be deemed to have been duly enrolled" }

def pafDeemedEnrolmentMonths : Nat := 3

/-! ### 2.2 General punishment scale (s. 73), deduction cap (s. 94), and summary punishments -/

def pafS73ScaleText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 73(d)–(i) (subs. Ord. 38 of 1984)"
    pdfFile := pafPdf
    pdfPage := 37
    verbatim := "(d) imprisonment for life, which shall be rigorous imprisonment for a term not exceeding twenty-five years ; | (e) long imprisonment, which may be rigorous or simple for any term not exceeding fourteen years; | (f) whipping not exceeding one hundred stripes ; | (g) short imprisonment, which may be rigorous or simple for any term not exceeding two years; | (i) detention for a period not exceeding two years in case of persons other than officer junior commissioned officers or warrant officers ;" }

def pafS94DeductionCapText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 94"
    pdfFile := pafPdf
    pdfPage := 44
    verbatim := "94. Limit of certain deductions. The total deductions from the pay and allowances of a person made under clauses (d) to (g) and clause (i) of section 90, and clauses (e) and (g) to (i) of section 91 shall not, except where he is sentenced to dismissal, exceed in any one month one‑half of his pay and allowances for that month." }

def pafLifeImprisonmentMaxYears : Nat := 25
def pafLongImprisonmentMaxYears : Nat := 14
def pafShortImprisonmentMaxYears : Nat := 2
def pafMaxWhippingStripes : Nat := 100
/-- s. 73(i): PAF court-martial detention runs up to 2 years (24 months) — four times the
6-month ceiling in the Army Act (s. 60(e)) and Navy Ordinance (s. 81(4)). -/
def pafMaxDetentionMonths : Nat := yearsToMonths 2

/-- s. 94: the `≤ 1/2` monthly ceiling (`2 * deduction ≤ monthlyPay`) applies ONLY to "the
total deductions … made under clauses (d) to (g) and clause (i) of section 90 [officers], and
clauses (e) and (g) to (i) of section 91 [warrant officers and airmen]", and even then not
"where he is sentenced to dismissal". Deductions under the clauses s. 94 does NOT enumerate
— s. 90(a)–(c) and (h), and s. 91(a)–(d) and (f) — are outside the ceiling altogether: e.g.
forfeiture of "all pay and allowances" for every day of absence without leave under s. 90(a)
or s. 91(a) is not limited to one-half.

`withinCappedClauses` says whether the deductions being tested fall within the classes s. 94
enumerates, and `deduction` is the month's total under those enumerated clauses. A `true`
result means only that s. 94 does not prohibit the deduction. -/
def pafMonthlyDeductionLawful
    (withinCappedClauses sentencedToDismissal : Bool) (deduction monthlyPay : Nat) : Bool :=
  !withinCappedClauses || sentencedToDismissal || decide (2 * deduction ≤ monthlyPay)

def pafS90UncappedAbsenceClauseText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 90, opening words and clause (a) (a clause NOT enumerated in s. 94)"
    pdfFile := pafPdf
    pdfPage := 42
    verbatim := "90. Deduction from pay and allowances of officers. Subject to the provisions of section 94, the following penal deductions may be made from the pay and allowances of an officer | (a) all pay and allowances due to an officer for every day he absents himself without leave, or overstays the period for which leave of absence has been granted to him," }

def pafS91UncappedAbsenceClauseText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 91, opening words and clause (a) (a clause NOT enumerated in s. 94)"
    pdfFile := pafPdf
    pdfPage := 43
    verbatim := "91. Deductions from pay and allowances of warrant officers and airmen. Subject to the provisions of section 94, the following penal deductions may be made from the pay and allowances of a warrant officer or an airman, that is to say: | (a) all pay and allowances for every day of absence either on desertion or without leave, or as a prisoner of war," }

/-- **PAF s. 94 scope:** within the enumerated clauses the ceiling is exactly one-half
(`50/100` passes, `51/100` fails) unless the person is sentenced to dismissal; a deduction
under an un-enumerated clause (e.g. full forfeiture for absence without leave, s. 90(a) /
s. 91(a)) is never limited by s. 94, whatever its size. -/
theorem paf_s94_cap_applies_only_to_enumerated_clauses :
    pafMonthlyDeductionLawful true false 50 100 = true ∧
    pafMonthlyDeductionLawful true false 51 100 = false ∧
    pafMonthlyDeductionLawful true true 100 100 = true ∧
    pafMonthlyDeductionLawful false false 100 100 = true ∧
    (∀ (dismissal : Bool) (deduction monthlyPay : Nat),
      pafMonthlyDeductionLawful false dismissal deduction monthlyPay = true) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   fun _ _ _ => rfl⟩

def pafS82SummaryAirmenText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 82(a)–(c), (g), (j), (k) (amended by Ord. 59 of 2001)"
    pdfFile := pafPdf
    pdfPage := 39
    verbatim := "(a) detention up to forty-five days ; | (b) confinement to the camp up to fourteen days; | (c) extra guard or duties not exceeding seven in number ; | (g) fine up to fourteen days’ pay in any one month ; | (j) any prescribed field punishment up to twenty‑eight days, in the case of a person on active service | (k)forfeiture of seniority not exceeding twelve months for an airman of the rank of Corporal Technician or Senior Technician; and" }

def pafS82lAndS84LimitsText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Sections 82(l) and 84(1), (3)–(5)"
    pdfFile := pafPdf
    pdfPage := 40
    verbatim := "(l) withholding of next increment not exceeding six months for an airman of the rank of Corporal Technician or Senior Technician: | 84. Limit of punishments under section 82. (1) An award of punishment under section 82shall not include field punishment in addition to one or more of the punishments specified in clauses (a) and (b) of that section. | (3) When punishments specified in the said clauses (a) and (b) are awarded to a person conjointly, or when already undergoing one or both of the said punishments and any other punishment is awarded, the whole extent of the punishments shall not exceed in the aggregate forty-two days. | (4) The punishments specified in clauses (a), (b), (c), (e), (g), and (j) of section 82 shall not be awarded to any person who is of the rank of non-commissioned officer or was, at the time of committing the offence for which he is punished, of such rank. | (5) The punishment specified in clause (f) of the said section shall not be awarded to any person below the rank of a non-commissioned officer." }

def pafSummaryDetentionMaxDays : Nat := 45
def pafSummaryCampConfinementMaxDays : Nat := 14
def pafSummaryExtraDutiesMax : Nat := 7
def pafSummaryFineMaxPayDays : Nat := 14
def pafSummaryFieldPunishmentMaxDays : Nat := 28
def pafSummarySeniorityForfeitureMaxMonths : Nat := 12
def pafSummaryIncrementWithholdMaxMonths : Nat := 6
def pafSummaryConjointAggregateMaxDays : Nat := 42

/-- ss. 82(a), 82(b), and 84(3): check whether a single or conjoint award of detention
(`detDays`) and camp confinement (`campDays`) to a non-NCO airman satisfies the printed text.
When `campDays = 0`, only s. 82(a) (`≤ 45`) applies; when both are awarded conjointly
(`0 < detDays` and `0 < campDays`), s. 84(3) additionally caps `detDays + campDays ≤ 42`.

**Scope note (second limb of s. 84(3), not separately modeled):** the 42-day aggregate is not
confined to a single conjoint award. It equally applies "when already undergoing one or both
of the said punishments and any other punishment is awarded": where a fresh award is made to
an airman who is ALREADY undergoing detention and/or confinement to camp, "the whole extent of
the punishments shall not exceed in the aggregate forty-two days". This predicate takes a
single award as input and has no argument for punishments already being undergone, so that
limb is NOT captured here: a `true` result does not establish compliance with s. 84(3) for an
airman who is already undergoing detention or confinement to camp. -/
def pafSummaryDetentionAndCampLawful (detDays campDays : Nat) : Bool :=
  decide (detDays ≤ pafSummaryDetentionMaxDays) &&
  decide (campDays ≤ pafSummaryCampConfinementMaxDays) &&
  (if decide (0 < detDays) && decide (0 < campDays) then
     decide (detDays + campDays ≤ pafSummaryConjointAggregateMaxDays)
   else true)

/-- **PAF s. 82(a) vs s. 84(3) internal arithmetic inversion:**
The PDF prints s. 82(a)'s standalone detention ceiling of **`forty-five` days** as a
substitution made by Ordinance 59 of 2001 (s. 2), while s. 84(3) — printed as substituted by
Act 8 of 1963 (s. 8) — keeps a conjoint aggregate ceiling of **42 days** (`42 < 45`).
Consequently, a
standalone 45-day detention award satisfies s. 82(a), whereas adding even 1 day of camp
confinement (or pairing 42 days detention + 1 day camp confinement) violates s. 84(3)'s
42-day conjoint ceiling. -/
theorem paf_s82_vs_s84_conjoint_inversion :
    pafSummaryConjointAggregateMaxDays = 42 ∧
    pafSummaryDetentionMaxDays = 45 ∧
    pafSummaryConjointAggregateMaxDays < pafSummaryDetentionMaxDays ∧
    pafSummaryDetentionAndCampLawful 45 0 = true ∧
    pafSummaryDetentionAndCampLawful 42 1 = false ∧
    pafSummaryDetentionAndCampLawful 41 1 = true ∧
    pafSummaryDetentionAndCampLawful 28 14 = true := by
  decide +kernel

def pafS86OfficerSummaryText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 86 (opening words)"
    pdfFile := pafPdf
    pdfPage := 40
    verbatim := "86. Punishment of officers and warrant officers. An officer having power to convene a general court‑martial or such other officer as is, with the consent of the Federal Government specified by the Chief of the Air Staff may, in the prescribed manner, proceed against an officer below the rank of wing commander or a warrant officer, who is charged with an offence under this Act, and award one or more of the following punishments, that is to say :" }

def pafS86ClausesAndS89AnomalyText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Sections 86(a), (c), (d), proviso, and 89(b)"
    pdfFile := pafPdf
    pdfPage := 41
    verbatim := "(a) forfeiture of seniority, or in the case of any of them whose promotion depends upon length of service, forfeiture of service for the purpose of promotion for a period not exceeding twelve months, but subject to the right of the accused previous to the award to elect to be tried by a court‑martial ; | (c) stoppage of pay and allowances for a period not exceeding three months, or until any proved loss or damage occasioned by the offence of which he is convicted is made good, whichever is less but subject to the right of the accused specified in clause (a) ; | (d) forfeiture of pay and allowances for a period not exceeding three months for an offence under clause (e) of section 42 in so far as it consists of neglect to obey flying orders or under section 62 or section 63 : | Provided that the punishments provided in this section shall not be inflicted on an officer of the rank of Squadron Leader unless the officer inflicting the punishment has been authorized to do so, through a special or general order, by the Chief of the Air Staff. | (b) in the case of punishments awarded by any other authority, the Federal Government, the Chief of the Army Staff or other officer specified by the Chief of the Army Staff." }

def pafOfficerSummaryMaxSeniorityMonths : Nat := 12
def pafOfficerSummaryMaxPayMonths : Nat := 3
/-- Printing/adaptation anomaly in PAF s. 89(b): F.A.O. 1975 replaced "Commander-in-Chief"
with "Chief of the Army Staff" instead of "Chief of the Air Staff". -/
def pafS89bPrintsChiefOfArmyStaff : Bool := true

/-! ### 2.3 PAF custody clocks, courts-martial, limitation, and appeals -/

def pafS50ChargeAccountText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 50(b)"
    pdfFile := pafPdf
    pdfPage := 30
    verbatim := "(b) having committed a person to Air Force custody fails without reasonable cause to deliver at the time of such committal, or as soon as practicable, and in any case within forty‑eight hours thereafter, to the officer or other person into whose custody the person arrested is committed, an account in writing signed by himself of the offence with which the person so committed is charged ;" }

def pafChargeAccountMaxHours : Nat := 48

def pafS102And103CustodyText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Sections 102(1), (3) and 103"
    pdfFile := pafPdf
    pdfPage := 46
    verbatim := "102. Duty of Commanding Officer in regard to detention. (1) It shall be the duty of every commanding officer to take care that a person under his command when charged with an offence is not detained in custody for more than forty‑eight hours after the committal of such person into custody is reported to him, without the charge being investigated, unless investigation within that period seems to him to be impracticable with due regard to the public service. | (3) In reckoning the period of forty‑eight hours | Sundays and public holidays shall be excluded. | 103. Interval between committal and trial. In every case where any such person as is mentioned in section 101 and as is not on active service remains in such custody for a longer period than eight days, without a court-martial for his trial being ordered to assemble, a special report giving reasons for the delay shall be made by his commanding officer in the manner prescribed; and a similar report shall be forwarded every eight days until a court‑martial is assembled or such person is released from custody." }

def pafInvestigationMaxHours : Nat := 48
def pafDelayReportIntervalDays : Nat := 8

def pafS106AbsenceText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 106(1)–(2)"
    pdfFile := pafPdf
    pdfPage := 47
    verbatim := "106. Inquiry into absence without leave. (1) When any person subject to this Act has been absent from his duty without due authority for a period of thirty days, a board of inquiry shall, as soon as practicable, be assembled | (2) If the person declared absent does not afterwards surrender or is not apprehended, he shall, for the purposes of this Act, be deemed to be a deserter." }

def pafAbsenceInquiryDays : Nat := 30

def pafS108To114CourtsText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Sections 108, 113, and 114"
    pdfFile := pafPdf
    pdfPage := 48
    verbatim := "108. Different kinds of courts‑martial. For the purposes of this Act there shall be three kinds of Courts‑martial, that is to say : (1) general Courts‑martial ; (2) district Courts‑martial ; and (3) field general Courts‑martial. | 113. Composition of general Court‑martial. A general Court‑martial shall consist of not less than five officers, each of whom has held a commission for not less than three whole years and of whom not less than four are of a rank not below that of flight‑lieutenant. | 114. Composition of district Court‑martial. A district Court‑martial shall consist of not less than three officers, each of whom has held a commission for not less than two whole years." }

def pafS115To118FgcmAndDcmText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Sections 115, 116(1)–(2), and 118"
    pdfFile := pafPdf
    pdfPage := 49
    verbatim := "115. Composition of field general Court‑martial. A field general Court-martial shall consist of not less than three officers. | 116. Dissolution of Court‑martial. (1) If a Court‑martial after the commencement of a trial is reduced below the minimum number of officers required by this Act, it shall be dissolved. (2) If on account of the illness of the judge advocate or of the accused before the finding, it is impossible to continue the trial, a Court‑martial shall be dissolved. | 118. Powers of district court‑martial. A district court‑martial shall have power to try any person subject to this Act, except an officer, junior commissioned officer or warrant officer, for any offence made punishable therein, and to pass any sentence authorised by this Act other than a sentence of stoning of death, death, amputation of hand, foot or both, imprisonment for a term exceeding two years or whipping exceeding forty stripes." }

/-- The three kinds of PAF courts-martial under s. 108 (no Summary Court-Martial). -/
inductive PafCourtMartialKind where
  | general
  | district
  | fieldGeneral
  deriving DecidableEq, Repr

def pafCourtMartialKindsCount : Nat := 3
def pafGcmMinOfficers : Nat := 5
def pafGcmMinCommissionYears : Nat := 3
def pafGcmMinFlightLieutenants : Nat := 4
def pafDcmMinOfficers : Nat := 3
def pafDcmMinCommissionYears : Nat := 2
def pafFgcmMinOfficers : Nat := 3
def pafDcmMaxImprisonmentMonths : Nat := yearsToMonths 2
def pafDcmMaxWhippingStripes : Nat := 40
def pafJudgeAdvocateIllnessDissolves : Bool := true

def pafS126And128Text : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Sections 126 and 128(3)"
    pdfFile := pafPdf
    pdfPage := 52
    verbatim := "126. President. At every Court‑martial the senior member shall sit as President. | (3) If the objection is allowed by one‑half or more of the votes of the officers entitled to vote, the objections shall be allowed, and the member objected to shall retire," }

def pafS130VotingText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 130(1)–(2)"
    pdfFile := pafPdf
    pdfPage := 53
    verbatim := "130. Voting by members: (1) Every decision of a Court‑martial shall be passed by an absolute majority of votes ; and where there is an equality of votes on either the finding or the sentence, the decision shall be in favour of the accused: | Provided that no sentence of death shall be passed without the concurrence, in the case of a general Court‑martial of at least two‑thirds of the members and in the case of a field general Court‑martial of all the members of the Court : | (2) In matters other than a challenge or the finding or sentence, the president shall have a second or casting vote." }

/-- s. 130(1) proviso 1: death sentence voting test in PAF courts-martial (`≥ 2/3` on GCM,
unanimous on FGCM, unavailable on DCM). Impossible tallies with `votesForDeath > totalMembers`
never pass. -/
def pafDeathVotePasses (k : PafCourtMartialKind) (votesForDeath totalMembers : Nat) : Bool :=
  match k with
  | .general      => decide (pafGcmMinOfficers ≤ totalMembers) &&
                     isAtLeastTwoThirds votesForDeath totalMembers
  | .fieldGeneral => decide (pafFgcmMinOfficers ≤ totalMembers) &&
                     isUnanimous votesForDeath totalMembers
  | .district     => false

theorem paf_court_martial_and_voting_rules :
    pafCourtMartialKindsCount = 3 ∧
    pafDeathVotePasses .general 3 5 = false ∧
    pafDeathVotePasses .general 4 5 = true ∧
    pafDeathVotePasses .general 10 5 = false ∧
    pafDeathVotePasses .fieldGeneral 2 3 = false ∧
    pafDeathVotePasses .fieldGeneral 3 3 = true ∧
    pafDeathVotePasses .fieldGeneral 4 3 = false ∧
    pafDeathVotePasses .district 3 3 = false := by
  decide +kernel

def pafS120Part1Text : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 120(1)"
    pdfFile := pafPdf
    pdfPage := 49
    verbatim := "120. Period of limitation for trial. (1) Except as provided by sub-section (2), no trial by Court‑martial of any person subject to this Act for any offence shall be commenced after the expiration of a period of three years from the date of such offence." }

def pafS120And121LimitationText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Sections 120(2)–(4) and 121(2)–(3)"
    pdfFile := pafPdf
    pdfPage := 50
    verbatim := "(2) The provisions of sub-sections (1) shall not apply to a trial for an offence of desertion or fraudulent enrolment or for any of the offences mentioned in section 37 or section 52 or section 71. | (3) In the computation of the period of time mentioned in sub-section (1), any time spent by such person as a prisoner of war, or in any enemy territory, or in evading arrest after the commission of the offence, shall be excluded. | (4) No trial for an offence of desertion (other than desertion on active service) or of fraudulent enrolment shall be commenced if the person in question (not being an officer) has, subsequently to the commission of the offence served continuously in an exemplary manner for not less than three years with any portion of the Pakistan regular forces. | (2) Except as provided by sub-sections (3) and (4) any such person shall not be tried for any offence, unless his trial commences within six months after he has ceased to be subject to this Act. | (3) The provisions of sub-section (2) shall not apply to the trial of any such person for an offence of desertion or fraudulent enrolment or for any of the offences mentioned in section 37 or section 52." }

def pafTrialLimitationYears : Nat := 3
def pafExemplaryServiceBarYears : Nat := 3
def pafPostSeparationMaxMonths : Nat := 6
def pafExcludesEnemyTerritory : Bool := true

inductive PafLimitationOffence where
  | desertionActiveService
  | desertionNotActiveService
  | fraudulentEnrolment
  | mutinyOrPropertyS37S52
  | civilOffenceS71 -- exempted in s. 120(2) but NOT in s. 121(3)!
  | ordinaryOffence
  deriving DecidableEq, Repr

def pafExemptFromThreeYearBar : PafLimitationOffence → Bool
  | .ordinaryOffence => false
  | _ => true

def pafExemptFromSixMonthBar : PafLimitationOffence → Bool
  | .ordinaryOffence | .civilOffenceS71 => false
  | _ => true

theorem paf_limitation_civil_offence_asymmetry :
    pafTrialLimitationYears = 3 ∧
    pafPostSeparationMaxMonths = 6 ∧
    pafExemptFromThreeYearBar .civilOffenceS71 = true ∧
    pafExemptFromSixMonthBar .civilOffenceS71 = false := by
  decide +kernel

def pafS158RevisionText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 158(1) & (3)"
    pdfFile := pafPdf
    pdfPage := 61
    verbatim := "158. Revision of finding and sentence. (1) Any finding or sentence of a court‑martial may be once revised by order of the confirming authority ; | (3) In case of such unavoidable absence the cause thereof shall be duly recorded in the proceedings, and the Court shall proceed with the revision, provided that, if a general court‑martial, it still consists of five officers, or, if a field general or district court‑martial, of three officers." }

def pafS162AAnd162BPart1Text : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Sections 162A(1)–(2) and 162B(1)"
    pdfFile := pafPdf
    pdfPage := 62
    verbatim := "162A. Court of Appeals for Hadd cases.. (1) Any person to whom a court-martial has awarded a sentence of hadd under an Islamic law may, within sixty days from the date of the sentence, prefer an appeal against the finding and sentence of the court-martial to a Court of Appeals consisting of the Chief of the Air Staff or an officer, being a Muslim, designated by him in this behalf, | (2) No sentence awarded by a court-martial as hadd under an Islamic law shall be executedunless it is confirmed by the Court of Appeals. | 162B. Court of Appeals for other than Hudood cases. (1) Any person to whom a court-martial has awarded any one or more of the following punishments: (a) death, (b) imprisonment for a period exceeding three months, (c) dismissal from the service," }

def pafS162BPart2Text : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 162B(1) cont., first proviso, and (2)(f)"
    pdfFile := pafPdf
    pdfPage := 63
    verbatim := "after the commencement of the Pakistan Air Force (Amendment) Act, 1992, may, within thirty days from the promulgation of the sentence, prefer an appeal against the finding or sentence of the Courtmartial to a Court of appeals consisting of an officer designated by the Chief of the Air Staff : | Provided that where an accused has pleaded guilty and has been convicted by a courtmartial on such plea, there shall be no appeal except as to the extent or legality of sentence: | (f) remit the whole or any part of the punishment or mitigate the punishment or commute the punishment for any less punishment or punishments mentioned in this Act." }

def pafHaddAppealDays : Nat := 60
def pafNonHaddAppealDays : Nat := 30
def pafAppealCanEnhance : Bool := false

/-- s. 162B(1): non-Hadd appeal clock runs 30 days from promulgation; guilty-plea convictions
can be appealed only as to extent or legality of sentence. -/
def pafNonHaddAppealTimely (promulgationDay filingDay : Nat) : Bool :=
  withinWindow pafNonHaddAppealDays promulgationDay filingDay

def pafNonHaddAppealScopeAllowed (pleadedGuilty challengingConviction : Bool) : Bool :=
  !(pleadedGuilty && challengingConviction)

def pafS165CustodyExecText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Section 165, first and second provisos"
    pdfFile := pafPdf
    pdfPage := 64
    verbatim := "Provided that in the case of a sentence of imprisonment for a period not exceeding three months, in lieu of a direction that the sentence shall be carried out by confinement in a Civil, Military or Air Force prison, a direction may be made that the sentence shall be carried out by confinement in Air Force custody : | Provided further that on active service a sentence of imprisonment may be carried out by confinement in such place as the officer commanding the forces in the field may from time to time appoint." }

/-- s. 165 first proviso: a sentence of imprisonment "for a period not exceeding three months"
may be directed to be carried out by confinement in Air Force custody in lieu of a Civil,
Military or Air Force prison. This is the threshold of that proviso, not an exhaustive limit:
the **second proviso** separately provides that "on active service" a sentence of imprisonment
may be carried out by confinement "in such place as the officer commanding the forces in the
field may from time to time appoint", with no term limit printed (not modeled as a predicate). -/
def pafAirForceCustodyImprisonmentMaxMonths : Nat := 3

def pafS185And186SuspensionText : StatutoryText :=
  { act := "Pakistan Air Force Act, 1953 (VI of 1953)"
    citation := "Sections 185(1) and 186(b)–(c)"
    pdfFile := pafPdf
    pdfPage := 68
    verbatim := "185. Reconsideration of case after suspension. (1) Where a sentence has been suspended, the case may at any time, and shall, at intervals of not more than four months, be reconsidered by the authority or officer specified in section 180, or by any Air or other officer not below the rank of squadron leader duly authorised by the authority or officer specified in section 180. | (b) if the further sentence is for a period of three months or more and is not suspended under this Act, the offender shall also be committed to prison or Air Force custody for the unexpired portion of the previous sentence, but both sentences shall run concurrently ; and | (c) if the further sentence is for a period of less than three months and is not" }

def pafSuspendedReviewMaxMonths : Nat := 4
def pafSuspendedReactivationMinMonths : Nat := 3

theorem paf_appeals_and_suspension_rules :
    pafHaddAppealDays = 60 ∧
    pafNonHaddAppealDays = 30 ∧
    pafAppealCanEnhance = false ∧
    pafNonHaddAppealTimely 10 40 = true ∧
    pafNonHaddAppealTimely 10 41 = false ∧
    pafNonHaddAppealScopeAllowed true true = false ∧
    pafNonHaddAppealScopeAllowed true false = true ∧
    pafAirForceCustodyImprisonmentMaxMonths = 3 ∧
    pafSuspendedReviewMaxMonths = 4 := by
  decide +kernel


/-! ## 3. Pakistan Navy Ordinance, 1961 (XXXV of 1961) -/

/-! ### 3.1 CNS tenure, retirement exemption, dangling CJCSC references, and release bar -/

def navyS14ATo14CTenureText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Sections 14A(1), 14B(1), and 14C (subs. Act XXXV of 2024; Act XXXV of 2025)"
    pdfFile := navyPdf
    pdfPage := 17
    verbatim := "14A. Appointment of the Chief of the Naval Staff.—(1 )The President shall, on the advice of the Prime Minister, appoint an Admiral as the Chief of the Naval Staff, for a tenure of five (05) years. | 14B. Reappointment and/or extension of the Chief of the Naval Staff.—(1) Notwithstanding anything contained in this Act or any other law for the time being in force, the President, on the advice of the Prime Minister, may reappoint the Chief of the Naval Staff for additional tenure of five (05) years, ** and/or extend the tenure(s) of the Chief of the Naval Staff up to five (05) years, on such terms and conditions, as may be determined by the President, on the advice of the Prime Minister, in the national security interest or exigencies, from time totime. | The retirement age and service limits prescribed for an Admiral, under the Rules and Regulations made under this Ordinance, shall not be applicable to the Chief of the Naval Staff, during his tenure of appointment, re-appointment and/or extension." }

def navyCnsTenureYears : Nat := 5
def navyCnsReappointmentYears : Nat := 5
def navyCnsMaxExtensionYears : Nat := 5
def navyCjcscSectionsOmitted : Bool := true

def navyS4DanglingCjcscText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 4(iva) (ins. Act III of 2020; unamended after Act XXXV of 2025 omitted s. 14D)"
    pdfFile := navyPdf
    pdfPage := 11
    verbatim := "(iva) “Chairman, Joint Chiefs of Staff Committee” means an officer who has been appointed as the Chairman, Joint Chiefs of Staff Committee, by the President, in accordance with Article 243 of the Constitution of the Islamic Republic of Pakistan, read with section 14D;." }

def navyS15DanglingProvisoAndS18ReleaseText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Sections 15 (provisos) and 18(a)"
    pdfFile := navyPdf
    pdfPage := 18
    verbatim := "Provided that the appointment, reappointment, extension, and tenure of the Chief of the Naval Staff shall be determined in accordance with sections 14A, 14B and 14C. | Provided further that the appointment, reappointment, extension, and tenure of the Chairman, Joint Chiefs of Staff Committee shall be determined in accordance with sections 14D, 14E and 14F. | 18. Release on expiry of period of engagement. A chief petty officer or sailor shall be entitled to be released at the expiration of the term of service for which he is engaged unless (a) such expiration occurs, (i) when war is imminent or existing, or (ii) when the strength of the branch of service to which he belongs is five per cent, below its strength," }

/-- Sections 14D–14F were omitted by Act XXXV of 2025, yet s. 4(iva) and s. 15 second proviso
still reference them in the official printed text. -/
def navyHasDanglingCjcscReference : Bool := true

def navyReleaseBranchDeficitThresholdPct : Nat := 5

/-- s. 18: a CPO or sailor is entitled to release on expiry of engagement unless (a)(i) war is
imminent or existing, (a)(ii) "the strength of the branch of service to which he belongs is
five per cent, below its strength", or (b) he is re-engaged.

**Explicit reading of limb (a)(ii):** the printed words neither say "at least" nor name the
baseline. This formalization reads them as the branch's actual strength being 5% **or more**
below its sanctioned strength, so the bar applies iff
`actualStrength * 100 ≤ sanctionedStrength * 95` (i.e. `100 * (sanctioned - actual) ≥ 5 * sanctioned`)
and entitlement requires `sanctionedStrength * 95 < actualStrength * 100`. The limb measures
the branch's EXISTING strength deficit at the expiry date — not the vacancy rate that the
release itself would produce (contrast the Frontier Corps / Coast Guards recruiting rolls,
which ask whether the discharge "would cause the vacancies … to exceed one tenth"). -/
def navyEntitledToReleaseOnExpiry
    (warImminentOrExisting reEngaged : Bool) (actualStrength sanctionedStrength : Nat) : Bool :=
  !warImminentOrExisting &&
  !reEngaged &&
  decide (0 < sanctionedStrength) &&
  decide (sanctionedStrength * (100 - navyReleaseBranchDeficitThresholdPct) < actualStrength * 100)

def navyS13DeemedEnrolmentText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 13"
    pdfFile := navyPdf
    pdfPage := 16
    verbatim := "13. Validity of enrolment. Every person who has for the space of three months been in receipt of pay as a person enrolled under this Ordinance and been borne on the books of any naval ship or naval establishment shall be deemed to have been duly enrolled" }

def navyDeemedEnrolmentMonths : Nat := 3

theorem navy_release_and_enrolment_rules :
    navyCnsTenureYears = 5 ∧
    navyDeemedEnrolmentMonths = 3 ∧
    navyReleaseBranchDeficitThresholdPct = 5 ∧
    navyEntitledToReleaseOnExpiry false false 96 100 = true ∧
    navyEntitledToReleaseOnExpiry false false 95 100 = false ∧
    navyEntitledToReleaseOnExpiry true false 100 100 = false := by
  decide +kernel

/-! ### 3.2 Punishments, deduction cap, and custody clocks -/

def navyS4ShortImprisonmentText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 4(xxxv)"
    pdfFile := navyPdf
    pdfPage := 13
    verbatim := "(xxxv) “short imprisonment” means simple or rigorous imprisonment for a term not exceeding two years ;" }

def navyShortImprisonmentMaxYears : Nat := 2

def navyS81DetentionText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 81(4)"
    pdfFile := navyPdf
    pdfPage := 36
    verbatim := "(4) Detention may be awarded for any term not exceeding six months ; and a sentence of detention shall in all cases involve stoppage of pay during the term of detention, and disrating." }

def navyMaxDetentionMonths : Nat := 6

def navyS83DeductionCapText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 83"
    pdfFile := navyPdf
    pdfPage := 38
    verbatim := "83. Limit of certain deductions. Except when the deductions are made under clauses (a) and (b) of the last preceding section, the total deductions from the pay and allowances of an officer ,chief petty officer or sailor shall not exceed in any one month, one-half of his pay and allowances for that month." }

def navyS82UncappedClausesText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 82(a)–(b) (the two clauses excepted from the s. 83 ceiling)"
    pdfFile := navyPdf
    pdfPage := 37
    verbatim := "(a) all pay and allowances for every day of absence without leave unless a satisfactory explanation is given to the commanding officer and approved, in case of officers, by the Chief of the Naval Staff ; | (b) all pay and allowances, for every day while he is in civil or naval custody or under suspension from duty on a charge for an offence of which he is afterwards convicted by a naval tribunal or a criminal Court and sentenced to imprisonment ;" }

/-- s. 83: "Except when the deductions are made under clauses (a) and (b)" of s. 82 (absence
without leave; custody or suspension followed by conviction and imprisonment), the total
monthly deductions from the pay and allowances of an officer, chief petty officer or sailor
cannot exceed one-half (`2 * deduction ≤ monthlyPay`). Unlike PAF s. 94, which caps only an
enumerated list of clauses and lifts the cap on a sentence of dismissal, Navy s. 83 caps EVERY
s. 82 deduction other than clauses (a)–(b) and prints NO dismissal carve-out. -/
def navyMonthlyDeductionLawful (underClauseAorB : Bool) (deduction monthlyPay : Nat) : Bool :=
  underClauseAorB || decide (2 * deduction ≤ monthlyPay)

def navyS60ChargeAccountText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 60(b)"
    pdfFile := navyPdf
    pdfPage := 29
    verbatim := "(b) having committed a person to naval custody falls without reasonable cause to deliver at the time of such committal, or as soon as practicable, and in any case within forty-eight hours thereafter, to the officer or other person into whose custody the person arrested is committed, an account in writing, signed by himself of the offence with which the person so committed is charged," }

def navyChargeAccountMaxHours : Nat := 48

def navyS90CloseArrestClocksText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 90(2)–(3)"
    pdfFile := navyPdf
    pdfPage := 40
    verbatim := "(2) Every person subject to this Ordinance who has been taken into naval custody and kept under close arrest shall be produced before his commanding officer within a period of 48 hours of such arrest, excluding the time necessary for the journey from the place of arrest to the commanding officer, and no such person shall be detained in custody beyond the said period without authority of the commanding officer. | (3) Whenever any person subject to this Ordinance having been taken into naval custody, remains, under close arrest for a period longer than eight days without being tried summarily or a Court for his trial being ordered to assemble, a special report on the necessity for further delay shall be made by his commanding officer to the Chief of the Naval Staff and a similar report shall be so made every eight days until the person under arrest is released from arrest or tried summarily or such a Court is ordered to assemble." }

def navyCloseArrestProductionMaxHours : Nat := 48
def navyCloseArrestReportIntervalDays : Nat := 8

/-! ### 3.3 Naval tribunals, bounded court-martial sizes, summary trials, and voting -/

def navyS95And96Text : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Sections 95(1) and 96(2)"
    pdfFile := navyPdf
    pdfPage := 41
    verbatim := "95. Naval tribunal. (l) An offence triable under this Ordinance shall be tried by a naval tribunal, namely : (a) general court-martial, (b) district court-martial, (c) summary general court-martial, (d) commanding officer, or such other officer or authority exercising powers of summary trial and punishment as may be prescribed. | (2) A general court-martial shall have an officer not below the substantive rank of commander as president and shall have power to try any person subject to this Ordinance for any offence punishable therein and to pass any sentence authorised thereby." }

def navyS97To99Part1Text : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Sections 97(2), 98(1)(b), 98(2), and 99(1)(a)–(b)"
    pdfFile := navyPdf
    pdfPage := 42
    verbatim := "(2) A district court-martial shall have an officer not below the substantive rank of lieutenant commander as president and shall have power to try any person subject to this Ordinance, who is of the rank of lieutenant or below or a chief petty officer or sailor, and to pass any sentence authorised by this Ordinance not exceeding, (a) in the case of an officer, forfeiture of seniority in rank or forfeiture of time for promotion for a period of one year; and (b) in the case of a chief petty officer or sailor, short imprisonment. | (b) on active service, by an officer commanding a flotilla or squadron not below the substantive rank of commander, | (2) A summary general court-martial shall have an officer not below the substantive rank of a lieutenant commander as president and shall have power to try any person subject to this Ordinance for any offence punishable therein and to pass any sentence authorised thereby. | 99. Composition of courts-martial. (1) A court-martial shall consist of such number of officers of any branch of the Pakistan Navy, who have held commissions for a period of not less than three years and who are of or above the rank of lieutenant as the authority ordering the court-martial may fix, subject to the following limits, namely : (a) a general court-martial shall consist of not less than five and not more than nine such officers; (b) a district court-martial shall consist of not less than three and not more than seven such officers; and" }

def navyS99Part2And101Text : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Sections 99(1)(c), 99(3)–(4), and 101(1)–(2)"
    pdfFile := navyPdf
    pdfPage := 43
    verbatim := "(c) a summary general court-martial shall consist of not less than three and not more than five such officers. | (3) The officer who orders a court-martial shall not be a member of the court-martial; and no court-martial shall consist of officers all of whom belong to the same ship or naval establishment. | (4) A court-martial for the trial of an officer shall not include more than one member, who is below the rank of such officer. | 101. Quorum and dissolution of courts-martial. (1) If at any time after a court-martial has been sworn and before the president has signed the finding and sentence, if any, the president or the judge advocate dies or is otherwise unable to attend, the court shall be dissolved. | (2) The proceedings of a court-martial shall be valid notwithstanding the absence of one or more of the members other than the president, so long as the number of members present throughout the proceedings is not reduced below the minimum required by this Ordinance to constitute the court; otherwise the court shall be dissolved." }

/-- The three kinds of Naval courts-martial under s. 95(1)(a)–(c) (distinct from CO/other
summary trial under s. 95(1)(d)). -/
inductive NavyCourtMartialKind where
  | general
  | district
  | summaryGeneral
  deriving DecidableEq, Repr

def navyCourtMartialKindsCount : Nat := 3
def navyAllCmMinCommissionYears : Nat := 3
def navyGcmMinOfficers : Nat := 5
def navyGcmMaxOfficers : Nat := 9
def navyDcmMinOfficers : Nat := 3
def navyDcmMaxOfficers : Nat := 7
def navySgcmMinOfficers : Nat := 3
def navySgcmMaxOfficers : Nat := 5
def navyMaxMembersJuniorToAccusedOfficer : Nat := 1
def navyDcmOfficerMaxSeniorityMonths : Nat := yearsToMonths 1
def navyDcmSailorMaxImprisonmentMonths : Nat := yearsToMonths 2

def navyMinOfficers : NavyCourtMartialKind → Nat
  | .general        => navyGcmMinOfficers
  | .district       => navyDcmMinOfficers
  | .summaryGeneral => navySgcmMinOfficers

def navyMaxOfficers : NavyCourtMartialKind → Nat
  | .general        => navyGcmMaxOfficers
  | .district       => navyDcmMaxOfficers
  | .summaryGeneral => navySgcmMaxOfficers

/-- s. 99(1), (3), (4): full composition validity check for a Naval court-martial. Unlike Army
and Air Force, the Navy imposes BOTH lower and upper officer limits, a uniform 3-year
commission and Lieutenant floor across all three kinds, a ban on single-ship/establishment
panels, a ban on the convening officer sitting, and at most 1 member junior to an accused
officer. -/
def navyCmCompositionValid
    (k : NavyCourtMartialKind)
    (officers minCommYears : Nat)
    (allAtLeastLieutenant conveningOfficerSits allFromSameShipOrEstab accusedIsOfficer : Bool)
    (membersJuniorToAccused : Nat) : Bool :=
  decide (navyMinOfficers k ≤ officers) &&
  decide (officers ≤ navyMaxOfficers k) &&
  decide (navyAllCmMinCommissionYears ≤ minCommYears) &&
  allAtLeastLieutenant &&
  !conveningOfficerSits &&
  !allFromSameShipOrEstab &&
  (!accusedIsOfficer || decide (membersJuniorToAccused ≤ navyMaxMembersJuniorToAccusedOfficer))

theorem navy_bounded_court_martial_composition_gates :
    navyCmCompositionValid .general 5 3 true false false true 1 = true ∧
    navyCmCompositionValid .general 9 3 true false false true 1 = true ∧
    navyCmCompositionValid .general 10 3 true false false true 0 = false ∧
    navyCmCompositionValid .general 5 3 true false false true 2 = false ∧
    navyCmCompositionValid .general 5 3 true false true false 0 = false ∧
    navyCmCompositionValid .district 7 3 true false false false 0 = true ∧
    navyCmCompositionValid .district 8 3 true false false false 0 = false ∧
    navyCmCompositionValid .district 3 2 true false false false 0 = false ∧
    navyCmCompositionValid .summaryGeneral 5 3 true false false false 0 = true ∧
    navyCmCompositionValid .summaryGeneral 6 3 true false false false 0 = false := by
  decide +kernel

def navyS102And103SummaryText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Sections 102(1)–(3) and 103"
    pdfFile := navyPdf
    pdfPage := 44
    verbatim := "102. Powers of commanding officers in respect of summary trial. (1) Subject to the provisions of this section, a Chief petty officer or sailor may be summarily tried by the officer in command of the naval ship or naval establishment to which the offender belongs either at the time of the commission of the offence or at the time of the trial, and may be awarded such punishment as may be prescribed. | (2) This section applies to every offence under this Ordinance other than an offence punishable with death or with hadd under any Islamic law. | (3) A commanding officer shall not have power under this section to award a sentence of imprisonment or detention for any term exceeding three months. | 103. Powers of other authorities in respect of summary trial. The Chief of the Naval Staff or any prescribed officer empowered by him in the behalf may in the prescribed manner and to such extent as may be specified by the Chief of the Naval Staff, summarily try an officer of the rank of lieutenant or below charged with an offence under this Ordinance and award any punishment authorised by this Ordinance not exceeding forfeiture of seniority in rank or forfeiture of time for promotion for period of six months." }

def navyCoSummaryMaxImprisonmentOrDetentionMonths : Nat := 3
def navyCnsSummaryOfficerMaxSeniorityMonths : Nat := 6

/-- s. 102(2)–(3): whether a Naval CO summary trial sentence of `months` imprisonment/detention
is within jurisdiction. **Unmodeled statutory precondition:** s. 102(1) confines commanding
officers' summary trial to "a Chief petty officer or sailor", tried by the officer in command
of the naval ship or naval establishment to which the offender belongs at the time of the
offence or of the trial. Officers are outside s. 102 altogether (an officer of the rank of
lieutenant or below may instead be summarily tried under s. 103); this predicate assumes the
accused is a chief petty officer or sailor. -/
def navyCoSummaryLawful (isDeathOrHadd : Bool) (months : Nat) : Bool :=
  !isDeathOrHadd && decide (months ≤ navyCoSummaryMaxImprisonmentOrDetentionMonths)

def navyS105And106LimitationText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Sections 105(1)–(4) and 106(2)–(3)"
    pdfFile := navyPdf
    pdfPage := 45
    verbatim := "105. Period of limitation for trial. (1) Save as provided in subsection (2), no trial by naval tribunal of any person subject to this Ordinance for any offence shall be commenced after the expiration of period of three years from the date of the commission of such offence. | (2) The provisions of subs-section (1) shall not apply to a trial for an offence of desertion or fraudulent enrolment or for any of the offences relating to mutiny or espionage or for any of those mentioned in section 63. | (3) In computing the period of time mentioned in sub-section (1), any time spent by such person as a prisoner of war, or in any enemy territory, or in evading arrest after the alleged commission of the offence, shall be excluded. | (4) Notwithstanding anything contained in sub-section (2), no trial for an offence of desertion (other than desertion on active service) or of fraudulent enrolment shall be commenced, if the person concerned (not being an officer) has, subsequently to the alleged commission of the offence, served continuously in an exemplary manner for not less than three years with any portion of the armed forces. | (2) Save as provided in sub-section (3), no such person as aforesaid shall be tried for an offence, unless his trial commences within six months of his ceasing to be subject to this Ordinance. | (3) The provisions of sub-section (2) shall not apply to the trial of any such person as aforesaid for an offence of desertion or fraudulent enrolment or for any of the offences relating to mutiny or espionage or for any of those mentioned in section 63." }

def navyTrialLimitationYears : Nat := 3
def navyExemplaryServiceBarYears : Nat := 3
def navyPostSeparationMaxMonths : Nat := 6
def navyExcludesEnemyTerritory : Bool := true

inductive NavyLimitationOffence where
  | desertionActiveService
  | desertionNotActiveService
  | fraudulentEnrolment
  | mutiny
  | espionage       -- uniquely enumerated by name in the Navy Ordinance!
  | propertyS63
  | civilOffenceS78 -- NOT exempted in either s. 105(2) or s. 106(3)
  | ordinaryOffence
  deriving DecidableEq, Repr

def navyExemptFromThreeYearBar : NavyLimitationOffence → Bool
  | .ordinaryOffence | .civilOffenceS78 => false
  | _ => true

def navyExemptFromSixMonthBar : NavyLimitationOffence → Bool
  | .ordinaryOffence | .civilOffenceS78 => false
  | _ => true

/-- **Navy limitation symmetry:** unlike the Army Act (ss. 91/92) and Air Force Act
(ss. 120/121), the Navy Ordinance uses the exact same five exempted offence classes in BOTH
s. 105(2) (3-year bar) and s. 106(3) (6-month post-separation bar), uniquely enumerating
espionage and omitting civil offences from both. -/
theorem navy_limitation_carveouts_symmetric (o : NavyLimitationOffence) :
    navyExemptFromThreeYearBar o = navyExemptFromSixMonthBar o := by
  cases o <;> rfl

def navyS109ObjectionText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 109(3)"
    pdfFile := navyPdf
    pdfPage := 46
    verbatim := "(3) If objection is made in respect of the president, and allowed by one-half or more of the officers entitled to vote, the Court shall adjourn until a new president is appointed by the convening authority." }

def navyS111VotingText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 111(1)–(2)"
    pdfFile := navyPdf
    pdfPage := 47
    verbatim := "111. Voting by members. (1) Every decision of a court-martial shall be passed by an absolute majority of votes; and where there is an equality of votes on either the finding or the sentence, the decision shall be in favor of the accused: | Provided that no sentence of death shall be passed without the concurrence, in the case of a general court-martial of at least two-thirds of the members, and in the case of a summary general court-martial of all the members of the Court ; | (2) In matters other than an objection under section 109 or a finding or a sentence, the president shall have a second or casting vote." }

/-- s. 111(1) proviso 1: death sentence voting test in Naval courts-martial (`≥ 2/3` on GCM
with `5 ≤ n ≤ 9`, and unanimous on SGCM with `3 ≤ n ≤ 5`). Impossible tallies with
`votesForDeath > totalMembers` never pass. -/
def navyDeathVotePasses (k : NavyCourtMartialKind) (votesForDeath totalMembers : Nat) : Bool :=
  match k with
  | .general =>
      decide (navyGcmMinOfficers ≤ totalMembers) &&
      decide (totalMembers ≤ navyGcmMaxOfficers) &&
      isAtLeastTwoThirds votesForDeath totalMembers
  | .summaryGeneral =>
      decide (navySgcmMinOfficers ≤ totalMembers) &&
      decide (totalMembers ≤ navySgcmMaxOfficers) &&
      isUnanimous votesForDeath totalMembers
  | .district => false

/-- On a 5-member Naval GCM, 2/3 requires 4 votes; on the maximum 9-member Naval GCM, 2/3
requires exactly 6 votes (5 fails because `3 * 5 = 15 < 18`); on a 5-member SGCM, death
requires all 5 votes. -/
theorem navy_death_voting_thresholds :
    navyDeathVotePasses .general 3 5 = false ∧
    navyDeathVotePasses .general 4 5 = true ∧
    navyDeathVotePasses .general 5 9 = false ∧
    navyDeathVotePasses .general 6 9 = true ∧
    navyDeathVotePasses .general 10 9 = false ∧
    navyDeathVotePasses .summaryGeneral 4 5 = false ∧
    navyDeathVotePasses .summaryGeneral 5 5 = true ∧
    navyDeathVotePasses .summaryGeneral 6 5 = false ∧
    navyDeathVotePasses .district 7 7 = false := by
  decide +kernel

def navyS133RevisionText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 133(1) & (3)"
    pdfFile := navyPdf
    pdfPage := 54
    verbatim := "133. Power of confirming authority to return the finding and sentence to the Court for revision. (1) Any finding or sentence of a court-martial may be revised by it by order of the confirming authority but only once ; | (3) In the case of unavoidable absence of any of its members the cause whereof shall be duly recorded in the proceedings, the court shall proceed with the revision, unless the president himself is absent or the number of member present is less than the minimum required to constitute the Court under section 99 in which case the court shall be dissolved" }

def navyS138ACourtOfAppealsText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 138A(1)–(2) (ins. Ord. 37 of 1984; subs. Act 29 of 1992)"
    pdfFile := navyPdf
    pdfPage := 56
    verbatim := "138A. Court of appeals. (1) There shall be a court of appeals which shall hear appeals against the finding and sentence of a court-martial in a case punishable with hadd under an Islamic law or when a person has been sentenced to death, imprisonment for a term exceeding three months or dismissal from service.. | (2) The court of appeals shall be appointed by the Chief of the Naval Staff and shall consist of officers of suitable rank and qualification who are eligible to serve on a court-martial." }

def navyS138ASub5HearingText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 138A(5), proviso"
    pdfFile := navyPdf
    pdfPage := 57
    verbatim := "Provided that no order under this sub-section shall be made to the prejudice of the accused unless he has been afforded an opportunity of being heard either personally or by his defending officer or his counsel." }

/-- Unlike Army ss. 133A–133B (60/40 days) and Air Force ss. 162A–162B (60/30 days), Navy
s. 138A prints NO statutory filing day-count in the Ordinance. -/
def navyCourtOfAppealsPrintedDays : Option Nat := none
def navyAppealMinImprisonmentExclMonths : Nat := 3

def navyS143CustodyExecText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Section 143, first and second provisos"
    pdfFile := navyPdf
    pdfPage := 58
    verbatim := "Provided that in the case of a sentence of imprisonment for a period not exceeding three months, the sentence may be directed to be carried out by confinement in naval custody instead of a prison: | Provided further that on active service a sentence of imprisonment may be carried out by confinement in such place as the officer commanding the naval forces may from time to time appoint." }

/-- s. 143 first proviso: a sentence of imprisonment "for a period not exceeding three months"
may be directed to be carried out by confinement in naval custody instead of a prison. This is
the threshold of that proviso, not an exhaustive limit: the **second proviso** separately
provides that "on active service" a sentence of imprisonment may be carried out by confinement
"in such place as the officer commanding the naval forces may from time to time appoint", with
no term limit printed (not modeled as a predicate). -/
def navyCustodyImprisonmentMaxMonths : Nat := 3

def navyS160And161SuspensionText : StatutoryText :=
  { act := "Pakistan Navy Ordinance, 1961 (XXXV of 1961)"
    citation := "Sections 160(1) and 161(b)"
    pdfFile := navyPdf
    pdfPage := 62
    verbatim := "160. Reconsideration of case after suspension. (1) Where a sentence has been suspended, the case may at any time, and shall, at intervals of not more than four months, be reconsidered by the authority or officer specified in section 155, or by an officer not below the rank of lieutenant commander duly authorised by the authority or officer specified in section 155. | (b) if the further sentence is for a period of three months or more and is not suspended under this Ordinance, the offender shall also be committed to prison or naval custody for the unexpired portion of the previous sentence, but both sentences shall run concurrently ; and" }

def navySuspendedReviewMaxMonths : Nat := 4
def navySuspendedReactivationMinMonths : Nat := 3

theorem navy_summary_appeal_and_suspension_rules :
    navyCoSummaryLawful false 3 = true ∧
    navyCoSummaryLawful false 4 = false ∧
    navyCoSummaryLawful true 1 = false ∧
    navyCnsSummaryOfficerMaxSeniorityMonths = 6 ∧
    navyCourtOfAppealsPrintedDays = none ∧
    navyCustodyImprisonmentMaxMonths = 3 ∧
    navySuspendedReviewMaxMonths = 4 := by
  decide +kernel


/-! ## 4. Defense Forces of Pakistan Act, 2026 (Act No. XLVII of 2026) -/

def dfS1CommencementText : StatutoryText :=
  { act := "Defense Forces of Pakistan Act, 2026 (Act No. XLVII of 2026)"
    citation := "Preamble date and Section 1(1)–(2)"
    pdfFile := dfPdf
    pdfPage := 2
    verbatim := "THE DEFENSE FORCES OF PAKISTAN ACT, 2026 | 20th August, 2026 | 1. Short title and commencement.__ (1) This Act shall be called the Defense Forces of Pakistan Act, 2026. | (2) It shall come into force at once and shall be deemed to have taken effect from the thirteenth day of November two thousand and twenty-five." }

def dfAssentDate : CalendarDate := { year := 2026, month := 8, day := 20 }
def dfDeemedEffectiveDate : CalendarDate := { year := 2025, month := 11, day := 13 }

def dfS2OverrideAndTypoText : StatutoryText :=
  { act := "Defense Forces of Pakistan Act, 2026 (Act No. XLVII of 2026)"
    citation := "Section 2(1)–(2)"
    pdfFile := dfPdf
    pdfPage := 2
    verbatim := "2. Act to override other laws.__ (1) The provisions of this Act, rules and regulations made, instructions, notifications and orders issued hereunder shall apply notwithstanding anything to the contrary contained in any other law, rules, regulations, instructions, notifications and orders and such laws, rules, regulation, instructions, notifications and orders shall, to the extent of any inconsistency, cease to have effect. | (2) Without prejudice to the generality of the foregoing, no provision of the Pakistan Army Act, 1952, the Pakistan Air Force Act, 1953, the Pakistan Navy Ordinance, 1967, the Cantonments Act, 1924 or any other law relating to the members of the Armed Forces shall be construed in a manner which is inconsistent with the provisions of this Act." }

/-- Printed statutory citation typo in s. 2(2): the Act prints `"the Pakistan Navy Ordinance,
1967"` whereas the actual Pakistan Navy Ordinance is **1961** (XXXV of 1961). -/
def dfPrintedNavyOrdinanceYear : Nat := 1967
def actualNavyOrdinanceYear : Nat := 1961

def dfS3HeadquartersText : StatutoryText :=
  { act := "Defense Forces of Pakistan Act, 2026 (Act No. XLVII of 2026)"
    citation := "Section 3(1)–(2)"
    pdfFile := dfPdf
    pdfPage := 2
    verbatim := "3. Establishment of the Defense Forces Headquarters.__ (1) There shall be established a Defense Forces Headquarters, which shall be the headquarters of the Armed Forces. | (2) The Defense Forces Headquarters shall function under the command and authority of the Chief of the Defense Forces, who shall be the principal military advisor to the Prime Minister on national security, defense and all matters relating to the Armed Forces." }

def dfS3Sub3ToS8Text : StatutoryText :=
  { act := "Defense Forces of Pakistan Act, 2026 (Act No. XLVII of 2026)"
    citation := "Sections 3(3), 4(2), 5, 6, 7, and 8"
    pdfFile := dfPdf
    pdfPage := 3
    verbatim := "(3) The Chief of the Defense Forces shall have the operational command and control of the Armed Forces, and shall be responsible to the Federal Government for all matters relating to such command and control. | (2) The Chief of the Defense Forces may retire, release, accept or reject resignation of, or discharge from the service, or retain in service, or relax age or service limit of retirement of any person subject to the laws relating to the Armed Forces, but excluding those appointed under Article 243 of the Constitution. | 5. Power to make rules and regulations.__ The Federal Government may, from time to time, make rules and regulations for the purposes of carrying into effect the provisions of this Act. | 6. Power to issue instructions etc.__ The Chief of the Defense Forces may, from time to time, issue instructions and orders for carrying into effect the provisions of this Act and the rules and regulations made hereunder. | 7. Removal of difficulties.__ If any difficulty arises in giving effect to the provisions of this Act and to remove any inconsistency between this Act and any other law, for the time being in force, the President may, by an order, remove such difficulty. | 8. Savings.__ Any rules, regulations, instructions, notifications, orders already made or issued or actions taken prior to the commencement of this Act, so far as they are not inconsistent with the provisions of this Act, shall be deemed to have been validly made, issued or taken and shall take effect from the thirteenth day of November two thousand and twenty-five." }

/-- s. 4(2): whether the Chief of the Defense Forces may exercise retirement, retention,
discharge, or age/service-limit relaxation powers over a person. Explicitly excluded for
appointees under Article 243 of the Constitution. -/
def dfCdfMayRelaxOrAdministerService
    (subjectToArmedForcesLaw appointedUnderArt243 : Bool) : Bool :=
  subjectToArmedForcesLaw && !appointedUnderArt243

/-- s. 7: Presidential removal-of-difficulties power carries no statutory sunset period. -/
def dfRemovalOfDifficultiesSunsetYears : Option Nat := none

/-- **Defense Forces Act 2026 rules, retrospective overlap, and printed typo:**
s. 1(2) and s. 8 backdate the Act to 13 November 2025 (14 days BEFORE Army s. 8G's 27 November
2025 abolition of CJCSC); s. 2(2) misprints the Pakistan Navy Ordinance year as `1967` rather
than `1961`; and s. 4(2) bars CDF retirement-relaxation power over Article 243 appointees. -/
theorem defense_forces_2026_rules_and_anomalies :
    dfDeemedEffectiveDate = { year := 2025, month := 11, day := 13 } ∧
    armyCjcscAbolitionDate.day - dfDeemedEffectiveDate.day = 14 ∧
    dfPrintedNavyOrdinanceYear ≠ actualNavyOrdinanceYear ∧
    dfCdfMayRelaxOrAdministerService true false = true ∧
    dfCdfMayRelaxOrAdministerService true true = false ∧
    dfCdfMayRelaxOrAdministerService false false = false ∧
    dfRemovalOfDifficultiesSunsetYears = none := by
  decide +kernel


/-! ## 5. Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959) -/

def rangersPo19OverrideText : StatutoryText :=
  { act := "West Pakistan Rangers (Administration and Control) Order, 1972 (P.O. No. 19 of 1972)"
    citation := "Article 2 (printed as an integral part of the Pakistan Rangers Ordinance, 1959)"
    pdfFile := rangersPdf
    pdfPage := 3
    verbatim := "2. Vesting of superintendence, etc., of the West Pakistan Rangers in the Federal Government. Notwithstanding anything contained in the West Pakistan Rangers (Reconstitution) Order, 1971, or the West Pakistan Rangers Ordinance, 1959, or any other law for the time being in force, the superintendence, control and administration of the West Pakistan Rangers constituted under the said Ordinance shall vest in the Federal Government" }

def rangersS1CsaOverrideText : StatutoryText :=
  { act := "Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)"
    citation := "Section 1(3) (added by Ord. XIII of 1985)"
    pdfFile := rangersPdf
    pdfPage := 4
    verbatim := "(3) The provisions of this Ordinance and the rules made thereunder shall have effect notwithstanding anything contained in the Civil Servants Act, 1973 (LXXI of 1973), and the rules made thereunder." }

def rangersS2DeemedMemberText : StatutoryText :=
  { act := "Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)"
    citation := "Section 2(g), proviso"
    pdfFile := rangersPdf
    pdfPage := 5
    verbatim := "Provided that every person who has for the space of six months been in receipt of pay as a member of the Pakistan Rangers and been borne on the rolls of the Pakistan Rangers, shall be deemed to be a member of the Force, notwithstanding that he has not signed a recruiting roll;" }

/-- s. 2(g) proviso: 6 months of pay and roll-bearing triggers deemed Rangers membership (twice
the 3-month rule in the Army, Air Force, and Navy statutes). -/
def rangersDeemedMembershipMonths : Nat := 6

def rangersS13HeadingAndPropertyText : StatutoryText :=
  { act := "Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)"
    citation := "Section 13 (marginal heading and clause (g)(iv))"
    pdfFile := rangersPdf
    pdfPage := 8
    verbatim := "13. Offences punishable with transportation for life or rigorous imprisonment for seven years. Any member of the Force who– | (iv) wilfully destroys, damages or injures any property of the value of five hundred rupees or more, placed in his charge; or" }

def rangersS13BodyPenaltyText : StatutoryText :=
  { act := "Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)"
    citation := "Section 13, concluding penalty clause (subs. W.P. Ord. XXXVI of 1962)"
    pdfFile := rangersPdf
    pdfPage := 9
    verbatim := "shall be punished with rigorous imprisonment for a term which may extend to fourteen years in respect of offences described in clauses (a) to (f), and to seven years in respect of offences described in clause (g)." }

def rangersS13ClauseAToFMaxYears : Nat := 14
def rangersS13ClauseGMaxYears : Nat := 7
def rangersS13PropertyThresholdRupees : Nat := 500
/-- Marginal-heading anomaly in s. 13: the heading still prints `"transportation for life or
rigorous imprisonment for seven years"`, whereas W.P. Ord. XXXVI of 1962 amended the body to
14 years RI for clauses (a)–(f) and 7 years RI for clause (g). -/
def rangersS13HeadingMismatchesBody : Bool := true

def rangersS14LessHeinousText : StatutoryText :=
  { act := "Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)"
    citation := "Section 14, concluding penalty clause"
    pdfFile := rangersPdf
    pdfPage := 10
    verbatim := "shall be punished with imprisonment for a term which may extend to one year or with fine which may extend to three months’ pay or with both." }

def rangersS14MaxImprisonmentYears : Nat := 1
def rangersS14MaxFinePayMonths : Nat := 3

def rangersS15DepartmentalLadderText : StatutoryText :=
  { act := "Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)"
    citation := "Section 15(1)(b)–(d), provisos, (1B), and (1C) (subs. Ord. XIII of 1985; Act XIV of 1992)"
    pdfFile := rangersPdf
    pdfPage := 11
    verbatim := "(b) fine to any amount not exceeding one month’s pay and allowances; | (c) detention in quarters for a term not exceeding one month; | (d) rigorous imprisonment for a term not exceeding two years with or without drill, extra guard, fatigue or other duty; | Provided that the punishments specified in clauses (c) and (d) shall not be awarded to a member of the Force of and above the rank of Sub-Inspector : | Provided further that no disciplinary action against a member of the Force shall be taken without providing him an opportunity of being heard. | Provided that a Commandant shall not award imprisonment for a term exceeding one year or, in the case of a member holding the rank of Sub-Inspector and above, the punishment of reduction in rank, removal, dismissal or compulsory retirement from service. | Provided that the Commandant shall not delegate powers of reduction in rank, removal, dismissal or compulsory retirement from service or award of rigorous imprisonment exceeding thirty days." }

def rangersS15Sub2PettyText : StatutoryText :=
  { act := "Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)"
    citation := "Section 15(2)(a)"
    pdfFile := rangersPdf
    pdfPage := 12
    verbatim := "(2) The Director-General, the Deputy Director-General, or any other officer of the Force not below the rank of a Company Commander, commanding a separate detachment or an out-post or in temporary command at headquarters during the absence of his superiors in the Force may, in a summary manner, award to any member of the Force, who is not a gazetted officer and who is subject to his authority, any of the following punishments for the commission of any petty offence against discipline | (a) confinement for not more than seven days in the quarter-guard or such other place as may be considered suitable with forfeiture of all emoluments during its continuance;" }

def rangersDgMaxFinePayMonths : Nat := 1
def rangersDgMaxDetentionMonths : Nat := 1
def rangersDgMaxRiMonths : Nat := yearsToMonths 2
def rangersCommandantMaxImprisonmentMonths : Nat := yearsToMonths 1
def rangersCommandantDelegateMaxRiDays : Nat := 30
def rangersPettySummaryMaxConfinementDays : Nat := 7

/-- s. 15(1) provisos: departmental detention/RI cannot be awarded to Sub-Inspector and above,
and NO disciplinary action can be taken without an opportunity of being heard. -/
def rangersDepartmentalRiLawful
    (heard isSubInspectorOrAbove : Bool) (maxMonths riMonths : Nat) : Bool :=
  heard && !isSubInspectorOrAbove && decide (riMonths ≤ maxMonths)

def rangersS15BToS20Text : StatutoryText :=
  { act := "Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)"
    citation := "Sections 15B(3), 16, 19, and 20(1), (3)"
    pdfFile := rangersPdf
    pdfPage := 13
    verbatim := "(3) Notwithstanding anything contained in any other law for the time being in force, all suits and proceedings (whether civil or criminal) against any person which may lawfully be brought for anything done or intended to be done under the powers conferred by, or in pursuance of, any provision of this Ordinance or the rules made thereunder, shall be commenced within three months after the act complained of was committed, and not otherwise, and notice in writing of such suit or proceedings and of the cause thereof shall be given to the defendant or his superior officer one month at least before the commencement of the suit or proceedings. | 16. Imprisonment for 90 days to result in dismissal. A member of the Force who is sentenced to a term of imprisonment for ninety days or more shall be deemed to have been dismissed from the Force. | 19. Sanction of prosecution. Notwithstanding anything to the contrary in any law, a member of the Force shall not be prosecuted under section 13 or section 14 or for any offence committed within ten miles of the border before a Court other than that mentioned in section 20 without the previous sanction, in the case of a gazetted officer, of Government, and in the case of other ranks, of the Director-General. | (1) Government may invest the Commandant or any other officer with the powers of a magistrate of first class for the purposes of inquiring into or trying any offence committed by a member of the Force not punishable with death. | (3) Notwithstanding anything contained in the said Code, the Commandant or any other officer trying an offence summarily, may pass a sentence of imprisonment for a term not exceeding six months." }

def rangersS20Sub4AppealText : StatutoryText :=
  { act := "Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)"
    citation := "Section 20(4)"
    pdfFile := rangersPdf
    pdfPage := 14
    verbatim := "(4) In all cases decided by the Commandant or any other officer as a magistrate, a person aggrieved may within thirty days of the order appeal to the Director-General or any other officer specially empowered in this behalf by Government." }

def rangersSuitLimitationMonths : Nat := 3
def rangersSuitPriorNoticeMinMonths : Nat := 1
def rangersDeemedDismissalMinDays : Nat := 90
def rangersBorderSanctionMiles : Nat := 10
def rangersSummaryMagistrateMaxMonths : Nat := 6
def rangersMagisterialAppealDays : Nat := 30

/-- s. 16: a sentence of imprisonment of 90 days or more triggers automatic deemed dismissal. -/
def rangersDeemedDismissed (imprisonmentDays : Nat) : Bool :=
  decide (rangersDeemedDismissalMinDays ≤ imprisonmentDays)

/-- s. 20(4): 30-day appeal window from a magisterial order under s. 20. -/
def rangersMagisterialAppealTimely (orderDay filingDay : Nat) : Bool :=
  withinWindow rangersMagisterialAppealDays orderDay filingDay

def rangersSchedulesText : StatutoryText :=
  { act := "Pakistan Rangers Ordinance, 1959 (W.P. Ordinance XIV of 1959)"
    citation := "First Schedule and Second Schedule"
    pdfFile := rangersPdf
    pdfPage := 15
    verbatim := "You are required to serve in the Pakistan Rangers for such period as may be prescribed by Government. | After the expiry of your tenure you may apply for your discharge which may be granted to you two months after the date of your application provided you are not on active duty. | You are required to serve in the Pakistan Rangers for a period of three years." }

/-- First Schedule: discharge "may be granted" two months after the date of application,
"provided you are not on active duty". **Unmodeled statutory gates:** the application can be
made only "After the expiry of your tenure" — i.e. after serving "for such period as may be
prescribed by Government" — and the grant is discretionary ("may be granted"), unlike the
Frontier Corps / Coast Guards rolls ("you will be granted your discharge"). -/
def rangersDischargeNoticeMonths : Nat := 2
def rangersDeputationTermYears : Nat := 3

/-- **Rangers departmental-vs-magisterial inversion and clocks:**
Remarkably, when trying an offence summarily as a First Class Magistrate under s. 20(3), a
Commandant's imprisonment ceiling is **6 months**, strictly lower than his own **12-month**
summary departmental cap (s. 15(1B)) and the DG's **24-month** departmental RI cap (s. 15(1)(d)).
Also verifies the 90-day deemed dismissal boundary and 30-day appeal clock. -/
theorem rangers_punishment_inversion_and_clocks :
    rangersSummaryMagistrateMaxMonths = 6 ∧
    rangersCommandantMaxImprisonmentMonths = 12 ∧
    rangersDgMaxRiMonths = 24 ∧
    rangersSummaryMagistrateMaxMonths < rangersCommandantMaxImprisonmentMonths ∧
    rangersCommandantMaxImprisonmentMonths < rangersDgMaxRiMonths ∧
    rangersDeemedDismissed 89 = false ∧
    rangersDeemedDismissed 90 = true ∧
    rangersDepartmentalRiLawful false false 24 6 = false ∧
    rangersDepartmentalRiLawful true true 24 6 = false ∧
    rangersDepartmentalRiLawful true false 24 24 = true ∧
    rangersMagisterialAppealTimely 10 40 = true ∧
    rangersMagisterialAppealTimely 10 41 = false := by
  decide +kernel


/-! ## 6. Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959) -/

def fcS2DeemedMemberText : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "Section 2(g), proviso"
    pdfFile := fcPdf
    pdfPage := 4
    verbatim := "Provided that every person who has from the date of enrolment been in the receipt of pay as a member of the Frontier Corps and has been borne on its roll shall be deemed to be a member of the Frontier Corps notwithstanding that he has not signed the said recruiting roll and affirmation;" }

/-- s. 2(g) proviso: unlike Armed Forces (3 months) and Pakistan Rangers (6 months), receipt of
pay and roll-bearing from the date of enrolment (0-month waiting period) deems membership. -/
def fcDeemedMembershipWaitMonths : Nat := 0

def fcS8MoreHeinousAndTribunalText : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "Section 8(1) penalty, proviso, and (2)"
    pdfFile := fcPdf
    pdfPage := 6
    verbatim := "shall be punishable, in the case of clause (a), with death or imprisonment for a term which may extend to fourteen years, and in other cases, with imprisonment for life or for a period of not less than seven years, or with imprisonment for a term which may extend to fourteen years, or with fine which may extend to three months’ pay and allowances excluding warm clothing and half mounting allowances, or with fine to that extent in addition to such sentence of * * * imprisonment: | Provided that if any member of the Frontier Corps while on active service with a force beyond the limits of Pakistan commits any offence described in clause (c), clause (d) or clause (dd), he may be punished with death. | (2) If any member of the Frontier Corps is charged with committing any offence described in clause (a) of sub-section (1), or an offence punishable under the proviso to that sub-section, or the offence of murder, he may, notwithstanding anything contained in this Ordinance or in any other law for the time being in force, be summarily tried for such offence by the Political Officer * * * sitting with two other officers appointed by the Political Officer in consultation with the Commandant for such purpose." }

def fcS8Sub3And4CapitalExecutionText : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "Section 8(3)–(4)"
    pdfFile := fcPdf
    pdfPage := 7
    verbatim := "Provided that, if circumstances permit, not less than one such officer shall be a person appointed under section 5. | (4) Notwithstanding anything contained in any other law for the time being in force, if in a trial under sub-section (2) one or both of the officers sitting with the Political Officer concur with him in finding the accused person guilty of an offence referred to in that sub-section, and if the Political Officer considers the case one in which a sentence of death should be passed, he may, in passing such sentence, direct that the accused person shall be forthwith shot to death, and such sentence shall be carried out in accordance with such direction." }

def fcS8MaxTermYears : Nat := 14
def fcS8OtherCasesMinYears : Nat := 7
def fcS8MaxFinePayMonths : Nat := 3
def fcSummaryCapitalTribunalSize : Nat := 3
def fcSummaryCapitalTribunalAppointedOfficers : Nat := 2

/-- s. 8(4): in the 3-officer Frontier Corps summary capital tribunal (Political Officer + 2
appointed officers), a direction that the accused "be forthwith shot to death" has two
distinct statutory conditions:
1. **Guilty finding:** "one or both of the officers sitting with the Political Officer concur
   with him in finding the accused person guilty". The sitting officers' concurrence goes to
   the FINDING OF GUILT only, so guilt needs the Political Officer plus ≥ 1 of the 2 sitting
   officers (≥ 2 of 3, not unanimity).
2. **Death warranted:** "the Political Officer considers the case one in which a sentence of
   death should be passed". Whether death is warranted is the Political Officer's decision
   alone; s. 8(4) gives the sitting officers no vote on sentence.

`politicalOfficerGuiltyAndDeath` bundles the Political Officer's own guilty finding with his
determination that death should be passed; `sittingOfficersConcurringInGuilt` counts the
sitting officers who concur in the guilty finding. -/
def fcSummaryCapitalDeathLawful
    (politicalOfficerGuiltyAndDeath : Bool) (sittingOfficersConcurringInGuilt : Nat) : Bool :=
  politicalOfficerGuiltyAndDeath &&
  decide (1 ≤ sittingOfficersConcurringInGuilt) &&
  decide (sittingOfficersConcurringInGuilt ≤ fcSummaryCapitalTribunalAppointedOfficers)

theorem fc_s8_summary_capital_tribunal_voting :
    fcSummaryCapitalTribunalSize = 1 + fcSummaryCapitalTribunalAppointedOfficers ∧
    fcSummaryCapitalDeathLawful true 1 = true ∧
    fcSummaryCapitalDeathLawful true 2 = true ∧
    fcSummaryCapitalDeathLawful true 0 = false ∧
    fcSummaryCapitalDeathLawful false 2 = false := by
  decide +kernel

def fcS9And10Part1Text : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "Sections 9 (penalty) and 10(1)(b)–(d)"
    pdfFile := fcPdf
    pdfPage := 8
    verbatim := "shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to three months pay and allowances excluding half mounting and warm clothing allowances or with both. | (b) fine to any amount not exceeding one month’s pay and allowances; | (c) detention in quarters for a term not exceeding one month; | (d) rigorous imprisonment for a term not exceeding two years, with or without drill, extra guard, fatigue or other duty;" }

def fcS10Part2And11Text : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "Sections 10(1) proviso, 10(2)–(3), and 11(1)–(2)"
    pdfFile := fcPdf
    pdfPage := 9
    verbatim := "Provided that the punishments specified in clauses (c) and (d) shall not be awarded to Junior Commissioned Officers. | (2) A Commandant may, in respect of members of the Frontier Corps subordinate to him exercise the powers conferred on the Inspector General by sub-section (1): | Provided that a Commandant shall not award imprisonment for a term exceeding one year, or, in the case of a Junior Commissioned Officer, the punishment of reduction in rank. | (3) A Commandant may delegate, to such extent as he may think fit, the powers conferred upon him by sub-section (2) to any person appointed under section 5 who is under his command. | 11. Place of imprisonment, and liability to dismissal on imprisonment.—(1) Every person sentenced under this Ordinance to imprisonment * * * may be removed or dismissed from the Frontier Corps | (2) Every person so sentenced to imprisonment shall, if he is so removed or dismissed, be imprisoned in the nearest prison or such other prison as the Federal Government may, by general or special order, direct, but if he is not so removed or dismissed, he may, if the Court or the Commandant so directs, be confined in the quarter guard or such other place as the Court or the Commandant may consider suitable." }

def fcS9MaxImprisonmentYears : Nat := 1
def fcS9MaxFinePayMonths : Nat := 3
def fcIgMaxFinePayMonths : Nat := 1
def fcIgMaxDetentionMonths : Nat := 1
def fcIgMaxRiMonths : Nat := yearsToMonths 2
def fcCommandantMaxImprisonmentMonths : Nat := yearsToMonths 1
/-- Unlike Rangers s. 15(1C) proviso (30-day RI cap on Commandant's delegate), FC s. 10(3)
prints NO separate lower statutory imprisonment cap on a Commandant's delegate (so the
delegate inherits up to the Commandant's 1-year cap). -/
def fcCommandantDelegatePrintedCapDays : Option Nat := none
/-- Unlike Rangers s. 16 and Coast Guards s. 9 (automatic deemed dismissal at ≥ 90 days),
FC s. 11(1) makes removal/dismissal on imprisonment discretionary ("may be removed or
dismissed"). -/
def fcHasAutomatic90DayDeemedDismissal : Bool := false

/-- s. 11(2): place of imprisonment of a person sentenced under the Ordinance to imprisonment.
If he is removed or dismissed he "shall … be imprisoned in the nearest prison" (or other
directed prison); if he is NOT removed or dismissed, "he may, if the Court or the Commandant
so directs, be confined in the quarter guard or such other place as the Court or the
Commandant may consider suitable". The sub-section prints NO limit on the term of imprisonment
that may be so served, so the predicate takes no term argument. -/
def fcQuarterGuardConfinementAvailable
    (removedOrDismissed courtOrCommandantDirects : Bool) : Bool :=
  !removedOrDismissed && courtOrCommandantDirects

/-- s. 11(2) prints no term-of-imprisonment ceiling on quarter-guard confinement of a member
who is not removed or dismissed (contrast the "not exceeding one month" condition in the
s. 18(2) first proviso and in Coast Guards s. 11). -/
def fcS11QuarterGuardPrintedTermCapMonths : Option Nat := none

def fcS16ProtectionText : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "Section 16(3)"
    pdfFile := fcPdf
    pdfPage := 10
    verbatim := "(3) Notwithstanding anything contained in any other law for the time being in force, all suits and proceedings (whether civil or criminal) against any person which may lawfully be brought for anything done or intended to be done under the powers conferred by, or in pursuance of, any provision of this Ordinance or the rules made thereunder, shall be commenced within three months after the act complained of was committed, and not otherwise, and notice in writing of such suit or proceeding and of the cause thereof shall be give to the defendant or his superior officer one month at least before the commencement of the suit or proceeding." }

def fcSuitLimitationMonths : Nat := 3
def fcSuitPriorNoticeMinMonths : Nat := 1

def fcS18CustodyExecText : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "Section 18(2), first and second provisos"
    pdfFile := fcPdf
    pdfPage := 11
    verbatim := "Provided that in the case of a sentence of rigorous imprisonment for a period not exceeding one month, the Court may direct that the sentence shall be carried out in the Frontier Corps custody: | Provided further that, on active service, a sentence of rigorous imprisonment may be carried out by confinement in such place as the Commandant of the corps in the field, may, from time to time appoint." }

/-- s. 18(2) first proviso: the threshold (1 month) up to which "the Court may direct that the
sentence [of rigorous imprisonment] shall be carried out in the Frontier Corps custody" instead
of the prisoner being forwarded to a civil prison. This is the threshold of that ONE standalone
proviso — it is NOT an absolute ceiling on Frontier Corps service custody:
- s. 11(2) separately allows a person sentenced to imprisonment who is not removed or
  dismissed to be confined in the quarter guard (or other suitable place) if the Court or the
  Commandant so directs, with no term limit (`fcQuarterGuardConfinementAvailable`,
  `fcS11QuarterGuardPrintedTermCapMonths = none`);
- the s. 18(2) **second proviso** allows, "on active service", a sentence of rigorous
  imprisonment to be carried out by confinement "in such place as the Commandant of the corps
  in the field, may, from time to time appoint" (not modeled as a predicate). -/
def fcCustodyRiMaxMonths : Nat := 1

/-- **FC s. 11(2) quarter-guard rule vs s. 18(2) first-proviso threshold:** the s. 18(2) first
proviso speaks to rigorous imprisonment of at most 1 month, but s. 11(2) quarter-guard
confinement carries no printed term cap and turns only on (i) the member not being removed or
dismissed and (ii) a direction of the Court or the Commandant. -/
theorem fc_s11_quarter_guard_and_s18_proviso_rules :
    fcCustodyRiMaxMonths = 1 ∧
    fcS11QuarterGuardPrintedTermCapMonths = none ∧
    fcQuarterGuardConfinementAvailable false true = true ∧
    fcQuarterGuardConfinementAvailable false false = false ∧
    fcQuarterGuardConfinementAvailable true true = false := by
  decide +kernel

def fcS23CustodyClocksText : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "Section 23(1)–(3)"
    pdfFile := fcPdf
    pdfPage := 12
    verbatim := "Provided that in the case offences of mutiny or murder, the offender may also be arrested by any person junior to him in rank. | (2) Every Commandant shall take care that a person under his command when charged with an offence is not detained in custody for more than forty-eight hours after the committal of such person into custody is reported to him, without the charge being investigated, unless investigation within that period seems to him to be impracticable having due regard to the public service | Provided that in reckoning the period of forty-eight hours all public holidays shall be excluded. | (3) In every case where any such person as is mentioned in sub-section (1) remains in custody for a period exceeding eight days, without the orders of his trial, a special report giving reason for the delay shall be made by the Commandant concerned to the Inspector General." }

def fcInvestigationMaxHours : Nat := 48
def fcCustodySpecialReportDays : Nat := 8

/-- s. 23(1) proviso: a person junior in rank may arrest ONLY in cases of mutiny or murder. -/
def fcJuniorRankMayArrest (isMutiny isMurder : Bool) : Bool :=
  isMutiny || isMurder

def fcFirstScheduleNwfpText : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "First Schedule, Part A (subs. Ord. IX of 1981)"
    pdfFile := fcPdf
    pdfPage := 13
    verbatim := "A. Frontier Corps, North-West Frontier Province— (1) The Headquarters, Frontier Corps, North-West Frontier Province; | (14) The Kohistan Scouts. | B. Frontier Corps, Baluchistan— (1) The Headquarters, Frontier Corps, Baluchistan;" }

def fcFirstScheduleBaluchistanText : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "First Schedule, Part B cont. (subs. Ord. IX of 1981)"
    pdfFile := fcPdf
    pdfPage := 14
    verbatim := "(4) The Chagai Militia; | (13) The Loralai Scouts." }

def fcFirstScheduleNwfpUnits : Nat := 14
def fcFirstScheduleBaluchistanUnits : Nat := 13
def fcFirstScheduleTotalUnits : Nat := fcFirstScheduleNwfpUnits + fcFirstScheduleBaluchistanUnits

def fcSecondScheduleDischargeText : StatutoryText :=
  { act := "Frontier Corps Ordinance, 1959 (Ordinance No. XXVI of 1959)"
    citation := "Second Schedule (Recruiting Roll)"
    pdfFile := fcPdf
    pdfPage := 15
    verbatim := "After you have served in the Frontier Corps for such period as has been fixed under the Frontier Corps Ordinance, 1959, you may at any time when not on active service, apply for your discharge, through the officer to whom you may be subordinate to the Commandant, and you will be granted your discharge after three months from the date of your application, unless your discharge would cause the vacancies in that unit of the Frontier Corps to exceed one tenth of the sanctioned strength, in which case you shall be bound to remain until this objection is waived or removed. But when on active service, you shall have no claim to a discharge," }

def fcDischargeNoticeMonths : Nat := 3
def fcDischargeMaxVacancyNumerator : Nat := 1
def fcDischargeMaxVacancyDenominator : Nat := 10

/-- Second Schedule: voluntary discharge after 3 months is granted when not on active service
unless resulting unit vacancies would strictly exceed 1/10 of sanctioned strength
(`10 * resultingVacancies > sanctionedStrength`, so allowed iff `10 * resultingVacancies ≤ sanctionedStrength`).
**Unmodeled statutory precondition:** the roll opens "After you have served in the Frontier
Corps for such period as has been fixed under the Frontier Corps Ordinance, 1959"; the right
to apply arises only once that fixed period has been served, which this predicate assumes. -/
def fcVoluntaryDischargeAllowed
    (onActiveService objectionWaived : Bool) (resultingVacancies sanctionedStrength : Nat) : Bool :=
  !onActiveService &&
  (objectionWaived ||
    (decide (0 < sanctionedStrength) &&
     decide (fcDischargeMaxVacancyDenominator * resultingVacancies ≤
             fcDischargeMaxVacancyNumerator * sanctionedStrength)))

theorem fc_units_custody_and_discharge_rules :
    fcFirstScheduleTotalUnits = 27 ∧
    fcJuniorRankMayArrest false false = false ∧
    fcJuniorRankMayArrest true false = true ∧
    fcJuniorRankMayArrest false true = true ∧
    fcVoluntaryDischargeAllowed false false 10 100 = true ∧
    fcVoluntaryDischargeAllowed false false 11 100 = false ∧
    fcVoluntaryDischargeAllowed false true 11 100 = true ∧
    fcVoluntaryDischargeAllowed true true 0 100 = false := by
  decide +kernel


/-! ## 7. Pakistan Coast Guards Act, 1973 (Act No. XVIII of 1973) -/

def cgS8To11Text : StatutoryText :=
  { act := "Pakistan Coast Guards Act, 1973 (Act No. XVIII of 1973)"
    citation := "Sections 8(1)–(2), 9, and 11"
    pdfFile := cgPdf
    pdfPage := 5
    verbatim := "8. Members to be subject to Pakistan Army Act, 1952.—(1) Every officer and member of the Force shall, unless he is already so subject, be subject to the Pakistan Army Act, 1952 (XXXIX of 1952), hereinafter referred to as the Act, as officers, junior commissioned officers and persons enrolled under the Act according as they are respectively officers, junior commissioned officers and other members of the Force. | (2) The Director General shall, in respect of all officers and members of the Force, have all the powers conferred by or under the Act on an officer empowered to convene a general court martial. | 9. Consequence of sentence of imprisonment.—A member of the Force who is sentenced to a term of imprisonment for a term which is not less than ninety days shall be deemed to have been dismissed from the Force. | 11. Place of imprisonment.—If a member of the Force sentenced under the Act to imprisonment for a term not exceeding one month is also dismissed from service, he shall be imprisoned in the nearest prison or such other prison as the Federal Government may, by general or special order, direct, but if he is not so dismissed, he may be confined in a quarterguard or such other place as the Director General may consider suitable." }

def cgDeemedDismissalMinDays : Nat := 90
/-- s. 11: the term of imprisonment ("not exceeding one month") to which the standalone Coast
Guards s. 11 place-of-imprisonment rule is confined. It is the reach of s. 11 only, not a
ceiling on service custody of Coast Guards members (see `cgQuarterguardEligible`). -/
def cgQuarterguardImprisonmentMaxMonths : Nat := 1

/-- s. 9: imprisonment of not less than 90 days (`≥ 90`) triggers automatic deemed dismissal. -/
def cgDeemedDismissed (imprisonmentDays : Nat) : Bool :=
  decide (cgDeemedDismissalMinDays ≤ imprisonmentDays)

/-- **Coast Guards s. 11 standalone quarter-guard rule — and nothing more.** s. 11 speaks only
to a member "sentenced under the Act [the Pakistan Army Act, 1952] to imprisonment for a term
not exceeding one month": if he "is also dismissed from service" he "shall be imprisoned in
the nearest prison" (or other directed prison), "but if he is not so dismissed, he may be
confined in a quarterguard or such other place as the Director General may consider suitable".
This predicate is `true` exactly when s. 11 ITSELF authorizes quarterguard confinement (term
`≤ 1` month and member not dismissed).

A `false` result for a longer term means only that s. 11 is silent — NOT that service custody
is unavailable. By s. 8(1) every officer and member of the Force is "subject to the Pakistan
Army Act, 1952", and Army Act s. 136 first proviso permits a sentence of imprisonment "for a
period not exceeding three months" to be directed to be carried out in military custody
(`armyMilitaryCustodyImprisonmentMaxMonths = 3`), while its second proviso permits confinement
wherever the officer commanding the forces in the field appoints on active service. How s. 11
interacts with those Army Act provisos is not modeled here. -/
def cgQuarterguardEligible (dismissed : Bool) (imprisonmentMonths : Nat) : Bool :=
  !dismissed && decide (imprisonmentMonths ≤ cgQuarterguardImprisonmentMaxMonths)

def cgS13AndS16Text : StatutoryText :=
  { act := "Pakistan Coast Guards Act, 1973 (Act No. XVIII of 1973)"
    citation := "Sections 13(1)–(2) and 16(1)–(2)"
    pdfFile := cgPdf
    pdfPage := 6
    verbatim := "13. Appeal and revision.—(1) In all cases decided by the Deputy Director General, of the Commandant or any other officer, a person aggrieved may, within thirty days of the order, appeal to the officer higher than the one awarding the punishment. | (2) A person aggrieved by an order of the Director General awarding any punishment may, within thirty days of the order, apply to the Federal Government for a revision. | 16. Placing of Force under command of Chief of Staff, Pakistan Army.—(1) The Federal Government may at any time, by order in writing, place the entire Force or any part of it under the command of the Chief of Staff of the Pakistan Army for employment within the overall operational plan of the Pakistan Army. | (2) Notwithstanding an order under sub-section (1), the Force shall continue to be subject to the provisions of this Act." }

def cgAppealMaxDays : Nat := 30
def cgRevisionMaxDays : Nat := 30

def cgAppealTimely (orderDay filingDay : Nat) : Bool :=
  withinWindow cgAppealMaxDays orderDay filingDay

def cgRevisionTimely (orderDay filingDay : Nat) : Bool :=
  withinWindow cgRevisionMaxDays orderDay filingDay

def cgSecondScheduleDischargeText : StatutoryText :=
  { act := "Pakistan Coast Guards Act, 1973 (Act No. XVIII of 1973)"
    citation := "Second Schedule (Recruiting Roll)"
    pdfFile := cgPdf
    pdfPage := 7
    verbatim := "After you have served in the Pakistan Coast Guards for such period as has been fixed under the Pakistan Coast Guards Act, 1973, you may at any time when not on active duty, apply for your discharge through the officer to whom you may be subordinate, to the Commandant, and you will be granted your discharge after three months from the date of your application, unless your discharge would cause the vacancies in that unit of the Coast Guards to exceed one tenth of the sanctioned strength, in which case you shall be bound to remain until this objection is waived or removed. But when on active duty, you shall have no claim to a discharge," }

def cgDischargeNoticeMonths : Nat := 3
def cgDischargeMaxVacancyNumerator : Nat := 1
def cgDischargeMaxVacancyDenominator : Nat := 10

/-- Second Schedule: voluntary discharge after 3 months when not on active duty unless unit
vacancies would strictly exceed 1/10 of sanctioned strength. **Unmodeled statutory
precondition:** the roll opens "After you have served in the Pakistan Coast Guards for such
period as has been fixed under the Pakistan Coast Guards Act, 1973"; the right to apply arises
only once that fixed period has been served, which this predicate assumes. -/
def cgVoluntaryDischargeAllowed
    (onActiveDuty objectionWaived : Bool) (resultingVacancies sanctionedStrength : Nat) : Bool :=
  !onActiveDuty &&
  (objectionWaived ||
    (decide (0 < sanctionedStrength) &&
     decide (cgDischargeMaxVacancyDenominator * resultingVacancies ≤
             cgDischargeMaxVacancyNumerator * sanctionedStrength)))

theorem coast_guards_dismissal_appeal_and_discharge_rules :
    cgDeemedDismissed 89 = false ∧
    cgDeemedDismissed 90 = true ∧
    cgQuarterguardEligible false 1 = true ∧
    cgQuarterguardEligible true 1 = false ∧
    cgQuarterguardEligible false 2 = false ∧
    cgAppealTimely 5 35 = true ∧
    cgAppealTimely 5 36 = false ∧
    cgRevisionTimely 5 35 = true ∧
    cgVoluntaryDischargeAllowed false false 10 100 = true ∧
    cgVoluntaryDischargeAllowed false false 11 100 = false ∧
    cgVoluntaryDischargeAllowed true true 0 100 = false := by
  decide +kernel


/-! ## 8. Cross-Statute Comparative Theorems & Statutory Anomalies -/

/-- **Tri-service Chief 5-year convergence and CNSC 3-year contrast (2024–2025 amendments):**
COAS/CDF (Army s. 8A), CAS (PAF s. 10A), and CNS (Navy s. 14A) all share identical 5-year
initial tenure, 5-year reappointment, and 5-year extension ceilings, strictly longer than the
3-year tenure/reappointment/extension ceiling of the Commander of the National Strategic
Command (Army ss. 8D–8E). -/
theorem tri_service_chief_tenure_convergence_and_cnsc_contrast :
    armyCoasCdfTenureYears = 5 ∧
    pafCasTenureYears = 5 ∧
    navyCnsTenureYears = 5 ∧
    armyCoasCdfReappointmentYears = pafCasReappointmentYears ∧
    pafCasReappointmentYears = navyCnsReappointmentYears ∧
    armyCoasCdfMaxExtensionYears = pafCasMaxExtensionYears ∧
    pafCasMaxExtensionYears = navyCnsMaxExtensionYears ∧
    armyCnscTenureYears = 3 ∧
    armyCnscTenureYears < armyCoasCdfTenureYears := by
  decide +kernel

/-- **Court-martial composition, kinds, and upper-bound contrasts across the three services:**
- Army provides 4 court-martial kinds (adding Summary Court-Martial), strictly more than
  Air Force (3) and Navy (3 courts-martial, plus CO/other summary trials as a 4th tribunal).
- Minimum panel floors converge across all three services (`GCM ≥ 5`, `DCM ≥ 3`,
  `FGCM/SGCM ≥ 3`), but ONLY the Navy imposes statutory upper bounds (`9`, `7`, `5`) AND
  requires 3 full years of commission even for a DCM (`navyAllCmMinCommissionYears = 3 > 2`). -/
theorem tri_service_court_martial_composition_contrasts :
    armyCourtMartialKindsCount = 4 ∧
    pafCourtMartialKindsCount = 3 ∧
    navyCourtMartialKindsCount = 3 ∧
    pafCourtMartialKindsCount < armyCourtMartialKindsCount ∧
    armyGcmMinOfficers = pafGcmMinOfficers ∧
    pafGcmMinOfficers = navyGcmMinOfficers ∧
    armyDcmMinOfficers = pafDcmMinOfficers ∧
    pafDcmMinOfficers = navyDcmMinOfficers ∧
    armyFgcmMinOfficers = pafFgcmMinOfficers ∧
    pafFgcmMinOfficers = navySgcmMinOfficers ∧
    armyDcmMinCommissionYears = 2 ∧
    pafDcmMinCommissionYears = 2 ∧
    navyAllCmMinCommissionYears = 3 ∧
    armyDcmMinCommissionYears < navyAllCmMinCommissionYears ∧
    navySgcmMaxOfficers < navyDcmMaxOfficers ∧
    navyDcmMaxOfficers < navyGcmMaxOfficers := by
  decide +kernel

/-- **Death-sentence voting across all three services vs Frontier Corps summary capital tribunal:**
The **Navy Ordinance s. 111** matches the **Army Act s. 105** and **Air Force Act s. 130**: a
**2/3 supermajority** on a GCM (requiring 4 of 5 on a 5-member GCM and 6 of 9 on a 9-member
Naval GCM) and **unanimity** on an FGCM/SGCM (requiring 3/3 on a 3-member panel). By sharp
contrast, the **Frontier Corps Ordinance s. 8(2)–(4)** 3-officer summary capital tribunal has no
supermajority rule on sentence at all: the GUILTY FINDING needs the Political Officer plus at
least one of the two sitting officers (2 of 3), and whether a sentence of death should be
passed — and carried out by shooting forthwith — is then the Political Officer's decision
alone. -/
theorem death_sentence_voting_tri_service_vs_frontier_corps :
    armyDeathVotePasses .general 4 5 = true ∧
    pafDeathVotePasses .general 4 5 = true ∧
    navyDeathVotePasses .general 4 5 = true ∧
    armyDeathVotePasses .general 3 5 = false ∧
    pafDeathVotePasses .general 3 5 = false ∧
    navyDeathVotePasses .general 3 5 = false ∧
    navyDeathVotePasses .general 6 9 = true ∧
    navyDeathVotePasses .general 5 9 = false ∧
    armyDeathVotePasses .fieldGeneral 2 3 = false ∧
    pafDeathVotePasses .fieldGeneral 2 3 = false ∧
    navyDeathVotePasses .summaryGeneral 2 3 = false ∧
    fcSummaryCapitalDeathLawful true 1 = true := by
  decide +kernel

/-- **Three-way Court of Appeals divergence across Defence Services and 30-day paramilitary
convergence:**
- Hadd cases: Army (60d) = Air Force (60d); Navy prints NO statutory day-count (`none`).
- Non-Hadd cases: Air Force (30d from promulgation, no enhancement) < Army (40d from earlier
  of announcement or promulgation, with enhancement power); Navy prints NO statutory day-count.
- Paramilitary appeals: Pakistan Rangers (30d), Pakistan Coast Guards appeal (30d), and
  Pakistan Coast Guards revision (30d) all match the Air Force's 30-day non-Hadd window. -/
theorem appellate_clocks_cross_service_divergence :
    armyHaddAppealDays = pafHaddAppealDays ∧
    armyHaddAppealDays = 60 ∧
    pafNonHaddAppealDays = 30 ∧
    armyNonHaddAppealDays = 40 ∧
    pafNonHaddAppealDays < armyNonHaddAppealDays ∧
    armyNonHaddAppealDays < armyHaddAppealDays ∧
    armyAppealCanEnhance = true ∧
    pafAppealCanEnhance = false ∧
    navyCourtOfAppealsPrintedDays = none ∧
    rangersMagisterialAppealDays = pafNonHaddAppealDays ∧
    cgAppealMaxDays = pafNonHaddAppealDays ∧
    cgRevisionMaxDays = pafNonHaddAppealDays := by
  decide +kernel

/-- **Summary and departmental custodial punishment ladder across all six armed and paramilitary
statutes (normalized to days using 30-day months for cross-unit comparison of printed caps):**
`Rangers petty (7d) < Army minor (28d) < Rangers delegate (30d) < PAF conjoint (42d) < PAF
single detention (45d) < Navy CO summary (3m = 90d) < Rangers summary magistrate (6m = 180d) <
Rangers/FC Commandant departmental (12m = 360d) < Rangers DG / FC IG departmental (24m = 720d)`.
This highlights BOTH the PAF `42d < 45d` internal inversion AND the Rangers `6m` magisterial
vs `12m`/`24m` departmental inversion. -/
theorem summary_punishment_ladder_across_six_statutes :
    rangersPettySummaryMaxConfinementDays = 7 ∧
    armyMinorPunishmentMaxDays = 28 ∧
    rangersCommandantDelegateMaxRiDays = 30 ∧
    pafSummaryConjointAggregateMaxDays = 42 ∧
    pafSummaryDetentionMaxDays = 45 ∧
    rangersPettySummaryMaxConfinementDays < armyMinorPunishmentMaxDays ∧
    armyMinorPunishmentMaxDays < rangersCommandantDelegateMaxRiDays ∧
    rangersCommandantDelegateMaxRiDays < pafSummaryConjointAggregateMaxDays ∧
    pafSummaryConjointAggregateMaxDays < pafSummaryDetentionMaxDays ∧
    pafSummaryDetentionMaxDays < 30 * navyCoSummaryMaxImprisonmentOrDetentionMonths ∧
    navyCoSummaryMaxImprisonmentOrDetentionMonths < rangersSummaryMagistrateMaxMonths ∧
    rangersSummaryMagistrateMaxMonths < rangersCommandantMaxImprisonmentMonths ∧
    rangersCommandantMaxImprisonmentMonths = fcCommandantMaxImprisonmentMonths ∧
    rangersCommandantMaxImprisonmentMonths < rangersDgMaxRiMonths ∧
    rangersDgMaxRiMonths = fcIgMaxRiMonths := by
  decide +kernel

/-- **Custody, charge-account, detention, and service-custody execution contrasts:**
- Written charge account on committal: Army **24 hours** (half of Air Force **48 hours** and
  Navy **48 hours**).
- Court-martial detention ceiling: Army **6 months** = Navy **6 months**, vs Air Force
  **24 months** (4× longer!).
- Standalone provisos letting a sentence of imprisonment be carried out in service custody
  instead of a civil prison, compared as PRINTED PROVISO THRESHOLDS only: Frontier Corps
  s. 18(2) first proviso (rigorous imprisonment **≤ 1 month**, on the Court's direction) and
  Coast Guards s. 11 (**≤ 1 month**, member not dismissed) are strictly lower than the first
  provisos to Army s. 136 = Air Force s. 165 = Navy s. 143 (**≤ 3 months**).
  These 1-month figures are NOT ceilings on Frontier Corps or Coast Guards service custody:
  FC s. 11(2) lets a member who is not removed or dismissed be confined in the quarter guard,
  if the Court or Commandant so directs, with no term limit
  (`fcS11QuarterGuardPrintedTermCapMonths = none`); Coast Guards members are subject to the
  Army Act (CG s. 8) and so to its s. 136 3-month military-custody proviso; and Army s. 136,
  Air Force s. 165, Navy s. 143 and FC s. 18(2) each carry a further active-service proviso
  allowing confinement wherever the commander in the field appoints.
- Suspended-sentence review (4 months) and fresh-sentence reactivation threshold (3 months)
  converge identically across all three Defence Services. -/
theorem custody_detention_and_suspension_contrasts :
    armyChargeAccountMaxHours = 24 ∧
    pafChargeAccountMaxHours = 48 ∧
    navyChargeAccountMaxHours = 48 ∧
    2 * armyChargeAccountMaxHours = pafChargeAccountMaxHours ∧
    armyMaxDetentionMonths = 6 ∧
    navyMaxDetentionMonths = 6 ∧
    pafMaxDetentionMonths = 24 ∧
    4 * armyMaxDetentionMonths = pafMaxDetentionMonths ∧
    cgQuarterguardImprisonmentMaxMonths = 1 ∧
    fcCustodyRiMaxMonths = 1 ∧
    armyMilitaryCustodyImprisonmentMaxMonths = 3 ∧
    pafAirForceCustodyImprisonmentMaxMonths = 3 ∧
    navyCustodyImprisonmentMaxMonths = 3 ∧
    cgQuarterguardImprisonmentMaxMonths < armyMilitaryCustodyImprisonmentMaxMonths ∧
    fcCustodyRiMaxMonths < armyMilitaryCustodyImprisonmentMaxMonths ∧
    fcS11QuarterGuardPrintedTermCapMonths = none ∧
    armySuspendedReviewMaxMonths = pafSuspendedReviewMaxMonths ∧
    pafSuspendedReviewMaxMonths = navySuspendedReviewMaxMonths ∧
    armySuspendedReactivationMinMonths = pafSuspendedReactivationMinMonths ∧
    pafSuspendedReactivationMinMonths = navySuspendedReactivationMinMonths := by
  decide +kernel

/-- **Deemed membership, deemed dismissal, voluntary discharge, and vacancy-cap contrasts:**
- Deemed enrolment/membership wait: Frontier Corps **0 months** < Armed Forces (Army/PAF/Navy)
  **3 months** < Pakistan Rangers **6 months**.
- Automatic 90-day deemed dismissal: Rangers (90d) = Coast Guards (90d), whereas Frontier Corps
  leaves dismissal discretionary (`fcHasAutomatic90DayDeemedDismissal = false`).
- Voluntary discharge notice: Rangers **2 months** (no vacancy cap) < Frontier Corps **3 months**
  = Coast Guards **3 months** (both blocked if vacancies exceed **1/10 = 10%**).
- Strength-based retention bars (different measures, so only the printed fractions are
  compared): Navy s. 18(a)(ii) looks at the branch's EXISTING deficit — read here as actual
  strength `≥ 5%` below sanctioned strength — whereas the Frontier Corps and Coast Guards
  rolls look at the unit vacancies that WOULD RESULT from the discharge exceeding **1/10 =
  10%** of sanctioned strength (`> 10%`). Numerically the Navy figure is half the FC/CG one. -/
theorem membership_dismissal_discharge_and_vacancy_contrasts :
    fcDeemedMembershipWaitMonths < armyDeemedEnrolmentMonths ∧
    armyDeemedEnrolmentMonths = pafDeemedEnrolmentMonths ∧
    pafDeemedEnrolmentMonths = navyDeemedEnrolmentMonths ∧
    armyDeemedEnrolmentMonths < rangersDeemedMembershipMonths ∧
    rangersDeemedDismissalMinDays = cgDeemedDismissalMinDays ∧
    rangersDeemedDismissalMinDays = 90 ∧
    fcHasAutomatic90DayDeemedDismissal = false ∧
    rangersDischargeNoticeMonths < fcDischargeNoticeMonths ∧
    fcDischargeNoticeMonths = cgDischargeNoticeMonths ∧
    navyReleaseBranchDeficitThresholdPct = 5 ∧
    2 * navyReleaseBranchDeficitThresholdPct = 10 ∧
    rangersSuitLimitationMonths = fcSuitLimitationMonths ∧
    rangersSuitPriorNoticeMinMonths = fcSuitPriorNoticeMinMonths := by
  decide +kernel

/-- **Catalog of six printed primary-source statutory anomalies verified across the 7 PDFs:**
1. Defense Forces Act, 2026 s. 2(2) misprints `"Pakistan Navy Ordinance, 1967"` instead of `1961`.
2. PAF Act, 1953 s. 82(a) standalone detention (`45` days) exceeds s. 84(3) conjoint cap (`42` days).
3. PAF Act, 1953 s. 89(b) erroneously prints `"Chief of the Army Staff"` for superior Air Force authority.
4. Both PAF Act (s. 4(xa), s. 18 proviso 2) and Navy Ordinance (s. 4(iva), s. 15 proviso 2)
   retain dangling CJCSC cross-references after their 2025 Acts omitted ss. 10D–10F / 14D–14F.
5. Army Act (ss. 91(1)/92(2)) and PAF Act (ss. 120(2)/121(3)) exempt civil offences from the
   3-year bar but NOT from the 6-month post-separation bar (whereas Navy ss. 105–106 are symmetric).
6. Pakistan Rangers Ordinance s. 13 marginal heading still prints `"transportation for life or
   rigorous imprisonment for seven years"` while its amended body sets `14` years / `7` years RI. -/
theorem verified_primary_source_statutory_anomalies :
    dfPrintedNavyOrdinanceYear ≠ actualNavyOrdinanceYear ∧
    pafSummaryConjointAggregateMaxDays < pafSummaryDetentionMaxDays ∧
    pafS89bPrintsChiefOfArmyStaff = true ∧
    pafHasDanglingCjcscReference = true ∧
    navyHasDanglingCjcscReference = true ∧
    (armyExemptFromThreeYearBar .civilOffenceS59 != armyExemptFromSixMonthBar .civilOffenceS59) = true ∧
    (pafExemptFromThreeYearBar .civilOffenceS71 != pafExemptFromSixMonthBar .civilOffenceS71) = true ∧
    rangersS13HeadingMismatchesBody = true := by
  decide +kernel

/-! ### Universal constructive invariants across all 7 statutes -/

/-- **Universal Army s. 23(2) NCO immunity:** regardless of field-punishment status, active
service, or duration, summary custodial/field minor punishment is NEVER lawful if the accused
is of or above NCO rank at award OR was of or above NCO rank at commission of the offence. -/
theorem army_s23_nco_immunity_universal
    (rAward rOff : ArmyRankClass) (isField active : Bool) (days : Nat)
    (h : rAward.isNcoOrAbove = true ∨ rOff.isNcoOrAbove = true) :
    armyMinorCustodialLawful rAward rOff isField active days = false := by
  dsimp only [armyMinorCustodialLawful]
  cases h with
  | inl ha => rw [ha]; rfl
  | inr ho =>
    rw [ho]
    cases rAward.isNcoOrAbove <;> rfl

/-- **Universal Army s. 91 officer immunity from exemplary-service bar:** for any offence
exempted from the 3-year bar under s. 91(1), an officer is NEVER barred by the 3-year
exemplary-service proviso, regardless of elapsed or exemplary-service months. -/
theorem army_s91_exemplary_service_never_bars_officers
    (off : ArmyLimitationOffence) (netMonths exMonths : Nat)
    (h : armyExemptFromThreeYearBar off = true) :
    armyTimelyUnderS91 off true netMonths exMonths = true := by
  dsimp only [armyTimelyUnderS91]
  rw [h]
  rfl

/-- **Universal tri-service DCM death-sentence bar:** across ALL vote counts and panel sizes,
a District Court-Martial in the Army, Air Force, or Navy can NEVER pass a death sentence. -/
theorem tri_service_dcm_never_passes_death (v t : Nat) :
    armyDeathVotePasses .district v t = false ∧
    pafDeathVotePasses .district v t = false ∧
    navyDeathVotePasses .district v t = false :=
  ⟨rfl, rfl, rfl⟩

/-- **Universal tri-service death-vote sanity bound:** in the Army, Air Force, and Navy alike,
for EVERY court-martial kind, a death vote can pass only if the concurring votes do not exceed
the number of members (`votes ≤ total`); impossible tallies are never accepted. -/
theorem tri_service_death_vote_never_exceeds_panel (votes total : Nat) :
    (∀ k, armyDeathVotePasses k votes total = true → votes ≤ total) ∧
    (∀ k, pafDeathVotePasses k votes total = true → votes ≤ total) ∧
    (∀ k, navyDeathVotePasses k votes total = true → votes ≤ total) := by
  have hTwoThirds : isAtLeastTwoThirds votes total = true → votes ≤ total := by
    intro h
    dsimp only [isAtLeastTwoThirds] at h
    exact z_of_decide_eq_true (z_and_eq_true_right (z_and_eq_true_left h))
  have hUnanimous : isUnanimous votes total = true → votes ≤ total := by
    intro h
    dsimp only [isUnanimous] at h
    exact Nat.le_of_eq (z_of_decide_eq_true (z_and_eq_true_right h))
  refine ⟨?_, ?_, ?_⟩
  · intro k h
    cases k with
    | general => exact hTwoThirds (z_and_eq_true_right h)
    | fieldGeneral => exact hUnanimous (z_and_eq_true_right h)
    | district => exact Bool.noConfusion h
    | summary => exact Bool.noConfusion h
  · intro k h
    cases k with
    | general => exact hTwoThirds (z_and_eq_true_right h)
    | fieldGeneral => exact hUnanimous (z_and_eq_true_right h)
    | district => exact Bool.noConfusion h
  · intro k h
    cases k with
    | general => exact hTwoThirds (z_and_eq_true_right h)
    | summaryGeneral => exact hUnanimous (z_and_eq_true_right h)
    | district => exact Bool.noConfusion h

/-- **Universal Army FGCM death-sentence unanimity:** a passing Army FGCM death vote implies
exact unanimity (`votes = total`) and at least 3 constituting officers (`3 ≤ total`). -/
theorem army_fgcm_death_requires_unanimity (votes total : Nat)
    (h : armyDeathVotePasses .fieldGeneral votes total = true) :
    votes = total ∧ armyFgcmMinOfficers ≤ total := by
  dsimp only [armyDeathVotePasses, isUnanimous] at h
  have h1 := z_of_decide_eq_true (z_and_eq_true_left h)
  have h2 := z_and_eq_true_right h
  have h3 := z_of_decide_eq_true (z_and_eq_true_right h2)
  exact ⟨h3, h1⟩

/-- **Universal Navy SGCM death-sentence unanimity and panel bounds:** a passing Naval SGCM
death vote implies exact unanimity (`votes = total`) AND compliance with the statutory panel
band `3 ≤ total ≤ 5`. -/
theorem navy_sgcm_death_requires_unanimity_and_bounds (votes total : Nat)
    (h : navyDeathVotePasses .summaryGeneral votes total = true) :
    votes = total ∧ navySgcmMinOfficers ≤ total ∧ total ≤ navySgcmMaxOfficers := by
  dsimp only [navyDeathVotePasses, isUnanimous] at h
  have hLeft := z_and_eq_true_left h
  have hRight := z_and_eq_true_right h
  have hMin := z_of_decide_eq_true (z_and_eq_true_left hLeft)
  have hMax := z_of_decide_eq_true (z_and_eq_true_right hLeft)
  have hEq := z_of_decide_eq_true (z_and_eq_true_right hRight)
  exact ⟨hEq, hMin, hMax⟩

/-- **Universal Navy GCM upper and lower panel bounds:** any panel with fewer than 5 or more
than 9 officers fails Naval GCM composition validity under s. 99(1)(a). -/
theorem navy_gcm_out_of_band_invalid
    (officers minComm : Nat) (ltOk convSits sameShip accOff : Bool) (juniorCount : Nat)
    (h : officers < navyGcmMinOfficers ∨ navyGcmMaxOfficers < officers) :
    navyCmCompositionValid .general officers minComm ltOk convSits sameShip accOff juniorCount = false := by
  dsimp only [navyCmCompositionValid, navyMinOfficers, navyMaxOfficers]
  cases h with
  | inl hlo =>
    rw [decide_eq_false (Nat.not_le_of_gt hlo)]
    rfl
  | inr hhi =>
    rw [decide_eq_false (Nat.not_le_of_gt hhi)]
    cases decide (navyGcmMinOfficers ≤ officers) <;> rfl

/-- **Universal Army s. 133B earlier-of-two-triggers bound:** when an announcement occurs on
or before promulgation (`a ≤ p`), a timely s. 133B appeal must fall in `[a, a + 40]`, so
delayed promulgation cannot extend the 40-day filing deadline. -/
theorem army_s133b_earlier_anchor_bound (a p f : Nat) (hap : a ≤ p)
    (h : armyNonHaddAppealTimely a p f = true) :
    a ≤ f ∧ f ≤ a + armyNonHaddAppealDays := by
  dsimp only [armyNonHaddAppealTimely, withinWindow] at h
  rw [Nat.min_def, if_pos hap] at h
  exact ⟨z_of_decide_eq_true (z_and_eq_true_left h),
         z_of_decide_eq_true (z_and_eq_true_right h)⟩

/-- **Universal PAF s. 82(a) / s. 84(3) conjoint detention bound:** whenever detention and camp
confinement are awarded conjointly (`0 < det` and `0 < camp`), compliance with s. 84(3)
strictly forces `det + camp ≤ 42` and hence `det < 45` (strictly below the standalone s. 82(a)
ceiling). -/
theorem paf_conjoint_award_forces_detention_below_standalone_cap
    (det camp : Nat) (hd : 0 < det) (hc : 0 < camp)
    (h : pafSummaryDetentionAndCampLawful det camp = true) :
    det + camp ≤ pafSummaryConjointAggregateMaxDays ∧ det < pafSummaryDetentionMaxDays := by
  dsimp only [pafSummaryDetentionAndCampLawful] at h
  have hRight := z_and_eq_true_right h
  rw [decide_eq_true hd, decide_eq_true hc] at hRight
  have hSum : det + camp ≤ 42 := z_of_decide_eq_true hRight
  have hDetLe : det ≤ 42 := Nat.le_trans (Nat.le_add_right det camp) hSum
  have h42_45 : 42 < 45 := by decide +kernel
  have hLt : det < 45 := Nat.lt_of_le_of_lt hDetLe h42_45
  exact ⟨hSum, hLt⟩

/-- **Universal PAF s. 94 vs Navy s. 83 monthly deduction ceiling — same fraction, different
coverage:** both provisions apply the exact same `≤ 1/2` monthly pay-and-allowances ceiling
**to their respective capped deduction classes**. Their statutory coverage and carve-outs
nevertheless differ:
- PAF s. 94 caps ONLY deductions under s. 90(d)–(g), (i) and s. 91(e), (g)–(i) — so e.g.
  absence without leave under s. 90(a) / s. 91(a) is uncapped — and lifts the cap where the
  person is sentenced to dismissal;
- Navy s. 83 caps EVERY s. 82 deduction except clauses (a)–(b), and has NO dismissal carve-out.

The identity below therefore fixes `withinCappedClauses = true`, `sentencedToDismissal = false`
(PAF) and `underClauseAorB = false` (Navy); it does not assert that the two provisions cover
the same deductions. -/
theorem paf_and_navy_monthly_deduction_ceiling_identical (deduction monthlyPay : Nat) :
    pafMonthlyDeductionLawful true false deduction monthlyPay =
    navyMonthlyDeductionLawful false deduction monthlyPay := rfl

/-- **PAF s. 94 vs Navy s. 83 coverage divergence:** a full-pay deduction (`100` of `100`) is
barred by neither provision when it is for absence without leave (un-enumerated in PAF s. 94;
excepted as s. 82(a) from Navy s. 83); but a PAF capped-class deduction escapes the one-half
ceiling on a sentence of dismissal, a carve-out Navy s. 83 does not print. -/
theorem paf_s94_and_navy_s83_coverage_differs :
    pafMonthlyDeductionLawful false false 100 100 = true ∧
    navyMonthlyDeductionLawful true 100 100 = true ∧
    pafMonthlyDeductionLawful true true 100 100 = true ∧
    pafMonthlyDeductionLawful true false 100 100 = false ∧
    navyMonthlyDeductionLawful false 100 100 = false ∧
    navyMonthlyDeductionLawful false 50 100 = true ∧
    navyMonthlyDeductionLawful false 51 100 = false := by
  decide +kernel

/-- **Universal Defense Forces Act 2026 s. 4(2) constitutional carve-out:** the Chief of the
Defense Forces can NEVER exercise s. 4(2) retirement, retention, discharge, or age/service-limit
relaxation powers over any person appointed under Article 243 of the Constitution. -/
theorem df_s4_art243_appointees_universally_excluded (subjectToLaw : Bool) :
    dfCdfMayRelaxOrAdministerService subjectToLaw true = false := by
  dsimp only [dfCdfMayRelaxOrAdministerService]
  cases subjectToLaw <;> rfl

/-- **Universal Rangers s. 15(1) second-proviso hearing mandate:** NO departmental
rigorous-imprisonment award under s. 15 is lawful without an opportunity of being heard. -/
theorem rangers_s15_unheard_always_unlawful (isSi : Bool) (maxM riM : Nat) :
    rangersDepartmentalRiLawful false isSi maxM riM = false := rfl

/-- **Universal Rangers vs Coast Guards 90-day deemed-dismissal identity:** for every
imprisonment term in days, Pakistan Rangers Ordinance s. 16 and Pakistan Coast Guards Act s. 9
yield the exact same deemed-dismissal outcome. -/
theorem rangers_and_cg_deemed_dismissal_identical (days : Nat) :
    rangersDeemedDismissed days = cgDeemedDismissed days := rfl

/-- **Universal Frontier Corps s. 8(4) Political Officer veto:** in the 3-officer Frontier
Corps summary capital tribunal, a direction for immediate execution by shooting is impossible
without the Political Officer's own guilty finding and his determination that death should be
passed, even if both sitting officers would find the accused guilty. -/
theorem fc_summary_capital_requires_political_officer (sittingConcur : Nat) :
    fcSummaryCapitalDeathLawful false sittingConcur = false := rfl

/-- **Universal Frontier Corps & Coast Guards voluntary-discharge identity and active-duty bar:**
their Second Schedule recruiting rolls impose the exact same voluntary-discharge gate
(`3 months` notice + `≤ 1/10` vacancy ceiling), and active duty/service universally bars any
claim to voluntary discharge even if the vacancy objection were waived. (Both rolls also share
the unmodeled precondition that the member has first served "for such period as has been
fixed" under the respective statute.) -/
theorem fc_and_cg_voluntary_discharge_identical_and_active_barred
    (active waived : Bool) (vac sanc : Nat) :
    fcVoluntaryDischargeAllowed active waived vac sanc =
      cgVoluntaryDischargeAllowed active waived vac sanc ∧
    fcVoluntaryDischargeAllowed true waived vac sanc = false ∧
    cgVoluntaryDischargeAllowed true waived vac sanc = false :=
  ⟨rfl, rfl, rfl⟩

end Statutes.MilitaryAndDefence
