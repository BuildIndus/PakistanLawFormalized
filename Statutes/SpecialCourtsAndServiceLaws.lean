import Statutes.Source

/-! # Special courts, security forces and constitutional-office salary statutes

Formalization of exact statutory pecuniary ceilings, court and panel compositions, voting
rules, disposal / appeal / detention / sunset clocks, security-force powers and
penalties, and salary and allowance schedules in ten federal statutes, each verified
directly against the official primary-source PDF in `src-data/pdfs/`:

1. **Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)** — deferred
   commencement (15 July 2004); exclusive jurisdiction over the sixteen as-enacted Part I
   suits up to Rs. 100,000 (ceiling variable by the High Court under s. 5(1)(a), and
   Schedule amendable by the High Court under s. 40) and over Penal Code offences
   punishable with up to three years; Rs. 25 process fee; the 2-, 3-, 7- and 15-day
   procedural clocks; the 45-day settlement window; the 60 + 30-day trial clock; costs
   capped at one-tenth of the claim; 30-day civil and criminal appeals, the three grounds
   against an award decree and the bar on second appeals.
2. **Conciliation Courts Ordinance, 1961 (XLIV of 1961)** — territorial scope (repealed
   for Punjab, varied for the Islamabad Capital Territory); compulsory Part I and
   consensual Part II reference with the s. 3 exclusions; the five-member court (Chairman
   and two representatives of each side) and its deemed constitution; Rs. 500 / Rs. 1,000
   compensation and Rs. 25 / Rs. 50 fine ceilings; the unanimity rule for Part II; the
   30-day application to the Controlling Authority or District Judge; the s. 14 limitation
   exclusion; the Schedule's civil ceilings (Rs. 1,000 / Rs. 10,000 / Rs. 25,000) and
   criminal value thresholds.
3. **Protection of Pakistan Act, 2014 (X of 2014)** — two-year life; BS-15 floor and the
   warning and last-resort gates on force; two-day search report; the three-member Joint
   Investigation Team; twenty-four hours before production; remand of fifteen days at a
   time and sixty in all; ninety-day preventive detention; qualifications of the Special
   Court judge, Special Judicial Magistrate and Prosecutor General; the twenty-year
   punishment scale; thirty-day appeal; the s. 26 validation window; the Schedule.
4. **West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962)** — extent;
   the three classes of court; the District Judge's unlimited original jurisdiction; the
   High Court's determination of a Civil Judge's pecuniary limits; the Rs. 1,000
   small-cause ceiling; appeal routing under ss. 17 and 18; succession to the charge of
   the district; suits against the State and Karachi's Rs. 25,000 line; the court seal;
   conversion of the former judicial offices.
5. **Anti-Narcotics Force Act, 1997 (III of 1997)** — constitution; the Inspector floor
   for station-house powers, warrantless arrest and asset tracing; the three-year penalty
   for breach of a restraint order; the eleven punishments and their limits; the
   Schedule of awarding authorities; ex-officio prosecutors; indemnity.
6. **Airports Security Force Act, 1975 (LXXVII of 1975)** — extent; officers and members;
   arrest and station-house powers; subjection to the Pakistan Army Act; the ninety-day
   line of ss. 7B and 7D; suspension; the thirty-day appeal and revision; appointing
   authorities by rank; delegation and indemnity.
7. **Maritime Security Agency Act, 1994 (X of 1994)** — the Maritime Zones; the
   Director-General's rank floor; subjection to the Navy Ordinance; statutory functions
   and zone-bound boarding; customs, fishery and police capacities; the Court of Appeal's
   jurisdiction and thirty-day clock; the consent gate on commutation; revision.
8. **Members of Parliament (Salaries and Allowances) Act, 1974 (XXVII of 1974)** —
   salary and the office-of-profit proviso; daily, conveyance, housing and sumptuary
   allowances; periods of residence on duty; the three-day absence rule; travel rates and
   the intermediate-journey cap; pro-rated travel vouchers and cash in lieu; telephone
   and office allowances; the Standing Committee Chairman's package.
9. **Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act,
   1975 (LXII of 1975)** — salary pegged to a Member's; equipment and sumptuary
   allowances; the Rs. 55,000 / Rs. 50,000 house ceilings; rail, air and road travel
   entitlements; tour allowances; leave and leave salary; air-accident compensation.
10. **Prime Minister's Salary, Allowances and Privileges Act, 1975 (LIX of 1975)** —
    retrospective effect; salary; equipment allowance; official transport during leave;
    the Second and Third Schedule maxima and the re-appropriation rule; air-accident
    compensation; leave; duty-free ceiling; lifetime security.

What the PDFs do not contain. Several figures commonly associated with these statutes are
absent from the texts in `src-data/` and are therefore not modelled: the Conciliation
Courts Ordinance as printed has no four-to-one majority rule (s. 8(1) is omitted); the
Civil Courts Ordinance fixes no pecuniary limits for classes of Civil Judge, and its
printed s. 18(1) — substituted by Act No. XV of 2025 for its application to the Islamabad
Capital Territory — carries no value threshold (provincial texts of s. 18(1) are not
printed in this federal PDF); the Maritime Security Agency Act creates no offence of
obstruction and no detention clock; the Protection of Pakistan Act has no s. 1(4) (the
sunset is the proviso to s. 1(3)). None of the ten statutes applies the Limitation Act to
its own appeal periods; the only reference to it is the exclusion in s. 14 of the
Conciliation Courts Ordinance.

Anomalies recorded as printed: the definition of `"rules"` in the Small Claims Ordinance
points to the repeal section; the Anti-Narcotics Force Schedule cites the wrong section;
section 7F(1) of the Airports Security Force Act prints `"the [Director]"` with the Act
XXV of 2012 substitution footnote where Act XXV of 2012 elsewhere substituted `"Director
General"`; the Maritime Security Agency Act letters two definition clauses `(f)`, and
cites the Navy Ordinance and the Air Force Act under numbers that differ from those in
the Anti-Narcotics Force Act; the Members of Parliament Act is dated 1984; the staff
figure in the Prime Minister's Second Schedule is misprinted (`"2,2500,000"`) and is
recovered from the printed total; and the proviso to s. 7(b) of the Prime Minister's Act
caps Third Schedule re-appropriation by `"the maximum specified in column 5"`, although
the substituted Third Schedule has only three columns.

Conventions. Every timeliness predicate enforces chronological order (`trigger ≤
action`) and is inclusive of its last unit, the trigger unit being excluded. Clocks keep
the statute's own unit (hours, days, months or years as abstract indices; no calendar
conversion is attempted). Money is in rupees. Fractions and proportions are tested by
cross-multiplication, with a positive denominator required, so that no rounding rule is
imported. Salary and allowance figures are those printed; where an Act lets them be
varied by notification the docstring says so and no notification is modelled. Where a
provision is silent, ambiguous or internally inconsistent the docstring says so and names
any reading the model adopts; facts that require judgment (good faith, opinion,
reasonable grounds, sufficient cause) are inputs. Each formalized rule sits below the
verbatim `StatutoryText` it rests on; where the PDF prints U+037E for a semicolon the
quotation keeps that character. Every theorem is kernel-checked and depends on no
axioms. -/

namespace Statutes.SpecialCourtsAndServiceLaws

private def scPdf : String :=
  "pdfs/administrator369ef7980ab81e0b188703977998df5e-c4b953b80c38.pdf"

private def ccPdf : String :=
  "pdfs/administratorf161addf2835d80f9c3e460daa990828-0227c1f21d56.pdf"

private def ppPdf : String :=
  "pdfs/administrator245b4aa097578e1179807a9c9e6f7a30-9bb07e2864d7.pdf"

private def wcPdf : String :=
  "pdfs/administrator5d7d18d5f109d261184cefff1237911a-a941f632bf0e.pdf"

private def anPdf : String :=
  "pdfs/administrator7db4367e97eddbb09333e0a9f87d4dfc-d7541e244392.pdf"

private def asPdf : String :=
  "pdfs/administratora06864a14032980df6c74221e72a8876-b7516e9a22b2.pdf"

private def msPdf : String :=
  "pdfs/administratoreb7a80b452cdcc24b998d3a7dd95b931-e77dc6d83999.pdf"

private def mpPdf : String :=
  "pdfs/administratoraf45b1e25c45d66e0487092c937227af-0535758b2201.pdf"

private def fmPdf : String :=
  "pdfs/administratorce13ec87456dc55c756d400cc19d3602-2bda1817ad70.pdf"

private def pmPdf : String :=
  "pdfs/administratorc7cdfe755077e6bc513ece84c7dec903-40b7b7c97c40.pdf"

/-! ## 0. Shared kernel-checked Boolean, clock and calendar primitives

These are modelling tools, not statutory rules; each statutory use below sits under its
own verbatim `StatutoryText`. -/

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

private theorem z_le_ten_mul (c : Nat) : c ≤ 10 * c := by
  rw [Nat.mul_comm]
  show c ≤ c * 9 + c
  rw [Nat.add_comm]
  exact z_le_add_right c (c * 9)

/-- An action at `action` after a statutory trigger at `trigger` is timely under an
inclusive clock of `limit` units iff `trigger ≤ action ≤ trigger + limit`. The trigger
unit itself is excluded from the count (the usual reading of `"within … of"` / `"from"`),
and the chronological lower bound stops a pre-trigger act from testing as timely. The
unit (hours, days, months) is fixed by each caller. -/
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

/-- **Timeliness monotonicity:** acting earlier (while still on or after the trigger)
preserves timeliness. -/
theorem withinWindow_earlier {t a₁ a₂ limit : Nat} (ht : t ≤ a₁) (hle : a₁ ≤ a₂)
    (h : withinWindow t a₂ limit = true) : withinWindow t a₁ limit = true :=
  z_and_intro (decide_eq_true ht)
    (decide_eq_true (Nat.le_trans hle (of_decide_eq_true (z_and_right h))))

/-- **Outer bound:** a timely action never falls after `trigger + limit`. -/
theorem withinWindow_le {t a limit : Nat} (h : withinWindow t a limit = true) :
    a ≤ t + limit :=
  of_decide_eq_true (z_and_right h)

/-- **A longer clock admits everything a shorter one does.** -/
theorem withinWindow_longer {t a l₁ l₂ : Nat} (hl : l₁ ≤ l₂)
    (h : withinWindow t a l₁ = true) : withinWindow t a l₂ = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (withinWindow_le h) (Nat.add_le_add_left hl t)))

/-- A calendar date. Dates are compared lexicographically by year, month and day; no
day-count arithmetic is attempted. -/
structure Date where
  year  : Nat
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr

/-- `a` falls on or before `b`. -/
def Date.onOrBefore (a b : Date) : Bool :=
  decide (a.year < b.year) ||
    (decide (a.year = b.year) &&
      (decide (a.month < b.month) || (decide (a.month = b.month) && decide (a.day ≤ b.day))))

/-- **Date order sanity:** the comparison is reflexive on a sample date and separates
adjacent days, months and years in the expected direction. -/
theorem date_onOrBefore_sanity :
    Date.onOrBefore ⟨2004, 7, 15⟩ ⟨2004, 7, 15⟩ = true ∧
    Date.onOrBefore ⟨2004, 7, 14⟩ ⟨2004, 7, 15⟩ = true ∧
    Date.onOrBefore ⟨2004, 7, 16⟩ ⟨2004, 7, 15⟩ = false ∧
    Date.onOrBefore ⟨2004, 8, 1⟩ ⟨2004, 7, 15⟩ = false ∧
    Date.onOrBefore ⟨2003, 12, 31⟩ ⟨2004, 7, 15⟩ = true ∧
    Date.onOrBefore ⟨2005, 1, 1⟩ ⟨2004, 7, 15⟩ = false := by
  decide +kernel

/-! ## 1. Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002) -/

def scCommencementText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 1(2)-(3) and the commencement footnote"
    pdfFile := scPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of Pakistan. | (3) It shall come into force on such date as the Federal Government may, by notification in the official Gazette, appoint in this behalf. | This Ordinance came into force on 15th July, 2004, vide S.R.O. 601 (I)/2004 dated 5th July, 2004." }

/-- Promulgation date printed under the Ordinance number: 19 June 2002. -/
def scPromulgationDate : Date := ⟨2002, 6, 19⟩

/-- Commencement was left to notification (s. 1(3)); the PDF's footnote records that the
Ordinance came into force on 15 July 2004. -/
def scCommencementDate : Date := ⟨2004, 7, 15⟩

/-- Whether the Ordinance was in force on a given date. -/
def scInForceOn (d : Date) : Bool := Date.onOrBefore scCommencementDate d

/-- **Deferred commencement:** the Ordinance was not in force on its promulgation date
nor on 14 July 2004, and was in force from 15 July 2004. -/
theorem scInForceOn_boundary :
    scInForceOn scPromulgationDate = false ∧
    scInForceOn ⟨2004, 7, 14⟩ = false ∧
    scInForceOn ⟨2004, 7, 15⟩ = true ∧
    scInForceOn ⟨2024, 5, 20⟩ = true := by
  decide +kernel

def scPresidingOfficerText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "ss. 3 and 4(1)-(2)"
    pdfFile := scPdf
    pdfPage := 4
    verbatim := "The provisions of this Ordinance shall have effect notwithstanding anything contained in any other law for the time being in force. | (1) The Government, in consultation with the High Court, may establish one or more Small Claims and Minor Offences Courts in each district or at such other place or places as it may deem necessary. | (2) The Court shall be presided over by a Civil Judge-cum-Judicial Magistrate." }

/-- A Court is validly established only by the (Provincial) Government in consultation
with the High Court, and is presided over by a Civil Judge-cum-Judicial Magistrate
(s. 4(1)-(2)). -/
def scCourtValidlyConstituted (establishedByGovernment consultedHighCourt
    presidedByCivilJudgeCumMagistrate : Bool) : Bool :=
  establishedByGovernment && consultedHighCourt && presidedByCivilJudgeCumMagistrate

/-- **Each constitutive element is necessary.** -/
theorem scCourtValidlyConstituted_iff :
    scCourtValidlyConstituted true true true = true ∧
    scCourtValidlyConstituted false true true = false ∧
    scCourtValidlyConstituted true false true = false ∧
    scCourtValidlyConstituted true true false = false := by
  decide +kernel

def scJurisdictionText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 5(1)"
    pdfFile := scPdf
    pdfPage := 4
    verbatim := "(1) The Court shall have exclusive jurisdiction to: (a) try all suits and claims arising therefrom, specified in Part I of the Schedule to this Ordinance, the subject matter of which does not exceed one hundred thousand rupees in value for the purposes of jurisdiction: Provided that the High Court may, by notification in the Official Gazette, vary such value from time to time; and (b) try offences specified in Part II of the Schedule to this Ordinance." }

/-- The pecuniary ceiling stated in s. 5(1)(a): one hundred thousand rupees. -/
def scStatutoryCeilingRs : Nat := 100000

/-- Civil jurisdiction under s. 5(1)(a): a Part I matter whose subject matter `"does not
exceed"` the ceiling. `ceilingRs` is the value for the time being in force: the proviso
lets the High Court vary it by notification, so it is an input that defaults to the
statutory Rs. 100,000. Because the jurisdiction is `"exclusive"`, the same predicate
states when the ordinary civil courts are excluded. -/
def scCivilJurisdiction (partIMatter : Bool) (valueRs : Nat)
    (ceilingRs : Nat := scStatutoryCeilingRs) : Bool :=
  partIMatter && decide (valueRs ≤ ceilingRs)

/-- **Inclusive Rs. 100,000 ceiling:** a Part I claim of exactly Rs. 100,000 is within
the Court's jurisdiction and one of Rs. 100,001 is not; a claim outside Part I is never
within it whatever its value. -/
theorem scCivilJurisdiction_boundary :
    scCivilJurisdiction true 100000 = true ∧
    scCivilJurisdiction true 100001 = false ∧
    scCivilJurisdiction false 1 = false := by
  decide +kernel

/-- **Jurisdiction is downward closed in value:** a smaller Part I claim is always within
jurisdiction when a larger one is. -/
theorem scCivilJurisdiction_smaller {p : Bool} {v₁ v₂ c : Nat} (hle : v₁ ≤ v₂)
    (h : scCivilJurisdiction p v₂ c = true) : scCivilJurisdiction p v₁ c = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans hle (of_decide_eq_true (z_and_right h))))

/-- **Effect of a High Court variation:** raising the ceiling never removes a claim from
the Court's jurisdiction, and a notified ceiling of Rs. 200,000 brings in a Rs. 150,000
claim that the statutory figure excludes. -/
theorem scCivilJurisdiction_variation {p : Bool} {v c₁ c₂ : Nat} (hc : c₁ ≤ c₂)
    (h : scCivilJurisdiction p v c₁ = true) : scCivilJurisdiction p v c₂ = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right h)) hc))

theorem scCivilJurisdiction_variation_example :
    scCivilJurisdiction true 150000 = false ∧
    scCivilJurisdiction true 150000 200000 = true := by
  decide +kernel

def scSchedulePartIText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "Schedule, Part I, items 1-13"
    pdfFile := scPdf
    pdfPage := 12
    verbatim := "1. Suit for recovery of money due on contract in writing, receipt or any other documents. 2. Claim for damages on account of contract in writing. 3. Suit for the specific performance or rescission of a contract in writing. 4. Suit for recovery of movable property or value thereof. 5. Suit for separate possession of joint immovable property through partition or otherwise. 6. Suit for compensation. 7. Suit for redemption of mortgage property. 8. Suit for enforcement of easement rights. 9. Suit for rendition of accounts of joint property. 10. Suit to restrain waste and remove nuisance. 11. Disputes under the Canal and Drainage Laws. 12. Mesne profits or property. 13. Suit for compensation for wrongful taking or damaging movable or immovable property." }

def scSchedulePartIITailText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "Schedule, Part I, items 14-16, and Part II"
    pdfFile := scPdf
    pdfPage := 13
    verbatim := "14. Suit for damages by cattle trespass. 15. Suit for damages and compensation arising out of traffic accidents. 16. Any other relief not falling under the Schedule but agreed to by the parties to be settled under this Ordinance. Part II All offences in the Pakistan Penal Code (Act XLV of 1860), punishable with imprisonment not exceeding three years or with fine or with both." }

/-- The sixteen as-enacted printed entries of Part I of the Schedule, in the order
printed. Under s. 40 (`scRuleMakingText`), the High Court may amend the Schedule from
time to time in the interest of justice; no subsequent Schedule amendment is modelled. -/
inductive ScSuit where
  | moneyOnWrittenContract
  | damagesOnWrittenContract
  | specificPerformanceOrRescission
  | movablePropertyOrValue
  | partitionOfJointImmovable
  | compensation
  | redemptionOfMortgage
  | easementRights
  | accountsOfJointProperty
  | wasteAndNuisance
  | canalAndDrainageDispute
  | mesneProfits
  | wrongfulTakingOrDamage
  | cattleTrespass
  | trafficAccident
  | otherReliefByAgreement
  deriving DecidableEq, Repr

/-- Part I in printed order (as-enacted printed Schedule; subject to the High Court's
Schedule-amendment power under s. 40). -/
def scPartIEntries : List ScSuit :=
  [.moneyOnWrittenContract, .damagesOnWrittenContract, .specificPerformanceOrRescission,
   .movablePropertyOrValue, .partitionOfJointImmovable, .compensation,
   .redemptionOfMortgage, .easementRights, .accountsOfJointProperty, .wasteAndNuisance,
   .canalAndDrainageDispute, .mesneProfits, .wrongfulTakingOrDamage, .cattleTrespass,
   .trafficAccident, .otherReliefByAgreement]

/-- Whether a suit is a Part I matter. Item 16 (`"Any other relief not falling under the
Schedule but agreed to by the parties"`) is a Part I matter only when the parties agree;
the other fifteen entries need no agreement. -/
def scIsPartIMatter (s : ScSuit) (partiesAgree : Bool) : Bool :=
  match s with
  | .otherReliefByAgreement => partiesAgree
  | _ => true

/-- **Part I has sixteen entries, and only the residual entry turns on agreement.** -/
theorem scPartI_shape :
    scPartIEntries.length = 16 ∧
    scIsPartIMatter .otherReliefByAgreement false = false ∧
    scIsPartIMatter .otherReliefByAgreement true = true ∧
    (∀ s, s ≠ ScSuit.otherReliefByAgreement → scIsPartIMatter s false = true) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro s hs
  cases s <;> first | rfl | exact absurd rfl hs

/-- Part II of the Schedule (as-enacted printed text; subject to the High Court's
Schedule-amendment power under s. 40): `"All offences in the Pakistan Penal Code …
punishable with imprisonment not exceeding three years or with fine or with both"`. The
test is the offence's maximum imprisonment in months (0 for an offence punishable with
fine only); offences under any other law are outside Part II, and Part II puts no ceiling
on the fine. -/
def scOffenceTriable (penalCodeOffence : Bool) (maxImprisonmentMonths : Nat) : Bool :=
  penalCodeOffence && decide (maxImprisonmentMonths ≤ 36)

/-- **Three-year line:** an offence carrying up to exactly three years is triable, one
carrying three years and a month is not; fine-only Penal Code offences are triable and
offences outside the Penal Code are not. -/
theorem scOffenceTriable_boundary :
    scOffenceTriable true 36 = true ∧
    scOffenceTriable true 37 = false ∧
    scOffenceTriable true 0 = true ∧
    scOffenceTriable false 6 = false := by
  decide +kernel

def scCriminalPowersText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 34(2)"
    pdfFile := scPdf
    pdfPage := 10
    verbatim := "(2) The Court shall have and exercise the power of a Judicial Magistrate of the First Class under the Code of Criminal Procedure, 1898 (Act V of 1898)." }

/-- In criminal proceedings the Court has the powers of a Judicial Magistrate of the
First Class (s. 34(2)). The Ordinance does not itself restate the sentencing limits of
such a Magistrate, so none is modelled here. -/
def scCriminalPowersOfFirstClassMagistrate : Bool := true

/-- **The Court's criminal jurisdiction is defined by the offence's maximum, not by any
sentencing figure in the Ordinance:** every triable offence carries at most 36 months. -/
theorem scOffenceTriable_max {p : Bool} {m : Nat} (h : scOffenceTriable p m = true) :
    m ≤ 36 ∧ scCriminalPowersOfFirstClassMagistrate = true :=
  ⟨of_decide_eq_true (z_and_right h), rfl⟩

def scProcessFeeText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 8"
    pdfFile := scPdf
    pdfPage := 5
    verbatim := "The plaintiff shall, alongwith the plaint, pay one time process fee of twenty five rupees for service of summons upon the defendants and postal stamps of the value of registered post acknowledgement due and where the Court orders for substituted service, deposit the charges of such substituted service, within three days of making such order failing which the suit may be dismissed." }

/-- The one-time process fee of ss. 6(vi) and 8: twenty-five rupees, whatever the number
of defendants (the fee is `"one time"` and is `"for service of summons upon the
defendants"`). Postal stamps and substituted-service charges are separate and are not
quantified by the Ordinance. -/
def scProcessFeeRs (_numDefendants : Nat) : Nat := 25

/-- Charges for substituted service must be deposited `"within three days of making such
order"`, failing which the suit `"may"` be dismissed. -/
def scSubstitutedServiceDepositTimely (orderDay depositDay : Nat) : Bool :=
  withinWindow orderDay depositDay 3

/-- **Flat fee and three-day deposit:** the fee is Rs. 25 for one defendant or fifty; a
deposit on the third day after the order is in time and one on the fourth is not. -/
theorem scProcessFee_and_deposit :
    scProcessFeeRs 1 = 25 ∧ scProcessFeeRs 50 = 25 ∧
    scSubstitutedServiceDepositTimely 10 13 = true ∧
    scSubstitutedServiceDepositTimely 10 14 = false ∧
    scSubstitutedServiceDepositTimely 10 9 = false := by
  decide +kernel

def scSummonsText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 9(1) and (3)"
    pdfFile := scPdf
    pdfPage := 5
    verbatim := "(1) The Court shall within two days of the presentation of the plaint, send to the defendant summons for final determination of the suit, through process server and by registered post, acknowledgement due, together with the copies of the plaint, schedule of witnesses, documents or list of documents relied upon. | (3) Every summons and its accompaniments under sub-section (1) shall be served within fifteen days." }

/-- Summons must be sent `"within two days of the presentation of the plaint"`
(s. 9(1)). -/
def scSummonsSentTimely (plaintDay sentDay : Nat) : Bool :=
  withinWindow plaintDay sentDay 2

/-- Summons `"shall be served within fifteen days"` (s. 9(3)). The sub-section does not
name the day from which the fifteen days run, so the starting day is an input. -/
def scSummonsServedTimely (startDay servedDay : Nat) : Bool :=
  withinWindow startDay servedDay 15

/-- **Two-day and fifteen-day summons clocks**, with the chronological lower bound. -/
theorem scSummons_clocks :
    scSummonsSentTimely 100 102 = true ∧ scSummonsSentTimely 100 103 = false ∧
    scSummonsSentTimely 100 99 = false ∧
    scSummonsServedTimely 100 115 = true ∧ scSummonsServedTimely 100 116 = false := by
  decide +kernel

def scSubstitutedServiceText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "ss. 9(6) and 11(1)"
    pdfFile := scPdf
    pdfPage := 6
    verbatim := "(6) In case of substituted service, the Court shall fix such time for the appearance of the defendant, as the case may require, which shall not exceed fifteen days. | (1) The defendant shall on the date fixed, appear before the Court and file his written statement duly verified on oath or solemn affirmation and attach therewith a list of his witnesses as also a summary of the evidence that each witness is expected to give: Provided that the Court may, on sufficient cause being shown, permit to file written statement which shall not exceed fifteen days." }

/-- Time fixed for appearance after substituted service `"shall not exceed fifteen
days"` (s. 9(6)). -/
def scSubstitutedAppearanceTimeOk (days : Nat) : Bool := decide (days ≤ 15)

/-- Extension for the written statement: only `"on sufficient cause being shown"`, and
not beyond fifteen days (s. 11(1) proviso). -/
def scWrittenStatementExtensionOk (sufficientCause : Bool) (days : Nat) : Bool :=
  sufficientCause && decide (days ≤ 15)

/-- **Fifteen-day ceilings:** fifteen days may be fixed and sixteen may not; no extension
of any length is available without sufficient cause. -/
theorem scFifteenDay_ceilings :
    scSubstitutedAppearanceTimeOk 15 = true ∧ scSubstitutedAppearanceTimeOk 16 = false ∧
    scWrittenStatementExtensionOk true 15 = true ∧
    scWrittenStatementExtensionOk true 16 = false ∧
    scWrittenStatementExtensionOk false 1 = false := by
  decide +kernel

def scAmicableSettlementText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 14(1)"
    pdfFile := scPdf
    pdfPage := 7
    verbatim := "(1) Where at any stage of the proceedings, it appears to the Court either on application of any party or otherwise, that there exists a possibility of amicable settlement between the parties, the Court may, subject to consent of parties, through Salis or any other person, conciliate, arbitrate, mediate or resolve through any other means, the claim or offence, as the case may be: Provided that the Court shall not proceed for amicable settlement of offences which are non-compoundable or, for reasons to be recorded in writing, where it considers such settlement to be either against the public policy or interest of the State." }

/-- Whether the Court may proceed to amicable settlement under s. 14(1): there must
appear a possibility of settlement and the parties must consent; the proviso forbids it
for non-compoundable offences, and where the Court (for recorded reasons) considers the
settlement against public policy or the interest of the State. -/
def scMayAttemptSettlement (possibilityAppears partiesConsent isOffence compoundable
    againstPolicyOrStateInterest : Bool) : Bool :=
  possibilityAppears && partiesConsent && !(isOffence && !compoundable) &&
    !againstPolicyOrStateInterest

/-- **Consent and the two proviso bars:** a civil claim or compoundable offence may be
settled with consent; without consent, or for a non-compoundable offence, or against
public policy, it may not. -/
theorem scMayAttemptSettlement_cases :
    scMayAttemptSettlement true true false false false = true ∧
    scMayAttemptSettlement true true true true false = true ∧
    scMayAttemptSettlement true false false false false = false ∧
    scMayAttemptSettlement true true true false false = false ∧
    scMayAttemptSettlement true true false false true = false ∧
    scMayAttemptSettlement false true false false false = false := by
  decide +kernel

def scAwardObjectionsText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 19(1) and (3)"
    pdfFile := scPdf
    pdfPage := 8
    verbatim := "(1) The Court shall, before passing a decree based on award, call objections of the parties to it within fifteen days of the receipt of award and settle such objections within fifteen days thereof. | (3) Where a person challenges the validity of the decree on the plea of fraud, misrepresentation or want of jurisdiction, he shall make an application to the Court within thirty days of passing the decree and no separate suit shall lie for it." }

/-- Objections to an award are called `"within fifteen days of the receipt of award"`
(s. 19(1)). -/
def scObjectionsTimely (awardReceivedDay objectionDay : Nat) : Bool :=
  withinWindow awardReceivedDay objectionDay 15

/-- The Court must `"settle such objections within fifteen days thereof"` (s. 19(1)).
`"thereof"` is read as running from the day the objections are filed; that day is an
input. -/
def scObjectionsSettledTimely (objectionDay settledDay : Nat) : Bool :=
  withinWindow objectionDay settledDay 15

/-- A challenge to the decree for fraud, misrepresentation or want of jurisdiction is by
application to the same Court `"within thirty days of passing the decree"`; no separate
suit lies (s. 19(3)). -/
def scDecreeChallengeTimely (decreeDay applicationDay : Nat) : Bool :=
  withinWindow decreeDay applicationDay 30

/-- **Award clocks:** fifteen days to object, fifteen to settle, thirty to challenge the
decree; in the slowest lawful case the objections are settled thirty days after receipt
of the award. -/
theorem scAward_clocks :
    scObjectionsTimely 0 15 = true ∧ scObjectionsTimely 0 16 = false ∧
    scObjectionsSettledTimely 15 30 = true ∧ scObjectionsSettledTimely 15 31 = false ∧
    scDecreeChallengeTimely 40 70 = true ∧ scDecreeChallengeTimely 40 71 = false ∧
    scDecreeChallengeTimely 40 39 = false := by
  decide +kernel

def scSettlementWindowText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 26"
    pdfFile := scPdf
    pdfPage := 9
    verbatim := "If the dispute or claim is not referred for settlement or no settlement is reached under subsection (1) of section 14 within forty five days of the reference or such extended time as may be granted by the Court, on showing good cause the Court shall proceed to record evidence." }

/-- The settlement window of s. 26: forty-five days from the reference, plus any
extension the Court grants on good cause (`extensionDays`, 0 when none). -/
def scSettlementWindowOpen (referenceDay day extensionDays : Nat) : Bool :=
  withinWindow referenceDay day (45 + extensionDays)

/-- The Court proceeds to record evidence when the matter was never referred, or when no
settlement was reached and the window has closed. -/
def scProceedToEvidence (referred settled : Bool) (referenceDay day extensionDays : Nat) :
    Bool :=
  !referred || (!settled && !scSettlementWindowOpen referenceDay day extensionDays)

/-- **Forty-five-day settlement window:** day 45 is inside it and day 46 outside; an
extension of ten days keeps it open to day 55; an unreferred suit goes to evidence at
once and a settled one never does. -/
theorem scSettlementWindow_cases :
    scSettlementWindowOpen 0 45 0 = true ∧ scSettlementWindowOpen 0 46 0 = false ∧
    scSettlementWindowOpen 0 55 10 = true ∧ scSettlementWindowOpen 0 56 10 = false ∧
    scProceedToEvidence false false 0 0 0 = true ∧
    scProceedToEvidence true false 0 45 0 = false ∧
    scProceedToEvidence true false 0 46 0 = true ∧
    scProceedToEvidence true true 0 46 0 = false := by
  decide +kernel

def scTrialClockText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 32(1)-(3)"
    pdfFile := scPdf
    pdfPage := 10
    verbatim := "(1) The Court shall conclude the trial within sixty days by taking day-to-day hearing, unless prevented by good cause in which case, the case shall be disposed of within the next thirty days. (2) On completion of evidence, the Court shall fix a date not exceeding seven days for hearing of arguments of parties. (3) The Court shall, after the case has been heard, pronounce judgment in open Court within three days." }

/-- Days allowed for the trial under s. 32(1): sixty, or `"the next thirty days"` as well
where the Court was prevented by good cause. -/
def scTrialDays (preventedByGoodCause : Bool) : Nat :=
  if preventedByGoodCause then 60 + 30 else 60

/-- Whether the trial was concluded in time. Section 32(1) does not say from which event
the sixty days run, so the starting day is an input. -/
def scTrialConcludedTimely (startDay concludedDay : Nat) (preventedByGoodCause : Bool) :
    Bool :=
  withinWindow startDay concludedDay (scTrialDays preventedByGoodCause)

/-- The date for arguments must be fixed `"not exceeding seven days"` after completion of
evidence (s. 32(2)). -/
def scArgumentsDateOk (evidenceCompleteDay argumentsDay : Nat) : Bool :=
  withinWindow evidenceCompleteDay argumentsDay 7

/-- Judgment must be pronounced in open Court `"within three days"` after the case has
been heard (s. 32(3)). -/
def scJudgmentTimely (heardDay judgmentDay : Nat) : Bool :=
  withinWindow heardDay judgmentDay 3

/-- **Sixty days, ninety with good cause:** day 60 is in time and day 61 is not unless
good cause is shown, when day 90 is in time and day 91 is not. -/
theorem scTrial_boundary :
    scTrialDays false = 60 ∧ scTrialDays true = 90 ∧
    scTrialConcludedTimely 0 60 false = true ∧ scTrialConcludedTimely 0 61 false = false ∧
    scTrialConcludedTimely 0 61 true = true ∧ scTrialConcludedTimely 0 90 true = true ∧
    scTrialConcludedTimely 0 91 true = false := by
  decide +kernel

/-- **Ninety days is the outer limit of s. 32(1)**, good cause or not. -/
theorem scTrial_outer_limit {s c : Nat} {g : Bool}
    (h : scTrialConcludedTimely s c g = true) : c ≤ s + 90 := by
  cases g
  · exact Nat.le_trans (withinWindow_le h) (Nat.add_le_add_left (by decide) s)
  · exact withinWindow_le h

/-- **Seven days for arguments and three for judgment.** -/
theorem scArguments_and_judgment_clocks :
    scArgumentsDateOk 50 57 = true ∧ scArgumentsDateOk 50 58 = false ∧
    scJudgmentTimely 57 60 = true ∧ scJudgmentTimely 57 61 = false ∧
    scJudgmentTimely 57 56 = false := by
  decide +kernel

def scCostsText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 33"
    pdfFile := scPdf
    pdfPage := 10
    verbatim := "If in any suit or claim, the Court while pronouncing judgment comes to the conclusion that the claim or defence is false or vexatious, it may make an order for payment of costs as determined by the Court, not exceeding one-tenth of the value of subject matter of the suit." }

/-- Costs under s. 33: only where the claim or defence is found false or vexatious, and
`"not exceeding one-tenth of the value of subject matter of the suit"`. The fraction is
tested by cross-multiplication (`10 * costs ≤ value`), so no rounding is imported. -/
def scCostsLawful (falseOrVexatious : Bool) (valueRs costsRs : Nat) : Bool :=
  falseOrVexatious && decide (10 * costsRs ≤ valueRs)

/-- **Exact one-tenth ceiling:** on a Rs. 100,000 suit Rs. 10,000 costs are lawful and
Rs. 10,001 are not; on a Rs. 99,999 suit the most that can be awarded is Rs. 9,999; no
costs at all may be awarded under s. 33 unless the claim or defence is false or
vexatious. -/
theorem scCosts_boundary :
    scCostsLawful true 100000 10000 = true ∧
    scCostsLawful true 100000 10001 = false ∧
    scCostsLawful true 99999 9999 = true ∧
    scCostsLawful true 99999 10000 = false ∧
    scCostsLawful false 100000 1 = false := by
  decide +kernel

/-- **Costs never exceed the claim.** -/
theorem scCosts_le_value {f : Bool} {v c : Nat} (h : scCostsLawful f v c = true) :
    c ≤ v :=
  Nat.le_trans (z_le_ten_mul c) (of_decide_eq_true (z_and_right h))

/-- **Within the statutory Rs. 100,000 jurisdiction, s. 33 costs never exceed
Rs. 10,000.** -/
theorem scCosts_le_ten_thousand {f p : Bool} {v c : Nat}
    (hj : scCivilJurisdiction p v = true) (h : scCostsLawful f v c = true) :
    c ≤ 10000 := by
  have hv : v ≤ 100000 := of_decide_eq_true (z_and_right hj)
  have hc : 10 * c ≤ 100000 := Nat.le_trans (of_decide_eq_true (z_and_right h)) hv
  by_cases hle : c ≤ 10000
  · exact hle
  · have hgt : 10001 ≤ c := Nat.lt_of_not_ge hle
    have hbig : 10 * 10001 ≤ 10 * c := Nat.mul_le_mul_left 10 hgt
    exact absurd (Nat.le_trans hbig hc) (by decide)

def scCivilAppealText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 38"
    pdfFile := scPdf
    pdfPage := 11
    verbatim := "(1) An appeal shall lie to the Court of District Judge within thirty days of the passing of decree of final order by the Court. (2) No appeal shall lie against the decree of the Court based on award, except on one or more of the following grounds, namely.- (a) that the Salis has misconduct himself or the proceedings. (b) that an award has been made after the issue of an order by the Court superseding the Salis or after the proceeding of award have become invalid by the order of the court; and (c) That a decree based on award has been illegally procured. (3) No appeal shall lie from decree passed by the Court with consent of the parties. (4) No second appeal shall lie against decree, judgment or order made under this ordinance" }

/-- How the decree under appeal came to be passed. -/
inductive ScDecreeBasis where
  | contested
  | consent
  | award
  deriving DecidableEq, Repr

/-- Whether a first appeal lies to the Court of District Judge (s. 38). None lies from a
consent decree (s. 38(3)); from a decree based on an award one lies only on `"one or
more"` of the three grounds of s. 38(2): misconduct of the Salis, an award made after
supersession or after the award proceedings became invalid, or a decree illegally
procured. -/
def scCivilAppealLies (basis : ScDecreeBasis)
    (salisMisconduct awardAfterSupersession illegallyProcured : Bool) : Bool :=
  match basis with
  | .contested => true
  | .consent => false
  | .award => salisMisconduct || awardAfterSupersession || illegallyProcured

/-- The appeal must be brought `"within thirty days of the passing of decree"`
(s. 38(1)). The Ordinance says nothing of extension or condonation and s. 3 makes it
override other laws; no rule of the Limitation Act is imported here. -/
def scCivilAppealTimely (decreeDay appealDay : Nat) : Bool :=
  withinWindow decreeDay appealDay 30

/-- `"No second appeal shall lie"` (s. 38(4)). -/
def scSecondAppealLies : Bool := false

/-- **Appealability by kind of decree:** a contested decree is appealable; a consent
decree never is; an award decree is appealable only on a listed ground, any one of which
suffices. -/
theorem scCivilAppealLies_cases :
    scCivilAppealLies .contested false false false = true ∧
    (∀ a b c, scCivilAppealLies .consent a b c = false) ∧
    scCivilAppealLies .award false false false = false ∧
    scCivilAppealLies .award true false false = true ∧
    scCivilAppealLies .award false true false = true ∧
    scCivilAppealLies .award false false true = true := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  intro a b c
  rfl

/-- **Thirty-day civil appeal clock and the single tier of appeal.** -/
theorem scCivilAppeal_clock :
    scCivilAppealTimely 200 230 = true ∧ scCivilAppealTimely 200 231 = false ∧
    scCivilAppealTimely 200 199 = false ∧ scSecondAppealLies = false := by
  decide +kernel

def scCriminalAppealText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 39"
    pdfFile := scPdf
    pdfPage := 11
    verbatim := "An appeal in criminal proceedings shall lie to the Court of Sessions within thirty days of conviction: Provided that an appeal against acquittal shall lie in accordance with the procedure prescribed under the Code of Criminal Procedure, 1898 (Act V of 1898)." }

/-- The appeal period fixed by the Ordinance itself for a criminal appeal: thirty days
from conviction; for an appeal against acquittal the proviso refers to the Code of
Criminal Procedure and the Ordinance fixes no period (`none`). -/
def scCriminalAppealDays (againstAcquittal : Bool) : Option Nat :=
  if againstAcquittal then none else some 30

/-- Timeliness of an appeal against conviction to the Court of Sessions. -/
def scConvictionAppealTimely (convictionDay appealDay : Nat) : Bool :=
  withinWindow convictionDay appealDay 30

/-- **Thirty days from conviction; acquittal appeals are left to the Code.** -/
theorem scCriminalAppeal_clock :
    scCriminalAppealDays false = some 30 ∧ scCriminalAppealDays true = none ∧
    scConvictionAppealTimely 5 35 = true ∧ scConvictionAppealTimely 5 36 = false ∧
    scConvictionAppealTimely 5 4 = false := by
  decide +kernel

def scRulesDefinitionText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "s. 2(1)(f)"
    pdfFile := scPdf
    pdfPage := 3
    verbatim := "(f) “rules” means rules made under section 42;" }

def scRuleMakingText : StatutoryText :=
  { act := "Small Claims and Minor Offences Courts Ordinance, 2002 (XXVI of 2002)"
    citation := "ss. 40-42(1)"
    pdfFile := scPdf
    pdfPage := 11
    verbatim := "The High Court may amend the Schedule, from time to time, in the interest of justice. | The High Court may, from time to time, after previous publication, make rules regulating the procedure of the Court. | (1) On coming into force of this Ordinance, the Provincial Small Cause Courts Act, 1887 (IX of 1887), shall stand repealed." }

/-- The section that s. 2(1)(f) names as the source of `"rules"`. -/
def scRulesSectionCited : Nat := 42

/-- The section that actually confers the rule-making power (on the High Court). -/
def scRulesSectionEnacted : Nat := 41

/-- **Drafting anomaly:** the definition of `"rules"` points at s. 42, which is the
repeal-and-savings section; the rule-making power sits in s. 41. -/
theorem scRules_crossReference_mismatch : scRulesSectionCited ≠ scRulesSectionEnacted := by
  decide

/-! ## 2. Conciliation Courts Ordinance, 1961 (XLIV of 1961) -/

def ccExtentText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 1(2), s. 2(c) with its Islamabad Capital Territory variant, and footnote 1"
    pdfFile := ccPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. | (c) “Controlling Authority” means an officer appointed by Government to be the Controlling Authority for purposes of this Ordinance. (it extends only to the Islamabad Capital Territory) (c) “Controlling Authority” means Sessions Judge. | This Ordinance has been repealed in its application to the Province of Punjab, by Punjab Act No. XXXIV of 1975, s. 233. | This Ordinance has been amended to the extent of Islamabad Capital Territory, see Ordinance No. XXVII of 1981, s. 5 and 4th Sch." }

/-- The territorial positions the PDF distinguishes: Punjab (footnote 1 records the
repeal of the Ordinance in its application there), the Islamabad Capital Territory (for
which the PDF prints substituted provisions inline) and the rest of Pakistan. -/
inductive CcTerritory where
  | punjab
  | islamabadCapitalTerritory
  | elsewhere
  deriving DecidableEq, Repr

/-- Whether the Ordinance applies, on the face of the PDF. Section 1(2) extends it to
`"the whole of Pakistan"`, but footnote 1 records its repeal in its application to the
Province of Punjab. -/
def ccAppliesIn : CcTerritory → Bool
  | .punjab => false
  | _ => true

/-- Who the Controlling Authority is (s. 2(c)). -/
inductive CcControllingAuthority where
  | officerAppointedByGovernment
  | sessionsJudge
  deriving DecidableEq, Repr

/-- Section 2(c): generally an officer appointed by Government; in the Islamabad Capital
Territory the Sessions Judge. Not defined where the Ordinance does not apply. -/
def ccControllingAuthority : CcTerritory → Option CcControllingAuthority
  | .punjab => none
  | .islamabadCapitalTerritory => some .sessionsJudge
  | .elsewhere => some .officerAppointedByGovernment

/-- **Territorial scope:** the extent clause notwithstanding, the PDF records that the
Ordinance does not apply in Punjab; the Controlling Authority is the Sessions Judge only
in the Capital. -/
theorem ccTerritory_table :
    ccAppliesIn .punjab = false ∧ ccAppliesIn .islamabadCapitalTerritory = true ∧
    ccAppliesIn .elsewhere = true ∧
    ccControllingAuthority .islamabadCapitalTerritory = some .sessionsJudge ∧
    ccControllingAuthority .elsewhere = some .officerAppointedByGovernment ∧
    ccControllingAuthority .punjab = none := by
  decide +kernel

def ccReferenceText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 3(1) and s. 3(2)(a)-(b)"
    pdfFile := ccPdf
    pdfPage := 3
    verbatim := "(1) Notwithstanding anything contained in the Code of Criminal Procedure, 1898 (Act V of 1898), or in the Code of Civil Procedure, 1908 (Act V of 1908),- (a) all cases falling under Part I of the Schedule shall, save as otherwise provided, hereinafter be referred to conciliation under this Ordinance, and no civil or criminal court shall have jurisdiction to try any such case ; and (b) any of the cases falling under Part II of the Schedule may be so referred if all the parties thereto agree to such a reference. | (2) The following cases relating to matters falling under Section B of Part I of the Schedule or under Section B of Part II thereof shall be excluded from conciliation, namely:__ (a) cases in which the interest of a minor is involved; (b) cases where provision for arbitration has been made in a contract between the parties" }

def ccExclusionsText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 3(2)(c)-(d), s. 3(3), s. 3(4) and the proviso to s. 4(1)"
    pdfFile := ccPdf
    pdfPage := 4
    verbatim := "(c) cases by or against the Federal or a Provincial Government or a public corporation or a public servant acting in the discharge of his duty ; (d) cases which according to the customary law of a community are referable to a community panchayat. | (3) Government may, by notification in the official Gazette, amend the Schedule so as to- (a) add thereto any class of cases relating to such disputes between private parties as are of a local nature and are capable of settlement by compromise ; (b) omit any entry therefrom ; or (c) alter or modify any entry therein. | (4) Nothing in this section shall apply to cases relating to an offence specified in the Schedule if the accused had previously been convicted of a cognizable offence. | Provided that no application under this section shall be made against a person of unsound mind." }

/-- The two Parts of the Schedule. -/
inductive CcPart where
  | partI
  | partII
  deriving DecidableEq, Repr

/-- The two Sections of each Part: A (criminal cases) and B (civil cases). -/
inductive CcSection where
  | criminalA
  | civilB
  deriving DecidableEq, Repr

/-- The facts of a case that bear on whether it goes to conciliation. -/
structure CcCase where
  part : CcPart
  sect : CcSection
  allPartiesAgree : Bool
  minorInterestInvolved : Bool
  arbitrationClause : Bool
  governmentOrPublicBodyParty : Bool
  referableToCommunityPanchayat : Bool
  accusedPreviouslyConvictedOfCognizable : Bool
  deriving DecidableEq, Repr

/-- The four exclusions of s. 3(2). They attach only to Section B (civil) matters of
either Part. -/
def ccExcludedCivilCase (c : CcCase) : Bool :=
  decide (c.sect = .civilB) &&
    (c.minorInterestInvolved || c.arbitrationClause || c.governmentOrPublicBodyParty ||
      c.referableToCommunityPanchayat)

/-- Section 3(4): s. 3 does not apply to a case relating to a scheduled offence where
the accused was previously convicted of a cognizable offence. Modelled as attaching to
Section A (criminal) matters. -/
def ccPreviousConvictionBar (c : CcCase) : Bool :=
  decide (c.sect = .criminalA) && c.accusedPreviouslyConvictedOfCognizable

/-- Whether the case is referred to conciliation under s. 3: Part I cases `"shall … be
referred"`; Part II cases `"may be so referred if all the parties thereto agree"`;
subject in both to the exclusions and the previous-conviction bar. -/
def ccReferable (c : CcCase) : Bool :=
  !ccExcludedCivilCase c && !ccPreviousConvictionBar c &&
    (decide (c.part = .partI) || c.allPartiesAgree)

/-- Section 3(1)(a): for a referable Part I case `"no civil or criminal court shall have
jurisdiction to try any such case"`, `"save as otherwise provided"` (ss. 17 and 18 let
certain criminal cases be withdrawn or forwarded to a Criminal Court; those transfers
are not modelled). Part II leaves the ordinary courts' jurisdiction intact. -/
def ccOrdinaryCourtsOusted (c : CcCase) : Bool :=
  ccReferable c && decide (c.part = .partI)

/-- A plain case of the given Part and Section with no excluding feature. -/
def ccPlainCase (p : CcPart) (s : CcSection) (agree : Bool) : CcCase :=
  { part := p, sect := s, allPartiesAgree := agree, minorInterestInvolved := false,
    arbitrationClause := false, governmentOrPublicBodyParty := false,
    referableToCommunityPanchayat := false, accusedPreviouslyConvictedOfCognizable := false }

/-- **Compulsory Part I, consensual Part II:** a Part I case is referred and the ordinary
courts are ousted whether or not the parties agree; a Part II case is referred only on
unanimous agreement and never ousts the ordinary courts. -/
theorem ccReferable_by_part :
    (∀ s a, ccReferable (ccPlainCase .partI s a) = true ∧
            ccOrdinaryCourtsOusted (ccPlainCase .partI s a) = true) ∧
    (∀ s, ccReferable (ccPlainCase .partII s true) = true ∧
          ccReferable (ccPlainCase .partII s false) = false) ∧
    (∀ s a, ccOrdinaryCourtsOusted (ccPlainCase .partII s a) = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s a; cases s <;> cases a <;> exact ⟨rfl, rfl⟩
  · intro s; cases s <;> exact ⟨rfl, rfl⟩
  · intro s a; cases s <;> cases a <;> rfl

/-- **Each s. 3(2) exclusion takes a civil case out of conciliation, even a compulsory
Part I case.** -/
theorem ccExclusions_defeat_civil :
    ccReferable { ccPlainCase .partI .civilB true with minorInterestInvolved := true } = false ∧
    ccReferable { ccPlainCase .partI .civilB true with arbitrationClause := true } = false ∧
    ccReferable { ccPlainCase .partI .civilB true with governmentOrPublicBodyParty := true }
      = false ∧
    ccReferable { ccPlainCase .partI .civilB true with referableToCommunityPanchayat := true }
      = false := by
  decide +kernel

/-- **The exclusions are confined to Section B:** a criminal Part I case in which a
minor's interest is involved is still referred; the previous-conviction bar, by contrast,
takes a criminal case out and leaves a civil one untouched. -/
theorem ccExclusions_confined :
    ccReferable { ccPlainCase .partI .criminalA false with minorInterestInvolved := true }
      = true ∧
    ccReferable { ccPlainCase .partI .criminalA false with
                    accusedPreviouslyConvictedOfCognizable := true } = false ∧
    ccReferable { ccPlainCase .partI .civilB false with
                    accusedPreviouslyConvictedOfCognizable := true } = true := by
  decide +kernel

/-- The proviso to s. 4(1): no application for a Conciliation Court may be made against
a person of unsound mind. -/
def ccApplicationCompetent (c : CcCase) (againstPersonOfUnsoundMind : Bool) : Bool :=
  ccReferable c && !againstPersonOfUnsoundMind

/-- **Unsound-mind bar:** it defeats the application whatever the case. -/
theorem ccApplication_unsound_mind (c : CcCase) : ccApplicationCompetent c true = false := by
  show (ccReferable c && false) = false
  exact z_and_false_right _

def ccCompositionText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 5(1)-(4)"
    pdfFile := ccPdf
    pdfPage := 5
    verbatim := "(1) A Conciliation Court shall be a body consisting of a Chairman and two representatives to be nominated, in the prescribed manner; by each of the parties to the dispute | shall be the Chairman of the Conciliation Court, but where he is, owing to illness or any other cause, unable to act as Chairman, or does not, on account of any personal consideration, wish to do so, or his impartiality is challenged by any party to the dispute, any other person appointed in the prescribed manner, not being a person nominated by any party, shall be the Chairman of the Court. | (3) If either party to the dispute consists of more than one person, the Chairman shall call upon the persons constituting that party to nominate the two representatives on its behalf, and if they fail so to nominate, shall authorize any one of such persons to do so, and thereupon the person so authorized shall alone have the right to nominate such representatives. | (4) Where representatives required under this section to be nominated are not nominated within the prescribed time, then,__ (a) if the case falls under Part I of the Schedule, the Conciliation Court shall, without such representatives, be deemed to have been validly constituted for the purposes of this Ordinance, and conciliation shall proceed accordingly; and (b) if the case falls under Part II of the Schedule, the Court shall issue a certificate that conciliation has failed." }

/-- Representatives nominated by each party (s. 5(1)). -/
def ccRepresentativesPerParty : Nat := 2

/-- Full strength of a Conciliation Court in a dispute between two sides: the Chairman
and two representatives of each. A side made up of several persons still nominates only
`"the two representatives on its behalf"` (s. 5(3)). -/
def ccFullStrength : Nat := 1 + 2 * ccRepresentativesPerParty

/-- **Five-member court:** Chairman + 2 + 2. -/
theorem ccFullStrength_eq : ccFullStrength = 5 := rfl

/-- A substitute Chairman (appointed where the Union Council Chairman is unable or
unwilling to act or his impartiality is challenged) must not be `"a person nominated by
any party"` (s. 5(2)). -/
def ccSubstituteChairmanEligible (nominatedByAParty : Bool) : Bool := !nominatedByAParty

/-- The Court's membership where the sides have nominated `repsA` and `repsB`
representatives within the prescribed time (s. 5(1) and (4)). With both pairs nominated
it is five. If any are missing, a Part I court is `"deemed to have been validly
constituted"` without them and proceeds; in a Part II case no court sits and a
certificate of failure issues (`none`). Nominations beyond two per side are ignored. -/
def ccMembership (p : CcPart) (repsA repsB : Nat) : Option Nat :=
  if 2 ≤ repsA ∧ 2 ≤ repsB then some ccFullStrength
  else match p with
    | .partI => some (1 + min repsA 2 + min repsB 2)
    | .partII => none

/-- **Constitution without representatives:** with full nominations the court has five
members in either Part; if one side defaults, a Part I court proceeds with three (or the
Chairman alone if both default), while in Part II conciliation fails. -/
theorem ccMembership_table :
    ccMembership .partI 2 2 = some 5 ∧ ccMembership .partII 2 2 = some 5 ∧
    ccMembership .partI 2 0 = some 3 ∧ ccMembership .partI 0 0 = some 1 ∧
    ccMembership .partI 1 2 = some 4 ∧
    ccMembership .partII 2 0 = none ∧ ccMembership .partII 1 2 = none ∧
    ccSubstituteChairmanEligible true = false ∧
    ccSubstituteChairmanEligible false = true := by
  decide +kernel

def ccTerritorialJurisdictionText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 6(1)-(2)"
    pdfFile := ccPdf
    pdfPage := 5
    verbatim := "a Conciliation Court shall be constituted and shall have jurisdiction to try a case only when the parties to the dispute ordinarily reside within the jurisdiction of the same Union Council in which the offence has been committed or the cause of action has arisen. (2) Where one of the parties to a dispute ordinarily resides, and the offence has been committed or the cause of action has arisen, in one ward of a city, municipality or cantonment, and the other party ordinarily resides in another ward of the same city, municipality or cantonment, then, a Conciliation Court may be constituted in the ward in which the offence has been committed or, as the case may be, the cause of action has arisen." }

/-- Local jurisdiction (s. 6): the parties ordinarily reside within the same Union
Council in which the offence was committed or the cause of action arose; or (sub-s. (2))
they reside in different wards of the same city, municipality or cantonment, one of them
in the ward where the offence was committed or the cause arose. -/
def ccLocalJurisdiction (sameUnionCouncilAsCause differentWardsOfSameCityOneInCauseWard :
    Bool) : Bool :=
  sameUnionCouncilAsCause || differentWardsOfSameCityOneInCauseWard

/-- **No jurisdiction over strangers to the locality.** -/
theorem ccLocalJurisdiction_cases :
    ccLocalJurisdiction true false = true ∧ ccLocalJurisdiction false true = true ∧
    ccLocalJurisdiction false false = false := by
  decide +kernel

def ccCompensationText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 7(1)-(2)"
    pdfFile := ccPdf
    pdfPage := 6
    verbatim := "(1) Save as otherwise provided in this Ordinance, a Conciliation Court shall have no power to pass a sentence of imprisonment or fine, but if it holds a person guilty of an offence specified in the Schedule, it may order the accused to pay to the aggrieved person compensation the amount of which may not exceed five hundred rupees, but if the offence is one punishable under section 428 or section 429 of the Pakistan Penal Code (Act XLV of 1860), the amount of compensation may exceed five hundred rupees but not one thousand rupees. (2) In a case relating to a matter falling under Section B of Part I of the Schedule or under Section B of Part II thereof, the Conciliation Court shall have the power to order payment of money up to the amount specified therein in respect of such matter or delivery of property to the person entitled thereto." }

/-- A Conciliation Court cannot sentence to imprisonment at all (s. 7(1)). -/
def ccMayImprison : Bool := false

/-- The ceiling on compensation for a scheduled offence (s. 7(1)): Rs. 500, or Rs. 1,000
where the offence is punishable under s. 428 or s. 429 of the Penal Code. -/
def ccCompensationCapRs (offenceUnder428or429 : Bool) : Nat :=
  if offenceUnder428or429 then 1000 else 500

/-- Whether a compensation order is within s. 7(1): the accused must have been held
guilty of a scheduled offence, and the amount `"may not exceed"` the ceiling. -/
def ccCompensationLawful (heldGuilty offenceUnder428or429 : Bool) (amountRs : Nat) : Bool :=
  heldGuilty && decide (amountRs ≤ ccCompensationCapRs offenceUnder428or429)

/-- **Rs. 500 / Rs. 1,000 compensation ceilings**, inclusive, and no compensation without
a finding of guilt. -/
theorem ccCompensation_boundary :
    ccCompensationLawful true false 500 = true ∧ ccCompensationLawful true false 501 = false ∧
    ccCompensationLawful true true 1000 = true ∧ ccCompensationLawful true true 1001 = false ∧
    ccCompensationLawful false false 1 = false ∧ ccMayImprison = false := by
  decide +kernel

/-- **No compensation order ever exceeds Rs. 1,000.** -/
theorem ccCompensation_le_thousand {g a : Bool} {n : Nat}
    (h : ccCompensationLawful g a n = true) : n ≤ 1000 := by
  have hn : n ≤ ccCompensationCapRs a := of_decide_eq_true (z_and_right h)
  cases a
  · exact Nat.le_trans hn (by decide)
  · exact hn

def ccFinalityText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 8(2)-(4) with footnotes 3 and 4 (sub-section (1) omitted)"
    pdfFile := ccPdf
    pdfPage := 6
    verbatim := "(2) Any party may, within thirty days of the decision of a Conciliation Court, apply, in the prescribed manner,- (a) to the Controlling Authority, if the case relates to a matter falling under Section A of that Part, or (it extends only to the Islamabad Capital Territory) (a) to the Controlling Authority, if the case relates to a matter falling under Section A of Part I of the Schedule. (b) to the District Judge, if the case relates to a matter falling under Section B thereof, and the Controlling Authority or the District Judge, as the case may be, if satisfied that there has been a failure of justice, may set aside or modify the decision, or direct that the dispute be referred back to the Conciliation Court for reconsideration. | (3) If the decision of Conciliation Court is not unanimous, and the case falls under Part II of the Schedule, the Court shall issue a certificate that conciliation has failed. (4) Notwithstanding anything in any law any matter decided by a Conciliation Court in accordance with the provisions of this Ordinance shall not be tried in any Court, including a Conciliation Court. | Sub-section (1) omitted by the Law Reforms Ordinance, 1972 (12 of 1972), s. 2 and Sch." }

/-- A decision is unanimous when every sitting member votes for it; an empty court
decides nothing. -/
def ccUnanimous (members votesFor : Nat) : Bool :=
  decide (0 < members) && decide (votesFor = members)

/-- What follows from the vote. -/
inductive CcOutcome where
  | decisionStands
  | certificateOfFailure
  deriving DecidableEq, Repr

/-- Section 8(3), the only voting rule left in the text: in a **Part II** case a decision
that `"is not unanimous"` yields a certificate that conciliation has failed. For Part I
the section as printed attaches no consequence to the size of the majority: sub-section
(1) has been omitted (footnote 3) and the PDF states no four-to-one or other majority
threshold, so none is modelled. Whether the vote is unanimous is taken from
`ccUnanimous`. -/
def ccOutcome (p : CcPart) (members votesFor : Nat) : CcOutcome :=
  match p with
  | .partI => .decisionStands
  | .partII => if ccUnanimous members votesFor then .decisionStands else .certificateOfFailure

/-- **Part II needs unanimity:** five votes of five let the decision stand; a four-to-one
or three-to-two split produces a certificate of failure. -/
theorem ccOutcome_partII :
    ccOutcome .partII 5 5 = .decisionStands ∧
    ccOutcome .partII 5 4 = .certificateOfFailure ∧
    ccOutcome .partII 5 3 = .certificateOfFailure ∧
    ccOutcome .partII 0 0 = .certificateOfFailure := by
  decide +kernel

/-- **In Part I the printed text draws no line between majorities:** unanimous,
four-to-one and three-to-two decisions are treated alike (each stands, subject to the
s. 8(2) application). -/
theorem ccOutcome_partI_split_irrelevant (members v₁ v₂ : Nat) :
    ccOutcome .partI members v₁ = ccOutcome .partI members v₂ := rfl

/-- The s. 8(2) application must be made `"within thirty days of the decision"`. It is
open to `"any party"`, whatever the voting. The Ordinance does not mention the
Limitation Act in this connection and none of its rules is imported. -/
def ccRevisionTimely (decisionDay applicationDay : Nat) : Bool :=
  withinWindow decisionDay applicationDay 30

/-- The authority to which the s. 8(2) application goes. -/
inductive CcRevisionForum where
  | controllingAuthority
  | districtJudge
  deriving DecidableEq, Repr

/-- Forum for a s. 8(2) application, scoped to Part I of the Schedule.
In the Islamabad Capital Territory variant, clause (a) expressly specifies `"Section A of
Part I of the Schedule"` (and clause (b) `"Section B thereof"`), routing Part I Section A
(criminal) to the Controlling Authority and Part I Section B (civil) to the District
Judge. In the general text, clause (a) retains `"Section A of that Part"` even though
sub-section (1) (which originally supplied the antecedent) was omitted by the Law Reforms
Ordinance, 1972 (footnote 3), leaving textual ambiguity for Part II Section A (and
Section B). Rather than over-broadly asserting Controlling Authority or District Judge
jurisdiction over Part II, the model returns a forum only for Part I and `none` for
Part II. -/
def ccRevisionForum : CcPart → CcSection → Option CcRevisionForum
  | .partI, .criminalA => some .controllingAuthority
  | .partI, .civilB => some .districtJudge
  | .partII, _ => none

/-- The forum may interfere only `"if satisfied that there has been a failure of
justice"`. -/
def ccRevisionMayInterfere (timely failureOfJustice : Bool) : Bool :=
  timely && failureOfJustice

/-- **Thirty-day application, routed by Section for Part I (silent/ambiguous for Part II),
on failure of justice only.** -/
theorem ccRevision_rules :
    ccRevisionTimely 10 40 = true ∧ ccRevisionTimely 10 41 = false ∧
    ccRevisionTimely 10 9 = false ∧
    ccRevisionForum .partI .criminalA = some .controllingAuthority ∧
    ccRevisionForum .partI .civilB = some .districtJudge ∧
    ccRevisionForum .partII .criminalA = none ∧
    ccRevisionForum .partII .civilB = none ∧
    ccRevisionMayInterfere true false = false ∧ ccRevisionMayInterfere false true = false ∧
    ccRevisionMayInterfere true true = true := by
  decide +kernel

def ccFailureRemedyText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 10"
    pdfFile := ccPdf
    pdfPage := 7
    verbatim := "Where a certificate is issued that conciliation has failed, either under clause (b) of sub-section (4) of section 5 or under sub-section (3) of section 8, any party to the dispute may seek its remedy in the court in which it would in law be entitled to seek such remedy if this Ordinance had not been promulgated." }

/-- Whether a party may take the dispute to the ordinary court (s. 10 read with
s. 8(4)): yes once a certificate of failure has issued; no where the Conciliation Court
has decided the matter (`"shall not be tried in any Court, including a Conciliation
Court"`). -/
def ccOrdinaryCourtOpen : CcOutcome → Bool
  | .certificateOfFailure => true
  | .decisionStands => false

/-- **A four-to-one Part II decision sends the parties back to the ordinary courts, and
so does a failure to nominate representatives in Part II; a Part I decision does not.** -/
theorem ccOrdinaryCourtOpen_cases :
    ccOrdinaryCourtOpen (ccOutcome .partII 5 4) = true ∧
    ccOrdinaryCourtOpen (ccOutcome .partII 5 5) = false ∧
    ccOrdinaryCourtOpen (ccOutcome .partI 5 3) = false ∧
    ccMembership .partII 0 2 = none := by
  decide +kernel

def ccSummonsFineText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 11(2)"
    pdfFile := ccPdf
    pdfPage := 7
    verbatim := "(2) If any person to whom a Conciliation Court has issued summons to appear and give evidence or to produce or cause the production of any document before it wilfully disobeys such summons, the Conciliation Court may take cognizance of such disobedience, and, after giving such person an opportunity to explain, sentence him to a fine not exceeding twenty-five rupees." }

/-- Ceiling on the fine for wilful disobedience of a summons (s. 11(2)). -/
def ccSummonsFineCapRs : Nat := 25

/-- The fine may be imposed only for wilful disobedience and after an opportunity to
explain. -/
def ccSummonsFineLawful (wilful opportunityGiven : Bool) (fineRs : Nat) : Bool :=
  wilful && opportunityGiven && decide (fineRs ≤ ccSummonsFineCapRs)

def ccContemptText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "ss. 12 and 13(2)"
    pdfFile := ccPdf
    pdfPage := 8
    verbatim := "A person shall be guilty of contempt of a Conciliation Court if he, without lawful excuse, - (a) offers any insult to the Conciliation Court or any member thereof while the Court is functioning as such ; or (b) causes any interruption in the work of the Conciliation Court ; or (c) fails to produce or deliver a document when ordered by the Conciliation Court to do so ; or (d) refuses to answer any question of the Conciliation Court which he is bound to answer; or (e) refuses to take oath to state the truth or to sign any statement made by him when required by the Conciliation Court to do so ; and the Conciliation Court may, without any complaint having been made to it, forthwith try such person for such contempt and sentence him to a fine not exceeding fifty rupees. | (2) All fines paid to a Conciliation Court under sections 11 and 12, or collected on behalf of a Conciliation Court under this section, shall form part of the funds of the local council concerned." }

/-- Ceiling on the fine for contempt of a Conciliation Court (s. 12). -/
def ccContemptFineCapRs : Nat := 50

/-- The contempt fine: only where there was no lawful excuse, and within the ceiling. -/
def ccContemptFineLawful (withoutLawfulExcuse : Bool) (fineRs : Nat) : Bool :=
  withoutLawfulExcuse && decide (fineRs ≤ ccContemptFineCapRs)

/-- **The only two fining powers:** Rs. 25 for disobeying a summons and Rs. 50 for
contempt, both inclusive ceilings and both far below the compensation ceiling. -/
theorem ccFines_boundary :
    ccSummonsFineLawful true true 25 = true ∧ ccSummonsFineLawful true true 26 = false ∧
    ccSummonsFineLawful true false 1 = false ∧ ccSummonsFineLawful false true 1 = false ∧
    ccContemptFineLawful true 50 = true ∧ ccContemptFineLawful true 51 = false ∧
    ccContemptFineLawful false 1 = false ∧
    ccContemptFineCapRs = 2 * ccSummonsFineCapRs ∧
    ccContemptFineCapRs < ccCompensationCapRs false := by
  decide +kernel

def ccLimitationText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 14"
    pdfFile := ccPdf
    pdfPage := 8
    verbatim := "Where a case relating to a matter falling under Section B of Part II of the Schedule is referred to conciliation and conciliation fails, and the case is subsequently taken to a Civil Court, in computing the period of limitation prescribed therefore by or under any law for the time being in force, the time spent on conciliation proceedings, commencing from the date of the application made under section 4 and ending on the day the certificate of failure of conciliation is issued, shall, notwithstanding anything in the Limitation Act, 1908 (IX of 1908), be excluded." }

/-- Days excluded from limitation under s. 14: the time `"commencing from the date of
the application made under section 4 and ending on the day the certificate of failure of
conciliation is issued"`. Both named days are counted; a certificate dated before the
application excludes nothing. The exclusion exists only for Section B matters of Part II
that fail and are later taken to a Civil Court. -/
def ccExcludedDays (p : CcPart) (s : CcSection) (applicationDay certificateDay : Nat) : Nat :=
  if p = .partII ∧ s = .civilB ∧ applicationDay ≤ certificateDay then
    certificateDay - applicationDay + 1
  else 0

/-- Whether a later civil suit is within a limitation period of `periodDays` running from
`accrualDay`, after the s. 14 exclusion (which applies `"notwithstanding anything in the
Limitation Act, 1908"`). The period itself comes from the general law and is an input. -/
def ccSuitInTime (accrualDay periodDays applicationDay certificateDay suitDay : Nat) : Bool :=
  withinWindow accrualDay suitDay
    (periodDays + ccExcludedDays .partII .civilB applicationDay certificateDay)

/-- **Exclusion arithmetic:** application on day 100 and certificate on day 130 exclude
31 days; same-day application and certificate exclude one; other Parts or Sections, and
a certificate that precedes the application, exclude nothing. -/
theorem ccExcludedDays_cases :
    ccExcludedDays .partII .civilB 100 130 = 31 ∧
    ccExcludedDays .partII .civilB 100 100 = 1 ∧
    ccExcludedDays .partII .civilB 130 100 = 0 ∧
    ccExcludedDays .partI .civilB 100 130 = 0 ∧
    ccExcludedDays .partII .criminalA 100 130 = 0 := by
  decide +kernel

/-- **The exclusion only ever helps the plaintiff:** a suit in time without it is in time
with it; and it can rescue a suit that would otherwise be late. -/
theorem ccSuitInTime_exclusion_helps {acc per app cert suit : Nat}
    (h : withinWindow acc suit per = true) : ccSuitInTime acc per app cert suit = true :=
  withinWindow_longer (z_le_add_right per _) h

theorem ccSuitInTime_example :
    withinWindow 0 1100 1095 = false ∧ ccSuitInTime 0 1095 100 130 1100 = true ∧
    ccSuitInTime 0 1095 100 130 1127 = false := by
  decide +kernel

def ccRepresentationText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "s. 16(1)-(2) and the Islamabad Capital Territory omission of s. 19"
    pdfFile := ccPdf
    pdfPage := 9
    verbatim := "(1) Notwithstanding anything contained in the Legal Practitioners Act, 1873 (XVIII of 1879), no legal practitioner shall be permitted to appear on behalf of any party to a dispute before any Conciliation Court or before any Controlling Authority or other authority exercising powers under this Ordinance. | (2) If a person required under this Ordinance to appear before a Conciliation Court is a purdanashin lady, the Conciliation Court may permit her to be represented by a duly authorized agent who shall in no case be a paid agent. | 19. Pending Cases. shall be omitted." }

/-- Who may appear on behalf of a person required to appear before a Conciliation Court
(s. 16). Under s. 16(1), no legal practitioner may appear on behalf of any party to a
dispute; under s. 16(2), any `"person required under this Ordinance to appear"` (covering
witnesses summoned to appear as well as parties) who is a purdanashin lady may, with the
Court's permission, be represented by a duly authorized agent who is not a paid agent. -/
def ccRepresentativeMayAppear (legalPractitioner personRequiredToAppearIsPardanashinLady
    courtPermits dulyAuthorized paidAgent : Bool) : Bool :=
  !legalPractitioner && personRequiredToAppearIsPardanashinLady && courtPermits &&
    dulyAuthorized && !paidAgent

/-- **No counsel, and no paid agents:** a legal practitioner is shut out in every case;
an unpaid authorized agent may appear for a pardanashin lady with permission, a paid one
may not. -/
theorem ccRepresentation_rules :
    (∀ a b c d, ccRepresentativeMayAppear true a b c d = false) ∧
    ccRepresentativeMayAppear false true true true false = true ∧
    ccRepresentativeMayAppear false true true true true = false ∧
    ccRepresentativeMayAppear false false true true false = false := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro a b c d
  rfl

/-- The saving for cases pending at commencement (s. 19) is printed for the general text
but `"shall be omitted"` for the Islamabad Capital Territory. -/
def ccPendingCasesSavingPrinted : CcTerritory → Bool
  | .elsewhere => true
  | _ => false

/-- **Section 19 is not part of the Capital Territory text.** -/
theorem ccPendingCasesSaving_table :
    ccPendingCasesSavingPrinted .elsewhere = true ∧
    ccPendingCasesSavingPrinted .islamabadCapitalTerritory = false := by
  decide +kernel

def ccSchedulePartIText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "Schedule, Part I, Section A and Section B"
    pdfFile := ccPdf
    pdfPage := 10
    verbatim := "(1) Sections 143 and 147 of the Pakistan Penal Code (Act XLV of 1860), read with the Third or the Fourth clause of section 141 of that Code, when the common object of the unlawful assembly is to commit an offence under section 323, or 426 or 447 of that Code, and when not more than ten persons are involved in the unlawful assembly. (2) Sections 160, 323, 334, 341, 342, 352, 358, 426, 447, 504, 506 (first part), 508, 509 and 510, Pakistan Penal Code. (3) Sections 403, 406, 417 and 420, Pakistan Penal Code, when the amount in respect of which the offence is committed does not exceed one hundred rupees. (4) Section 427, Pakistan Penal Code, when the value of the property involved does not exceed one hundred rupees. (5) Sections 428 and 429, Pakistan Penal Code, when the value of the animal does not exceed one hundred rupees. (6) Sections 24, 26 and 27 of the Cattle-trespass Act, 1871 (I of 1871). (7) Attempts to commit or the abetment of the commission of any of the above offences. | 1. Suit for the recovery of money due on contracts, receipts or other documents. 2. Suit for the recovery of movable property, or for the value thereof. - In the case of Union Councils, - when the amount claimed, or the - price of movable property, does - not exceed one thousand rupees - ; and 3. Suit for compensation for wrongfully taking or damaging movable property. 4. Suit for damages by cattle trespass. - In the case of Town Committees, - Municipal Corporations, Municipal Committees, - Metropolitan Corporations and - Cantonment Boards when the amount claimed, - or the price of movable property, does - not exceed ten thousand rupees." }

def ccSchedulePartIIText : StatutoryText :=
  { act := "Conciliation Courts Ordinance, 1961 (XLIV of 1961)"
    citation := "Schedule, Part II, Section A and Section B"
    pdfFile := ccPdf
    pdfPage := 11
    verbatim := "(1) Sections 324, 343, 355, 357, 427, 430, 448, 461, 498, 500, 501 and 502, Pakistan Penal Code (Act XLV of 1860). (2) Section 379, Pakistan Penal Code, when the value of the property involved does not exceed two hundred and fifty rupees. (3) Sections 380 and 381, Pakistan Penal Code, when the value of the property involved does not exceed one hundred rupees. (4) Sections 403, 406, 417 and 420, Pakistan Penal Code, when the amount in respect of which the offence is committed exceeds one hundred rupees, but does not exceed two hundred and fifty rupees. (5) Section 408, Pakistan Penal Code, when the value of the property involved does not exceed one hundred rupees. (6) Section 411, Pakistan Penal Code, when the value of the property involved does not exceed two hundred and fifty rupees. (7) Sections 428 and 429, Pakistan Penal Code, when the value of the animal exceeds one hundred rupees but does not exceed five hundred rupees. (8) Section 451, Pakistan Penal Code, when the offence is committed with the intention of committing any of the offences mentioned in Section A of Part I of this Schedule or in this section. (9) Attempts to commit or the abetment of the commission of any of the above offences. Section B-Civil cases All civil cases (excepting those mentioned in Section B of Part I of this Schedule), in which the value of the claim does not exceed twenty-five thousand rupees." }

/-- The local bodies distinguished by Section B of Part I: Union Councils on the one
hand; Town Committees, Municipal Corporations, Municipal Committees, Metropolitan
Corporations and Cantonment Boards on the other. -/
inductive CcLocalBody where
  | unionCouncil
  | townMunicipalOrCantonment
  deriving DecidableEq, Repr

/-- As-enacted printed Part I, Section B pecuniary ceiling for the four listed suits:
Rs. 1,000 before a Union Council and Rs. 10,000 before the urban bodies. (The printed
brace is rendered as dashes by the PDF; the ceilings are read as governing all four
listed suits.) Under s. 3(3) (`ccExclusionsText`), Government may amend the Schedule by
Gazette notification (adding, omitting, altering or modifying entries); these are the
printed statutory figures, and no subsequent Schedule-amendment notification is modelled. -/
def ccPartICivilCeilingRs : CcLocalBody → Nat
  | .unionCouncil => 1000
  | .townMunicipalOrCantonment => 10000

/-- As-enacted printed Part II, Section B ceiling for all other civil cases: Rs. 25,000
(subject to Government's Schedule-amendment power under s. 3(3)). -/
def ccPartIICivilCeilingRs : Nat := 25000

/-- Where a civil claim falls in the Schedule. -/
inductive CcCivilClass where
  | partI
  | partII
  | listedSuitAbovePartICeiling
  | outsideSchedule
  deriving DecidableEq, Repr

/-- Classification of a civil claim. `listedSuit` says whether it is one of the four
suits of Part I, Section B. A listed suit within the local body's ceiling is Part I. Any
other civil case not exceeding Rs. 25,000 is Part II. Part II covers `"All civil cases
(excepting those mentioned in Section B of Part I …)"`: whether a listed suit that
exceeds the Part I ceiling but not Rs. 25,000 is thereby excluded from Part II or falls
into it is not settled by the text, and it is reported as its own class. -/
def ccCivilClass (listedSuit : Bool) (body : CcLocalBody) (valueRs : Nat) : CcCivilClass :=
  if listedSuit then
    if valueRs ≤ ccPartICivilCeilingRs body then .partI
    else if valueRs ≤ ccPartIICivilCeilingRs then .listedSuitAbovePartICeiling
    else .outsideSchedule
  else if valueRs ≤ ccPartIICivilCeilingRs then .partII
  else .outsideSchedule

/-- **Civil ceilings, inclusive:** Rs. 1,000 (Union Council) and Rs. 10,000 (urban
bodies) for Part I; Rs. 25,000 for Part II; a listed suit between the two ceilings is the
class the text leaves open. -/
theorem ccCivilClass_boundaries :
    ccCivilClass true .unionCouncil 1000 = .partI ∧
    ccCivilClass true .unionCouncil 1001 = .listedSuitAbovePartICeiling ∧
    ccCivilClass true .townMunicipalOrCantonment 10000 = .partI ∧
    ccCivilClass true .townMunicipalOrCantonment 10001 = .listedSuitAbovePartICeiling ∧
    ccCivilClass true .unionCouncil 25001 = .outsideSchedule ∧
    ccCivilClass false .unionCouncil 25000 = .partII ∧
    ccCivilClass false .unionCouncil 25001 = .outsideSchedule ∧
    ccCivilClass false .townMunicipalOrCantonment 500 = .partII := by
  decide +kernel

/-- **The urban Part I ceiling is ten times the Union Council ceiling, and the Part II
ceiling two and a half times the urban one.** -/
theorem ccCivilCeiling_ratios :
    ccPartICivilCeilingRs .townMunicipalOrCantonment = 10 * ccPartICivilCeilingRs .unionCouncil ∧
    2 * ccPartIICivilCeilingRs = 5 * ccPartICivilCeilingRs .townMunicipalOrCantonment := by
  decide +kernel

/-- Part I, Section A, entry (1) (as-enacted printed Schedule, subject to Government's
s. 3(3) Schedule-amendment power): unlawful assembly cases are within it only `"when not
more than ten persons are involved"`. -/
def ccUnlawfulAssemblyWithinPartI (personsInvolved : Nat) : Bool :=
  decide (personsInvolved ≤ 10)

/-- Sections 403, 406, 417 and 420 of the Penal Code (as-enacted printed Schedule, subject
to s. 3(3) amendment): Part I where the amount does not exceed Rs. 100; Part II where it
`"exceeds one hundred rupees, but does not exceed two hundred and fifty rupees"`;
otherwise outside the Schedule. -/
def ccMisappropriationPart (amountRs : Nat) : Option CcPart :=
  if amountRs ≤ 100 then some .partI
  else if amountRs ≤ 250 then some .partII
  else none

/-- Sections 428 and 429 (mischief to animals; as-enacted printed Schedule, subject to
s. 3(3) amendment): Part I up to Rs. 100, Part II above Rs. 100 and up to Rs. 500,
otherwise outside the Schedule. -/
def ccAnimalMischiefPart (valueRs : Nat) : Option CcPart :=
  if valueRs ≤ 100 then some .partI
  else if valueRs ≤ 500 then some .partII
  else none

/-- Section 427 (mischief; as-enacted printed Schedule, subject to s. 3(3) amendment):
Part I, entry (4) takes it `"when the value of the property involved does not exceed one
hundred rupees"`; Part II, entry (1) lists s. 427 with no value limit, so every larger
case is a Part II case. (A case of Rs. 100 or less answers both entries as printed; it is
placed in Part I, the specific entry.) -/
def ccMischief427Part (valueRs : Nat) : CcPart :=
  if valueRs ≤ 100 then .partI else .partII

/-- Part II value limits for the theft-related entries (as-enacted printed Schedule,
subject to s. 3(3) amendment): s. 379 and s. 411 up to Rs. 250; ss. 380, 381 and 408 up
to Rs. 100. None of these appears in Part I. -/
def ccTheftWithinPartII (section379or411 : Bool) (valueRs : Nat) : Bool :=
  decide (valueRs ≤ (if section379or411 then 250 else 100))

/-- **Criminal value thresholds, inclusive:** Rs. 100 divides Part I from Part II; Rs. 250
closes Part II for ss. 403, 406, 417, 420, 379 and 411; Rs. 500 closes it for ss. 428 and
429; ten persons is the limit for unlawful assembly. -/
theorem ccCriminalThresholds :
    ccMisappropriationPart 100 = some .partI ∧ ccMisappropriationPart 101 = some .partII ∧
    ccMisappropriationPart 250 = some .partII ∧ ccMisappropriationPart 251 = none ∧
    ccAnimalMischiefPart 100 = some .partI ∧ ccAnimalMischiefPart 101 = some .partII ∧
    ccAnimalMischiefPart 500 = some .partII ∧ ccAnimalMischiefPart 501 = none ∧
    ccTheftWithinPartII true 250 = true ∧ ccTheftWithinPartII true 251 = false ∧
    ccTheftWithinPartII false 100 = true ∧ ccTheftWithinPartII false 101 = false ∧
    ccUnlawfulAssemblyWithinPartI 10 = true ∧ ccUnlawfulAssemblyWithinPartI 11 = false := by
  decide +kernel

/-- **Section 427 is never outside the Schedule, although the kindred animal-mischief
sections are capped:** mischief to property worth Rs. 501 is a Part II case while
mischief to an animal worth Rs. 501 is not conciliable at all. -/
theorem ccMischief427_uncapped :
    (∀ v, ccMischief427Part v = .partI ∨ ccMischief427Part v = .partII) ∧
    ccMischief427Part 100 = .partI ∧ ccMischief427Part 101 = .partII ∧
    ccMischief427Part 501 = .partII ∧ ccAnimalMischiefPart 501 = none := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro v
  show (if v ≤ 100 then CcPart.partI else CcPart.partII) = .partI ∨
       (if v ≤ 100 then CcPart.partI else CcPart.partII) = .partII
  by_cases h : v ≤ 100
  · rw [if_pos h]; exact Or.inl rfl
  · rw [if_neg h]; exact Or.inr rfl

/-- **The compensation ceiling always covers the scheduled value:** for every
misappropriation or animal-mischief case within the Schedule, the s. 7(1) ceiling is at
least the amount or value involved. -/
theorem ccCompensation_covers_scheduled_value (v : Nat) :
    (ccMisappropriationPart v ≠ none → v ≤ ccCompensationCapRs false) ∧
    (ccAnimalMischiefPart v ≠ none → v ≤ ccCompensationCapRs true) := by
  refine ⟨?_, ?_⟩
  · intro hne
    by_cases h1 : v ≤ 100
    · exact Nat.le_trans h1 (by decide)
    · by_cases h2 : v ≤ 250
      · exact Nat.le_trans h2 (by decide)
      · exact absurd (show ccMisappropriationPart v = none by
          show (if v ≤ 100 then some CcPart.partI else if v ≤ 250 then some CcPart.partII
                else none) = none
          rw [if_neg h1, if_neg h2]) hne
  · intro hne
    by_cases h1 : v ≤ 100
    · exact Nat.le_trans h1 (by decide)
    · by_cases h2 : v ≤ 500
      · exact Nat.le_trans h2 (by decide)
      · exact absurd (show ccAnimalMischiefPart v = none by
          show (if v ≤ 100 then some CcPart.partI else if v ≤ 500 then some CcPart.partII
                else none) = none
          rw [if_neg h1, if_neg h2]) hne

/-! ## 3. Protection of Pakistan Act, 2014 (X of 2014) -/

def ppaSunsetText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "header date and s. 1(2)-(3) with its proviso"
    pdfFile := ppPdf
    pdfPage := 3
    verbatim := "14th July, 2014 An Act to provide for protection against waging of war or insurrection against Pakistan | (2) It extends to the whole of Pakistan. (3) It shall come into force at once: Provided that this Act shall remain in force for a period of two years from the date it comes into force." }

/-- The Act's statutory life: `"a period of two years from the date it comes into
force"` (proviso to s. 1(3); the PDF has no s. 1(4)). -/
def ppaLifeYears : Nat := 2

/-- The date printed under the Act number. -/
def ppaHeaderDate : Date := ⟨2014, 7, 14⟩

/-- Where a given day stands relative to the Act's two-year life. -/
inductive PpaStatus where
  | notYetInForce
  | inForce
  | secondAnniversary
  | expired
  deriving DecidableEq, Repr

/-- Status of the Act on day `d`, given its commencement date `c`. The Act is in force
from `c` and has expired after the second anniversary of `c`. Whether the anniversary
day itself falls inside `"a period of two years from"` the commencement date depends on
whether the first day is counted, which the Act does not say; that single day is reported
separately rather than decided. -/
def ppaStatus (c d : Date) : PpaStatus :=
  let anniversary : Date := ⟨c.year + ppaLifeYears, c.month, c.day⟩
  if d = anniversary then .secondAnniversary
  else if !Date.onOrBefore c d then .notYetInForce
  else if Date.onOrBefore d anniversary then .inForce
  else .expired

/-- **Two-year sunset:** taking the header date (14 July 2014) as the commencement date,
the Act is in force on that day and on 13 July 2016, has expired on 15 July 2016, and
was not in force on 13 July 2014; 14 July 2016 is the one day the text leaves open. -/
theorem ppaSunset_boundary :
    ppaStatus ppaHeaderDate ⟨2014, 7, 13⟩ = .notYetInForce ∧
    ppaStatus ppaHeaderDate ⟨2014, 7, 14⟩ = .inForce ∧
    ppaStatus ppaHeaderDate ⟨2016, 7, 13⟩ = .inForce ∧
    ppaStatus ppaHeaderDate ⟨2016, 7, 14⟩ = .secondAnniversary ∧
    ppaStatus ppaHeaderDate ⟨2016, 7, 15⟩ = .expired ∧
    ppaStatus ppaHeaderDate ⟨2025, 1, 1⟩ = .expired := by
  decide +kernel

def ppaDefinitionsText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "s. 2(b) and (d)"
    pdfFile := ppPdf
    pdfPage := 3
    verbatim := "civil armed forces” means Police, Frontier Constabulary, Frontier Corps, Pakistan Coast Guards, Pakistan Rangers or any other civil armed force notified by the Government as such; | “enemy alien” means a militant:- (a) whose identity is unascertainable as a Pakistani, in the locality where he has been arrested or in the locality where he claims to be residing, whether by documentary or oral evidence; or (b) who has been deprived of his citizenship, under the Pakistan Citizenship Act, 1951 (11 of 1951), acquired by naturalization;" }

/-- The five forces named in the definition of `"civil armed forces"`, before the
residual `"any other civil armed force notified by the Government"`. -/
inductive PpaCivilArmedForce where
  | police
  | frontierConstabulary
  | frontierCorps
  | pakistanCoastGuards
  | pakistanRangers
  deriving DecidableEq, Repr

/-- The named forces in printed order. -/
def ppaNamedCivilArmedForces : List PpaCivilArmedForce :=
  [.police, .frontierConstabulary, .frontierCorps, .pakistanCoastGuards, .pakistanRangers]

/-- A militant is an `"enemy alien"` when his identity as a Pakistani is unascertainable
in the locality of arrest or claimed residence, or when he has been deprived of
citizenship acquired by naturalization (s. 2(d)). -/
def ppaEnemyAlien (militant identityUnascertainable deprivedOfNaturalizedCitizenship : Bool) :
    Bool :=
  militant && (identityUnascertainable || deprivedOfNaturalizedCitizenship)

/-- **Five named civil armed forces, Police first; only a militant can be an enemy
alien.** -/
theorem ppaDefinitions_shape :
    ppaNamedCivilArmedForces.length = 5 ∧
    ppaNamedCivilArmedForces.head? = some .police ∧
    ppaEnemyAlien true true false = true ∧ ppaEnemyAlien true false true = true ∧
    ppaEnemyAlien true false false = false ∧ ppaEnemyAlien false true true = false := by
  decide +kernel

def ppaUseOfForceText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "s. 3(1) and s. 3(2)(a) with its first two provisos"
    pdfFile := ppPdf
    pdfPage := 5
    verbatim := "(1) Any police officer not below BS-15 or member of the armed forces or civil armed forces who is present or deployed in any area may, on reasonable apprehension of commission of a scheduled offence after giving sufficient warning, use necessary force to prevent the commission of a scheduled offence, and in so doing shall, in the case of an officer of the armed forces or civil armed forces, exercise all the powers of a police officer under the Code. | (a) after giving prior warning use such force as may be deemed necessary or appropriate, keeping in view all the facts and circumstances of the situation, against any person who is committing or in all probability is likely to commit a scheduled offence, it shall be lawful for any such officer after forming reasonable apprehension that death or grievous hurt may be caused by such act, to fire, or order the firing upon any person or persons against whom he is authorized to use force in terms hereof: Provided that the decision to fire or order firing shall be taken only by way of last resort, and shall in no case extend to the inflicting of more harm than is necessary to prevent the scheduled offence which has given rise to the reasonable apprehension of death or grievous hurt: | Provided further that all cases of firing which have resulted in death or grievous hurt shall be reviewed in an internal inquiry conducted by a person appointed by the head of the concerned law enforcement agency:" }

/-- Who may act under s. 3: a police officer `"not below BS-15"`, or a member of the
armed forces or civil armed forces. `policeBasicScale` is `none` for a person who is not
a police officer. (Section 2(b) lists `"Police"` among the civil armed forces, so the
BS-15 floor and the second limb overlap on the face of the text; the model keeps the
floor for police officers as s. 3 states it.) -/
def ppaAuthorisedOfficer (policeBasicScale : Option Nat)
    (memberOfArmedOrOtherCivilArmedForces : Bool) : Bool :=
  memberOfArmedOrOtherCivilArmedForces ||
    (match policeBasicScale with
     | some bs => decide (15 ≤ bs)
     | none => false)

/-- Use of necessary force under s. 3(1): an authorised officer present or deployed in
the area, a reasonable apprehension of a scheduled offence, and sufficient warning. -/
def ppaMayUseForce (authorised presentOrDeployed reasonableApprehension warningGiven : Bool) :
    Bool :=
  authorised && presentOrDeployed && reasonableApprehension && warningGiven

/-- Firing under s. 3(2)(a): the conditions for force, a reasonable apprehension that
death or grievous hurt may be caused, and the first proviso's `"last resort"`. -/
def ppaMayFire (mayUseForce apprehendsDeathOrGrievousHurt lastResort : Bool) : Bool :=
  mayUseForce && apprehendsDeathOrGrievousHurt && lastResort

/-- Whether an internal inquiry is mandatory (second proviso): every firing that results
in death or grievous hurt. -/
def ppaInternalInquiryRequired (firingCausedDeathOrGrievousHurt : Bool) : Bool :=
  firingCausedDeathOrGrievousHurt

/-- **BS-15 floor for police:** BS-15 qualifies and BS-14 does not; a member of the armed
forces qualifies without any grade test. -/
theorem ppaAuthorisedOfficer_boundary :
    ppaAuthorisedOfficer (some 15) false = true ∧
    ppaAuthorisedOfficer (some 14) false = false ∧
    ppaAuthorisedOfficer none true = true ∧
    ppaAuthorisedOfficer none false = false := by
  decide +kernel

/-- **Warning and last resort are indispensable:** no force without warning, and no
firing unless it is the last resort and death or grievous hurt is apprehended. -/
theorem ppaForce_gates :
    ppaMayUseForce true true true true = true ∧
    ppaMayUseForce true true true false = false ∧
    ppaMayUseForce false true true true = false ∧
    ppaMayFire true true true = true ∧ ppaMayFire true true false = false ∧
    ppaMayFire true false true = false ∧ ppaMayFire false true true = false ∧
    ppaInternalInquiryRequired true = true := by
  decide +kernel

def ppaInvestigationText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "proviso to s. 3(2)(c) and s. 5(1)-(4)"
    pdfFile := ppPdf
    pdfPage := 6
    verbatim := "Provided that after the search, the circumstances justifying it and the items recovered shall be reported within two days to Special Judicial Magistrate of the area by the officer conducting the search. | All the scheduled offences shall be cognizable and non-bailable. | (2) All scheduled offences, where armed forces/civil armed forces are acting in aid of civil authority, shall be inquired into and investigated by a Joint Investigation Team comprising of one gazzetted police officer and two officers from the armed forces/civil armed forces. The Joint Investigation Team shall be headed by the Police Officer as aforesaid. | (3) Whenever a person is arrested or detained in custody under clause (b) or clause (c) of sub-section (2) of section 3 and it appears that the inquiry or investigation cannot be completed within the period of twenty-four hours, the head of Joint Investigation Team or any other officer acting under him, excluding the time necessary for journey from the place of arrest or detention to the court shall produce him before a Special Judicial Magistrate and may apply for remand of the accused to the custody of the police or custody of any other investigating agency. (4) A Special Judicial Magistrate may remand the accused, from time to time, in such custody as such Special Judicial Magistrate thinks fit for a term not exceeding sixty days: Provided that the Special Judicial Magistrate shall not remand an accused person to custody under this section for a period exceeding fifteen days at a time:" }

/-- A warrantless search must be reported to the Special Judicial Magistrate `"within two
days"`. -/
def ppaSearchReportTimely (searchDay reportDay : Nat) : Bool :=
  withinWindow searchDay reportDay 2

/-- Composition of a Joint Investigation Team (s. 5(2)): one gazetted police officer and
two officers from the armed forces or civil armed forces, headed by the police officer. -/
def ppaJitValid (gazettedPoliceOfficers forcesOfficers : Nat) (headedByPoliceOfficer : Bool) :
    Bool :=
  decide (gazettedPoliceOfficers = 1) && decide (forcesOfficers = 2) && headedByPoliceOfficer

/-- Size of a Joint Investigation Team. -/
def ppaJitSize : Nat := 1 + 2

/-- Custody without production before a Special Judicial Magistrate (s. 5(3)): the
sub-section works on `"the period of twenty-four hours"`, `"excluding the time necessary
for journey from the place of arrest or detention to the court"`. -/
def ppaCustodyWithoutProductionOk (hoursSinceArrest journeyHours : Nat) : Bool :=
  decide (hoursSinceArrest ≤ 24 + journeyHours)

/-- Every remand spell is `"not exceeding fifteen days at a time"`. -/
def ppaSpellsWithinCap : List Nat → Bool
  | [] => true
  | d :: ds => decide (d ≤ 15) && ppaSpellsWithinCap ds

/-- Total days of remand. -/
def ppaSpellsTotal : List Nat → Nat
  | [] => 0
  | d :: ds => d + ppaSpellsTotal ds

/-- A series of remand orders is lawful under s. 5(4) when each spell is at most fifteen
days and the whole is `"not exceeding sixty days"`. -/
def ppaRemandLawful (spells : List Nat) : Bool :=
  ppaSpellsWithinCap spells && decide (ppaSpellsTotal spells ≤ 60)

/-- **Search report, team of three, twenty-four hours:** the report is due by the second
day; the team is one police officer plus two forces officers under police leadership; the
24-hour period is extended only by journey time. -/
theorem ppaInvestigation_boundaries :
    ppaSearchReportTimely 7 9 = true ∧ ppaSearchReportTimely 7 10 = false ∧
    ppaJitSize = 3 ∧ ppaJitValid 1 2 true = true ∧ ppaJitValid 1 2 false = false ∧
    ppaJitValid 2 1 true = false ∧ ppaJitValid 1 3 true = false ∧
    ppaCustodyWithoutProductionOk 24 0 = true ∧ ppaCustodyWithoutProductionOk 25 0 = false ∧
    ppaCustodyWithoutProductionOk 27 3 = true ∧ ppaCustodyWithoutProductionOk 28 3 = false := by
  decide +kernel

/-- **Fifteen days at a time, sixty in all:** four spells of fifteen days are lawful; a
single spell of sixteen is not; a sixty-first day is not, however the spells are cut. -/
theorem ppaRemand_examples :
    ppaRemandLawful [15, 15, 15, 15] = true ∧
    ppaRemandLawful [16] = false ∧
    ppaRemandLawful [15, 15, 15, 15, 1] = false ∧
    ppaRemandLawful [10, 10, 10, 10, 10, 10] = true ∧
    ppaRemandLawful [] = true := by
  decide +kernel

/-- **Spell cap bounds the total:** `n` spells within the cap never add up to more than
`15 * n` days. -/
theorem ppaSpellsTotal_le : ∀ spells : List Nat, ppaSpellsWithinCap spells = true →
    ppaSpellsTotal spells ≤ 15 * spells.length
  | [], _ => Nat.le_refl 0
  | d :: ds, h => by
    have hd : d ≤ 15 := of_decide_eq_true (z_and_left h)
    have ih : ppaSpellsTotal ds ≤ 15 * ds.length := ppaSpellsTotal_le ds (z_and_right h)
    show d + ppaSpellsTotal ds ≤ 15 * ds.length + 15
    rw [Nat.add_comm d]
    exact Nat.add_le_add ih hd

/-- **The full sixty days cannot be had on fewer than four remand orders.** -/
theorem ppaRemand_sixty_needs_four_orders {spells : List Nat}
    (h : ppaRemandLawful spells = true) (hfull : ppaSpellsTotal spells = 60) :
    4 ≤ spells.length := by
  have hb : ppaSpellsTotal spells ≤ 15 * spells.length := ppaSpellsTotal_le spells (z_and_left h)
  rw [hfull] at hb
  by_cases h4 : 4 ≤ spells.length
  · exact h4
  · have h3 : spells.length ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h4)
    have h45 : 15 * spells.length ≤ 15 * 3 := Nat.mul_le_mul_left 15 h3
    exact absurd (Nat.le_trans hb h45) (by decide)

/-- **No lawful remand series exceeds sixty days.** -/
theorem ppaRemand_total_le {spells : List Nat} (h : ppaRemandLawful spells = true) :
    ppaSpellsTotal spells ≤ 60 :=
  of_decide_eq_true (z_and_right h)

def ppaPreventiveDetentionText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "s. 6(1) with its provisos"
    pdfFile := ppPdf
    pdfPage := 7
    verbatim := "The Government may, by an order in writing, authorize the detention of a person for a period specified in the order shall not exceed ninety days if the Government has reasonable grounds to believe that such person is acting in a manner prejudicial to the integrity, security, defense of Pakistan | Provided that detention of such person shall be in accordance with the provisions of Article 10 of the Constitution: Provided further that without prejudice to the above, an enemy alien may be detained by the Government to prevent him from acting as aforesaid for such period as may be determined by it from time to time in accordance with Article 10 of the Constitution." }

/-- The ceiling on the period specified in a preventive-detention order: ninety days. -/
def ppaDetentionCapDays : Nat := 90

/-- Whether a detention order is within s. 6(1). It must be in writing and rest on
reasonable grounds. For an ordinary detainee the specified period `"shall not exceed
ninety days"`; for an enemy alien the second proviso allows `"such period as may be
determined by it from time to time"`, so the Act itself states no number of days. Both
limbs are expressly subject to Article 10 of the Constitution, which is not modelled
here. -/
def ppaDetentionOrderLawful (inWriting reasonableGrounds enemyAlien : Bool) (days : Nat) :
    Bool :=
  inWriting && reasonableGrounds && (enemyAlien || decide (days ≤ ppaDetentionCapDays))

/-- **Ninety-day ceiling, inclusive:** ninety days may be specified and ninety-one may
not; an oral order or one without reasonable grounds is bad whatever its length; the
enemy-alien limb carries no figure in the Act. -/
theorem ppaDetention_boundary :
    ppaDetentionOrderLawful true true false 90 = true ∧
    ppaDetentionOrderLawful true true false 91 = false ∧
    ppaDetentionOrderLawful false true false 30 = false ∧
    ppaDetentionOrderLawful true false false 30 = false ∧
    ppaDetentionOrderLawful true true true 91 = true := by
  decide +kernel

/-- **Detention may outlast police remand by thirty days:** the preventive-detention
ceiling exceeds the s. 5(4) remand ceiling. -/
theorem ppaDetention_vs_remand : ppaDetentionCapDays = 60 + 30 := rfl

def ppaSpecialCourtText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "s. 8(2), (5) and (7)"
    pdfFile := ppPdf
    pdfPage := 8
    verbatim := "(2) The Government, after consultation with the Chief Justice of the concerned High Court, may appoint any person as judge of the Special Court constituted under this Act who is or has been a Sessions Judge in any province of Pakistan, or has been an advocate of the High Court for a period of not less than ten years, and is not more than seventy years of age. | (5) The Government may, after consultation with the Chief Justice of the concerned High Court, appoint any Magistrate of the First Class serving as a member of the subordinate judiciary under any High Court or any other officer of not less than BS-18 of the Pakistan Administrative Service or Provincial Management Service of any Province or any person who is or has been an advocate of the High Court for a period not less than five years, as Special Judicial Magistrate. | (7) No Special Court shall take cognizance of a scheduled offence except on a report submitted under section 7." }

/-- Eligibility to be judge of a Special Court (s. 8(2)): a present or former Sessions
Judge, or an advocate of the High Court of not less than ten years' standing; `"and is
not more than seventy years of age"`. The age limit is read as governing both limbs. -/
def ppaJudgeEligible (isOrWasSessionsJudge : Bool) (yearsAsHighCourtAdvocate age : Nat) : Bool :=
  (isOrWasSessionsJudge || decide (10 ≤ yearsAsHighCourtAdvocate)) && decide (age ≤ 70)

/-- Eligibility to be Special Judicial Magistrate (s. 8(5)): a Magistrate of the First
Class of the subordinate judiciary, or an officer of not less than BS-18 of the Pakistan
Administrative Service or a Provincial Management Service (`serviceBasicScale`, `none`
for a person in neither service), or an advocate of the High Court of not less than five
years' standing. -/
def ppaMagistrateEligible (firstClassMagistrate : Bool) (serviceBasicScale : Option Nat)
    (yearsAsHighCourtAdvocate : Nat) : Bool :=
  firstClassMagistrate ||
    (match serviceBasicScale with
     | some bs => decide (18 ≤ bs)
     | none => false) ||
    decide (5 ≤ yearsAsHighCourtAdvocate)

/-- **Judge: ten years at the Bar or the Sessions bench, and at most seventy.** -/
theorem ppaJudgeEligible_boundary :
    ppaJudgeEligible false 10 70 = true ∧ ppaJudgeEligible false 9 50 = false ∧
    ppaJudgeEligible false 10 71 = false ∧ ppaJudgeEligible true 0 70 = true ∧
    ppaJudgeEligible true 0 71 = false := by
  decide +kernel

/-- **Magistrate: BS-18 or five years at the Bar.** -/
theorem ppaMagistrateEligible_boundary :
    ppaMagistrateEligible true none 0 = true ∧
    ppaMagistrateEligible false (some 18) 0 = true ∧
    ppaMagistrateEligible false (some 17) 0 = false ∧
    ppaMagistrateEligible false none 5 = true ∧
    ppaMagistrateEligible false none 4 = false := by
  decide +kernel

def ppaProsecutorGeneralText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "s. 12(1)"
    pdfFile := ppPdf
    pdfPage := 9
    verbatim := "(1) The Government may appoint any person as Prosecutor General who is not less than forty-five years of age and has been an advocate of the High Court for a period of not less than ten years." }

/-- Eligibility to be Prosecutor General: `"not less than forty-five years of age"` and
an advocate of the High Court for not less than ten years. -/
def ppaProsecutorGeneralEligible (age yearsAsHighCourtAdvocate : Nat) : Bool :=
  decide (45 ≤ age) && decide (10 ≤ yearsAsHighCourtAdvocate)

/-- **Forty-five and ten, both inclusive floors.** -/
theorem ppaProsecutorGeneral_boundary :
    ppaProsecutorGeneralEligible 45 10 = true ∧ ppaProsecutorGeneralEligible 44 10 = false ∧
    ppaProsecutorGeneralEligible 45 9 = false := by
  decide +kernel

/-- **Eligibility transfer and age-overlap window between Prosecutor General and Special
Court judge:** anyone eligible as Prosecutor General (`45 ≤ age` and `10 ≤ yrs`, s. 12(1))
who satisfies `age ≤ 70` also satisfies the advocate-track eligibility for Special Court
judge (s. 8(2)), placing such a person within the twenty-five-year overlap `45 ≤ age ≤ 70`
(`70 - 45 = 25`). -/
theorem ppaProsecutor_vs_judge {age yrs : Nat}
    (h : ppaProsecutorGeneralEligible age yrs = true) (hage : age ≤ 70) :
    ppaJudgeEligible false yrs age = true ∧ 45 ≤ age ∧ age ≤ 70 ∧ 70 - 45 = 25 :=
  ⟨z_and_intro (z_and_right h) (decide_eq_true hage),
   of_decide_eq_true (z_and_left h), hage, rfl⟩

def ppaPunishmentText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "ss. 16, 18 and 19"
    pdfFile := ppPdf
    pdfPage := 10
    verbatim := "Notwithstanding anything contained in the Pakistan Penal Code or any other law for the time being in force, a scheduled offence shall be punishable with imprisonment which may extend to twenty years, with fine and confiscation of property unless the scheduled offence already provides a higher punishment and the Special Court convicting the accused may also deprive him of the citizenship acquired by him by naturalization. | The provisions of sections 374, 426, 435, 439, 439A, 491, 496, 497, 498 and 561A of the Code shall not be applicable to the scheduled offences. | An appeal against the final judgment of a Special Court shall lie to the High Court. | (3) Any aggrieved person or the Government may file an appeal against the final judgment of a Special Court within a period of thirty days from the pronouncement of judgment." }

/-- The general imprisonment ceiling of s. 16, in years. -/
def ppaImprisonmentCapYears : Nat := 20

/-- Whether a sentence satisfies the s. 16 scale under a literal cumulative reading of
`"and"`. The section makes a scheduled offence punishable `"with imprisonment which may
extend to twenty years, with fine and confiscation of property"`, `"unless the scheduled
offence already provides a higher punishment"`. Where the offence already carries a higher
punishment the s. 16 scale does not govern, and the function returns `true` without
testing the term. Requiring both `fineImposed` and `confiscationOrdered` adopts a literal
cumulative reading of `"with fine and confiscation of property"` (note that `"punishable
with …"` in criminal statutes can alternatively be construed as fixing a maximum
authorized punishment rather than mandating every component). -/
def ppaSentenceWithinS16 (offenceAlreadyProvidesHigher : Bool) (years : Nat)
    (fineImposed confiscationOrdered : Bool) : Bool :=
  offenceAlreadyProvidesHigher ||
    (decide (years ≤ ppaImprisonmentCapYears) && fineImposed && confiscationOrdered)

/-- Deprivation of citizenship under s. 16 reaches only citizenship `"acquired by him by
naturalization"`, and only on conviction. -/
def ppaMayDepriveCitizenship (convicted citizenshipByNaturalization : Bool) : Bool :=
  convicted && citizenshipByNaturalization

/-- **Twenty-year ceiling with cumulative fine and confiscation (literal reading of
`"and"`):** twenty years is within the scale and twenty-one is not; under the literal
cumulative reading modelled here, omitting fine or confiscation falls outside it;
citizenship by birth is untouched. -/
theorem ppaPunishment_boundary :
    ppaSentenceWithinS16 false 20 true true = true ∧
    ppaSentenceWithinS16 false 21 true true = false ∧
    ppaSentenceWithinS16 false 10 false true = false ∧
    ppaSentenceWithinS16 false 10 true false = false ∧
    ppaSentenceWithinS16 true 25 false false = true ∧
    ppaMayDepriveCitizenship true true = true ∧
    ppaMayDepriveCitizenship true false = false ∧
    ppaMayDepriveCitizenship false true = false := by
  decide +kernel

/-- The provisions of the Code of Criminal Procedure that s. 18 disapplies. -/
def ppaExcludedCodeSections : List String :=
  ["374", "426", "435", "439", "439A", "491", "496", "497", "498", "561A"]

/-- **Ten Code provisions are disapplied.** -/
theorem ppaExcludedCodeSections_count : ppaExcludedCodeSections.length = 10 := rfl

/-- An appeal against the final judgment of a Special Court lies to the High Court and
must be filed `"within a period of thirty days from the pronouncement of judgment"`
(s. 19(1) and (3)). The Act does not refer to the Limitation Act and none of its rules
is imported. -/
def ppaAppealTimely (judgmentDay appealDay : Nat) : Bool :=
  withinWindow judgmentDay appealDay 30

/-- Both sides may appeal: `"Any aggrieved person or the Government"`. -/
def ppaMayAppeal (aggrievedPerson isGovernment : Bool) : Bool :=
  aggrievedPerson || isGovernment

/-- **Thirty-day appeal clock**, with the chronological lower bound, open to the
Government as well as to an aggrieved person. -/
theorem ppaAppeal_clock :
    ppaAppealTimely 300 330 = true ∧ ppaAppealTimely 300 331 = false ∧
    ppaAppealTimely 300 299 = false ∧
    ppaMayAppeal false true = true ∧ ppaMayAppeal true false = true ∧
    ppaMayAppeal false false = false := by
  decide +kernel

def ppaValidationText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "s. 26"
    pdfFile := ppPdf
    pdfPage := 11
    verbatim := "All inquiries, investigations and proceedings initiated and conducted, anything done, actions taken, sentences or orders passed, rules or regulations made, notifications issued, powers conferred, assumed or exercised by any person or authority or forum between the 6th day of June, 2014 and the date this Act comes into force (both days inclusive) shall be deemed to have been validly initiated, conducted, done, taken, passed, made, issued, conferred, assumed or exercised under this Act and shall have effect accordingly." }

/-- First day of the validation window of s. 26. -/
def ppaValidationStart : Date := ⟨2014, 6, 6⟩

/-- Whether an act done on day `d` is validated by s. 26: done `"between the 6th day of
June, 2014 and the date this Act comes into force (both days inclusive)"`. -/
def ppaValidated (commencement d : Date) : Bool :=
  Date.onOrBefore ppaValidationStart d && Date.onOrBefore d commencement

/-- **Validation window, both days inclusive:** 6 June 2014 and the commencement day are
inside it; 5 June 2014 and the day after commencement are not. -/
theorem ppaValidation_boundary :
    ppaValidated ppaHeaderDate ⟨2014, 6, 6⟩ = true ∧
    ppaValidated ppaHeaderDate ⟨2014, 6, 5⟩ = false ∧
    ppaValidated ppaHeaderDate ⟨2014, 7, 14⟩ = true ∧
    ppaValidated ppaHeaderDate ⟨2014, 7, 15⟩ = false := by
  decide +kernel

def ppaScheduleAmendmentText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "s. 22"
    pdfFile := ppPdf
    pdfPage := 11
    verbatim := "The Government may, by notification in the official gazette, amend the Schedule by adding or modifying any entry therein or omitting any entry therefrom." }

def ppaSchedulePurposeText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "Schedule, paragraph (1), opening words"
    pdfFile := ppPdf
    pdfPage := 12
    verbatim := "Scheduled Offences (1) The following acts, if committed with the purpose of waging war or insurrection against Pakistan or threatening the security of Pakistan shall be the scheduled offences and includes other offences relating to:" }

def ppaSchedulePenalCodeText : StatutoryText :=
  { act := "Protection of Pakistan Act, 2014 (X of 2014)"
    citation := "Schedule, paragraph (1)(xx) and paragraphs (2)-(3)"
    pdfFile := ppPdf
    pdfPage := 13
    verbatim := "(xx) illegally crossing national boundaries in connection with Scheduled offence; (2) Offences punishable under sections 121, 121A, 122,123, 123A, 123B, 124, 124A, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139 and 140 of the Pakistan Penal Code. (3) Preparation, abetment, attempt or conspiracy to commit any of the offences specified in this Schedule." }

/-- Number of as-enacted printed heads, (i) to (xx), in paragraph (1) of the Schedule
(subject to the Government's power under s. 22 to amend the Schedule by notification in
the official Gazette). -/
def ppaScheduleHeads : Nat := 20

/-- The as-enacted printed Penal Code sections named in paragraph (2) of the Schedule
(subject to amendment by the Government under s. 22). -/
def ppaSchedulePenalCodeSections : List String :=
  ["121", "121A", "122", "123", "123A", "123B", "124", "124A", "125", "126", "127", "128",
   "129", "130", "131", "132", "133", "134", "135", "136", "137", "138", "139", "140"]

/-- Whether an act is a scheduled offence under the as-enacted printed Schedule (subject
to the Government's Schedule-amendment power under s. 22). A paragraph (1) act counts
only `"if committed with the purpose of waging war or insurrection against Pakistan or
threatening the security of Pakistan"`; a paragraph (2) Penal Code offence needs no such
purpose; and paragraph (3) adds preparation, abetment, attempt and conspiracy, which the
inputs treat as falling under the head of the principal offence. -/
def ppaScheduledOffence (paragraph1Act withProscribedPurpose paragraph2PenalCodeOffence :
    Bool) : Bool :=
  (paragraph1Act && withProscribedPurpose) || paragraph2PenalCodeOffence

/-- **Shape of the as-enacted printed Schedule (amendable by Government under s. 22):**
twenty heads and twenty-four Penal Code sections; a paragraph (1) act without the
proscribed purpose is not a scheduled offence. -/
theorem ppaSchedule_shape :
    ppaScheduleHeads = 20 ∧ ppaSchedulePenalCodeSections.length = 24 ∧
    ppaScheduledOffence true true false = true ∧
    ppaScheduledOffence true false false = false ∧
    ppaScheduledOffence false false true = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962) -/

def wcExtentText : StatutoryText :=
  { act := "West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962)"
    citation := "s. 1(1)-(2) with footnotes 1 and 2"
    pdfFile := wcPdf
    pdfPage := 3
    verbatim := "(1) This Ordinance may be called the West Pakistan Civil Courts Ordinance, 1962. | (2) It extends to the whole of the Province of West Pakistan, except the Tribal Areas | This Ordinance as in force time to time, shall apply to the, Tribal Areas of Quetta Division, by the West Pakistan Civil Courts Ordinance (Extension to Tribal Areas of Quetta Division) Regulation, 1963 (West Pakistan Regulation No. II of 1963), s. 2. | Figure “1961” appeared in the original notification dated 08-01-1962 vide page 87 of the Gazette of West Pakistan. However, in all subsequent reference, it reads as 1962." }

/-- The areas the PDF distinguishes for the Ordinance's extent and territorial
amendments: the Islamabad Capital Territory (for which Act No. XV of 2025 substitutes
s. 18(1)), the provincial territories outside the Tribal Areas, the Tribal Areas of
Quetta Division (extended by Regulation II of 1963), and other Tribal Areas. -/
inductive WcArea where
  | islamabadCapitalTerritory
  | provinceOutsideTribalAreas
  | tribalAreasOfQuettaDivision
  | otherTribalAreas
  deriving DecidableEq, Repr

/-- Extent on the face of the PDF: the whole Province of West Pakistan (including the
area now comprising the Islamabad Capital Territory, for which Act No. XV of 2025 amends
s. 18(1)) `"except the Tribal Areas"` (s. 1(2)), with footnote 1 recording application to
the Tribal Areas of Quetta Division by West Pakistan Regulation No. II of 1963. -/
def wcExtendsTo : WcArea → Bool
  | .islamabadCapitalTerritory => true
  | .provinceOutsideTribalAreas => true
  | .tribalAreasOfQuettaDivision => true
  | .otherTribalAreas => false

/-- The year in the short title as first gazetted, per footnote 2. -/
def wcShortTitleYearAsGazetted : Nat := 1961

/-- The year in the short title as now printed. -/
def wcShortTitleYearAsPrinted : Nat := 1962

/-- **Extent and title:** the Ordinance applies in ICT, provincial areas outside Tribal
Areas, and the Tribal Areas of Quetta Division, but not other Tribal Areas; the short
title's year differs from the figure in the original notification. -/
theorem wcExtent_table :
    wcExtendsTo .islamabadCapitalTerritory = true ∧
    wcExtendsTo .provinceOutsideTribalAreas = true ∧
    wcExtendsTo .tribalAreasOfQuettaDivision = true ∧
    wcExtendsTo .otherTribalAreas = false ∧
    wcShortTitleYearAsGazetted ≠ wcShortTitleYearAsPrinted := by
  decide +kernel

def wcClassesText : StatutoryText :=
  { act := "West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962)"
    citation := "ss. 3 and 7"
    pdfFile := wcPdf
    pdfPage := 4
    verbatim := "there shall be the following classes of Civil Courts, namely:- (a) the Court of the District Judge; (b) the Court of the Additional District Judge; and (c) the Court of the Civil Judge. | Except as otherwise provided by any enactment for the time being in force, the Court of the District Judge shall have jurisdiction in original civil suits without limit as regards the value." }

/-- The three classes of Civil Courts of s. 3 (besides Courts of Small Causes and courts
under other enactments). -/
inductive WcCourt where
  | districtJudge
  | additionalDistrictJudge
  | civilJudge
  deriving DecidableEq, Repr

/-- The classes in printed order. -/
def wcCourtClasses : List WcCourt := [.districtJudge, .additionalDistrictJudge, .civilJudge]

/-- Original civil jurisdiction of the District Judge (s. 7): `"without limit as regards
the value"`, except as otherwise provided by another enactment. -/
def wcDistrictJudgeOriginalJurisdiction (otherwiseProvidedByEnactment : Bool)
    (_valueRs : Nat) : Bool :=
  !otherwiseProvidedByEnactment

/-- **Three classes of court; the District Judge's original jurisdiction is unlimited in
value.** -/
theorem wcDistrictJudge_unlimited :
    wcCourtClasses.length = 3 ∧
    (∀ v, wcDistrictJudgeOriginalJurisdiction false v = true) ∧
    (∀ v, wcDistrictJudgeOriginalJurisdiction true v = false) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

def wcCivilJudgeLimitsText : StatutoryText :=
  { act := "West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962)"
    citation := "ss. 9 and 11"
    pdfFile := wcPdf
    pdfPage := 5
    verbatim := "The jurisdiction to be exercised in original civil suits as regards the value by any person appointed to be a Civil Judge shall be determined by the High Court either by including him in a class or otherwise as it thinks fit. | The High Court may, by notification, within such local limits as it thinks fit, confer upon any Civil Judge the jurisdiction of a Judge of a Court of Small Causes under the Provincial Small Cause Courts Act, 1887 (IX of 1887), for the trial of suits, cognizable by such Courts, up to such value not exceeding one thousand rupees as it thinks fit." }

/-- Pecuniary jurisdiction of a Civil Judge (s. 9). The Ordinance fixes no figure and
defines no classes: the jurisdiction `"shall be determined by the High Court either by
including him in a class or otherwise as it thinks fit"`. (Section 24(2-A) mentions a
`"Civil Judge of the First Class"`, but no section states what any class may try.) The
High Court's determination is therefore an input, given as the set of suit values it has
placed within the Judge's jurisdiction. -/
def wcCivilJudgeOriginalJurisdiction (determinedByHighCourt : Nat → Bool) (valueRs : Nat) :
    Bool :=
  determinedByHighCourt valueRs

/-- **No class limit is enacted:** for any suit value the answer depends wholly on the
High Court's determination. -/
theorem wcCivilJudge_limit_not_enacted (v : Nat) :
    wcCivilJudgeOriginalJurisdiction (fun _ => true) v = true ∧
    wcCivilJudgeOriginalJurisdiction (fun _ => false) v = false :=
  ⟨rfl, rfl⟩

/-- The only rupee ceiling s. 11 states: a Civil Judge may be invested with Small Cause
Court jurisdiction `"up to such value not exceeding one thousand rupees"`. -/
def wcSmallCauseInvestitureOk (valueCapRs : Nat) : Bool := decide (valueCapRs ≤ 1000)

/-- **Rs. 1,000 small-cause ceiling, inclusive.** -/
theorem wcSmallCause_boundary :
    wcSmallCauseInvestitureOk 1000 = true ∧ wcSmallCauseInvestitureOk 1001 = false := by
  decide +kernel

def wcAppealsText : StatutoryText :=
  { act := "West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962)"
    citation := "ss. 17 and 18 with the footnote to s. 18"
    pdfFile := wcPdf
    pdfPage := 6
    verbatim := "(1) Save as otherwise provided by any enactment for the time being in force, an appeal from a decree or order of a District Judge or Additional District Judge exercising original jurisdiction shall lie to the High Court. (2) An appeal shall not lie to the High Court from a decree or order of an Additional District Judge in any case in which, if the decree or order had been made by the District Judge, an appeal would not lie to that Court. | Save as aforesaid, an appeal from a decree or order of a Civil Judge shall lie to the District Judge. (2) Where the function of receiving any appeals which lie to the District Judge under the last preceding sub-section has been assigned to an Additional District Judge, the appeal may be preferred to the Additional District Judge. (3) The High Court may, by notification, direct that appeals lying to the District Judge from all or any of the decrees or orders passed in any original suit by any Civil Judge shall be referred to such other Civil Judge as may be mentioned in the notification, and the appeals shall thereupon be preferred accordingly, and the Court of such Civil Judge shall be deemed to be a District Court for the purposes of all appeals so preferred. | Subs. by Act No. XV of 2025, s.2 (Its application to the Islamabad Capital Territory)." }

/-- Forum of first appeal. -/
inductive WcAppealForum where
  | highCourt
  | districtJudge
  deriving DecidableEq, Repr

/-- Forum of first appeal by territory and court appealed from (ss. 17(1) and 18(1)).
Where the Ordinance extends, an appeal from a District Judge or Additional District Judge
exercising original jurisdiction lies to the High Court (s. 17(1)). For appeals from a
Civil Judge, footnote 1 on p. 6 states that the printed text of s. 18(1) (`"Save as
aforesaid, an appeal from a decree or order of a Civil Judge shall lie to the District
Judge"`) was substituted by Act No. XV of 2025 **for its application to the Islamabad
Capital Territory**. Accordingly, the no-value-threshold rule (`some .districtJudge`) is
scoped strictly to `.islamabadCapitalTerritory`; for provincial areas and Quetta Tribal
Areas, where provincial texts of s. 18(1) are not printed in this federal PDF, the
function returns `none` (as it also does for `.otherTribalAreas` where the Ordinance does
not extend). Both sections yield to other enactments (`"Save as otherwise provided"`,
`"Save as aforesaid"`), which are not modelled. -/
def wcFirstAppealForum (area : WcArea) (court : WcCourt) (_valueRs : Nat) :
    Option WcAppealForum :=
  match area, court with
  | .otherTribalAreas, _ => none
  | _, .districtJudge => some .highCourt
  | _, .additionalDistrictJudge => some .highCourt
  | .islamabadCapitalTerritory, .civilJudge => some .districtJudge
  | _, .civilJudge => none

/-- **No pecuniary threshold in s. 18(1) for the Islamabad Capital Territory:** under the
Act No. XV of 2025 substitution printed for ICT, every appeal from a Civil Judge goes to
the District Judge regardless of suit value; for provincial areas the federal PDF does
not print the provincial text of s. 18(1) (`none`). -/
theorem wcCivilJudgeAppeal_value_independent (v : Nat) :
    wcFirstAppealForum .islamabadCapitalTerritory .civilJudge v = some .districtJudge ∧
    wcFirstAppealForum .islamabadCapitalTerritory .civilJudge 1 =
      wcFirstAppealForum .islamabadCapitalTerritory .civilJudge 100000000 ∧
    wcFirstAppealForum .provinceOutsideTribalAreas .civilJudge v = none ∧
    wcFirstAppealForum .tribalAreasOfQuettaDivision .civilJudge v = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Appeals from the District Judge and the Additional District Judge go to the High
Court** wherever the Ordinance extends (s. 17(1)). -/
theorem wcDistrictJudgeAppeal_forum (v : Nat) :
    wcFirstAppealForum .islamabadCapitalTerritory .districtJudge v = some .highCourt ∧
    wcFirstAppealForum .islamabadCapitalTerritory .additionalDistrictJudge v = some .highCourt ∧
    wcFirstAppealForum .provinceOutsideTribalAreas .districtJudge v = some .highCourt ∧
    wcFirstAppealForum .provinceOutsideTribalAreas .additionalDistrictJudge v = some .highCourt ∧
    wcFirstAppealForum .otherTribalAreas .districtJudge v = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Section 17(2): no appeal lies to the High Court from an Additional District Judge in
a case where none would lie had the District Judge made the decree or order. -/
def wcAdditionalJudgeAppealLies (wouldLieFromDistrictJudge : Bool) : Bool :=
  wouldLieFromDistrictJudge

/-- Who may receive an appeal that lies to the District Judge (s. 18(2)-(3)): the
District Judge; an Additional District Judge to whom that function has been assigned; or
a Civil Judge named in a High Court notification, whose court is then `"deemed to be a
District Court"` for those appeals. -/
def wcMayReceiveDistrictAppeal (court : WcCourt) (functionAssigned namedInHighCourtNotification :
    Bool) : Bool :=
  match court with
  | .districtJudge => true
  | .additionalDistrictJudge => functionAssigned
  | .civilJudge => namedInHighCourtNotification

/-- **A Civil Judge hears appeals from a Civil Judge only by High Court notification.** -/
theorem wcMayReceiveDistrictAppeal_cases :
    wcMayReceiveDistrictAppeal .districtJudge false false = true ∧
    wcMayReceiveDistrictAppeal .additionalDistrictJudge true false = true ∧
    wcMayReceiveDistrictAppeal .additionalDistrictJudge false true = false ∧
    wcMayReceiveDistrictAppeal .civilJudge true false = false ∧
    wcMayReceiveDistrictAppeal .civilJudge false true = true ∧
    wcAdditionalJudgeAppealLies false = false := by
  decide +kernel

def wcVacancyText : StatutoryText :=
  { act := "West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962)"
    citation := "s. 21"
    pdfFile := wcPdf
    pdfPage := 7
    verbatim := "In the event of the death of a District Judge or of his being prevented from performing his duties by illness or other cause, the Additional District Judge, if any, or in the absence of the Additional District Judge from the district, the senior most of the Civil Judges at the headquarters, shall assume charge of the district without interruption of his ordinary jurisdiction, and while so in charge shall perform the duties of the District Judge with respect to the filing of suits and appeals, receiving pleadings, execution of processes and the like, and shall be designated Additional District Judge or Civil Judge, as the case may be, in charge of the district and shall continue in such charge until the office of the District Judge has been resumed or assumed by an officer duly appointed thereto." }

/-- Who assumes charge of the district on a vacancy or incapacity of the District Judge. -/
inductive WcInCharge where
  | additionalDistrictJudge
  | seniorMostCivilJudgeAtHeadquarters
  deriving DecidableEq, Repr

/-- Section 21: the Additional District Judge if there is one and he is in the district;
otherwise the senior-most Civil Judge at the headquarters. -/
def wcInChargeOnVacancy (additionalJudgeExists additionalJudgePresentInDistrict : Bool) :
    WcInCharge :=
  if additionalJudgeExists && additionalJudgePresentInDistrict then .additionalDistrictJudge
  else .seniorMostCivilJudgeAtHeadquarters

/-- **Order of succession to the charge of the district.** -/
theorem wcInChargeOnVacancy_cases :
    wcInChargeOnVacancy true true = .additionalDistrictJudge ∧
    wcInChargeOnVacancy true false = .seniorMostCivilJudgeAtHeadquarters ∧
    wcInChargeOnVacancy false false = .seniorMostCivilJudgeAtHeadquarters := by
  decide +kernel

def wcStateSuitsText : StatutoryText :=
  { act := "West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962)"
    citation := "s. 24(1), (2) and (2-A)"
    pdfFile := wcPdf
    pdfPage := 7
    verbatim := "(1) No Civil Court not having jurisdiction in original suits without limit as regards value and no Court of the Small Causes shall receive, entertain or register any suit in which Pakistan or any of its Provinces or any public officer as defined in clause (17) of section 2 of the Code of Civil Procedure, 1908 (V of 1908), in his official capacity is a party. (2) In every such case the plaintiff shall be referred to the Court of the Civil Judge having jurisdiction in original suits without limit as regard value and such suit shall be instituted only in the Court of such Civil Judge and shall be heard at the headquarters of the district. | (2-A) Notwithstanding anything contained in sub-sections (1) and (2), in the Karachi District, any such suit, if the value thereof does not exceed twenty-five thousand rupees, may be instituted in and be tried by the Court of the District Judge, the Additional District Judge or Civil Judge of the First Class, and where the value of the suit exceeds twenty-five thousand rupees, it shall be instituted in and be tried by the High Court." }

def wcStateSuitsExceptionText : StatutoryText :=
  { act := "West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962)"
    citation := "s. 24(3)"
    pdfFile := wcPdf
    pdfPage := 8
    verbatim := "(3) Nothing in this section shall be deemed to apply to a suit relating to the affairs of a Government Railway or to any suit merely because a public officer is a party thereto, in his capacity as- (a) a member of a local authority" }

/-- Whether s. 24 governs a suit: Pakistan, a Province, or a public officer in his
official capacity is a party; and the suit is neither one relating to the affairs of a
Government Railway nor one in which the officer is a party merely as a member of a local
authority or as curator, guardian, manager or representative under the listed
provisions (s. 24(3)). -/
def wcStateSuitRuleApplies (stateOrOfficialParty governmentRailwaySuit
    officerPartyMerelyAsLocalAuthorityMemberOrFiduciary : Bool) : Bool :=
  stateOrOfficialParty && !governmentRailwaySuit &&
    !officerPartyMerelyAsLocalAuthorityMemberOrFiduciary

/-- Where a suit governed by s. 24 must be brought. -/
inductive WcStateSuitForum where
  | civilJudgeWithUnlimitedJurisdiction
  | karachiDistrictCourts
  | highCourt
  deriving DecidableEq, Repr

/-- Forum for a suit governed by s. 24. Outside the Karachi District: only the Civil
Judge having jurisdiction without limit as regards value, at the district headquarters
(sub-ss. (1)-(2)). In the Karachi District (sub-s. (2-A)): the District Judge, Additional
District Judge or Civil Judge of the First Class where the value `"does not exceed
twenty-five thousand rupees"`, and the High Court where it exceeds that sum. -/
def wcStateSuitForum (karachiDistrict : Bool) (valueRs : Nat) : WcStateSuitForum :=
  if karachiDistrict then
    if valueRs ≤ 25000 then .karachiDistrictCourts else .highCourt
  else .civilJudgeWithUnlimitedJurisdiction

/-- **Karachi's Rs. 25,000 line, inclusive, is the only pecuniary division of forum the
Ordinance itself draws:** Rs. 25,000 stays in the district courts and Rs. 25,001 goes to
the High Court; elsewhere the value is irrelevant. -/
theorem wcStateSuitForum_boundary :
    wcStateSuitForum true 25000 = .karachiDistrictCourts ∧
    wcStateSuitForum true 25001 = .highCourt ∧
    (∀ v, wcStateSuitForum false v = .civilJudgeWithUnlimitedJurisdiction) :=
  ⟨by decide +kernel, by decide +kernel, fun _ => rfl⟩

/-- **The railway and fiduciary exceptions take a suit out of s. 24.** -/
theorem wcStateSuitRule_exceptions :
    wcStateSuitRuleApplies true false false = true ∧
    wcStateSuitRuleApplies true true false = false ∧
    wcStateSuitRuleApplies true false true = false ∧
    wcStateSuitRuleApplies false false false = false := by
  decide +kernel

def wcSealText : StatutoryText :=
  { act := "West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962)"
    citation := "s. 26"
    pdfFile := wcPdf
    pdfPage := 8
    verbatim := "Every Court shall have and use, as the occasion may arise, a circular seal two inches in diameter bearing round its circumference the title of the Court in English and Urdu script and in the centre a device and impression of a crescent moon with the horns pointing upwards surmounted by a star" }

/-- Diameter of the court seal, in inches. -/
def wcSealDiameterInches : Nat := 2

/-- A seal conforms when it is circular, two inches across, and bears the court's title
in English and Urdu around a crescent with horns pointing upwards surmounted by a star. -/
def wcSealConforms (circular : Bool) (diameterInches : Nat)
    (titleInEnglishAndUrdu crescentAndStar : Bool) : Bool :=
  circular && decide (diameterInches = wcSealDiameterInches) && titleInEnglishAndUrdu &&
    crescentAndStar

/-- **A two-inch circular seal, exactly.** -/
theorem wcSeal_exact :
    wcSealConforms true 2 true true = true ∧ wcSealConforms true 3 true true = false ∧
    wcSealConforms false 2 true true = false ∧ wcSealConforms true 2 false true = false := by
  decide +kernel

def wcSavingsText : StatutoryText :=
  { act := "West Pakistan Civil Courts Ordinance, 1962 (W.P. Ordinance II of 1962)"
    citation := "s. 28(4)"
    pdfFile := wcPdf
    pdfPage := 9
    verbatim := "(4) (i) The District Judges; (ii) the Additional Judges, the Joint Judges and the Assistant Judges; and (iii) the First Class Subordinate Judges, the Second Class Subordinate Judges, the Subordinate Judges, the Joint Subordinate Judges and Civil Judges, appointed under any of the enactments repealed under sub-section (1) shall, on the commencement of this Ordinance, become District Judges, Additional District Judges and Civil Judges respectively under this Ordinance, and exercise powers and jurisdiction as such." }

/-- The judicial offices under the repealed enactments that s. 28(4) carries over. -/
inductive WcFormerOffice where
  | districtJudge
  | additionalJudge
  | jointJudge
  | assistantJudge
  | firstClassSubordinateJudge
  | secondClassSubordinateJudge
  | subordinateJudge
  | jointSubordinateJudge
  | civilJudge
  deriving DecidableEq, Repr

/-- All nine former offices, in printed order. -/
def wcFormerOffices : List WcFormerOffice :=
  [.districtJudge, .additionalJudge, .jointJudge, .assistantJudge,
   .firstClassSubordinateJudge, .secondClassSubordinateJudge, .subordinateJudge,
   .jointSubordinateJudge, .civilJudge]

/-- What each former office became on commencement (s. 28(4)). -/
def wcConvertedTo : WcFormerOffice → WcCourt
  | .districtJudge => .districtJudge
  | .additionalJudge => .additionalDistrictJudge
  | .jointJudge => .additionalDistrictJudge
  | .assistantJudge => .additionalDistrictJudge
  | _ => .civilJudge

/-- **The old graded Subordinate Judges were merged into the single office of Civil
Judge:** of the nine former offices one became District Judge, three Additional District
Judge and five Civil Judge, the First Class and Second Class Subordinate Judges landing
in the same class. -/
theorem wcConversion_counts :
    wcFormerOffices.length = 9 ∧
    (wcFormerOffices.filter (fun o => wcConvertedTo o = .districtJudge)).length = 1 ∧
    (wcFormerOffices.filter (fun o => wcConvertedTo o = .additionalDistrictJudge)).length = 3 ∧
    (wcFormerOffices.filter (fun o => wcConvertedTo o = .civilJudge)).length = 5 ∧
    wcConvertedTo .firstClassSubordinateJudge = wcConvertedTo .secondClassSubordinateJudge := by
  decide +kernel

/-! ## 5. Anti-Narcotics Force Act, 1997 (III of 1997) -/

/-- The ranks the Act names. The Act prints no rank table; the order used here is the one
the Schedule implies (its grade columns run from Inspector down to Constable, and its
awarding authorities rise from Assistant Director to Director-General as the grade of
the person punished rises). -/
inductive AnRank where
  | constable
  | headConstable
  | assistantSubInspector
  | subInspector
  | inspector
  | assistantDirector
  | deputyDirector
  | director
  | directorGeneral
  deriving DecidableEq, Repr

/-- Seniority level of a rank (higher is senior). -/
def AnRank.level : AnRank → Nat
  | .constable => 0
  | .headConstable => 1
  | .assistantSubInspector => 2
  | .subInspector => 3
  | .inspector => 4
  | .assistantDirector => 5
  | .deputyDirector => 6
  | .director => 7
  | .directorGeneral => 8

/-- `r` is `"not below the rank of"` `floor`. -/
def AnRank.notBelow (r floor : AnRank) : Bool := decide (floor.level ≤ r.level)

def anConstitutionText : StatutoryText :=
  { act := "Anti-Narcotics Force Act, 1997 (III of 1997)"
    citation := "ss. 3(2)-(3) and 4"
    pdfFile := anPdf
    pdfPage := 3
    verbatim := "(2) The Force shall consist of a Director-General to be appointed by the Federal Government and such number of other officials as the Federal Government may, from time to time, appoint to be members of the Force. (3) On commencement of this Act, the Pakistan Narcotics Control Board constituted under the Government of Pakistan, Planning Division’s Resolution, dated the 8th March, 1973, and Anti-Narcotics Task Force constituted under the Anti-Narcotics Task Force Ordinance, 1994 (LXXVI of 1994), shall stand merged and all personnels, including officers, ministerial staff and the contingent staff of the said Board and Task Force shall, subject to the provisions of section 11 become members of the Force and be governed in accordance with this Ordinance and the rules made thereunder. | (1) The superintendence of the Force shall vest in the Federal Government. (2) The Administration of the Force shall vest in the Director-General who shall exercise in respect of the Force all powers of an Inspector-General of Police under the Police Act, 1861 (V of 1861); and all other powers under the Act. (3) In case of any officers and members from the Armed Forces, the Director-General shall have all powers conferred by or under the Pakistan Army Act, 1952 (XXXIX of 1952), the Pakistan Air Force Act, 1953 (VI of 1953), and the Pakistan Navy Ordinance, 1961 (XXXVI of 1961), respectively as an officer empowered to convene a General Court Martial: Provided that such powers shall be exercised only by the Director-General who is in the regular service of any of the Armed Forces." }

/-- Strength of the Force: one Director-General and such other members as the Federal
Government appoints (s. 3(2)). -/
def anForceStrength (otherMembers : Nat) : Nat := 1 + otherMembers

/-- Court-martial convening powers over members drawn from the Armed Forces (s. 4(3)):
the Director-General has them, but the proviso confines their exercise to a
Director-General `"who is in the regular service of any of the Armed Forces"`. -/
def anDgMayConveneCourtMartial (memberFromArmedForces dgInRegularArmedService : Bool) : Bool :=
  memberFromArmedForces && dgInRegularArmedService

/-- **The Force is never empty, and a civilian Director-General cannot convene a
court martial.** -/
theorem anConstitution_rules :
    (∀ n, 0 < anForceStrength n) ∧
    anDgMayConveneCourtMartial true true = true ∧
    anDgMayConveneCourtMartial true false = false ∧
    anDgMayConveneCourtMartial false true = false := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro n
  show 0 < 1 + n
  rw [Nat.add_comm]
  exact Nat.succ_pos n

def anPowersText : StatutoryText :=
  { act := "Anti-Narcotics Force Act, 1997 (III of 1997)"
    citation := "s. 6(2)-(4)"
    pdfFile := anPdf
    pdfPage := 4
    verbatim := "(2) Save when the Director-General otherwise direct, a member of the Force, not below the rank of an Inspector may, for the purpose of any inquiry or investigation under this Act, exercise all the powers of an officer-in-charge of a police-station in any area in which he is for the time being and, when so exercising such powers, shall be deemed to be the officer-in-charge of a police-station discharging his functions as such within the limits of his station. (3) Without prejudice to the generality of te provisions of sub-section (1) and sub-section (2), any member of the Force not below the rank of Inspector, authorized by the Director-General in this behalf, may arrest without warrant any person who has committed or against whom a reasonable suspicion exists that he has committed any of the offences relating to narcotics referred to in clause (a) of section 5. (4) Notwithstanding anything contained in any other law for the time being in force, a member of the Force not below the rank of Inspector authorised by the Director-General, may inquire, investigate and trace the assets of a person who has committed an offence referred to in clause (a) of section 5 or when in his opinion, there is a reasonable suspicion that the said assets were acquired through illicit involvement in narcotics; and may, for this purpose, require a bank or other financial institution or departments, whether under the control of Government or otherwise to furnish such information as he may specify." }

/-- Powers of an officer-in-charge of a police station (s. 6(2)): a member `"not below
the rank of an Inspector"`, `"save when the Director-General otherwise direct"`. -/
def anStationHousePowers (rank : AnRank) (dgDirectsOtherwise : Bool) : Bool :=
  rank.notBelow .inspector && !dgDirectsOtherwise

/-- Arrest without warrant (s. 6(3)): a member not below Inspector, authorized by the
Director-General, of a person who has committed, or is reasonably suspected of having
committed, a narcotics offence referred to in s. 5(a). -/
def anMayArrestWithoutWarrant (rank : AnRank) (authorizedByDG committedOrReasonablySuspected :
    Bool) : Bool :=
  rank.notBelow .inspector && authorizedByDG && committedOrReasonablySuspected

/-- Tracing of assets (s. 6(4)): a member not below Inspector authorised by the
Director-General, where the person has committed a s. 5(a) offence or the assets are
reasonably suspected to have been acquired through illicit involvement in narcotics. -/
def anMayTraceAssets (rank : AnRank) (authorizedByDG offenceOrSuspectAssets : Bool) : Bool :=
  rank.notBelow .inspector && authorizedByDG && offenceOrSuspectAssets

/-- **Inspector floor:** an Inspector qualifies and a Sub-Inspector does not, for
station-house powers, warrantless arrest and asset tracing alike; the arrest and tracing
powers also need the Director-General's authorization, which station-house powers do
not. -/
theorem anInspector_floor :
    anStationHousePowers .inspector false = true ∧
    anStationHousePowers .subInspector false = false ∧
    anStationHousePowers .inspector true = false ∧
    anMayArrestWithoutWarrant .inspector true true = true ∧
    anMayArrestWithoutWarrant .subInspector true true = false ∧
    anMayArrestWithoutWarrant .inspector false true = false ∧
    anMayArrestWithoutWarrant .director false true = false ∧
    anMayTraceAssets .inspector true true = true ∧
    anMayTraceAssets .subInspector true true = false ∧
    anMayTraceAssets .inspector false true = false := by
  decide +kernel

/-- **Arrest authority implies station-house rank:** whoever may arrest without warrant
under s. 6(3) is of a rank that carries station-house powers unless the Director-General
has directed otherwise. -/
theorem anArrest_implies_station_rank {r : AnRank} {a c : Bool}
    (h : anMayArrestWithoutWarrant r a c = true) : anStationHousePowers r false = true :=
  z_and_intro (z_and_left (z_and_left h)) rfl

def anFreezingPenaltyText : StatutoryText :=
  { act := "Anti-Narcotics Force Act, 1997 (III of 1997)"
    citation := "s. 6(5) (continued) and s. 6(6)"
    pdfFile := anPdf
    pdfPage := 5
    verbatim := "transfer, or otherwise dispose of such property in any manner except with the previous permission of that member and such order shall be subject to any order made by the Court having jurisdiction in the matter. (6) any contravention of any order made under sub-section (4) or (5) shall be punishable with rigorous imprisonment for a term which may extend to three years, or with fine, or with both." }

/-- A dealing with property under a s. 6(5) restraint order is permitted only with the
previous permission of the member who made the order; the order is itself subject to any
order of the Court having jurisdiction. -/
def anDealingPermitted (previousPermissionOfMember courtOrderAllows : Bool) : Bool :=
  previousPermissionOfMember || courtOrderAllows

/-- Sentence for contravening an order under s. 6(4) or (5): `"rigorous imprisonment for
a term which may extend to three years, or with fine, or with both"`. Months of
imprisonment (0 if none) and whether a fine is imposed; the Act states no ceiling for
the fine. -/
def anContraventionSentenceLawful (months : Nat) (fineImposed : Bool) : Bool :=
  (decide (0 < months) || fineImposed) && decide (months ≤ 36)

/-- **Three-year ceiling:** thirty-six months with or without fine, or fine alone, is
lawful; thirty-seven months is not, and neither is a nil sentence. -/
theorem anContravention_boundary :
    anContraventionSentenceLawful 36 false = true ∧
    anContraventionSentenceLawful 36 true = true ∧
    anContraventionSentenceLawful 0 true = true ∧
    anContraventionSentenceLawful 37 true = false ∧
    anContraventionSentenceLawful 0 false = false ∧
    anDealingPermitted false false = false ∧ anDealingPermitted true false = true := by
  decide +kernel

def anPunishmentsText : StatutoryText :=
  { act := "Anti-Narcotics Force Act, 1997 (III of 1997)"
    citation := "s. 8(1)(a)"
    pdfFile := anPdf
    pdfPage := 5
    verbatim := "(1) The following minor and major punishments shall be awarded to the officers and members of staff of the Force, namely:- (a) Minor Punishments: (i) Censure; (ii) forfeiture of approved service upto two years; (iii) withholding of promotion upto one year; (iv) stoppage of increment for a period not exceeding three years without cumulative effect; (v) fine to any amount not exceeding one month’s pay; (vi) confinement to quarters for a term not exceeding fifteen days, with or without punishment, drill, extra guard, fatigue or other duty; and (vii) extra drill not exceeding fifteen days, fatigue or other duties." }

def anMajorPunishmentsText : StatutoryText :=
  { act := "Anti-Narcotics Force Act, 1997 (III of 1997)"
    citation := "s. 8(1)(b), s. 8(2)-(3) and s. 9"
    pdfFile := anPdf
    pdfPage := 6
    verbatim := "(b) Major Punishments: (i) Reduction in rank; (ii) compulsory retirement; (iii) removal from service; and (iv) dismissal from service. (2) Removal from service does not, but dismissal from service does, disqualify for future employment. | (3) In this section, removal or dismissal from service does not include the discharge of person- (a) appointed on probation, during the period of probation, or in accordance with probation or training rules applicable to him; or (b) appointed, otherwise than under a contract, to hold a temporary appointment on the expiration of the period of appointment; or (c) engaged under a contract, in accordance with the terms of the contract. | the authority may impose on him one or more punishments specified in sub-section (1) of section 8." }

/-- The eleven punishments of s. 8(1): seven minor and four major. -/
inductive AnPunishment where
  | censure
  | forfeitureOfApprovedService
  | withholdingOfPromotion
  | stoppageOfIncrement
  | fine
  | confinementToQuarters
  | extraDrill
  | reductionInRank
  | compulsoryRetirement
  | removalFromService
  | dismissalFromService
  deriving DecidableEq, Repr

/-- All punishments in printed order. -/
def anAllPunishments : List AnPunishment :=
  [.censure, .forfeitureOfApprovedService, .withholdingOfPromotion, .stoppageOfIncrement,
   .fine, .confinementToQuarters, .extraDrill, .reductionInRank, .compulsoryRetirement,
   .removalFromService, .dismissalFromService]

/-- Whether a punishment is a major one (s. 8(1)(b)). -/
def AnPunishment.isMajor : AnPunishment → Bool
  | .reductionInRank | .compulsoryRetirement | .removalFromService | .dismissalFromService =>
      true
  | _ => false

/-- Whether a minor punishment of the stated `quantity` is within its s. 8(1)(a) limit.
The unit is the provision's own: years for forfeiture of approved service (up to two),
withholding of promotion (up to one) and stoppage of increment (not exceeding three,
without cumulative effect); rupees for a fine (not exceeding one month's pay,
`monthlyPayRs`); days for confinement to quarters and extra drill (not exceeding
fifteen). Censure and the major punishments carry no quantity and always pass. -/
def anWithinLimit (p : AnPunishment) (quantity monthlyPayRs : Nat) : Bool :=
  match p with
  | .forfeitureOfApprovedService => decide (quantity ≤ 2)
  | .withholdingOfPromotion => decide (quantity ≤ 1)
  | .stoppageOfIncrement => decide (quantity ≤ 3)
  | .fine => decide (quantity ≤ monthlyPayRs)
  | .confinementToQuarters => decide (quantity ≤ 15)
  | .extraDrill => decide (quantity ≤ 15)
  | _ => true

/-- Section 8(2): `"Removal from service does not, but dismissal from service does,
disqualify for future employment."` -/
def anDisqualifiesForFutureEmployment : AnPunishment → Bool
  | .dismissalFromService => true
  | _ => false

/-- **Seven minor and four major punishments.** -/
theorem anPunishment_counts :
    anAllPunishments.length = 11 ∧
    (anAllPunishments.filter (fun p => !p.isMajor)).length = 7 ∧
    (anAllPunishments.filter AnPunishment.isMajor).length = 4 := by
  decide +kernel

/-- **Every minor-punishment limit, at and just past its boundary.** -/
theorem anWithinLimit_boundaries :
    anWithinLimit .forfeitureOfApprovedService 2 0 = true ∧
    anWithinLimit .forfeitureOfApprovedService 3 0 = false ∧
    anWithinLimit .withholdingOfPromotion 1 0 = true ∧
    anWithinLimit .withholdingOfPromotion 2 0 = false ∧
    anWithinLimit .stoppageOfIncrement 3 0 = true ∧
    anWithinLimit .stoppageOfIncrement 4 0 = false ∧
    anWithinLimit .fine 40000 40000 = true ∧
    anWithinLimit .fine 40001 40000 = false ∧
    anWithinLimit .confinementToQuarters 15 0 = true ∧
    anWithinLimit .confinementToQuarters 16 0 = false ∧
    anWithinLimit .extraDrill 15 0 = true ∧
    anWithinLimit .extraDrill 16 0 = false := by
  decide +kernel

/-- **Only dismissal bars future employment;** removal and compulsory retirement do
not. -/
theorem anDisqualification_only_dismissal (p : AnPunishment) :
    anDisqualifiesForFutureEmployment p = true ↔ p = .dismissalFromService := by
  cases p <;> decide

/-- A discharge that is not `"removal or dismissal"` (s. 8(3)): of a probationer during
probation, of a temporary appointee on expiry of the appointment, or of a contract
employee under the contract. -/
def anDischargeIsNotRemoval (probationerDuringProbation temporaryOnExpiry
    contractPerTerms : Bool) : Bool :=
  probationerDuringProbation || temporaryOnExpiry || contractPerTerms

/-- **Each of the three s. 8(3) cases suffices on its own.** -/
theorem anDischarge_cases :
    anDischargeIsNotRemoval true false false = true ∧
    anDischargeIsNotRemoval false true false = true ∧
    anDischargeIsNotRemoval false false true = true ∧
    anDischargeIsNotRemoval false false false = false := by
  decide +kernel

def anAuthorityText : StatutoryText :=
  { act := "Anti-Narcotics Force Act, 1997 (III of 1997)"
    citation := "ss. 10, 12, 13 and 14"
    pdfFile := anPdf
    pdfPage := 7
    verbatim := "The authorities to award punishment under section 8 are specified in the Schedule to this Act. | (1) The police Act, 1861 (V of 1861), the Police Rules, 1934, and the Punjab Police (Efficiency and Discipline) Rules, 1975, shall, mutatis mutandis, be applicable to all members upto the rank of an Inspector, if not inconsistent with the provisions of this Act or where operation of any provision thereof is excluded by the Director-General by a specific order made in this behalf. (2) Subject to subsection (1), all members of the Force including the ministerial staff except those on deputation from the armed forces shall be governed by the Civil Servants Act, 1973 (LXXI of 1973), and rules made thereunder. | Every member of the Force shall be deemed to be always on duty and be liable to serve anywhere within or without Pakistan. | Notwithstanding anything contained in the Code, all Directors, Deputy Directors and Assistant Directors of the Force, shall be ex-officio public prosecutors in respect of all offences relating to narcotic and specified in clause (a) of section 5, for trial before the Special Court or any other court when so directed by the Director-General and may conduct the proceedings in the said Court and deal with any matter connected therewith or ancillary thereto." }

def anScheduleHeadText : StatutoryText :=
  { act := "Anti-Narcotics Force Act, 1997 (III of 1997)"
    citation := "Schedule, heading and rows 1-4"
    pdfFile := anPdf
    pdfPage := 8
    verbatim := "SCHEDULE (Section 9) Authorities to Award Punishment | 1. Extra Drill not exceeding 15 days Fatigue or other duties. Dy. Director Asstt. Director 2. Confinement to quarters upto 15 days. Dy. Director Asstt. Director 3. Censure. Director Director Dy. Director Asstt. Director" }

def anScheduleTailText : StatutoryText :=
  { act := "Anti-Narcotics Force Act, 1997 (III of 1997)"
    citation := "Schedule, rows 5-9 and Explanatory Note"
    pdfFile := anPdf
    pdfPage := 9
    verbatim := "7. Withholding of promotion for one year or less. Director Director Dy. Director Asstt. Director 8. Reduction from substantive rank to a lower rank reduction in pay. Director Director Dy. Director Asstt. Director 9. Dismissal, removal from service, compulsory retirement. Director General Director General Director Director ____________________________________________________________________________________ Explanatory Note.- The punishments as mentioned in the Punishment Table may also be inflicted on members of the various ranks shown in the heading Nos. 3 to 6 by an officer of higher rank." }

/-- The four grade columns of the Schedule (its columns 3 to 6). -/
inductive AnGrade where
  | inspector
  | subInspectorOrAsi
  | headConstable
  | constable
  deriving DecidableEq, Repr

/-- The nine rows of the Schedule. -/
inductive AnScheduleRow where
  | extraDrill
  | confinementToQuarters
  | censure
  | forfeitureOfApprovedService
  | stoppageOfIncrements
  | fine
  | withholdingOfPromotion
  | reductionInRank
  | dismissalRemovalOrCompulsoryRetirement
  deriving DecidableEq, Repr

/-- The Schedule row that governs each s. 8 punishment. Row 9 gathers three of the four
major punishments. -/
def anRowOf : AnPunishment → AnScheduleRow
  | .censure => .censure
  | .forfeitureOfApprovedService => .forfeitureOfApprovedService
  | .withholdingOfPromotion => .withholdingOfPromotion
  | .stoppageOfIncrement => .stoppageOfIncrements
  | .fine => .fine
  | .confinementToQuarters => .confinementToQuarters
  | .extraDrill => .extraDrill
  | .reductionInRank => .reductionInRank
  | .compulsoryRetirement => .dismissalRemovalOrCompulsoryRetirement
  | .removalFromService => .dismissalRemovalOrCompulsoryRetirement
  | .dismissalFromService => .dismissalRemovalOrCompulsoryRetirement

/-- The awarding authority the Schedule lists for each row and grade. Rows 1 and 2
(extra drill, confinement to quarters) list an authority only for the Head Constable and
Constable columns; their Inspector and Sub-Inspector / Assistant Sub-Inspector cells are
blank (`none`). -/
def anAuthority : AnScheduleRow → AnGrade → Option AnRank
  | .extraDrill, .headConstable => some .deputyDirector
  | .extraDrill, .constable => some .assistantDirector
  | .extraDrill, _ => none
  | .confinementToQuarters, .headConstable => some .deputyDirector
  | .confinementToQuarters, .constable => some .assistantDirector
  | .confinementToQuarters, _ => none
  | .dismissalRemovalOrCompulsoryRetirement, .inspector => some .directorGeneral
  | .dismissalRemovalOrCompulsoryRetirement, .subInspectorOrAsi => some .directorGeneral
  | .dismissalRemovalOrCompulsoryRetirement, _ => some .director
  | _, .inspector => some .director
  | _, .subInspectorOrAsi => some .director
  | _, .headConstable => some .deputyDirector
  | _, .constable => some .assistantDirector

/-- Whether an officer of rank `r` may award the punishment to a member of the given
grade: the listed authority, or (Explanatory Note) `"an officer of higher rank"`. A
blank cell empowers no one. -/
def anMayAward (r : AnRank) (p : AnPunishment) (g : AnGrade) : Bool :=
  match anAuthority (anRowOf p) g with
  | some a => r.notBelow a
  | none => false

/-- **Schedule cells:** minor punishments of an Inspector lie with a Director, of a Head
Constable with a Deputy Director and of a Constable with an Assistant Director; dismissal
of an Inspector or Sub-Inspector lies with the Director-General and of the lower grades
with a Director; the drill and confinement rows are blank for the two senior grades. -/
theorem anAuthority_table :
    anAuthority .censure .inspector = some .director ∧
    anAuthority .fine .subInspectorOrAsi = some .director ∧
    anAuthority .stoppageOfIncrements .headConstable = some .deputyDirector ∧
    anAuthority .withholdingOfPromotion .constable = some .assistantDirector ∧
    anAuthority .reductionInRank .inspector = some .director ∧
    anAuthority .dismissalRemovalOrCompulsoryRetirement .inspector = some .directorGeneral ∧
    anAuthority .dismissalRemovalOrCompulsoryRetirement .subInspectorOrAsi
      = some .directorGeneral ∧
    anAuthority .dismissalRemovalOrCompulsoryRetirement .headConstable = some .director ∧
    anAuthority .dismissalRemovalOrCompulsoryRetirement .constable = some .director ∧
    anAuthority .extraDrill .inspector = none ∧
    anAuthority .confinementToQuarters .subInspectorOrAsi = none ∧
    anAuthority .extraDrill .headConstable = some .deputyDirector ∧
    anAuthority .confinementToQuarters .constable = some .assistantDirector := by
  decide +kernel

/-- **Every listed authority is at least an Assistant Director, and for dismissal,
removal or compulsory retirement at least a Director.** -/
theorem anAuthority_floors (row : AnScheduleRow) (g : AnGrade) (a : AnRank)
    (h : anAuthority row g = some a) :
    a.notBelow .assistantDirector = true ∧
    (row = .dismissalRemovalOrCompulsoryRetirement → a.notBelow .director = true) := by
  cases row <;> cases g <;> first
    | exact Option.noConfusion h
    | (have ha := Option.some.inj h; subst ha; exact ⟨rfl, fun _ => rfl⟩)
    | (have ha := Option.some.inj h; subst ha
       exact ⟨rfl, fun hr => AnScheduleRow.noConfusion hr⟩)

/-- **Higher-rank rule of the Explanatory Note:** a Director-General may award every
punishment for which the Schedule lists any authority, and an Assistant Director may
punish only a Constable. -/
theorem anMayAward_examples :
    anMayAward .directorGeneral .censure .constable = true ∧
    anMayAward .directorGeneral .dismissalFromService .inspector = true ∧
    anMayAward .director .dismissalFromService .inspector = false ∧
    anMayAward .director .dismissalFromService .constable = true ∧
    anMayAward .deputyDirector .censure .inspector = false ∧
    anMayAward .assistantDirector .fine .constable = true ∧
    anMayAward .assistantDirector .fine .headConstable = false ∧
    anMayAward .directorGeneral .extraDrill .inspector = false := by
  decide +kernel

/-- The section that the Schedule's own heading cites. -/
def anScheduleSectionCited : Nat := 9

/-- The section that refers the reader to the Schedule for the awarding authorities. -/
def anScheduleSectionEnacted : Nat := 10

/-- **Drafting anomaly:** the Schedule is headed `"(Section 9)"` (grounds of punishment),
but it is s. 10 that specifies the authorities by reference to the Schedule. -/
theorem anSchedule_crossReference_mismatch :
    anScheduleSectionCited ≠ anScheduleSectionEnacted := by
  decide

/-- The police enactments of s. 12(1) apply to `"all members upto the rank of an
Inspector"`, unless inconsistent with the Act or excluded by a specific order of the
Director-General. -/
def anPoliceLawsApply (rank : AnRank) (excludedOrInconsistent : Bool) : Bool :=
  AnRank.notBelow .inspector rank && !excludedOrInconsistent

/-- Section 14: `"all Directors, Deputy Directors and Assistant Directors"` are ex-officio
public prosecutors for s. 5(a) narcotics offences. The Director-General is not in the
list. -/
def anExOfficioProsecutor : AnRank → Bool
  | .director | .deputyDirector | .assistantDirector => true
  | _ => false

/-- **Police discipline stops at Inspector, prosecution starts above it:** the police
laws reach an Inspector but not an Assistant Director; exactly the three Director grades
prosecute, and the Director-General does not do so by virtue of s. 14. -/
theorem anDiscipline_and_prosecution :
    anPoliceLawsApply .inspector false = true ∧
    anPoliceLawsApply .constable false = true ∧
    anPoliceLawsApply .assistantDirector false = false ∧
    anPoliceLawsApply .inspector true = false ∧
    anExOfficioProsecutor .assistantDirector = true ∧
    anExOfficioProsecutor .deputyDirector = true ∧
    anExOfficioProsecutor .director = true ∧
    anExOfficioProsecutor .directorGeneral = false ∧
    anExOfficioProsecutor .inspector = false := by
  decide +kernel

/-- **No rank is both under police discipline and an ex-officio prosecutor.** -/
theorem anPoliceLaws_prosecutor_disjoint (r : AnRank) (e : Bool) :
    (anPoliceLawsApply r e && anExOfficioProsecutor r) = false := by
  cases r <;> cases e <;> rfl

def anIndemnityText : StatutoryText :=
  { act := "Anti-Narcotics Force Act, 1997 (III of 1997)"
    citation := "s. 16"
    pdfFile := anPdf
    pdfPage := 7
    verbatim := "No suit, prosecution, or other proceedings shall lie against the Federal Government, Provincial Government, Director-General or any member of the Force or any other person exercising any power or performing any function under this Act or the rules made thereunder for anything which is done is good faith or intended to be done under this Act or the rules." }

/-- Indemnity (s. 16): no proceedings lie for anything `"done is good faith or intended
to be done"` under the Act or the rules. Good faith is an input. -/
def anProceedingsBarred (doneOrIntendedUnderAct goodFaith : Bool) : Bool :=
  doneOrIntendedUnderAct && goodFaith

/-- **The indemnity does not cover acts in bad faith or outside the Act.** -/
theorem anIndemnity_cases :
    anProceedingsBarred true true = true ∧ anProceedingsBarred true false = false ∧
    anProceedingsBarred false true = false := by
  decide +kernel

/-! ## 6. Airports Security Force Act, 1975 (LXXVII of 1975) -/

def asExtentText : StatutoryText :=
  { act := "Airports Security Force Act, 1975 (LXXVII of 1975)"
    citation := "s. 1(2)-(4) and s. 2(a)"
    pdfFile := asPdf
    pdfPage := 3
    verbatim := "(2) It extends to all aerodromes and airports, all civil aviation stations, centres or offices in Pakistan, all Pakistan air services and activities relating to civil aviation. (3) It shall apply to all members and officers of the Force wherever they may be. (4) It shall come into force at once. | (a) “aerodrome” means any area of land or water designed, equipped, set apart or commonly used or intended to be used, either wholly or in part, for affording facilities for the landing, departure and movement of aircraft and includes all buildings, sheds, vessels, piers, installations and equipments, and other structures thereon or appertaining thereto, but does not include any aerodrome which is exclusively used by the Pakistan Air Force or any portion of an aerodrome which is used by the Pakistan Air Force" }

/-- Whether a place is an `"aerodrome"` for the Act (s. 2(a)): an area used for the
landing, departure and movement of aircraft, but not an aerodrome used exclusively by
the Pakistan Air Force, nor the portion of an aerodrome that the Air Force uses. -/
def asIsAerodrome (usedForAircraftMovement exclusivelyAirForce airForcePortion : Bool) : Bool :=
  usedForAircraftMovement && !exclusivelyAirForce && !airForcePortion

/-- The Act applies to members and officers of the Force `"wherever they may be"`
(s. 1(3)), so its personal application does not depend on place. -/
def asAppliesToPerson (officerOrMemberOfForce : Bool) (_insideAerodrome : Bool) : Bool :=
  officerOrMemberOfForce

/-- **Air Force aerodromes are outside the Act; its personnel carry it everywhere.** -/
theorem asExtent_rules :
    asIsAerodrome true false false = true ∧ asIsAerodrome true true false = false ∧
    asIsAerodrome true false true = false ∧
    asAppliesToPerson true false = true ∧ asAppliesToPerson true true = true ∧
    asAppliesToPerson false true = false := by
  decide +kernel

def asDefinitionsText : StatutoryText :=
  { act := "Airports Security Force Act, 1975 (LXXVII of 1975)"
    citation := "s. 2(i), (k) and (l)"
    pdfFile := asPdf
    pdfPage := 4
    verbatim := "Director General means the Commander incharge of the Force; | “member” means a person, other than an officer, who is appointed to the Force and has signed an affirmation in the form set out in the First Schedule; (1) “officer” means a person who is so appointed to the Force and has signed an affirmation in the form set out in the First Schedule;" }

/-- The two statuses in the Force. `"member"` is defined to exclude an officer, so the
two never overlap. -/
inductive AsStatus where
  | officer
  | member
  deriving DecidableEq, Repr

/-- A person holds a status only if appointed to the Force and having signed the First
Schedule affirmation (s. 2(k)-(l)). -/
def asStatus (appointed signedAffirmation appointedAsOfficer : Bool) : Option AsStatus :=
  if appointed && signedAffirmation then
    some (if appointedAsOfficer then .officer else .member)
  else none

/-- **No status without the signed affirmation.** -/
theorem asStatus_requires_affirmation :
    asStatus true true true = some .officer ∧ asStatus true true false = some .member ∧
    asStatus true false true = none ∧ asStatus false true false = none := by
  decide +kernel

def asPowersText : StatutoryText :=
  { act := "Airports Security Force Act, 1975 (LXXVII of 1975)"
    citation := "s. 6(1)(g), s. 6(1A) and s. 6(2)"
    pdfFile := asPdf
    pdfPage := 7
    verbatim := "(g) search and arrest without warrant any person who he suspects of endangering, or attempting to endanger, or having endangered, the safety of an aerodrome or airport or an aircraft or a civil aviation installation and may use such force as may be necessary in the discharge of his duties aforesaid | The Director General may, with the previous approval of the Federal Government, call for military assistance in connection with post-landing and anti-hijacking operations at an airport or aerodrome; and, when he does so, all officers and members and all civil agencies operating at the airport or aerodrome shall function in accordance with the directions of the military authority rendering such assistance. | (2) An officer, for the purpose of this Act, shall exercise, within the areas in which this Act applies, all the powers conferred on an officer-in-charge of a police station under the Police Order, 2002 (Chief Executive’s Order No. 22 of 2002), and the Code of Criminal Procedure, 1898 Act (V of 1898)." }

/-- Search and arrest without warrant (s. 6(1)(g)) is open to `"an officer or member"`
alike, on suspicion that the person is endangering, attempting to endanger, or has
endangered the safety of an aerodrome, airport, aircraft or civil aviation
installation. -/
def asMayArrestWithoutWarrant (_status : AsStatus) (suspectsEndangeringSafety : Bool) : Bool :=
  suspectsEndangeringSafety

/-- The powers of an officer-in-charge of a police station (s. 6(2)) belong to `"an
officer"` only, and only `"within the areas in which this Act applies"`. -/
def asStationHousePowers (status : AsStatus) (withinAreaOfAct : Bool) : Bool :=
  decide (status = .officer) && withinAreaOfAct

/-- Military assistance (s. 6(1A)) may be called for by the Director General only with
the previous approval of the Federal Government, and only in connection with
post-landing and anti-hijacking operations. -/
def asMayCallMilitaryAssistance (previousFederalApproval postLandingOrAntiHijacking : Bool) :
    Bool :=
  previousFederalApproval && postLandingOrAntiHijacking

/-- **Members may arrest but only officers hold station-house powers.** -/
theorem asPowers_by_status :
    asMayArrestWithoutWarrant .member true = true ∧
    asMayArrestWithoutWarrant .officer true = true ∧
    asMayArrestWithoutWarrant .officer false = false ∧
    asStationHousePowers .officer true = true ∧
    asStationHousePowers .member true = false ∧
    asStationHousePowers .officer false = false ∧
    asMayCallMilitaryAssistance true true = true ∧
    asMayCallMilitaryAssistance false true = false ∧
    asMayCallMilitaryAssistance true false = false := by
  decide +kernel

def asArmyActText : StatutoryText :=
  { act := "Airports Security Force Act, 1975 (LXXVII of 1975)"
    citation := "ss. 7A(1)-(2) and (4), 7B, 7C and 7D"
    pdfFile := asPdf
    pdfPage := 8
    verbatim := "(1) Every officer and member of the Force shall, unless he is already so subject, be subject to the Pakistan Army Act, 1952 (XXXIX of 1952) hereafter in this Chapter referred to as the Act. (2) The Director General shall, in respect of all officers and members of the Force, have all the powers conferred by or under the Act on an officer empowered to convene a general court martial. | (4) Notwithstanding anything contained in any other law for the time being in force, except the authorities specified in sub-sections (1) and (2) of section 7F, no other authority, tribunal or court shall have jurisdiction to vary, modify; alter, annual, set aside, revise or review any order passed by any officer of the Force, authorised under the Pakistan Army Act, 1952 (XXXIX of 1952). | An officer or member of the Force who is sentenced to imprisonment for a term which is not less than ninety days shall be deemed to have been dismissed from the Force. 7C. Suspension. Any officer shall be competent to suspend in the prescribed manner a member of the Force working under him for any mis-conduct, remissness or negligence in the discharge of his duties. 7D. Place of imprisonment. If a member of the Force sentenced under the Act to imprisonment for a term shorter than ninety days is also dismissed from service, he shall be imprisoned in the nearest prison or such other prison as the Federal Government may, by general or special order, direct; but if he is not so dismissed, he may be confined in a quarter guard or such other place as the Director General may consider suitable." }

/-- Every officer and member is subject to the Pakistan Army Act, 1952 (s. 7A(1)),
whether by this section or because `"already so subject"`. -/
def asSubjectToArmyAct (_status : AsStatus) (_alreadySubject : Bool) : Bool := true

/-- Section 7B: `"An officer or member of the Force"` sentenced to imprisonment `"for a
term which is not less than ninety days"` is deemed to have been dismissed from the Force. -/
def asDeemedDismissed (_status : AsStatus) (sentenceDays : Nat) : Bool :=
  decide (90 ≤ sentenceDays)

/-- Where a sentenced member is held under s. 7D. -/
inductive AsPlaceOfConfinement where
  | prison
  | quarterGuardOrOtherSuitablePlace
  deriving DecidableEq, Repr

/-- Section 7D, which applies expressly to `"a member of the Force"` (excluding officers
under s. 2(k)-(l)) sentenced under the Army Act to a term `"shorter than ninety days"`:
prison if he is also dismissed; if not, he `"may be confined in a quarter guard"` or
other place the Director General considers suitable. Unlike s. 7B (which covers `"an
officer or member"`), s. 7D does not apply to officers (`none`), and is also silent on
terms of ninety days or more (`none`), for which s. 7B supplies deemed dismissal without
naming a place of imprisonment. -/
def asPlaceOfConfinement (status : AsStatus) (sentenceDays : Nat) (alsoDismissed : Bool) :
    Option AsPlaceOfConfinement :=
  match status with
  | .officer => none
  | .member =>
    if sentenceDays < 90 then
      some (if alsoDismissed then .prison else .quarterGuardOrOtherSuitablePlace)
    else none

/-- **Ninety-day line and officer/member distinction:** s. 7B covers both officers and
members at ninety days or more, while s. 7D covers only members sentenced to fewer than
ninety days (so an officer's 89-day sentence is not assigned to s. 7D). -/
theorem asNinetyDay_boundary :
    asDeemedDismissed .member 89 = false ∧ asDeemedDismissed .member 90 = true ∧
    asDeemedDismissed .officer 89 = false ∧ asDeemedDismissed .officer 90 = true ∧
    asPlaceOfConfinement .member 89 true = some .prison ∧
    asPlaceOfConfinement .member 89 false = some .quarterGuardOrOtherSuitablePlace ∧
    asPlaceOfConfinement .member 90 true = none ∧
    asPlaceOfConfinement .officer 89 true = none ∧
    asPlaceOfConfinement .officer 89 false = none := by
  decide +kernel

/-- **Sections 7B and 7D partition a member's sentences with no gap or overlap, while
s. 7D never applies to officers:** for a member (`AsStatus.member`), a term is a deemed
dismissal under s. 7B exactly when s. 7D does not govern confinement; for an officer,
s. 7D is inapplicable (`none`) regardless of sentence length. -/
theorem asSentence_partition (days : Nat) (dismissed : Bool) :
    (asDeemedDismissed .member days = true ↔
      asPlaceOfConfinement .member days dismissed = none) ∧
    asPlaceOfConfinement .officer days dismissed = none := by
  refine ⟨?_, rfl⟩
  show decide (90 ≤ days) = true ↔
    (if days < 90 then
      some (if dismissed then AsPlaceOfConfinement.prison
            else AsPlaceOfConfinement.quarterGuardOrOtherSuitablePlace)
     else none) = none
  by_cases h : days < 90
  · rw [if_pos h, decide_eq_false (Nat.not_le_of_gt h)]
    exact ⟨fun hf => Bool.noConfusion hf, fun hs => Option.noConfusion hs⟩
  · rw [if_neg h, decide_eq_true (Nat.le_of_not_lt h)]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Suspension (s. 7C): by `"any officer"`, of `"a member of the Force working under
him"`, for misconduct, remissness or negligence. An officer cannot be suspended under
this section. -/
def asMaySuspend (suspender target : AsStatus) (targetWorksUnderSuspender
    misconductRemissnessOrNegligence : Bool) : Bool :=
  decide (suspender = .officer) && decide (target = .member) && targetWorksUnderSuspender &&
    misconductRemissnessOrNegligence

/-- **Only officers suspend, and only members under them.** -/
theorem asMaySuspend_cases :
    asMaySuspend .officer .member true true = true ∧
    asMaySuspend .member .member true true = false ∧
    asMaySuspend .officer .officer true true = false ∧
    asMaySuspend .officer .member false true = false ∧
    asMaySuspend .officer .member true false = false ∧
    asSubjectToArmyAct .member false = true := by
  decide +kernel

def asAppealText : StatutoryText :=
  { act := "Airports Security Force Act, 1975 (LXXVII of 1975)"
    citation := "ss. 7F and 7G(1)-(2) with footnote 1"
    pdfFile := asPdf
    pdfPage := 9
    verbatim := "(1) In all cases decided by the Director, a Chief Security Officer or any other officer, a person aggrieved may, within thirty days of the order, appeal to the officer higher than the one awarding the punishment. (2) A person aggrieved by an order of the Director General awarding any punishment may, within thirty days of the order, apply to the Federal Government for revision. | (1) The Federal Government may, by notification in the official Gazette, appoint a Deputy Director-General (Coordination) and such number of Directors, Deputy Directors, Assistant Directors and Deputy Assistant Directors as it may think fit. (2) The Director General may appoint, within the cadre strength sanctioned by the Federal Government, such number of Inspectors, Sub-Inspectors, Assistant Sub-Inspectors, Sergeants and Corporals as he may consider necessary for the efficient performance of the functions of the Force. | Subs by Act No XXV of 2012, SS.2.4.5." }

/-- The two remedies of s. 7F. -/
inductive AsRemedy where
  | appealToHigherOfficer
  | revisionByFederalGovernment
  deriving DecidableEq, Repr

/-- Remedy by the author of the order (s. 7F): against an order of the Director General
awarding a punishment (s. 7F(2)), revision by the Federal Government; against an order of
a Director, a Chief Security Officer or any other officer (s. 7F(1)), appeal `"to the
officer higher than the one awarding the punishment"`.
**Confirmed PDF anomaly:** s. 7F(1) prints `"the 1[Director]"` carrying the Act No. XXV
of 2012 substitution footnote, whereas Act No. XXV of 2012 elsewhere (ss. 6(1)(f), 6(1A),
7A(2), 7D, 7F(2), 7G(2)) substituted `"Director General"`. Because s. 7F(2) separately
governs orders of the Director General by revision to the Federal Government, the model
routes Director General orders to `.revisionByFederalGovernment` and all other officers'
orders to `.appealToHigherOfficer`. -/
def asRemedy (orderByDirectorGeneral : Bool) : AsRemedy :=
  if orderByDirectorGeneral then .revisionByFederalGovernment else .appealToHigherOfficer

/-- Both remedies must be sought `"within thirty days of the order"`. On the face of
s. 7A(4) no other statutory authority, tribunal or court may vary or review the order
(subject to constitutional writ jurisdiction under Article 199 of the 1973 Constitution),
and the Act mentions no extension of time. -/
def asRemedyTimely (orderDay filedDay : Nat) : Bool :=
  withinWindow orderDay filedDay 30

/-- Statutory ouster on the face of s. 7A(4): `"except the authorities specified in
sub-sections (1) and (2) of section 7F, no other authority, tribunal or court shall have
jurisdiction"` to vary, modify, alter, annul, set aside, revise or review an order passed
by an officer of the Force under the Army Act. As a sub-constitutional statutory ouster,
this clause remains subject to the High Courts' constitutional writ jurisdiction under
Article 199 of the Constitution of the Islamic Republic of Pakistan, 1973 (subject to
Article 199(3) where applicable). -/
def asForumHasJurisdiction (isSection7FAuthority : Bool) : Bool := isSection7FAuthority

/-- **One thirty-day clock for both remedies; statutory ouster of other forums on the
face of s. 7A(4) (subject to Article 199 constitutional writ jurisdiction).** -/
theorem asRemedy_rules :
    asRemedy true = .revisionByFederalGovernment ∧
    asRemedy false = .appealToHigherOfficer ∧
    asRemedyTimely 50 80 = true ∧ asRemedyTimely 50 81 = false ∧
    asRemedyTimely 50 49 = false ∧
    asForumHasJurisdiction false = false := by
  decide +kernel

/-- The ranks named in s. 7G. -/
inductive AsRank where
  | deputyDirectorGeneralCoordination
  | director
  | deputyDirector
  | assistantDirector
  | deputyAssistantDirector
  | inspector
  | subInspector
  | assistantSubInspector
  | sergeant
  | corporal
  deriving DecidableEq, Repr

/-- All ranks of s. 7G in printed order. -/
def asRanks : List AsRank :=
  [.deputyDirectorGeneralCoordination, .director, .deputyDirector, .assistantDirector,
   .deputyAssistantDirector, .inspector, .subInspector, .assistantSubInspector, .sergeant,
   .corporal]

/-- Who appoints to a rank. -/
inductive AsAppointer where
  | federalGovernment
  | directorGeneral
  deriving DecidableEq, Repr

/-- Section 7G: the Federal Government appoints the Deputy Director-General
(Coordination), Directors, Deputy Directors, Assistant Directors and Deputy Assistant
Directors; the Director General appoints Inspectors, Sub-Inspectors, Assistant
Sub-Inspectors, Sergeants and Corporals. -/
def asAppointer : AsRank → AsAppointer
  | .deputyDirectorGeneralCoordination | .director | .deputyDirector | .assistantDirector
  | .deputyAssistantDirector => .federalGovernment
  | _ => .directorGeneral

/-- The Director General's appointments must stay `"within the cadre strength sanctioned
by the Federal Government"`. -/
def asDgAppointmentOk (rank : AsRank) (inPost sanctionedStrength : Nat) : Bool :=
  decide (asAppointer rank = .directorGeneral) && decide (inPost < sanctionedStrength)

/-- **Five ranks each:** the ten ranks divide evenly between the two appointing
authorities, and the Director General cannot appoint past the sanctioned strength or to a
Federal Government rank. -/
theorem asAppointments_shape :
    asRanks.length = 10 ∧
    (asRanks.filter (fun r => asAppointer r = .federalGovernment)).length = 5 ∧
    (asRanks.filter (fun r => asAppointer r = .directorGeneral)).length = 5 ∧
    asDgAppointmentOk .inspector 9 10 = true ∧
    asDgAppointmentOk .inspector 10 10 = false ∧
    asDgAppointmentOk .director 0 10 = false := by
  decide +kernel

def asDelegationText : StatutoryText :=
  { act := "Airports Security Force Act, 1975 (LXXVII of 1975)"
    citation := "ss. 8, 9 and 10"
    pdfFile := asPdf
    pdfPage := 10
    verbatim := "No suit, prosecution or other legal proceeding shall lie against any person for anything which is in good faith done, or intended to be done, under this Act or the rules or regulations. 9. Delegation of powers by the Federal Government. The Federal Government may, by notification in the official Gazette, delegate all or any of its powers under this Act, except those under section 11, to the Director General or such officer as it may deem fit. 10. Delegation of powers by the Director-General. The Director General may, by notification in the official Gazette and with the prior approval in writing of the Federal Government, delegate all or any of his powers under the rules for the efficient functioning of the Force to any officer or authority subordinate to him." }

/-- Indemnity (s. 8): for anything `"in good faith done, or intended to be done"` under
the Act, rules or regulations. -/
def asProceedingsBarred (doneOrIntendedUnderAct goodFaith : Bool) : Bool :=
  doneOrIntendedUnderAct && goodFaith

/-- The Federal Government may delegate any of its powers under the Act `"except those
under section 11"` (the rule-making power) (s. 9). -/
def asFederalPowerDelegable (sectionOfPower : Nat) : Bool := decide (sectionOfPower ≠ 11)

/-- The Director General may delegate his powers under the rules only by Gazette
notification and with the prior written approval of the Federal Government (s. 10). -/
def asDgDelegationValid (gazetteNotification priorWrittenFederalApproval : Bool) : Bool :=
  gazetteNotification && priorWrittenFederalApproval

/-- **Rule-making cannot be delegated; the Director General delegates only with prior
written approval.** -/
theorem asDelegation_rules :
    asFederalPowerDelegable 11 = false ∧ asFederalPowerDelegable 7 = true ∧
    asDgDelegationValid true true = true ∧ asDgDelegationValid true false = false ∧
    asDgDelegationValid false true = false ∧
    asProceedingsBarred true false = false ∧ asProceedingsBarred true true = true := by
  decide +kernel

/-! ## 7. Maritime Security Agency Act, 1994 (X of 1994) -/

def msZonesText : StatutoryText :=
  { act := "Maritime Security Agency Act, 1994 (X of 1994)"
    citation := "s. 1(2) and s. 2(1)(f)"
    pdfFile := msPdf
    pdfPage := 3
    verbatim := "(2) It applies to all officers and members of the Pakistan staff of the Pakistan Maritime Security Agency wherever they may be. | (f) “Maritime Zones” means the territorial waters, the Contiguous Zone, Continental Shelf, Exclusive Economic Zone of Pakistan or any other zone or area declared as such by the Federal Government" }

/-- The four zones named in the definition of `"Maritime Zones"`, before the residual
`"any other zone or area declared as such by the Federal Government"`. -/
inductive MsZone where
  | territorialWaters
  | contiguousZone
  | continentalShelf
  | exclusiveEconomicZone
  deriving DecidableEq, Repr

/-- The named zones in printed order. -/
def msNamedZones : List MsZone :=
  [.territorialWaters, .contiguousZone, .continentalShelf, .exclusiveEconomicZone]

/-- Whether waters are within the `"Maritime Zones"`: one of the four named zones, or an
area declared as such by the Federal Government. -/
def msWithinMaritimeZones (namedZone : Option MsZone) (declaredByFederalGovernment : Bool) :
    Bool :=
  namedZone.isSome || declaredByFederalGovernment

/-- **Four named zones plus a declared residue.** -/
theorem msZones_shape :
    msNamedZones.length = 4 ∧
    msWithinMaritimeZones (some .exclusiveEconomicZone) false = true ∧
    msWithinMaritimeZones none true = true ∧
    msWithinMaritimeZones none false = false := by
  decide +kernel

def msDefinitionLetteringText : StatutoryText :=
  { act := "Maritime Security Agency Act, 1994 (X of 1994)"
    citation := "s. 2(1), clauses printed after (g), and s. 2(2)"
    pdfFile := msPdf
    pdfPage := 4
    verbatim := "(h) “officer” means a person appointed in a pay scale as an officer of the Agency, but does not include a member of the staff; (f) “prescribed” means prescribed by rules made under this Act; (j) “regulations” means regulations made under this Act ; (k) “rules” means rules made under this Act | (2) All words and expressions used but not defined in this Act shall, unless the context otherwise requires, have the same meanings as assigned to them in the Pakistan Navy Ordinance, 1961 (XXXV of 1961)." }

/-- The clause letters of s. 2(1) as printed across pages 3 and 4. -/
def msDefinitionLettersPrinted : List String :=
  ["a", "b", "c", "d", "e", "f", "g", "h", "f", "j", "k", "l"]

/-- **Drafting anomaly:** twelve definition clauses are printed, but the ninth
(`"prescribed"`) is lettered `(f)` a second time and no clause is lettered `(i)`. -/
theorem msDefinitionLettering_anomaly :
    msDefinitionLettersPrinted.length = 12 ∧
    (msDefinitionLettersPrinted.filter (fun s => s = "f")).length = 2 ∧
    msDefinitionLettersPrinted.contains "i" = false := by
  decide +kernel

def msConstitutionText : StatutoryText :=
  { act := "Maritime Security Agency Act, 1994 (X of 1994)"
    citation := "s. 3(2) and s. 4"
    pdfFile := msPdf
    pdfPage := 4
    verbatim := "(2) The Agency shall consist of a Director-General to be appointed by the Prime Minister from amongst the officers of Pakistan Navy who shall not be below the rank of Commodore and such other officers and members of the staff as may be appointed by the secretary of the division concerned, from time to time, including- | (b) Director (Operation); (c) Director (Administration) ; (d) Director (Technical) ; (e) Director (Budget and Accounts) ; and (f) Director (Legal Affairs). | the command and administration of the Agency shall vest in, and be exercised by, the Director-General as its chief executive" }

/-- Eligibility to be Director-General (s. 3(2)): appointed by the Prime Minister `"from
amongst the officers of Pakistan Navy who shall not be below the rank of Commodore"`. -/
def msDirectorGeneralEligible (appointedByPrimeMinister navyOfficer notBelowCommodore : Bool) :
    Bool :=
  appointedByPrimeMinister && navyOfficer && notBelowCommodore

/-- The posts s. 3(2) names besides the Director-General: a Deputy Director-General and
five Directors (Operation, Administration, Technical, Budget and Accounts, Legal
Affairs). -/
def msNamedPosts : Nat := 1 + 5

/-- **Commodore floor; six named posts under the Director-General.** -/
theorem msConstitution_rules :
    msDirectorGeneralEligible true true true = true ∧
    msDirectorGeneralEligible true true false = false ∧
    msDirectorGeneralEligible true false true = false ∧
    msDirectorGeneralEligible false true true = false ∧
    msNamedPosts = 6 := by
  decide +kernel

def msServiceText : StatutoryText :=
  { act := "Maritime Security Agency Act, 1994 (X of 1994)"
    citation := "ss. 7, 8 and 9(1)-(2)"
    pdfFile := msPdf
    pdfPage := 5
    verbatim := "Every officer and member of the staff shall be liable to serve in the Agency within and outside Pakistan, until he reaches the age of superannuation or his services are terminated by the competent authority in accordance with this Act or the rules made thereunder, or on reversion to his original service or office being a transferee to the Agency on deputation or on secondment. | No member of the Agency shall- (a) resign from his service during the term of his appointment; or (b) withdraw himself from all or any of the duties of his appointment. | (1) Subject to the provisions of this Act, every officer and member of the staff shall, whether appointed through initial recruitment or otherwise, unless he is already so subject, be subject to the Pakistan Navy Ordinance, 1961 (XXXV of 1961), hereinafter referred to as the said Ordinance. (2) Notwithstanding anything contained in sub-section (1), a civil servant transferred to the Agency on deputation or a person subject to the Pakistan Army Act, 1952 (XXXIX of 1952), or the Pakistan Air Force Act, 1953 (XXXV of 1953), on secondment to the Agency, not otherwise subject to this Act, shall be so subject to this Act and the said Ordinance to the extent and under such conditions as the Federal Government may direct" }

/-- Section 8: no resignation during the term of appointment and no withdrawal from
duty. -/
def msMayResign (duringTermOfAppointment : Bool) : Bool := !duringTermOfAppointment

/-- How a person came to serve in the Agency. -/
inductive MsPersonnel where
  | officerOrMemberOfStaff
  | civilServantOnDeputation
  | armyOrAirForceSecondee
  deriving DecidableEq, Repr

/-- Subjection to the Pakistan Navy Ordinance, 1961 (s. 9). Officers and members of the
staff are subject to it outright. A civil servant on deputation, or a person subject to
the Army Act or the Air Force Act on secondment, is subject only `"to the extent and
under such conditions as the Federal Government may direct"`, except that the proviso
makes him subject in any of its five listed cases (seducing from duty; offences relating
to defence works or Agency property; Official Secrets offences relating to the Agency;
offences on Agency vessels, aircraft or property; embarking as a passenger on them). -/
def msSubjectToNavyOrdinance (p : MsPersonnel) (federalDirectionCovers provisoCase : Bool) :
    Bool :=
  match p with
  | .officerOrMemberOfStaff => true
  | _ => federalDirectionCovers || provisoCase

/-- **Staff are always subject; deputationists and secondees only by direction or in a
proviso case; and no one may resign mid-term.** -/
theorem msService_rules :
    msSubjectToNavyOrdinance .officerOrMemberOfStaff false false = true ∧
    msSubjectToNavyOrdinance .civilServantOnDeputation false false = false ∧
    msSubjectToNavyOrdinance .civilServantOnDeputation false true = true ∧
    msSubjectToNavyOrdinance .armyOrAirForceSecondee true false = true ∧
    msSubjectToNavyOrdinance .armyOrAirForceSecondee false false = false ∧
    msMayResign true = false := by
  decide +kernel

/-- The number of the Pakistan Navy Ordinance, 1961 as cited in this Act (ss. 2(2) and
9(1)): XXXV of 1961. -/
def msNavyOrdinanceNumberCited : Nat := 35

/-- The number of the same Ordinance as cited in s. 4(3) of the Anti-Narcotics Force Act
(`anConstitutionText`): XXXVI of 1961. -/
def anNavyOrdinanceNumberCited : Nat := 36

/-- The number of the Pakistan Air Force Act, 1953 as cited in s. 9(2) of this Act:
XXXV of 1953. -/
def msAirForceActNumberCited : Nat := 35

/-- The number of the same Act as cited in s. 4(3) of the Anti-Narcotics Force Act:
VI of 1953. -/
def anAirForceActNumberCited : Nat := 6

/-- **Cross-statute citation anomaly:** the two official PDFs cite the Navy Ordinance and
the Air Force Act under different numbers. The model records both as printed and does
not choose between them. -/
theorem msCitationNumbers_disagree :
    msNavyOrdinanceNumberCited ≠ anNavyOrdinanceNumberCited ∧
    msAirForceActNumberCited ≠ anAirForceActNumberCited := by
  decide

def msFunctionsText : StatutoryText :=
  { act := "Maritime Security Agency Act, 1994 (X of 1994)"
    citation := "s. 10(1) and s. 10(2)(a)-(d)"
    pdfFile := msPdf
    pdfPage := 6
    verbatim := "(1) The Agency shall be responsible for the regulation and protection of the maritime interests of Pakistan and to assert and enforce national jurisdiction and sovereignty in the Maritime Zones. (2) Without prejudice to the generality of the provisions of sub-section (1), the functions of the Agency shall be to- (a) prevent unauthorised exploitation of any economic resources by any person, agency, vessel or device within the Maritime Zones ; (b) protect Pakistani fishing vessels and crew against any threat, instructions or interference within the Maritime Zones; (c) enforce the national and international laws, agreements and conventions on and under the water in the Maritime Zones ; (d) assist and coordinate search and rescue for the vessels, property and lives in distress and render such assistance which may be necessary in any emergency in the Maritime Zones and on high seas" }

def msOfficerFunctionsText : StatutoryText :=
  { act := "Maritime Security Agency Act, 1994 (X of 1994)"
    citation := "s. 10(2)(k)-(l) and ss. 11(1), 12 and 13"
    pdfFile := msPdf
    pdfPage := 7
    verbatim := "(k) provide an effective secondary maritime force for deployment in any emergency, war or conflict; and (l) perform such other functions as may be assigned to it by the Federal Government, from time to time, to protect maritime interests of Pakistan. | (1) In addition to the powers and functions as officers of the Agency, such officers may perform functions of- (i) Officers of customs as may be entrusted to them and exercise such powers under the Customs Act, 1969 (IV of 1969), as may be delegated to them under section 6 of that Act ; and (ii) Fishery Officers as may be entrusted to them under the Exclusive Fishery Zone (Regulation of Fishing) Act, 1975 (XXXII of 1975), and exercise such powers under the said Act as may be delegated to them under section 14 thereof. (iii) Police Officer, and exercise all the powers conferred on an officer in charge of a Police Station under the Police Act, 1861 (V of 1861) and under the Code of Criminal Procedure, 1898 (Act V of 1898). | In exercise of the powers and performance of their functions under this Act, the officers and members of the staff may make inquiries, examinations, inspections, investigation, searches, seizures, and arrests for prevention, detection and suppression of contravention of any law for the time being in force within the Maritime Zones and for that purpose, the officers and members of the staff may board any vessel except ships, vessels or crafts of Pakistan Armed Forces. | No suit, prosecution or other legal proceedings shall lie against any person for anything which is in good faith done or intended to be done under this Act or any rules or regulations made thereunder." }

/-- Number of functions, (a) to (l), listed in s. 10(2). -/
def msListedFunctions : Nat := 12

/-- Territorial classes among the twelve functions listed in s. 10(2):
- `maritimeZoneFunction`: clauses (a)-(c) and (e)-(j), tied to the Maritime Zones (clause
  (e) also naming ports, harbours, coastal areas and estuaries);
- `searchAndRescue`: clause (d), `"in the Maritime Zones and on high seas"`;
- `emergencyWarOrConflictDeployment`: clause (k), secondary maritime force deployment in
  any emergency, war or conflict (not confined to the Maritime Zones);
- `assignedMaritimeInterestFunction`: clause (l), other functions assigned by the Federal
  Government to protect maritime interests of Pakistan (not confined to the Maritime Zones). -/
inductive MsFunctionKind where
  | maritimeZoneFunction
  | searchAndRescue
  | emergencyWarOrConflictDeployment
  | assignedMaritimeInterestFunction
  deriving DecidableEq, Repr

/-- Where the Agency's s. 10(2) functions are exercisable. Clauses (a)-(c) and (e)-(j)
are tied to the Maritime Zones; clause (d) extends `"in the Maritime Zones and on high
seas"`; clauses (k) (deployment in any emergency, war or conflict) and (l) (other
functions assigned by the Federal Government to protect maritime interests of Pakistan)
are not limited to the Maritime Zones, consistent with s. 1(2) (application `"wherever
they may be"`) and s. 7 (liability to serve `"within and outside Pakistan"`). -/
def msFunctionExercisable (withinMaritimeZones onHighSeas : Bool)
    (fn : MsFunctionKind) : Bool :=
  match fn with
  | .maritimeZoneFunction => withinMaritimeZones
  | .searchAndRescue => withinMaritimeZones || onHighSeas
  | .emergencyWarOrConflictDeployment => true
  | .assignedMaritimeInterestFunction => true

/-- Boarding and search under s. 12: by officers and members of the staff, for the
prevention, detection and suppression of contraventions `"within the Maritime Zones"`,
and never of ships, vessels or craft of the Pakistan Armed Forces. -/
def msMayBoard (withinMaritimeZones vesselOfPakistanArmedForces : Bool) : Bool :=
  withinMaritimeZones && !vesselOfPakistanArmedForces

/-- The additional capacities of s. 11(1). -/
inductive MsCapacity where
  | customsOfficer
  | fisheryOfficer
  | policeOfficer
  deriving DecidableEq, Repr

/-- Section 11(1) speaks of `"officers of the Agency"`, not members of the staff. Customs
and fishery functions are exercisable only `"as may be entrusted"` and with powers
`"delegated"` under the parent Acts; the police capacity, with the powers of an officer
in charge of a Police Station, is conferred by the section itself. -/
def msOfficerCapacity (isOfficer : Bool) (c : MsCapacity) (entrustedAndDelegated : Bool) : Bool :=
  isOfficer &&
    (match c with
     | .policeOfficer => true
     | _ => entrustedAndDelegated)

/-- **Territorial reach of functions and boarding:** clauses (a)-(c)/(e)-(j) run in the
Maritime Zones; search and rescue (d) also runs on the high seas; emergency/war/conflict
deployment (k) and assigned maritime-interest functions (l) are exercisable outside the
Maritime Zones as well; s. 12 boarding is confined to the Maritime Zones and never
reaches Pakistan Armed Forces vessels. -/
theorem msJurisdiction_rules :
    msListedFunctions = 12 ∧
    msFunctionExercisable true false .maritimeZoneFunction = true ∧
    msFunctionExercisable false true .maritimeZoneFunction = false ∧
    msFunctionExercisable false true .searchAndRescue = true ∧
    msFunctionExercisable false false .searchAndRescue = false ∧
    (∀ z h, msFunctionExercisable z h .emergencyWarOrConflictDeployment = true) ∧
    (∀ z h, msFunctionExercisable z h .assignedMaritimeInterestFunction = true) ∧
    msMayBoard true false = true ∧ msMayBoard true true = false ∧
    msMayBoard false false = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

/-- **Police powers by statute, customs and fishery powers by delegation, and none of
them for a member of the staff.** -/
theorem msOfficerCapacity_rules :
    msOfficerCapacity true .policeOfficer false = true ∧
    msOfficerCapacity true .customsOfficer false = false ∧
    msOfficerCapacity true .customsOfficer true = true ∧
    msOfficerCapacity true .fisheryOfficer false = false ∧
    msOfficerCapacity true .fisheryOfficer true = true ∧
    (∀ c d, msOfficerCapacity false c d = false) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro c d
  rfl

/-- Indemnity (s. 13): for anything `"in good faith done or intended to be done"` under
the Act, rules or regulations. -/
def msProceedingsBarred (doneOrIntendedUnderAct goodFaith : Bool) : Bool :=
  doneOrIntendedUnderAct && goodFaith

/-- **Good faith is a condition of the indemnity.** -/
theorem msIndemnity_cases :
    msProceedingsBarred true true = true ∧ msProceedingsBarred true false = false := by
  decide +kernel

def msCourtOfAppealText : StatutoryText :=
  { act := "Maritime Security Agency Act, 1994 (X of 1994)"
    citation := "s. 15(1)-(4) and (6)"
    pdfFile := msPdf
    pdfPage := 8
    verbatim := "(1) There shall be a Court of Appeal which shall hear appeals against the findings and sentence of court martial- (a) in offences punishable under hudood laws ; (b) in which an officer or member of the staff is sentenced to death or imprisonment for a term exceeding three months ; (c) in a case in which an officer or member of the staff is dismissed from service ; and (d) in such other cases as may be referred to it by the Director-General. | (2) Subject to the provisions of sub-section (1), an aggrieved person may, within thirty days of the promulgation of the sentence, file an appeal before the Court of Appeal. (3) The Court of Appeal shall be appointed by the Director General and shall consist of officers of suitable ranks and qualifications who are eligible to serve on a court martial. | Provided that no order under this sub-section shall be made to the prejudice of the accused or any other person unless he has been afforded an opportunity of being heard either personally or by his defending officer or his counsel. | (6) Subject to the provisions of sections 16 and 17 the decision of the Court of Appeal shall be final and shall not be called in question before any court or other authority." }

/-- Whether a court-martial case is one the Court of Appeal hears (s. 15(1)): an offence
punishable under hudood laws; a sentence of death, or of imprisonment `"for a term
exceeding three months"`; dismissal from service; or a reference by the
Director-General. To avoid assuming a fixed number of days per month while capturing
sub-month excesses (such as a three-month-and-ten-day / 100-day sentence), the prison
term is represented as whole months plus additional days `(imprisonmentMonths,
extraDays)`: the term exceeds three months when `3 < imprisonmentMonths` or when
`imprisonmentMonths = 3 ∧ 0 < extraDays`. -/
def msAppealable (hudoodOffence sentencedToDeath : Bool) (imprisonmentMonths extraDays : Nat)
    (dismissed referredByDirectorGeneral : Bool) : Bool :=
  hudoodOffence || sentencedToDeath ||
    decide (3 < imprisonmentMonths) ||
    (decide (imprisonmentMonths = 3) && decide (0 < extraDays)) ||
    dismissed || referredByDirectorGeneral

/-- The appeal must be filed `"within thirty days of the promulgation of the
sentence"`. -/
def msAppealTimely (promulgationDay appealDay : Nat) : Bool :=
  withinWindow promulgationDay appealDay 30

/-- An order to the prejudice of the accused or any other person requires that he was
heard, personally or by his defending officer or counsel (proviso to s. 15(4)). -/
def msAppellateOrderValid (prejudicial heard : Bool) : Bool := !prejudicial || heard

/-- **`"Exceeding three months"` is a strict threshold, including sub-month excesses:**
an exact three-month sentence `(3, 0)` carries no appeal as of right, while three months
and one day `(3, 1)`, three months and ten days `(3, 10)`, or four months `(4, 0)` each
do; dismissal, death, a hudood offence or a reference each suffices alone. -/
theorem msAppealable_boundary :
    msAppealable false false 3 0 false false = false ∧
    msAppealable false false 3 1 false false = true ∧
    msAppealable false false 3 10 false false = true ∧
    msAppealable false false 4 0 false false = true ∧
    msAppealable true false 0 0 false false = true ∧
    msAppealable false true 0 0 false false = true ∧
    msAppealable false false 0 0 true false = true ∧
    msAppealable false false 0 0 false true = true ∧
    msAppealable false false 0 0 false false = false := by
  decide +kernel

/-- **Thirty days from promulgation, and no prejudicial order unheard.** -/
theorem msAppeal_procedure :
    msAppealTimely 12 42 = true ∧ msAppealTimely 12 43 = false ∧
    msAppealTimely 12 11 = false ∧
    msAppellateOrderValid true false = false ∧ msAppellateOrderValid true true = true ∧
    msAppellateOrderValid false false = true := by
  decide +kernel

def msQisasRevisionText : StatutoryText :=
  { act := "Maritime Security Agency Act, 1994 (X of 1994)"
    citation := "s. 16(2) with its proviso, and s. 17"
    pdfFile := msPdf
    pdfPage := 9
    verbatim := "(2) Where an offence has been waived or compounded, the Court may, in its discretion having regard to the facts and circumstances of the case acquit or award Ta’zir to the offender according to nature of the offence: Provided that, in a case in which sentence of death or imprisonment for life shall have been passed against an offender convicted for an offence of qatl or jurh, such sentence shall not be commuted without the consent of the heirs of the victim or, as the case may be, of the victim. | may, either on its own accord or on an application made to it, call for the record of any case decided by the court martial or in which no appeal lies and may make such order in the case as it thinks fit." }

/-- Commutation of a sentence of death or imprisonment for life passed for qatl or jurh
needs the consent of the victim's heirs or, as the case may be, of the victim (proviso
to s. 16(2)). Other sentences are not touched by the proviso. -/
def msCommutationAllowed (deathOrLifeForQatlOrJurh consentOfHeirsOrVictim : Bool) : Bool :=
  !deathOrLifeForQatlOrJurh || consentOfHeirsOrVictim

/-- The Prime Minister's revisional power (s. 17) reaches `"any case decided by the court
martial or in which no appeal lies"`, of his own accord or on application. -/
def msRevisable (decidedByCourtMartial noAppealLies : Bool) : Bool :=
  decidedByCourtMartial || noAppealLies

/-- **Consent gate on commutation; revision covers what appeal does not.** -/
theorem msQisas_and_revision :
    msCommutationAllowed true false = false ∧ msCommutationAllowed true true = true ∧
    msCommutationAllowed false false = true ∧
    msRevisable true false = true ∧ msRevisable false true = true ∧
    msRevisable false false = false := by
  decide +kernel

/-- **An exact three-month court-martial sentence, not appealable under s. 15(1), is
still open to revision under s. 17.** -/
theorem msRevision_fills_appeal_gap :
    msAppealable false false 3 0 false false = false ∧ msRevisable true true = true := by
  decide +kernel

def msPortChargesText : StatutoryText :=
  { act := "Maritime Security Agency Act, 1994 (X of 1994)"
    citation := "s. 20"
    pdfFile := msPdf
    pdfPage := 10
    verbatim := "The exemption from the levy of any port tax, toll, rate or other charges in any part of Pakistan, allowed to the vessels, ships and crafts of the Pakistan Navy, shall to the same extent and manner, be admissible to the vessels, ships and crafts of the Agency." }

/-- Agency vessels enjoy exactly the exemption from port charges allowed to vessels of
the Pakistan Navy, `"to the same extent and manner"`. -/
def msVesselExempt (navyVesselWouldBeExempt : Bool) : Bool := navyVesselWouldBeExempt

/-- **Parity with the Navy, neither more nor less.** -/
theorem msVesselExempt_parity (b : Bool) : msVesselExempt b = b := rfl

/-! ## 8. Members of Parliament (Salaries and Allowances) Act, 1974 (XXVII of 1974)

The rupee figures below are those printed in the Act. Sections 14A to 14C make the Act
subject to Federal Government instructions and allow the Finance Committees to revise
salaries and allowances by notification, so the figures in force at a given time may
differ; no notification is modelled. -/

def mpHeaderText : StatutoryText :=
  { act := "Members of Parliament (Salaries and Allowances) Act, 1974 (XXVII of 1974)"
    citation := "title, header date and s. 1"
    pdfFile := mpPdf
    pdfPage := 3
    verbatim := "THE MEMBERS OF PARLIAMENT (SALARIES AND ALLOWANCES) ACT, 1974 | 24th April, 1984 An Act to consolidate and amend the law relating to salaries and allowances of members of Parliament | (1) This Act may be called the Members of Parliament (Salaries and Allowances) Act, 1974. (2) It shall come into force at once." }

/-- The year of the Act in its title and short title. -/
def mpShortTitleYear : Nat := 1974

/-- The year in the date printed under the Act number (`"24th April, 1984"`). -/
def mpHeaderDateYear : Nat := 1984

/-- **Printing anomaly:** the PDF dates an Act of 1974 that `"shall come into force at
once"` to 24 April 1984, ten years after the year in its own short title. -/
theorem mpHeaderDate_anomaly : mpHeaderDateYear = mpShortTitleYear + 10 := rfl

def mpSalaryText : StatutoryText :=
  { act := "Members of Parliament (Salaries and Allowances) Act, 1974 (XXVII of 1974)"
    citation := "s. 2(g) (exclusions), s. 3 and s. 4(1)-(2)"
    pdfFile := mpPdf
    pdfPage := 4
    verbatim := "but does not include the Speaker or Deputy Speaker of the Assembly, the Chairman or Deputy Chairman of the Senate, the Prime Minister, a Federal Minister or a Minister of State | A member shall be entitled to receive a salary at the rate of thirty-six thousand four hundred and twenty-three rupees per mensem: Provided that a person who, by virtue of his holding an office of profit in the service of Pakistan declared by law not to disqualify its holder from being a member, is entitled to receive a salary, the amount of the salary to which he is entitled under this Act shall be only such amount as would not, together with the amount of salary calculated on a monthly basis to which he is entitled by virtue of his holding such an office, exceed five thousand rupees per mensem. | (1) For each day during any period of residence on duty, a member shall be entitled to receive daily allowance at the rate of two thousand rupees and conveyance allowance at the rate of two hundred and fifty rupees. (2) A member who arrives at the place of duty or departs from such place shall be entitled to draw daily allowance and conveyance allowance for the day of arrival or the day of departure, as the case may be: Provided that not more than one daily allowance and one conveyance allowance may, in any case, be claimed in respect of any one day." }

/-- Office-holders whom s. 2(g) takes out of the definition of `"member"`: Speaker,
Deputy Speaker, Chairman, Deputy Chairman, Prime Minister, Federal Minister, Minister of
State. -/
def mpExcludedOffices : Nat := 7

/-- Whether a parliamentarian is a `"member"` for this Act. -/
def mpIsMember (memberOfEitherHouse holdsExcludedOffice : Bool) : Bool :=
  memberOfEitherHouse && !holdsExcludedOffice

/-- Monthly salary printed in s. 3: Rs. 36,423. -/
def mpSalaryRs : Nat := 36423

/-- The combined ceiling in the proviso to s. 3: Rs. 5,000 per mensem. -/
def mpOfficeOfProfitCombinedCapRs : Nat := 5000

/-- Salary payable under the Act. `officeSalaryRs` is `none` for an ordinary member and
`some s` for a member who draws a monthly salary `s` from a non-disqualifying office of
profit. For the latter the proviso allows `"only such amount as would not, together
with"` the office salary, `"exceed five thousand rupees per mensem"`: that is
`5000 - s`, and nothing once `s` reaches Rs. 5,000 (truncated subtraction). -/
def mpSalaryPayable (officeSalaryRs : Option Nat) : Nat :=
  match officeSalaryRs with
  | none => mpSalaryRs
  | some s => mpOfficeOfProfitCombinedCapRs - s

/-- **Salary and the office-of-profit proviso:** Rs. 36,423 for an ordinary member; a
member with a Rs. 2,000 office salary receives Rs. 3,000; at Rs. 5,000 or more he
receives nothing. -/
theorem mpSalaryPayable_cases :
    mpSalaryPayable none = 36423 ∧ mpSalaryPayable (some 2000) = 3000 ∧
    mpSalaryPayable (some 4999) = 1 ∧ mpSalaryPayable (some 5000) = 0 ∧
    mpSalaryPayable (some 60000) = 0 := by
  decide +kernel

/-- **The proviso's ceiling was left far below the salary:** whatever the office salary,
an office-holding member's salary under the Act never exceeds Rs. 5,000, less than a
seventh of the Rs. 36,423 paid to every other member. -/
theorem mpOfficeHolder_salary_le_cap (s : Nat) :
    mpSalaryPayable (some s) ≤ 5000 ∧ 7 * 5000 < mpSalaryRs := by
  refine ⟨?_, by decide⟩
  show 5000 - s ≤ 5000
  induction s with
  | zero => exact Nat.le_refl 5000
  | succ n ih => exact Nat.le_trans (Nat.pred_le (5000 - n)) ih

/-- Daily allowance per day of residence on duty (s. 4(1)). -/
def mpDailyAllowanceRs : Nat := 2000

/-- Conveyance allowance per day of residence on duty (s. 4(1)). -/
def mpConveyanceAllowanceRs : Nat := 250

/-- At most one daily and one conveyance allowance may be claimed for any one day
(proviso to s. 4(2)), although both the day of arrival and the day of departure count. -/
def mpClaimsForOneDayOk (dailyClaims conveyanceClaims : Nat) : Bool :=
  decide (dailyClaims ≤ 1) && decide (conveyanceClaims ≤ 1)

/-- **One allowance of each kind per day.** -/
theorem mpClaimsForOneDay_boundary :
    mpClaimsForOneDayOk 1 1 = true ∧ mpClaimsForOneDayOk 2 1 = false ∧
    mpClaimsForOneDayOk 1 2 = false := by
  decide +kernel

def mpResidenceText : StatutoryText :=
  { act := "Members of Parliament (Salaries and Allowances) Act, 1974 (XXVII of 1974)"
    citation := "Explanation to s. 4, clauses (a)-(b), and ss. 4A and 4B"
    pdfFile := mpPdf
    pdfPage := 5
    verbatim := "(a) in the case of a session, the period of such residence, not exceeding three days, immediately preceding the commencement of the session and the period of such residence, not exceeding three days, immediately following the end of the session ; and (b) in the case of a sitting of a committee or transaction of any other business, the period of such residence, not exceeding two days, immediately preceding the commencement of the sitting of the committee or of the other business and the period of such residence, not exceeding two days, immediately following the conclusion of the sitting of the committee or of the other business. | Notwithstanding anything contained in this Act, a member who, without leave of the House, remains absent for three consecutive days of its sittings, shall not be entitled to receive any daily allowance or conveyance allowance in respect of the days of such absence. | A member shall receive sumptuary allowance at the rate of three thousand rupees per mensem." }

/-- The business a period of residence on duty attaches to. -/
inductive MpBusiness where
  | session
  | committeeOrOtherBusiness
  deriving DecidableEq, Repr

/-- Days of residence allowed before, and again after, the business: three for a session
and two for a committee sitting or other business. -/
def mpMarginDays : MpBusiness → Nat
  | .session => 3
  | .committeeOrOtherBusiness => 2

/-- Days in a `"period of residence on duty"`: the days of the business itself plus the
days actually resided before and after it, each margin capped. -/
def mpResidenceDays (b : MpBusiness) (businessDays residedBefore residedAfter : Nat) : Nat :=
  businessDays + min residedBefore (mpMarginDays b) + min residedAfter (mpMarginDays b)

/-- **Margins of three and two days:** a ten-day session with a week's stay either side
counts as sixteen days; a one-day committee sitting counts as at most five. -/
theorem mpResidenceDays_examples :
    mpResidenceDays .session 10 7 7 = 16 ∧
    mpResidenceDays .session 10 1 0 = 11 ∧
    mpResidenceDays .committeeOrOtherBusiness 1 7 7 = 5 ∧
    mpResidenceDays .committeeOrOtherBusiness 1 0 0 = 1 := by
  decide +kernel

/-- **The margins never add more than six days to a session or four to other
business.** -/
theorem mpResidenceDays_le (b : MpBusiness) (d pre post : Nat) :
    mpResidenceDays b d pre post ≤ d + 2 * mpMarginDays b := by
  show d + min pre (mpMarginDays b) + min post (mpMarginDays b) ≤ d + 2 * mpMarginDays b
  rw [Nat.add_assoc, Nat.two_mul]
  exact Nat.add_le_add_left
    (Nat.add_le_add (z_min_le_right pre (mpMarginDays b)) (z_min_le_right post (mpMarginDays b))) d

/-- Section 4A: a member who `"without leave of the House, remains absent for three
consecutive days of its sittings"` loses the daily and conveyance allowances `"in
respect of the days of such absence"`. The section does not mention the housing
allowance. -/
def mpAbsenceForfeitureRs (consecutiveSittingDaysAbsentWithoutLeave : Nat) : Nat :=
  if 3 ≤ consecutiveSittingDaysAbsentWithoutLeave then
    consecutiveSittingDaysAbsentWithoutLeave * (mpDailyAllowanceRs + mpConveyanceAllowanceRs)
  else 0

/-- **Three-day trigger:** two days' absence forfeits nothing; three days forfeit all
three days' daily and conveyance allowances (Rs. 6,750). -/
theorem mpAbsenceForfeiture_boundary :
    mpAbsenceForfeitureRs 2 = 0 ∧ mpAbsenceForfeitureRs 3 = 6750 ∧
    mpAbsenceForfeitureRs 4 = 9000 := by
  decide +kernel

/-- Sumptuary allowance per month (s. 4B). -/
def mpSumptuaryRs : Nat := 3000

def mpTravelText : StatutoryText :=
  { act := "Members of Parliament (Salaries and Allowances) Act, 1974 (XXVII of 1974)"
    citation := "s. 5(1)(a)-(c)"
    pdfFile := mpPdf
    pdfPage := 5
    verbatim := "(a) Where the journey is performed by rail, an amount equal to the aggregate of one air-conditioned class fare and one second class fare; (b) where the journey is performed by air, an amount equal to the aggregate of one business class air fare and one hundred and fifty rupees; and (c) where the journey or any part thereof is performed by road, a mileage allowance at the rate of twenty-five Rupees per kilometer." }

def mpIntermediateText : StatutoryText :=
  { act := "Members of Parliament (Salaries and Allowances) Act, 1974 (XXVII of 1974)"
    citation := "ss. 6 and 7"
    pdfFile := mpPdf
    pdfPage := 6
    verbatim := "Where, during a session or a sitting of a committee, a member absents himself for less than fifteen days from the place where the session or sitting is held and performs a journey for visiting any place in Pakistan, he shall be entitled to receive travelling allowance in respect of the journey to such place and for the return journey from such place to the place where the session or the sitting is held at the following rates, namely:- (a) where the journey is performed by rail, an amount equal to one air-conditioned class fare; (b) where the journey is performed by air, an amount equal to one business class air fare by the shortest practicable route; and (c) where the journey or any part thereof is performed by road, a mileage allowance at the rate of twenty-five Rupees per kilometer: Provided that the amount of travelling allowance under this section shall not in any case exceed the aggregate of the daily, conveyance and housing allowance admissible under sections 4 and 9 to which the member would have been entitled had he not so absented himself. | at the same place does not exceed Three days and, during such interval, a member- (a) remains at such place, he shall be entitled to receive for each day of residence at such place daily, conveyance and housing allowances at the rates specified in sections 4 and 9 ; or (b) leaves such place for another place, he shall be entitled to receive travelling allowance at the same rates and subject to the same conditions as are specified in section 6 as if he were absent from such place during the session or sitting of the committee." }

/-- Mode of travel. -/
inductive MpMode where
  | rail
  | air
  | road
  deriving DecidableEq, Repr

/-- Travelling allowance for a journey to or from the place of business (s. 5(1)). Rail:
one air-conditioned class fare plus one second class fare. Air: one business class fare
plus Rs. 150. Road: Rs. 25 per kilometre. The fares are inputs; `km` is used only for
road. -/
def mpTravelAllowanceRs (m : MpMode) (acOrBusinessFareRs secondClassFareRs km : Nat) : Nat :=
  match m with
  | .rail => acOrBusinessFareRs + secondClassFareRs
  | .air => acOrBusinessFareRs + 150
  | .road => 25 * km

/-- Travelling allowance for an intermediate journey (s. 6), before the proviso's cap:
one air-conditioned class fare, one business class fare, or Rs. 25 per kilometre. -/
def mpIntermediateRateRs (m : MpMode) (acOrBusinessFareRs km : Nat) : Nat :=
  match m with
  | .rail => acOrBusinessFareRs
  | .air => acOrBusinessFareRs
  | .road => 25 * km

/-- **Travel rates:** rail adds the second class fare, air adds Rs. 150, road is Rs. 25
a kilometre. -/
theorem mpTravelAllowance_examples :
    mpTravelAllowanceRs .rail 4000 900 0 = 4900 ∧
    mpTravelAllowanceRs .air 30000 0 0 = 30150 ∧
    mpTravelAllowanceRs .road 0 0 400 = 10000 ∧
    mpIntermediateRateRs .air 30000 0 = 30000 := by
  decide +kernel

/-- **An intermediate journey is never paid at more than the main-journey rate.** -/
theorem mpIntermediateRate_le (m : MpMode) (fare second km : Nat) :
    mpIntermediateRateRs m fare km ≤ mpTravelAllowanceRs m fare second km := by
  cases m
  · exact z_le_add_right fare second
  · exact z_le_add_right fare 150
  · exact Nat.le_refl _

def mpHousingVouchersText : StatutoryText :=
  { act := "Members of Parliament (Salaries and Allowances) Act, 1974 (XXVII of 1974)"
    citation := "ss. 9 and 10(1)-(2A) and (6)"
    pdfFile := mpPdf
    pdfPage := 7
    verbatim := "A member shall be paid a housing allowance at the rate of four hundred and fifty rupees for each day during any period of residence on duty. 10. Free travel.-(1) Every member shall be provided during a year with such vouchers of the value of three hundred thousand rupees as would enable him to travel ** at any time without payment of any fair by any Pakistani airline or by Pakistan Railways: Provided that, where a person becomes a member during the course of a year, the value of the vouchers with which he is provided during that year shall not exceed the value which bears the same proportion to three hundred thousand rupees, as the unexpired portion of the year bears to a year. (2) A member who does not wish to be provided with such vouchers shall be paid an allowance which bears the same proportion to the value of the vouchers he would have been entitled to be provided with under sub-section (1) as the sum of ninety thousand rupees bears to the sum of three hundred thousand rupees. (2A) A member shall, in addition to the vouchers referred to in sub-section (1) or, as the case may be, amount of ninety thousand rupees in cash referred to in sub-section (2), be entitled to thirty business class open return air tickets from the airport nearest or most viable to his constituency to Islamabad or the equivalent value thereof in travel vouchers. | (6) the un-utilized air tickets and travel vouchers to which a Member is entitled under this section shall carry forward to next financial year and not lapse at the end of a financial year." }

/-- Housing allowance per day of residence on duty (s. 9). -/
def mpHousingAllowanceRs : Nat := 450

/-- The three per-day allowances of ss. 4 and 9 taken together. -/
def mpPerDayBundleRs : Nat :=
  mpDailyAllowanceRs + mpConveyanceAllowanceRs + mpHousingAllowanceRs

/-- **Rs. 2,700 for each day of residence on duty.** -/
theorem mpPerDayBundle_eq : mpPerDayBundleRs = 2700 := rfl

/-- Whether an intermediate journey qualifies under s. 6: the member `"absents himself
for less than fifteen days"`. -/
def mpIntermediateEligible (daysAbsent : Nat) : Bool := decide (daysAbsent < 15)

/-- The proviso to s. 6: the allowance may not exceed the daily, conveyance and housing
allowances the member would have drawn had he stayed, i.e. the per-day bundle for the
days of absence. -/
def mpIntermediateClaimOk (daysAbsent claimRs : Nat) : Bool :=
  mpIntermediateEligible daysAbsent && decide (claimRs ≤ mpPerDayBundleRs * daysAbsent)

/-- **Fifteen-day line (strict) and the stay-put cap:** fourteen days qualify and fifteen
do not; a two-day absence supports a claim of at most Rs. 5,400. -/
theorem mpIntermediate_boundary :
    mpIntermediateEligible 14 = true ∧ mpIntermediateEligible 15 = false ∧
    mpIntermediateClaimOk 2 5400 = true ∧ mpIntermediateClaimOk 2 5401 = false ∧
    mpIntermediateClaimOk 15 1 = false := by
  decide +kernel

/-- **No intermediate-journey claim can exceed Rs. 37,800** (fourteen days at
Rs. 2,700). -/
theorem mpIntermediateClaim_le {d c : Nat} (h : mpIntermediateClaimOk d c = true) :
    c ≤ 37800 := by
  have hd : d ≤ 14 := Nat.le_of_lt_succ (of_decide_eq_true (z_and_left h))
  have hc : c ≤ mpPerDayBundleRs * d := of_decide_eq_true (z_and_right h)
  exact Nat.le_trans hc (Nat.mul_le_mul_left mpPerDayBundleRs hd)

/-- Section 7: an interval between sessions or sittings at the same place that `"does
not exceed Three days"` is treated as residence on duty (if the member stays) or as an
intermediate absence (if he leaves). -/
def mpShortInterval (intervalDays : Nat) : Bool := decide (intervalDays ≤ 3)

/-- Allowance for a member who stays through a short interval: the per-day bundle for
each day; nothing under s. 7 for a longer interval. -/
def mpShortIntervalStayRs (intervalDays : Nat) : Nat :=
  if mpShortInterval intervalDays then mpPerDayBundleRs * intervalDays else 0

/-- **Three-day interval, inclusive.** -/
theorem mpShortInterval_boundary :
    mpShortInterval 3 = true ∧ mpShortInterval 4 = false ∧
    mpShortIntervalStayRs 3 = 8100 ∧ mpShortIntervalStayRs 4 = 0 := by
  decide +kernel

/-- Annual value of travel vouchers (s. 10(1)). -/
def mpVoucherValueRs : Nat := 300000

/-- The cash figure of s. 10(2). -/
def mpCashInLieuFullYearRs : Nat := 90000

/-- The proviso to s. 10(1) for a person who becomes a member during the year: the
voucher value `"shall not exceed the value which bears the same proportion to"`
Rs. 300,000 `"as the unexpired portion of the year bears to a year"`. Tested by
cross-multiplication (`value × year ≤ 300,000 × unexpired`), with a positive year length
and an unexpired portion no longer than the year; the Act does not fix the unit in which
the portion is measured, so both lengths are inputs in the same unit. -/
def mpVoucherValueOk (valueRs unexpired yearLength : Nat) : Bool :=
  decide (0 < yearLength) && decide (unexpired ≤ yearLength) &&
    decide (valueRs * yearLength ≤ mpVoucherValueRs * unexpired)

/-- Cash in lieu of vouchers (s. 10(2)): the allowance bears to the voucher value the
proportion Rs. 90,000 bears to Rs. 300,000. Stated as an exact proportion so that no
rounding rule is imported. -/
def mpCashInLieuProportionate (voucherValueRs cashRs : Nat) : Bool :=
  decide (cashRs * mpVoucherValueRs = voucherValueRs * mpCashInLieuFullYearRs)

/-- **Pro-rated vouchers:** a full-year member may have Rs. 300,000 and no more; a member
joining with half the year left may have Rs. 150,000 and no more; a zero-length year or
an unexpired portion longer than the year is rejected. -/
theorem mpVoucherValue_boundary :
    mpVoucherValueOk 300000 12 12 = true ∧ mpVoucherValueOk 300001 12 12 = false ∧
    mpVoucherValueOk 150000 6 12 = true ∧ mpVoucherValueOk 150001 6 12 = false ∧
    mpVoucherValueOk 75000 91 365 = false ∧ mpVoucherValueOk 74794 91 365 = true ∧
    mpVoucherValueOk 0 0 0 = false ∧ mpVoucherValueOk 1 13 12 = false := by
  decide +kernel

/-- **Thirty per cent in cash:** Rs. 90,000 for the full Rs. 300,000 and Rs. 45,000 for a
half-year entitlement of Rs. 150,000. -/
theorem mpCashInLieu_examples :
    mpCashInLieuProportionate 300000 90000 = true ∧
    mpCashInLieuProportionate 150000 45000 = true ∧
    mpCashInLieuProportionate 300000 90001 = false ∧
    mpCashInLieuProportionate 300000 300000 = false := by
  decide +kernel

/-- **A pro-rated voucher entitlement never exceeds the annual Rs. 300,000.** -/
theorem mpVoucherValue_le {v u y : Nat} (h : mpVoucherValueOk v u y = true) :
    v ≤ mpVoucherValueRs := by
  have hy : 0 < y := of_decide_eq_true (z_and_left (z_and_left h))
  have hu : u ≤ y := of_decide_eq_true (z_and_right (z_and_left h))
  have hv : v * y ≤ mpVoucherValueRs * u := of_decide_eq_true (z_and_right h)
  have hvy : v * y ≤ mpVoucherValueRs * y :=
    Nat.le_trans hv (Nat.mul_le_mul_left mpVoucherValueRs hu)
  by_cases hle : v ≤ mpVoucherValueRs
  · exact hle
  · have hgt : mpVoucherValueRs + 1 ≤ v := Nat.lt_of_not_ge hle
    have hvy' : y * v ≤ y * mpVoucherValueRs := by
      rw [Nat.mul_comm y v, Nat.mul_comm y mpVoucherValueRs]; exact hvy
    have h1 : y * mpVoucherValueRs + y ≤ y * v := Nat.mul_le_mul_left y hgt
    have h2 : y * mpVoucherValueRs + y ≤ y * mpVoucherValueRs := Nat.le_trans h1 hvy'
    have h3 : y + y * mpVoucherValueRs ≤ 0 + y * mpVoucherValueRs := by
      rw [Nat.zero_add, Nat.add_comm]; exact h2
    exact absurd hy (Nat.not_lt_of_ge (z_le_of_add_le_add_right h3))

/-- Business class open return air tickets under s. 10(2A), in addition to the vouchers
or cash. -/
def mpAnnualAirTickets : Nat := 30

/-- Unused tickets and vouchers `"shall carry forward to next financial year and not
lapse"` (s. 10(6)): the balance available in the next year. -/
def mpTicketsAvailableNextYear (unusedThisYear : Nat) : Nat :=
  unusedThisYear + mpAnnualAirTickets

/-- **Carry-forward:** five unused tickets make thirty-five available the next year. -/
theorem mpTickets_carry_forward :
    mpTicketsAvailableNextYear 5 = 35 ∧ mpTicketsAvailableNextYear 0 = 30 := by
  decide +kernel

def mpMonthlyAllowancesText : StatutoryText :=
  { act := "Members of Parliament (Salaries and Allowances) Act, 1974 (XXVII of 1974)"
    citation := "s. 11 (continued), ss. 11A, 12(2)-(3), 13(1) and 13A(a)-(e)"
    pdfFile := mpPdf
    pdfPage := 8
    verbatim := "four thousand and six hundred rupees on account of telephone charges whether a telephone is so installed or not. 11A. Office maintenance allowance.-A member shall be entitled to receive an office maintenance allowance at the rate of five thousand rupees per mensem. | (2) An ex-member who remained a member of either House of Parliament for atleast one term shall also be entitled to such facilities as are notified from time to time * * *. (3) A member and ex-member shall be entitled to the same medical facilities as are admissible to an officer of BPS-22 of the Federal Government. | (1) A leader for the House and a Leader of Opposition, other than the Prime Minister, shall be entitled to the salaries, allowances and privileges as are admissible to a Federal Minister under the Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975 (LXII of 1975). | (a) an honorarium of twenty five thousand rupees per month ; (b) the services of a Private Secretary in Basic Pay Scale 17, Stenographer in Basic Pay Scale 15, Driver in Basic Pay Scale 4 and one Naib Qasid in Basic Pay Scale 1 ; (c) telephone facility in the office to a limit of ten thousand rupees per month ; (d) office accommodation with necessary furniture and equipment ; (e) 1200CC to 1600CC car and three hundred and sixty liters of petrol per month for local use" }

/-- Monthly telephone allowance, payable `"whether a telephone is so installed or not"`
(s. 11). -/
def mpTelephoneAllowanceRs : Nat := 4600

/-- Monthly office maintenance allowance (s. 11A). -/
def mpOfficeMaintenanceRs : Nat := 5000

/-- The fixed monthly payments to an ordinary member: salary, sumptuary allowance,
telephone allowance and office maintenance allowance. -/
def mpFixedMonthlyRs : Nat :=
  mpSalaryRs + mpSumptuaryRs + mpTelephoneAllowanceRs + mpOfficeMaintenanceRs

/-- **Rs. 49,023 a month in fixed payments, of which the salary is Rs. 36,423.** -/
theorem mpFixedMonthly_eq : mpFixedMonthlyRs = 49023 ∧ mpFixedMonthlyRs - mpSalaryRs = 12600 := by
  decide +kernel

/-- An ex-member is entitled to the notified facilities only if he `"remained a member of
either House of Parliament for atleast one term"` (s. 12(2)). -/
def mpExMemberFacilities (termsServed : Nat) : Bool := decide (1 ≤ termsServed)

/-- The pay scale whose medical facilities members and ex-members share (s. 12(3)). -/
def mpMedicalParityScale : Nat := 22

/-- Section 13(1): a Leader of the House or Leader of the Opposition, `"other than the
Prime Minister"`, draws a Federal Minister's salary, allowances and privileges. -/
def mpLeaderPaidAsFederalMinister (leaderOfHouseOrOpposition isPrimeMinister : Bool) : Bool :=
  leaderOfHouseOrOpposition && !isPrimeMinister

/-- **One full term for ex-members; a Prime Minister who leads the House is not paid as a
Minister under s. 13.** -/
theorem mpFacilities_rules :
    mpExMemberFacilities 1 = true ∧ mpExMemberFacilities 0 = false ∧
    mpMedicalParityScale = 22 ∧
    mpLeaderPaidAsFederalMinister true false = true ∧
    mpLeaderPaidAsFederalMinister true true = false ∧
    mpLeaderPaidAsFederalMinister false false = false ∧
    mpIsMember true false = true ∧ mpIsMember true true = false ∧
    mpExcludedOffices = 7 := by
  decide +kernel

def mpChairmanText : StatutoryText :=
  { act := "Members of Parliament (Salaries and Allowances) Act, 1974 (XXVII of 1974)"
    citation := "s. 13A(e)(iii)-(iv) and (f), and ss. 14B and 14C(1)"
    pdfFile := mpPdf
    pdfPage := 9
    verbatim := "(iii) cost of petrol beyond prescribed ceiling of 360 liters per month shall be borne by the Chairmen of the Standing Committees of a House themselves; (iv) no deduction of conveyance allowance shall be made to which the Chairman is entitled as member of the Parliament | (f) installation of telephone at the residence at Islamabad at Government expense and exemption of rental and payment of charges of calls upto a maximum of five thousand rupees per month. | The Salaries, allowances and privileges of Members shall automatically be increased by the Finance Committee of the National Assembly Secretariat or by the Finance Committee of the Senate Secretariat, as the case may be, by notification in the official Gazette in proportion to the increase in the emoluments of the civil servant.. 14C. Increase in salaries etc.-(1) The Finance Committee of the National Assembly Secretariat may, by notification in the official Gazette, revise the salaries and allowances of members to enable them to perform their functions and discharge their responsibilities in a befitting and effective manner." }

/-- Monthly honorarium of the Chairman of a Standing Committee (s. 13A(a)), `"in addition
to the salary, allowances and facilities admissible as a member"`. -/
def mpChairmanHonorariumRs : Nat := 25000

/-- Basic Pay Scales of the Chairman's four staff: Private Secretary, Stenographer,
Driver and Naib Qasid (s. 13A(b)). -/
def mpChairmanStaffScales : List Nat := [17, 15, 4, 1]

/-- Monthly ceiling on the Chairman's office telephone (s. 13A(c)). -/
def mpChairmanOfficeTelephoneCapRs : Nat := 10000

/-- Monthly ceiling on call charges for the Chairman's residence telephone at Islamabad
(s. 13A(f)). -/
def mpChairmanResidenceTelephoneCapRs : Nat := 5000

/-- Monthly petrol ceiling in litres (s. 13A(e)). -/
def mpChairmanPetrolCeilingLitres : Nat := 360

/-- Litres whose cost the Chairman bears himself: those beyond the monthly ceiling
(s. 13A(e)(iii)). -/
def mpPetrolBorneByChairmanLitres (litresUsed : Nat) : Nat :=
  litresUsed - mpChairmanPetrolCeilingLitres

/-- The official car must be `"1200CC to 1600CC"` (s. 13A(e)). -/
def mpChairmanCarOk (engineCc : Nat) : Bool := decide (1200 ≤ engineCc) && decide (engineCc ≤ 1600)

/-- A Chairman's fixed monthly cash: a member's fixed payments plus the honorarium. The
conveyance allowance is not reduced on account of the car (s. 13A(e)(iv)). -/
def mpChairmanFixedMonthlyRs : Nat := mpFixedMonthlyRs + mpChairmanHonorariumRs

/-- **Chairman's package:** Rs. 25,000 honorarium on top of a member's Rs. 49,023; four
staff; petrol free up to 360 litres and at his own cost beyond; a car of 1200 to 1600 cc;
telephone ceilings of Rs. 10,000 (office) and Rs. 5,000 (residence). -/
theorem mpChairman_package :
    mpChairmanFixedMonthlyRs = 74023 ∧ mpChairmanStaffScales.length = 4 ∧
    mpPetrolBorneByChairmanLitres 360 = 0 ∧ mpPetrolBorneByChairmanLitres 400 = 40 ∧
    mpChairmanCarOk 1200 = true ∧ mpChairmanCarOk 1600 = true ∧
    mpChairmanCarOk 1199 = false ∧ mpChairmanCarOk 1601 = false ∧
    mpChairmanOfficeTelephoneCapRs = 2 * mpChairmanResidenceTelephoneCapRs := by
  decide +kernel

/-! ## 9. Federal Ministers and Ministers of State (Salaries, Allowances and Privileges)
Act, 1975 (LXII of 1975)

The figures are those printed in the Act. Sections 22, 22A and 22B make the Act subject to
Government instructions and allow salaries, allowances and privileges to be revised by
notification; no notification is modelled. -/

/-- The two offices the Act covers. Section 2(e) defines `"Minister"` to mean both. -/
inductive FmOffice where
  | federalMinister
  | ministerOfState
  deriving DecidableEq, Repr

def fmSalaryText : StatutoryText :=
  { act := "Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975 (LXII of 1975)"
    citation := "ss. 3, 4, 5 and 6"
    pdfFile := fmPdf
    pdfPage := 4
    verbatim := "The Federal Ministers and Ministers of State shall receive a monthly salary equivalent to the salary of a Member of the National Assembly. | On his first appointment, a Federal Minister and a Minister of State may draw five thousand rupees as an allowance for equipping himself: Provided that during the ten years immediately preceding the said appointment, he had not drawn an allowance for the same purpose upon election or appointment to the office of Chairman, Speaker, Federal Minister, Governor or Minister of State or a diplomatic office. | (1) A Ministry shall be entitled to claim actual expenses to the extent mentioned below from his ordinary place of residence to the seat of Government on taking up office and from the seat of Government to his ordinary place of residence on laying down office:- (a) the actual travelling expenses for himself and his family; (b) the cost of transporting personal servants, not exceeding two, by the lowest class of accommodation; (c) the cost of transporting household effects, not exceeding one hundred and twenty maunds, by goods train, steamer or other craft, excluding aircraft, and his personal car, if any. (2) No claim shall lie for any travel or transportation not performed within six months of the date of taking up or laying down office, as the case may be. | Every Federal Minister and Minister of State shall receive sumptuary allowance at the rate of six thousand rupees per mensem." }

/-- Monthly salary (s. 3, as substituted by the Finance Act, 2025): `"equivalent to the
salary of a Member of the National Assembly"`, for both offices alike. The printed base
figure is taken from s. 3 of the Members of Parliament (Salaries and Allowances) Act as
printed (`mpSalaryRs`), prior to automatic or notified salary revisions under ss. 14B-14C
of that Act (or ss. 22A-22B of this Act). -/
def fmSalaryRs (_o : FmOffice) : Nat := mpSalaryRs

/-- **Salary parity:** a Federal Minister and a Minister of State draw the same salary,
and it is the Member's Rs. 36,423. -/
theorem fmSalary_parity :
    fmSalaryRs .federalMinister = fmSalaryRs .ministerOfState ∧
    fmSalaryRs .federalMinister = 36423 :=
  ⟨rfl, rfl⟩

/-- Equipment allowance (s. 4): Rs. 5,000 `"on his first appointment"`, for either
office, unless within the preceding ten years he drew an allowance for the same purpose
on election or appointment as Chairman, Speaker, Federal Minister, Governor or Minister
of State or to a diplomatic office. -/
def fmEquipmentAllowanceRs (firstAppointment drewSimilarWithinTenYears : Bool) : Nat :=
  if firstAppointment && !drewSimilarWithinTenYears then 5000 else 0

/-- Number of offices listed in the proviso to s. 4. -/
def fmEquipmentBarOffices : Nat := 6

/-- Personal servants whose transport is reimbursed on taking up or laying down office:
`"not exceeding two"` (s. 5(1)(b)). -/
def fmTransferServantsReimbursed (servants : Nat) : Nat := min servants 2

/-- Household effects whose transport is reimbursed: `"not exceeding one hundred and
twenty maunds"` (s. 5(1)(c)). -/
def fmTransferEffectsReimbursedMaunds (maunds : Nat) : Nat := min maunds 120

/-- No claim lies for travel or transport `"not performed within six months of the date
of taking up or laying down office"` (s. 5(2)). -/
def fmTransferClaimTimely (officeEventMonth travelMonth : Nat) : Bool :=
  withinWindow officeEventMonth travelMonth 6

/-- Monthly sumptuary allowance (s. 6), the same for both offices. -/
def fmSumptuaryRs (_o : FmOffice) : Nat := 6000

/-- **Equipment, transfer and sumptuary rules:** Rs. 5,000 once, barred by an earlier
draw within ten years; two servants and 120 maunds; six months to travel; Rs. 6,000 a
month sumptuary, twice a Member's Rs. 3,000. -/
theorem fmAppointment_rules :
    fmEquipmentAllowanceRs true false = 5000 ∧ fmEquipmentAllowanceRs true true = 0 ∧
    fmEquipmentAllowanceRs false false = 0 ∧ fmEquipmentBarOffices = 6 ∧
    fmTransferServantsReimbursed 5 = 2 ∧ fmTransferServantsReimbursed 1 = 1 ∧
    fmTransferEffectsReimbursedMaunds 200 = 120 ∧
    fmTransferClaimTimely 0 6 = true ∧ fmTransferClaimTimely 0 7 = false ∧
    fmSumptuaryRs .federalMinister = 2 * mpSumptuaryRs ∧
    fmSumptuaryRs .ministerOfState = fmSumptuaryRs .federalMinister := by
  decide +kernel

def fmResidenceTermText : StatutoryText :=
  { act := "Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975 (LXII of 1975)"
    citation := "ss. 7(2) and 8(1)"
    pdfFile := fmPdf
    pdfPage := 4
    verbatim := "(2) A Minister who resigns his office but is not re-appointed may be allowed the use of the staff car provided to him for the same period for which he is allowed to retain official residence but, during this period, he shall pay for the petrol and oil and for the official driver who will remain in charge of the car. | (1) Every Minister shall be entitled, without payment of rent, to the use of a residence throughout his term of office, and for a period of fifteen days immediately thereafter, and no charge shall fall on him personally in respect of its maintenance." }

def fmHousingText : StatutoryText :=
  { act := "Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975 (LXII of 1975)"
    citation := "ss. 8(2)-(4), 9 and 10"
    pdfFile := fmPdf
    pdfPage := 5
    verbatim := "(2) The assessed rent of a house hired for the use of a Federal Minister shall in no case exceed fifty five thousand rupees per mensem and that of a house hired for the use of a Minister of State fifty thousand rupees per mensem. (3) The official residence of the Federal Minister and Minister of State shall be furnished by Government at a cost not exceeding one hundred thousand rupees in accordance with such scale as may be prescribed by the Federal Government from time to time. (4) Lum sum utility allowance of twenty-two thousand rupees per mensem shall be paid of a Federal Minister and the Minister of State for payment of utility bills | If, at the time of his entering upon office, an official residence as per entitlement is not available, a Federal Minister or a Minister of State shall, until such residence is provided by the Government, be paid subject to a maximum of fifty five thousand rupees per mensem in the case of a Federal Minister and fifty thousand rupees per mensem in the case of a Minister of State. | Where a Federal Minister or a Minister of State chooses to reside in his own house, the Federal Minister may be paid a monthly sum of fifty-five thousand rupees and the Minister of State fifty thousand rupees, in lieu of the furnished accommodation and to cover all expenses on its maintenance: Provided that no furniture or furnishing shall be provided therein at the cost of Government: Provided further that, if the Minister holds his office in the house, the room used as his office shall be furnished at Government expenses: Provided also that a Federal Minister and Minister of State shall be entitled to utility allowance specified in sub-section (4) of section 8." }

/-- Days after the end of the term for which the rent-free residence continues
(s. 8(1)); a Minister who resigns and is not re-appointed may keep the staff car `"for
the same period"`, paying for petrol, oil and the driver (s. 7(2)). -/
def fmPostTermDays : Nat := 15

/-- Whether the residence entitlement subsists on a day `daysAfterTermEnd` days after
the term ended (0 while in office). -/
def fmResidenceEntitled (daysAfterTermEnd : Nat) : Bool :=
  decide (daysAfterTermEnd ≤ fmPostTermDays)

/-- The monthly rupee ceiling that ss. 8(2), 9 and 10 all use: Rs. 55,000 for a Federal
Minister and Rs. 50,000 for a Minister of State. It caps the assessed rent of a hired
house (s. 8(2)), the payment while no official residence is available (s. 9), and is the
sum paid to a Minister living in his own house (s. 10). -/
def fmHouseCeilingRs : FmOffice → Nat
  | .federalMinister => 55000
  | .ministerOfState => 50000

/-- Ceiling on the cost of furnishing the official residence (s. 8(3)). -/
def fmFurnishingCapRs : Nat := 100000

/-- Lump-sum monthly utility allowance (s. 8(4)), also payable to a Minister living in
his own house (third proviso to s. 10). -/
def fmUtilityAllowanceRs : Nat := 22000

/-- Whether a hired house is within s. 8(2). -/
def fmHiredHouseRentOk (o : FmOffice) (assessedRentRs : Nat) : Bool :=
  decide (assessedRentRs ≤ fmHouseCeilingRs o)

/-- Monthly cash to a Minister who lives in his own house (s. 10): the house sum plus
the utility allowance. No furniture is supplied at Government cost (first proviso). -/
def fmOwnHouseMonthlyRs (o : FmOffice) : Nat := fmHouseCeilingRs o + fmUtilityAllowanceRs

/-- **House ceilings, inclusive, and the constant Rs. 5,000 gap between the offices:**
Rs. 55,000 and Rs. 50,000; own-house cash of Rs. 77,000 and Rs. 72,000; fifteen days'
grace after the term. -/
theorem fmHousing_rules :
    fmHiredHouseRentOk .federalMinister 55000 = true ∧
    fmHiredHouseRentOk .federalMinister 55001 = false ∧
    fmHiredHouseRentOk .ministerOfState 50000 = true ∧
    fmHiredHouseRentOk .ministerOfState 50001 = false ∧
    fmHouseCeilingRs .federalMinister = fmHouseCeilingRs .ministerOfState + 5000 ∧
    fmOwnHouseMonthlyRs .federalMinister = 77000 ∧
    fmOwnHouseMonthlyRs .ministerOfState = 72000 ∧
    fmResidenceEntitled 15 = true ∧ fmResidenceEntitled 16 = false := by
  decide +kernel

/-- **The one-time furnishing ceiling is less than two months of a Federal Minister's
house ceiling.** -/
theorem fmFurnishing_vs_rent : fmFurnishingCapRs < 2 * fmHouseCeilingRs .federalMinister := by
  decide +kernel

def fmRailText : StatutoryText :=
  { act := "Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975 (LXII of 1975)"
    citation := "s. 11(1) and s. 11(2)(i)-(ii)"
    pdfFile := fmPdf
    pdfPage := 6
    verbatim := "(1) Subject to the provisions made hereafter, a Minister travelling on official duty shall be treated as a first grade officer. | A Federal Minister shall be entitled- (a) to requisition at the cost of Government a reserved railway saloon, if available, or a two-berthed or four-berthed first class compartment, including an air-conditioned compartment if available on the train; (b) to take with him not more than two personal servants by the lowest class of accommodation when travelling by a two-berthed or four-berthed railway compartment and not more than four personal servants when travelling by a requisitioned railway saloon; (c) to the carriage of personal baggage not exceeding three maunds when travelling by a railway compartment and not exceeding six maunds when travelling by a requisitioned railway saloon; (d) to take with him without payment of fares his family members not exceeding four, when travelling in a requisitioned railway compartment or a saloon; (e) to draw an allowance of fifty rupees for every twenty-four hours of the period of joumey and an allowance of twenty-five rupees for a lesser period, in addition to the daily allowance admissible under section 12. (ii) A Minister of State shall be entitled- (a) to requisition at the cost of Government a coupe or four-berthed first class compartment, including an air-conditioned compartment if available on the train; (b) to take with him not more than two personal servants by the lowest class of accommodation when travelling by a two-berthed or four-berthed railway compartment; (c) to the carriage of personal baggage not exceeding three maunds when travelling by a railway compartment; (d) to take with him without payment of fares his family members not exceeding four, when travelling in a requisitioned railway compartment; (e) to draw an allowance of fifty rupees for every twenty-four hours of the period of journey and an allowance of twenty-five rupees for a lesser period" }

/-- Rail accommodation. -/
inductive FmRailAccommodation where
  | saloon
  | compartment
  deriving DecidableEq, Repr

/-- Rail entitlement as `(personal servants, maunds of baggage)` (s. 11(2)). A Federal
Minister may requisition a saloon (four servants, six maunds) or a compartment (two
servants, three maunds). A Minister of State has no saloon (`none`): only a coupé or
four-berthed compartment, with two servants and three maunds. -/
def fmRailEntitlement (o : FmOffice) (a : FmRailAccommodation) : Option (Nat × Nat) :=
  match o, a with
  | .federalMinister, .saloon => some (4, 6)
  | .ministerOfState, .saloon => none
  | _, .compartment => some (2, 3)

/-- Family members who may travel free in requisitioned rail accommodation: not
exceeding four, for either office. -/
def fmRailFamilyCap : Nat := 4

/-- Journey allowance by rail (s. 11(3) repeats the rule for steamer and launch): `"fifty
rupees for every twenty-four hours of the period of journey and … twenty-five rupees for
a lesser period"`. Read as Rs. 50 for each complete twenty-four hours and Rs. 25 for a
remaining part of one. It is paid in addition to the s. 12 daily allowance. -/
def fmJourneyAllowanceRs (hours : Nat) : Nat :=
  50 * (hours / 24) + (if hours % 24 = 0 then 0 else 25)

/-- **The saloon is the Federal Minister's alone;** in a compartment the two offices are
treated alike. -/
theorem fmRailEntitlement_table :
    fmRailEntitlement .federalMinister .saloon = some (4, 6) ∧
    fmRailEntitlement .ministerOfState .saloon = none ∧
    fmRailEntitlement .federalMinister .compartment = some (2, 3) ∧
    fmRailEntitlement .ministerOfState .compartment = some (2, 3) ∧
    fmRailFamilyCap = 4 := by
  decide +kernel

/-- **Journey allowance steps:** Rs. 25 for anything under a day, Rs. 50 at exactly
twenty-four hours, Rs. 75 for a day and a part, Rs. 100 for two days. -/
theorem fmJourneyAllowance_steps :
    fmJourneyAllowanceRs 0 = 0 ∧ fmJourneyAllowanceRs 1 = 25 ∧
    fmJourneyAllowanceRs 23 = 25 ∧ fmJourneyAllowanceRs 24 = 50 ∧
    fmJourneyAllowanceRs 25 = 75 ∧ fmJourneyAllowanceRs 48 = 100 := by
  decide +kernel

def fmAirRoadText : StatutoryText :=
  { act := "Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975 (LXII of 1975)"
    citation := "s. 11(4)(a)-(g) and s. 11(5)(a)"
    pdfFile := fmPdf
    pdfPage := 7
    verbatim := "A Minister may, if the public interest so demands, travel by air, in which case he shall be entitled- (a) to the actual business class air fare, while travelling within the country, and first class air fare, while travelling abroad; (b) to the cost of transporting personal luggage not exceeding one hundred pounds inclusive of the free allowance given by the air company | one member of his family when traveling by a commercial aeroplane or four members of his family when traveling by a requisitioned aeroplane | (g) to take with him by air one personal servant or a peon in lieu of the entitlements in clauses (e) and (f). (5) Journey by road.-(a) A Minister shall be entitled, for a journey performed by road beyond a radius of eight kilometers from his headquarters, to an allowance of three rupees per kilometer if the journey is performed by a private vehicle, and in any other case to an allowance at the rate of fifty rupees per day:" }

def fmRoadProvisoText : StatutoryText :=
  { act := "Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975 (LXII of 1975)"
    citation := "proviso to s. 11(5)(a), s. 11(5)(b) and s. 12"
    pdfFile := fmPdf
    pdfPage := 8
    verbatim := "Provided that the allowance mentioned in this sub-section shall be admissible only in respect of- (i) a journey or that part of a journey which has to be undertaken by road in the public interest or in the absence of railway communication; and (ii) a short journey which cannot conveniently be undertaken by rail and which involves an absence from headquarters for more than eight consecutive hours. (b) In respect of a journey performed by road beyond a radius of five miles from his headquarters, a Minister shall be entitled to claim the actual cost of transporting- (i) not more than two personal servants, provided that the servants travelled by a conveyance other than that by which the Minister travelled, and (ii) up to a maximum of three maunds of personal luggage: | (1) A Minister, while on tour, shall be entitled to receive a daily allowance at the rate of four hundred rupees for each day. (2) A Minister who arrives at the place of duty or departs from such place shall be entitled to draw daily allowance at the full rate for the day of arrival or the day of departure, as the case may be, irrespective of the time of arrival or departure: Provided that not more than one daily allowance at the full rate may, in any case, be claimed in respect of any one day. (3) Where a Minister on tour stays in an hotel because of non-availability of accommodation in any Government Guest House or Rest House, he shall be entitled to the reimbursement of actual rent charges of a small suite paid by him for the period of stay in that hotel, in addition to the daily allowance: Provided that a Minister who does not wish to avail himself of such accommodation shall be paid a subsidy at the rate of fifty rupees for each day during any period of tour on duty." }

/-- Air travel requires that `"the public interest so demands"` (s. 11(4)). -/
def fmMayTravelByAir (publicInterestDemands : Bool) : Bool := publicInterestDemands

/-- Ceiling on personal luggage carried by air at Government cost, in pounds, `"inclusive
of the free allowance given by the air company"` (s. 11(4)(b)). -/
def fmAirLuggageCapPounds : Nat := 100

/-- Family members a Minister may take by air within the country (s. 11(4)(d)): one on
a commercial aeroplane, four on a requisitioned one. -/
def fmAirFamilyCap (requisitionedAeroplane : Bool) : Nat :=
  if requisitionedAeroplane then 4 else 1

/-- Road allowance is available only for a journey `"beyond a radius of eight
kilometers from his headquarters"`, and only (proviso) for a journey that has to be made
by road in the public interest or for want of a railway, or a short journey that cannot
conveniently be made by rail and involves `"an absence from headquarters for more than
eight consecutive hours"`. Clause (b) of the same sub-section states its own radius in
miles (`"five miles"`); only clause (a) is modelled here. -/
def fmRoadAllowanceEligible (radiusKm : Nat) (publicInterestOrNoRailway
    cannotConvenientlyGoByRail : Bool) (absenceHours : Nat) : Bool :=
  decide (8 < radiusKm) &&
    (publicInterestOrNoRailway || (cannotConvenientlyGoByRail && decide (8 < absenceHours)))

/-- Amount of the road allowance (s. 11(5)(a)): Rs. 3 per kilometre by private vehicle,
and Rs. 50 per day in any other case. -/
def fmRoadAllowanceRs (privateVehicle : Bool) (km days : Nat) : Nat :=
  if privateVehicle then 3 * km else 50 * days

/-- **Road allowance thresholds are strict:** eight kilometres or eight hours is not
enough; nine is. -/
theorem fmRoadAllowance_boundary :
    fmRoadAllowanceEligible 8 true false 0 = false ∧
    fmRoadAllowanceEligible 9 true false 0 = true ∧
    fmRoadAllowanceEligible 9 false true 8 = false ∧
    fmRoadAllowanceEligible 9 false true 9 = true ∧
    fmRoadAllowanceEligible 9 false false 24 = false ∧
    fmRoadAllowanceRs true 100 1 = 300 ∧ fmRoadAllowanceRs false 100 2 = 100 := by
  decide +kernel

/-- **Air limits:** one relative on a commercial flight, four on a requisitioned
aeroplane, a hundred pounds of luggage, and no air travel at all without a public
interest. -/
theorem fmAir_rules :
    fmAirFamilyCap false = 1 ∧ fmAirFamilyCap true = 4 ∧ fmAirLuggageCapPounds = 100 ∧
    fmMayTravelByAir false = false := by
  decide +kernel

/-- Daily allowance while on tour (s. 12(1)). -/
def fmDailyAllowanceRs : Nat := 400

/-- Daily subsidy for a Minister who does not avail himself of hotel accommodation
(proviso to s. 12(3)). -/
def fmTourSubsidyRs : Nat := 50

/-- How a Minister on tour is lodged, for s. 12(3). -/
inductive FmTourLodging where
  | governmentGuestOrRestHouse
  | hotelForWantOfGovernmentAccommodation (actualSmallSuiteRentRs : Nat)
  | declinesSuchAccommodation
  deriving DecidableEq, Repr

/-- Tour entitlement for `days` days (s. 12): the daily allowance for each day (the days
of arrival and departure counting in full, but never more than one allowance for any one
day). Where the Minister stays in an hotel because no Government Guest House or Rest
House is available, the actual rent of a small suite is reimbursed in addition; a
Minister `"who does not wish to avail himself of such accommodation"` is paid the Rs. 50
subsidy for each day instead. -/
def fmTourEntitlementRs (days : Nat) (lodging : FmTourLodging) : Nat :=
  fmDailyAllowanceRs * days +
    (match lodging with
     | .governmentGuestOrRestHouse => 0
     | .hotelForWantOfGovernmentAccommodation rent => rent
     | .declinesSuchAccommodation => fmTourSubsidyRs * days)

/-- **Tour arithmetic:** three days in a Government rest house bring Rs. 1,200; three
days with the subsidy Rs. 1,350; with a Rs. 30,000 hotel bill, Rs. 31,200. -/
theorem fmTourEntitlement_examples :
    fmTourEntitlementRs 3 .governmentGuestOrRestHouse = 1200 ∧
    fmTourEntitlementRs 3 .declinesSuchAccommodation = 1350 ∧
    fmTourEntitlementRs 3 (.hotelForWantOfGovernmentAccommodation 30000) = 31200 ∧
    fmTourEntitlementRs 0 .declinesSuchAccommodation = 0 := by
  decide +kernel

/-- **Cross-statute comparison as printed:** a Minister's daily allowance on tour
(Rs. 400) is one-fifth of the daily allowance of an ordinary Member on duty
(Rs. 2,000). -/
theorem fmDailyAllowance_vs_member : 5 * fmDailyAllowanceRs = mpDailyAllowanceRs := by
  decide +kernel

def fmLeaveText : StatutoryText :=
  { act := "Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975 (LXII of 1975)"
    citation := "ss. 17 and 18 with the starred footnote"
    pdfFile := fmPdf
    pdfPage := 9
    verbatim := "(1) The Prime Minister may grant to a Minister during his term of office at any one time or from time to time, leave of absence for urgent reasons of health or private affairs, for a period not exceeding in the aggregate three months * * *: Provided that a Federal Minister and a Minister of State shall earn four days leave per month subject to a maximum of three months. Provided that a Minister shall be entitled to avail himself of the unutilised period of the leave aforesaid immediately after laying down his office. (2) * A Federal Minister shall be entitled to receive leave salary of Two hundred thousand rupees per month and a Minister of State One hundred eighty thousand rupees per month. | Each Minister, except while on leave, shall be entitled to have one private secretary, one personal assistant, one Urdu stenographer or stenotypist, one quasid and one naib quasid | Leave Salary of a Federal Minister and a Minister of State has been enhanced from Rs. 99,808/- p.m. to Rs. 200,000/- p.m. and Rs. 92,324/- p.m. to Rs. 180,000/- p.m respectively with effect from 01.10.2016" }

/-- Ceiling on leave of absence, `"in the aggregate three months"` (s. 17(1)). -/
def fmLeaveCapMonths : Nat := 3

/-- Leave may be granted only by the Prime Minister, for urgent reasons of health or
private affairs, and within the aggregate ceiling. -/
def fmLeaveGrantOk (grantedByPrimeMinister urgentHealthOrPrivateAffairs : Bool)
    (aggregateMonths : Nat) : Bool :=
  grantedByPrimeMinister && urgentHealthOrPrivateAffairs &&
    decide (aggregateMonths ≤ fmLeaveCapMonths)

/-- Days of leave earned (first proviso to s. 17(1)): `"four days leave per month subject
to a maximum of three months"`. The Act gives the rate in days and the ceiling in months
without converting one to the other, so the ceiling expressed in days is an input. -/
def fmLeaveEarnedDays (monthsServed threeMonthsInDays : Nat) : Nat :=
  min (4 * monthsServed) threeMonthsInDays

/-- Leave a Minister may still take `"immediately after laying down his office"`
(second proviso to s. 17(1)): the unutilised part of the leave aforesaid. -/
def fmUnutilisedLeaveDays (earnedDays takenDays : Nat) : Nat := earnedDays - takenDays

/-- Monthly leave salary (s. 17(2)): Rs. 200,000 for a Federal Minister and Rs. 180,000
for a Minister of State. The starred footnote records that these figures were introduced
by a Cabinet Division office memorandum with effect from 1 October 2016. -/
def fmLeaveSalaryRs : FmOffice → Nat
  | .federalMinister => 200000
  | .ministerOfState => 180000

/-- The leave salaries that the starred footnote says were replaced. -/
def fmFormerLeaveSalaryRs : FmOffice → Nat
  | .federalMinister => 99808
  | .ministerOfState => 92324

/-- Personal staff of each Minister `"except while on leave"` (s. 18): private
secretary, personal assistant, Urdu stenographer or stenotypist, quasid and naib
quasid. -/
def fmPersonalStaff (onLeave : Bool) : Nat := if onLeave then 0 else 5

/-- **Leave rules:** three months in aggregate and only from the Prime Minister; four
days earned a month; on a ninety-day reckoning of three months the ceiling is reached in
the twenty-third month of service. -/
theorem fmLeave_rules :
    fmLeaveGrantOk true true 3 = true ∧ fmLeaveGrantOk true true 4 = false ∧
    fmLeaveGrantOk false true 1 = false ∧ fmLeaveGrantOk true false 1 = false ∧
    fmLeaveEarnedDays 1 90 = 4 ∧ fmLeaveEarnedDays 22 90 = 88 ∧
    fmLeaveEarnedDays 23 90 = 90 ∧ fmLeaveEarnedDays 60 90 = 90 ∧
    fmUnutilisedLeaveDays 88 30 = 58 ∧ fmUnutilisedLeaveDays 30 30 = 0 ∧
    fmPersonalStaff false = 5 ∧ fmPersonalStaff true = 0 := by
  decide +kernel

/-- **Earned leave never exceeds the ceiling, whatever its measure in days.** -/
theorem fmLeaveEarned_le (m cap : Nat) : fmLeaveEarnedDays m cap ≤ cap :=
  z_min_le_right (4 * m) cap

/-- **Leave-salary ratio 10 : 9**, where every other money entitlement of the two offices
is either equal or Rs. 5,000 apart. -/
theorem fmLeaveSalary_ratio :
    9 * fmLeaveSalaryRs .federalMinister = 10 * fmLeaveSalaryRs .ministerOfState ∧
    fmLeaveSalaryRs .federalMinister - fmLeaveSalaryRs .ministerOfState = 20000 := by
  decide +kernel

/-- **Comparison of unamended printed text figures (prior to notification revisions):**
on the bare printed figures of the two PDFs — where s. 3 of the Members of Parliament Act
still prints the 2015 base figure of Rs. 36,423 (before ss. 14B-14C automatic/notified
revisions, to which Ministers' salary is pegged under the Finance Act, 2025), whereas
s. 17(2) of this Act prints the 2016 Cabinet Division O.M. leave-salary figures
(Rs. 200,000 / Rs. 180,000) — the printed leave-salary figure is more than four times the
unamended printed salary figure, and roughly double the former leave-salary figure. This
reflects the different revision dates of the printed statutory texts rather than an
actual inversion of notified pay. -/
theorem fmLeaveSalary_exceeds_salary (o : FmOffice) :
    4 * fmSalaryRs o < fmLeaveSalaryRs o ∧
    fmFormerLeaveSalaryRs o < fmLeaveSalaryRs o ∧
    fmLeaveSalaryRs o < 3 * fmFormerLeaveSalaryRs o := by
  cases o <;> decide +kernel

def fmCompensationText : StatutoryText :=
  { act := "Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975 (LXII of 1975)"
    citation := "ss. 20(1)-(3) and 21(1)"
    pdfFile := fmPdf
    pdfPage := 10
    verbatim := "(1) If a Minister, while travelling by air, on official duty, by any flight, scheduled or unscheduled (including flight in a Government-owned aircraft of any type), dies or receives an injury as a result of an accident, the Government shall pay to the person or persons referred to in sub-section (2) a sum of three hundred thousand rupees in the case of death, and an amount to be determined by the Government having regard to scales of compensation applied by insurance companies in like cases, in the case of injury. (2) The compensation shall be payable, in the case of injury, to the Minister and, in the case of death, to such member or members of his family, or, if there be no such member any other person or persons as may be nominated by him, and in the absence of such nomination to his heirs. (3) A nomination under sub-section (2) may be made, and may also be revoked or altered, by a notice in writing signed by the Minister and addressed to the Accountant General, Pakistan Revenues. | (1) The family of a Minister shall be entitled to travel by air or by rail from the headquarters of the Minister to his hometown and back once a year at Government expense." }

/-- What an air-accident provision yields. -/
inductive AirAccidentCompensation where
  | notPayable
  | fixedSumRs (rupees : Nat)
  | determinedByGovernment
  deriving DecidableEq, Repr

/-- Compensation under s. 20(1), which applies where a Minister `"while travelling by
air, on official duty … dies or receives an injury as a result of an accident"`: on death
a fixed Rs. 300,000; on injury an amount determined by the Government by reference to
insurers' scales, which the Act does not fix. -/
def fmAirAccidentCompensation (onOfficialDutyByAir died : Bool) : AirAccidentCompensation :=
  if onOfficialDutyByAir then (if died then .fixedSumRs 300000 else .determinedByGovernment)
  else .notPayable

/-- Nomination registered in writing with the Accountant General under s. 20(2)-(3)
(and identically under s. 11(2)-(3) of the Prime Minister's Act). -/
inductive FmNomination where
  | none
  | familyMembers
  | otherPerson
  deriving DecidableEq, Repr

/-- Who takes the air-accident compensation on death (s. 20(2)). -/
inductive FmPayee where
  | nominatedFamilyMembers
  | nominatedOtherPerson
  | heirs
  deriving DecidableEq, Repr

/-- Payee on death under s. 20(2)-(3): `"to such member or members of his family, or, if
there be no such member any other person or persons as may be nominated by him, and in
the absence of such nomination to his heirs"`. `"as may be nominated by him"` governs
family members too (s. 20(3) requires a signed written notice addressed to the Accountant
General, Pakistan Revenues). Accordingly: if family members exist and a family member is
nominated, that nominee takes; if no family member exists and another person is nominated,
that nominee takes; and **in the absence of any valid nomination — including where family
members exist without a nomination, or where a non-family person is nominated despite
family members existing — the heirs take**. -/
def fmDeathPayee (hasFamilyMember : Bool) (nomination : FmNomination) : FmPayee :=
  match nomination with
  | .familyMembers => if hasFamilyMember then .nominatedFamilyMembers else .heirs
  | .otherPerson => if hasFamilyMember then .heirs else .nominatedOtherPerson
  | .none => .heirs

/-- Trips to the home town and back that the family may make each year at Government
expense (s. 21(1)). -/
def fmFamilyHomeTripsPerYear : Nat := 1

/-- **Fixed sum on death only; valid nominee takes, and without a valid nomination heirs
take even if family members exist.** -/
theorem fmCompensation_rules :
    fmAirAccidentCompensation true true = .fixedSumRs 300000 ∧
    fmAirAccidentCompensation true false = .determinedByGovernment ∧
    fmAirAccidentCompensation false true = .notPayable ∧
    fmDeathPayee true .familyMembers = .nominatedFamilyMembers ∧
    fmDeathPayee true .none = .heirs ∧
    fmDeathPayee true .otherPerson = .heirs ∧
    fmDeathPayee false .otherPerson = .nominatedOtherPerson ∧
    fmDeathPayee false .none = .heirs ∧
    (∀ f, fmDeathPayee f .none = .heirs) ∧
    fmFamilyHomeTripsPerYear = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro f
  cases f <;> rfl

/-- Fixed monthly cash of a Minister on duty who lives in his own house: salary,
sumptuary allowance, house sum and utility allowance. -/
def fmFixedMonthlyOwnHouseRs (o : FmOffice) : Nat :=
  fmSalaryRs o + fmSumptuaryRs o + fmOwnHouseMonthlyRs o

/-- **Monthly totals as printed:** Rs. 119,423 for a Federal Minister and Rs. 114,423
for a Minister of State, the whole Rs. 5,000 difference lying in the house sum. -/
theorem fmFixedMonthly_totals :
    fmFixedMonthlyOwnHouseRs .federalMinister = 119423 ∧
    fmFixedMonthlyOwnHouseRs .ministerOfState = 114423 ∧
    fmFixedMonthlyOwnHouseRs .federalMinister - fmFixedMonthlyOwnHouseRs .ministerOfState
      = fmHouseCeilingRs .federalMinister - fmHouseCeilingRs .ministerOfState := by
  decide +kernel

/-! ## 10. Prime Minister's Salary, Allowances and Privileges Act, 1975 (LIX of 1975)

The figures are those printed in the Act. Section 3 carries the printed note `"See the
relevant notification for latest figures/information"`, and ss. 16 and 16A make the Act
subject to Government instructions and to automatic revision with civil servants'
emoluments; no notification is modelled. -/

def pmCommencementText : StatutoryText :=
  { act := "Prime Minister's Salary, Allowances and Privileges Act, 1975 (LIX of 1975)"
    citation := "header date and s. 1(2)"
    pdfFile := pmPdf
    pdfPage := 3
    verbatim := "23rd July, 1975 An Act to determine the salary, allowances and privileges of the Prime Minister. | (2) It shall come into force at once and shall be deemed to have taken effect on the fourteenth day of August, 1973." }

/-- The date printed under the Act number. -/
def pmHeaderDate : Date := ⟨1975, 7, 23⟩

/-- The date from which s. 1(2) deems the Act to have taken effect. -/
def pmDeemedEffectDate : Date := ⟨1973, 8, 14⟩

/-- Whether the Act governs a given date: on or after the deemed effect date. -/
def pmGoverns (d : Date) : Bool := Date.onOrBefore pmDeemedEffectDate d

/-- **Retrospective effect:** the Act reaches back to 14 August 1973, nearly two years
before its date, but not to 13 August 1973. -/
theorem pmRetrospective_effect :
    Date.onOrBefore pmDeemedEffectDate pmHeaderDate = true ∧
    pmDeemedEffectDate ≠ pmHeaderDate ∧
    pmGoverns ⟨1973, 8, 14⟩ = true ∧ pmGoverns ⟨1973, 8, 13⟩ = false ∧
    pmGoverns ⟨1974, 1, 1⟩ = true := by
  decide +kernel

def pmSalaryText : StatutoryText :=
  { act := "Prime Minister's Salary, Allowances and Privileges Act, 1975 (LIX of 1975)"
    citation := "s. 3 with its starred note"
    pdfFile := pmPdf
    pdfPage := 4
    verbatim := "The salary to be paid to the Prime Minister shall be fifty six thousand rupees per mensem. | See the relevant notification for latest figures/information" }

/-- Monthly salary printed in s. 3. -/
def pmSalaryRs : Nat := 56000

/-- **Salary ladder as printed in the three Acts:** the Prime Minister's Rs. 56,000
exceeds the Rs. 36,423 of a Member and of a Minister by Rs. 19,577. -/
theorem pmSalary_ladder :
    pmSalaryRs = 56000 ∧ mpSalaryRs < pmSalaryRs ∧
    pmSalaryRs - fmSalaryRs .federalMinister = 19577 := by
  decide +kernel

def pmEquipmentText : StatutoryText :=
  { act := "Prime Minister's Salary, Allowances and Privileges Act, 1975 (LIX of 1975)"
    citation := "ss. 4, 5 and 6(1)"
    pdfFile := pmPdf
    pdfPage := 5
    verbatim := "The Prime Minister may, on his assumption of office as such, draw twenty thousand rupees as an allowance for equipping himself: Provided that, during the ten years immediately preceding the assumption of that office he had not drawn an allowance for the same purpose upon election or appointment to the office of President, Prime Minister, Chairman, Speaker, Federal Minister, Governor or Minister of State or a diplomatic office. | (1) The Prime Minister shall be entitled to claim actual expenses to the extent mentioned below for the journey from his ordinary place of residence to the seat of Government on taking up office and from the seat of Government to his ordinary place of residence on laying down office:- (a) the actual travelling expenses for himself and his family; (b) the cost of transporting personal servants, not exceeding three, by the lowest class of accommodation; and (c) the cost of transporting household effects, not exceeding one hundred and twenty maunds, by goods train, steamer or other craft, excluding aircraft, and his personal car, if any. (2) No claim shall lie for any travel or transportation not performed within six months of the date of assuming or laying down office, as the case may be. | Throughout his term of office, the Prime Minister shall be entitled without payment of rent or hire to the use of his official residence, and of the railway saloons, rivercraft, aircraft and official cars, and no charge shall fall on him personally in respect of the maintenance thereof: Provided that the Prime Minister shall not, except when proceeding on or returning from leave, be entitled to the use of the railway saloons, rivercraft, aircraft or official cars during any period for which he is on leave." }

/-- Equipment allowance (s. 4): Rs. 20,000 on assumption of office, unless within the
preceding ten years he drew an allowance for the same purpose on election or appointment
as President, Prime Minister, Chairman, Speaker, Federal Minister, Governor or Minister
of State or to a diplomatic office. -/
def pmEquipmentAllowanceRs (drewSimilarWithinTenYears : Bool) : Nat :=
  if drewSimilarWithinTenYears then 0 else 20000

/-- Number of offices listed in the proviso to s. 4. -/
def pmEquipmentBarOffices : Nat := 8

/-- Personal servants whose transport is reimbursed on taking up or laying down office:
`"not exceeding three"` (s. 5(1)(b)). -/
def pmTransferServantsReimbursed (servants : Nat) : Nat := min servants 3

/-- Household effects whose transport is reimbursed: not exceeding 120 maunds
(s. 5(1)(c)). -/
def pmTransferEffectsReimbursedMaunds (maunds : Nat) : Nat := min maunds 120

/-- No claim lies for travel or transport not performed within six months of assuming or
laying down office (s. 5(2)). -/
def pmTransferClaimTimely (officeEventMonth travelMonth : Nat) : Bool :=
  withinWindow officeEventMonth travelMonth 6

/-- Use of the railway saloons, rivercraft, aircraft and official cars (s. 6(1) and its
proviso): throughout the term, but during leave only `"when proceeding on or returning
from leave"`. The official residence is not within the proviso. -/
def pmMayUseOfficialTransport (inOffice onLeave proceedingOnOrReturningFromLeave : Bool) :
    Bool :=
  inOffice && (!onLeave || proceedingOnOrReturningFromLeave)

/-- **Assumption-of-office rules:** Rs. 20,000 unless barred; three servants, 120 maunds,
six months; official transport is suspended during leave except for the journeys to and
from it. -/
theorem pmAssumption_rules :
    pmEquipmentAllowanceRs false = 20000 ∧ pmEquipmentAllowanceRs true = 0 ∧
    pmTransferServantsReimbursed 5 = 3 ∧ pmTransferEffectsReimbursedMaunds 121 = 120 ∧
    pmTransferClaimTimely 0 6 = true ∧ pmTransferClaimTimely 0 7 = false ∧
    pmMayUseOfficialTransport true false false = true ∧
    pmMayUseOfficialTransport true true false = false ∧
    pmMayUseOfficialTransport true true true = true ∧
    pmMayUseOfficialTransport false false false = false := by
  decide +kernel

/-- **Prime Minister against Minister, as printed:** four times the equipment allowance,
one more servant, the same 120 maunds and the same six months; and the Prime Minister's
proviso lists two more barring offices (President and Prime Minister). -/
theorem pmVsMinister_assumption :
    pmEquipmentAllowanceRs false = 4 * fmEquipmentAllowanceRs true false ∧
    pmTransferServantsReimbursed 9 = fmTransferServantsReimbursed 9 + 1 ∧
    pmTransferEffectsReimbursedMaunds 500 = fmTransferEffectsReimbursedMaunds 500 ∧
    pmEquipmentBarOffices = fmEquipmentBarOffices + 2 := by
  decide +kernel

def pmReappropriationText : StatutoryText :=
  { act := "Prime Minister's Salary, Allowances and Privileges Act, 1975 (LIX of 1975)"
    citation := "s. 7 proviso to clause (a), clause (b) with its proviso, clause (c), and ss. 8-9"
    pdfFile := pmPdf
    pdfPage := 6
    verbatim := "Provided that the Prime Minister may, without exceeding the maximum specified in column 7 of the aforesaid Schedule, reappropriate, whenever necessary, from one sub-head in that Schedule to any other sub-head therein except to or from the sub-heads relating to discretionary grant and sumptuary allowance; (b) an allowance for expenses connected with improvements in and maintenance of the official residence and maintenance of the furniture and furnishings thereof, not exceeding the maximum amounts specified in the Third Schedule: Provided that the Prime Minister may, without exceeding the maximum specified in column 5 of the aforesaid Schedule, reappropriate, whenever necessary from one Sub-head in that Schedule to another subhead therein; (c) the actual charges for electricity and gas consumption. | There shall be paid from time to time to the Prime Minister such further amounts necessary to enable him to discharge conveniently and with dignity the duties of his office as the Prime Minister may by general or special order authorise, and any such order may be given retrospective effect whenever necessary. | Nothing in this Act shall apply to any payment on account of the deferred pay, leave salaries, allowances, cost of passage or increments due to any officer provision for whose pay is made in the Second Schedule, and the amounts of such payment shall be in addition to the maximum amounts specified in that Schedule." }

def pmSchedulesText : StatutoryText :=
  { act := "Prime Minister's Salary, Allowances and Privileges Act, 1975 (LIX of 1975)"
    citation := "Second Schedule with its Notes and footnote 1, and Third Schedule"
    pdfFile := pmPdf
    pdfPage := 9
    verbatim := "Maximum yearly amounts for expenditure in respect of certain matters. | Discretionary Grant Sumptuary Allowance Staff including other charges Contract Allowance Official conveyance including motor cars and their replacement Tour expanses Total | Rs. 1,000,000 Rs. 600,000 Rs. 2,2500,000 Rs. 1,500,000 Rs. 750,000 Rs. 750,000 Rs. 7,100,000 | (i) The amount of discretionary grant shall be replenished on its utilistion as a revolving fund. | Maximum yearly amounts for improvement and maintenance of official residence. | Subs. by the Finance Act, 1996 (9 of 1996) s. 9, for figures “4,00,000” “2,00,000” “15,50,000”, “6,50,000”, “3,25,000”, “4,00,000” and “35,25,000”. | Rates, taxes and Water Total (1) (2) (3) Rs. 1,200,000 Rs. 150,000 Rs. 1,350,000." }

/-- Second Schedule, column 1: discretionary grant. -/
def pmDiscretionaryGrantRs : Nat := 1000000

/-- Second Schedule, column 2: sumptuary allowance. -/
def pmSumptuaryRs : Nat := 600000

/-- Second Schedule, column 4: contract allowance. -/
def pmContractAllowanceRs : Nat := 1500000

/-- Second Schedule, column 5: official conveyance. -/
def pmConveyanceRs : Nat := 750000

/-- Second Schedule, column 6: tour expenses. -/
def pmTourExpensesRs : Nat := 750000

/-- Second Schedule, column 7: total. -/
def pmSecondScheduleTotalRs : Nat := 7100000

/-- The Second Schedule's row total for a given column 3 (`"Staff including other
charges"`) figure. -/
def pmSecondScheduleSum (staffRs : Nat) : Nat :=
  pmDiscretionaryGrantRs + pmSumptuaryRs + staffRs + pmContractAllowanceRs + pmConveyanceRs +
    pmTourExpensesRs

/-- **Column 3 is misprinted.** The PDF prints the staff figure as `"Rs. 2,2500,000"`,
which is not a well-formed number. Neither of its two natural repairs (Rs. 22,500,000 or
Rs. 2,250,000) reproduces the printed total of Rs. 7,100,000; Rs. 2,500,000 does. -/
theorem pmSecondSchedule_misprint :
    pmSecondScheduleSum 22500000 ≠ pmSecondScheduleTotalRs ∧
    pmSecondScheduleSum 2250000 ≠ pmSecondScheduleTotalRs ∧
    pmSecondScheduleSum 2500000 = pmSecondScheduleTotalRs := by
  decide +kernel

/-- **Rs. 2,500,000 is the only staff figure consistent with the other six printed
figures.** -/
theorem pmSecondSchedule_staff_unique (staffRs : Nat)
    (h : pmSecondScheduleSum staffRs = pmSecondScheduleTotalRs) : staffRs = 2500000 := by
  have h1 : pmDiscretionaryGrantRs + pmSumptuaryRs + staffRs + pmContractAllowanceRs +
      pmConveyanceRs + pmTourExpensesRs = pmSecondScheduleTotalRs := h
  rw [Nat.add_comm (pmDiscretionaryGrantRs + pmSumptuaryRs) staffRs, Nat.add_assoc,
    Nat.add_assoc, Nat.add_assoc, Nat.add_comm] at h1
  have h2 : 4600000 + staffRs = 4600000 + 2500000 := h1
  exact z_add_left_cancel h2

/-- The staff figure that reconciles the Second Schedule. It is derived, not printed. -/
def pmStaffReconciledRs : Nat := 2500000

/-- The seven figures that footnote 1 says the Finance Act, 1996 replaced (written there
in lakh grouping): six heads and their total. -/
def pmFormerSecondSchedule : List Nat := [400000, 200000, 1550000, 650000, 325000, 400000]

/-- The former total, `"35,25,000"`. -/
def pmFormerSecondScheduleTotalRs : Nat := 3525000

/-- **The replaced Schedule balanced:** its six heads add up exactly to its total, which
confirms that column 7 is the sum of columns 1 to 6. -/
theorem pmFormerSecondSchedule_balanced :
    pmFormerSecondSchedule.foldl (· + ·) 0 = pmFormerSecondScheduleTotalRs := by
  decide +kernel

/-- The pooled ceiling for the four re-appropriable sub-heads (staff, contract allowance,
conveyance and tour expenses): the column 7 maximum less the two ring-fenced sub-heads. -/
def pmReappropriablePoolRs : Nat :=
  pmSecondScheduleTotalRs - pmDiscretionaryGrantRs - pmSumptuaryRs

/-- Whether a year's spending under s. 7(a) is within the Second Schedule. The proviso
allows re-appropriation between sub-heads `"without exceeding the maximum specified in
column 7"`, `"except to or from the sub-heads relating to discretionary grant and
sumptuary allowance"`. So those two keep their own ceilings, and the other four share a
pool. Note (i) makes the discretionary grant a revolving fund replenished on
utilisation, so `discretionaryOutstandingRs` is the amount drawn and not yet
replenished rather than a yearly total. -/
def pmSecondScheduleSpendOk (discretionaryOutstandingRs sumptuaryRs staffRs contractRs
    conveyanceRs tourRs : Nat) : Bool :=
  decide (discretionaryOutstandingRs ≤ pmDiscretionaryGrantRs) &&
    decide (sumptuaryRs ≤ pmSumptuaryRs) &&
    decide (staffRs + contractRs + conveyanceRs + tourRs ≤ pmReappropriablePoolRs)

/-- **Re-appropriation within the pool only:** the pool is Rs. 5,500,000; tour savings
may fund extra staff cost, but sumptuary or discretionary savings may not, and the
sumptuary ceiling cannot be raised from the pool. -/
theorem pmReappropriation_rules :
    pmReappropriablePoolRs = 5500000 ∧
    pmReappropriablePoolRs =
      pmStaffReconciledRs + pmContractAllowanceRs + pmConveyanceRs + pmTourExpensesRs ∧
    pmSecondScheduleSpendOk 1000000 600000 2500000 1500000 750000 750000 = true ∧
    pmSecondScheduleSpendOk 1000000 600000 3000000 1500000 750000 250000 = true ∧
    pmSecondScheduleSpendOk 0 0 3000000 1500000 750000 750000 = false ∧
    pmSecondScheduleSpendOk 1000000 600001 0 0 0 0 = false ∧
    pmSecondScheduleSpendOk 1000001 0 0 0 0 0 = false := by
  decide +kernel

/-- **Lawful spending within the Second Schedule heads never exceeds column 7:** this
bound governs s. 7(a) expenditure under the Second Schedule heads alone; ss. 8 and 9
independently authorise further amounts ordered by the Prime Minister and payments on
account of officers' deferred pay, leave salaries, allowances, cost of passage and
increments in addition to the Second Schedule maxima. -/
theorem pmSecondScheduleSpend_le_total {d s a b c t : Nat}
    (h : pmSecondScheduleSpendOk d s a b c t = true) :
    d + s + (a + b + c + t) ≤ pmSecondScheduleTotalRs := by
  have hd : d ≤ pmDiscretionaryGrantRs := of_decide_eq_true (z_and_left (z_and_left h))
  have hs : s ≤ pmSumptuaryRs := of_decide_eq_true (z_and_right (z_and_left h))
  have hp : a + b + c + t ≤ pmReappropriablePoolRs := of_decide_eq_true (z_and_right h)
  exact Nat.add_le_add (Nat.add_le_add hd hs) hp

/-- Third Schedule, column 1: improvement, repairs and maintenance of the residence. -/
def pmResidenceMaintenanceRs : Nat := 1200000

/-- Third Schedule, column 2: rates, taxes and water. -/
def pmRatesTaxesWaterRs : Nat := 150000

/-- Third Schedule, column 3: total. -/
def pmThirdScheduleTotalRs : Nat := 1350000

/-- The column number cited by the proviso to s. 7(b) for the Third Schedule maximum. -/
def pmThirdScheduleProvisoColumnCited : Nat := 5

/-- The actual number of columns printed in the substituted Third Schedule (p. 9). -/
def pmThirdScheduleColumnsPrinted : Nat := 3

/-- **Drafting anomaly:** the proviso to s. 7(b) caps Third Schedule re-appropriation by
`"the maximum specified in column 5 of the aforesaid Schedule"`, although the Third
Schedule as substituted by the Finance Act, 1996 (s. 9) has only three columns (with the
total in column 3). -/
theorem pmThirdSchedule_column_mismatch :
    pmThirdScheduleColumnsPrinted < pmThirdScheduleProvisoColumnCited := by
  decide

/-- Spending under s. 7(b): the proviso lets the Prime Minister re-appropriate between
the sub-heads without exceeding the Third Schedule maximum, so only the total binds.
Because the proviso refers to `"column 5"` while the substituted Third Schedule has only
three columns (`pmThirdSchedule_column_mismatch`), the model enforces the printed
column 3 total (`pmThirdScheduleTotalRs`). -/
def pmThirdScheduleSpendOk (maintenanceRs ratesRs : Nat) : Bool :=
  decide (maintenanceRs + ratesRs ≤ pmThirdScheduleTotalRs)

/-- **The Third Schedule balances, and only its column 3 total binds.** -/
theorem pmThirdSchedule_rules :
    pmResidenceMaintenanceRs + pmRatesTaxesWaterRs = pmThirdScheduleTotalRs ∧
    pmThirdScheduleSpendOk 1200000 150000 = true ∧
    pmThirdScheduleSpendOk 1300000 50000 = true ∧
    pmThirdScheduleSpendOk 1200001 150000 = false := by
  decide +kernel

def pmCompensationText : StatutoryText :=
  { act := "Prime Minister's Salary, Allowances and Privileges Act, 1975 (LIX of 1975)"
    citation := "s. 11(1)-(2)"
    pdfFile := pmPdf
    pdfPage := 6
    verbatim := "(1) If the Prime Minister, while travelling by air on official duty, by any flight scheduled or un-scheduled (including flight in a Government-owned aircraft of any type), dies or receives an injury as a result of an accident, the Government shall pay to the person or persons referred to in sub-section (2) a sum of one million rupees in the case of death, and an amount to be determined by the Government having regard to scales of compensation applied by insurance companies in like cases, in the case of an injury. (2) The compensation shall be payable, in the case of injury, to the Prime Minister, and, in the case of death, to such member or members of his family, or, if there be no such member, such other person or persons as may be nominated, by him, and in the absence of such nomination to his heirs." }

/-- Compensation under s. 11(1): on death in an air accident on official duty a fixed
Rs. 1,000,000 (`"one million"`); on injury an amount determined by the Government. -/
def pmAirAccidentCompensation (onOfficialDutyByAir died : Bool) : AirAccidentCompensation :=
  if onOfficialDutyByAir then (if died then .fixedSumRs 1000000 else .determinedByGovernment)
  else .notPayable

/-- Payee on death under s. 11(2)-(3): the same nomination-first rule as s. 20(2)-(3) of
the Federal Ministers Act (`fmDeathPayee`), with written nomination addressed to the
Accountant General, Pakistan Revenues (s. 11(3), p. 7): nominated family member(s) if
family exists; nominated other person(s) only if no family member exists; and in the
absence of a valid nomination (even where family members exist), the heirs. -/
def pmDeathPayee (hasFamilyMember : Bool) (nomination : FmNomination) : FmPayee :=
  fmDeathPayee hasFamilyMember nomination

/-- **Rs. 1,000,000 on death, against Rs. 300,000 for a Minister;** injury is left to the
Government and the death-payee nomination rule matches the Federal Ministers Act. -/
theorem pmCompensation_rules :
    pmAirAccidentCompensation true true = .fixedSumRs 1000000 ∧
    pmAirAccidentCompensation true false = fmAirAccidentCompensation true false ∧
    pmAirAccidentCompensation false true = .notPayable ∧
    pmAirAccidentCompensation true true ≠ fmAirAccidentCompensation true true ∧
    (∀ f n, pmDeathPayee f n = fmDeathPayee f n) ∧
    pmDeathPayee true .none = .heirs := by
  refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl, rfl⟩
  decide +kernel

def pmLeaveText : StatutoryText :=
  { act := "Prime Minister's Salary, Allowances and Privileges Act, 1975 (LIX of 1975)"
    citation := "ss. 12 and 14(1)(a)"
    pdfFile := pmPdf
    pdfPage := 7
    verbatim := "(1) The Prime Minister may avail himself of leave of absence during his term of office, at any one time or from time to time, for urgent reasons of health or private affairs, for a period not exceeding three months in the aggregate. (2) The leave allowance of the Prime Minister shall be fifty six thousand rupees per mensem. | (a) articles for the personal use, wear or consumption of the Prime Minister or any member of his family provided that the cost of such articles shall not exceed two hundred thousand rupees per annum" }

/-- Ceiling on leave of absence: three months in the aggregate (s. 12(1)). -/
def pmLeaveCapMonths : Nat := 3

/-- The Prime Minister `"may avail himself"` of leave, for urgent reasons of health or
private affairs, within the aggregate ceiling. No grantor is named. -/
def pmLeaveOk (urgentHealthOrPrivateAffairs : Bool) (aggregateMonths : Nat) : Bool :=
  urgentHealthOrPrivateAffairs && decide (aggregateMonths ≤ pmLeaveCapMonths)

/-- Monthly leave allowance (s. 12(2)). -/
def pmLeaveAllowanceRs : Nat := 56000

/-- Annual ceiling on the cost of articles for personal use that may be imported or
purchased out of bond free of customs duties and sales tax (s. 14(1)(a)). -/
def pmDutyFreePersonalCapRs : Nat := 200000

/-- Whether a year's duty-free personal articles are within the ceiling. -/
def pmDutyFreePersonalOk (annualCostRs : Nat) : Bool :=
  decide (annualCostRs ≤ pmDutyFreePersonalCapRs)

/-- **Leave and duty-free ceilings, inclusive:** three months; Rs. 200,000 a year; and
the leave allowance equals the salary. -/
theorem pmLeave_rules :
    pmLeaveOk true 3 = true ∧ pmLeaveOk true 4 = false ∧ pmLeaveOk false 1 = false ∧
    pmLeaveAllowanceRs = pmSalaryRs ∧
    pmDutyFreePersonalOk 200000 = true ∧ pmDutyFreePersonalOk 200001 = false ∧
    pmLeaveCapMonths = fmLeaveCapMonths := by
  decide +kernel

/-- **Comparison of unamended printed text figures across the two PDFs (prior to
notification revisions):** s. 12(2) of this Act still prints the 2002 Ordinance figure of
Rs. 56,000 (matching printed s. 3, which expressly cites `"the relevant notification for
latest figures/information"`, alongside automatic civil-service revision under s. 16A),
whereas s. 17(2) of the Federal Ministers Act prints the 2016 Cabinet Division O.M.
leave-salary figures (Rs. 200,000 / Rs. 180,000). On those unamended printed figures as
they stand in the two PDFs, a Federal Minister's printed leave salary is more than three
and a half times the Prime Minister's printed leave allowance, and a Minister of State's
more than three times. -/
theorem pmLeaveAllowance_below_ministers :
    7 * pmLeaveAllowanceRs < 2 * fmLeaveSalaryRs .federalMinister ∧
    3 * pmLeaveAllowanceRs < fmLeaveSalaryRs .ministerOfState := by
  decide +kernel

def pmSecurityText : StatutoryText :=
  { act := "Prime Minister's Salary, Allowances and Privileges Act, 1975 (LIX of 1975)"
    citation := "ss. 16A and 17"
    pdfFile := pmPdf
    pdfPage := 8
    verbatim := "The salary, allowances and privileges of the Prime Minister shall automatically be revised alongwith the revision of the emoluments of the civil servants. | Every person who has held the office of the Prime Minister under Clause (4) of Article 91 of the Constitution shall be entitled for life to the suitable security" }

/-- Security for life (s. 17) belongs to `"every person who has held the office of the
Prime Minister under Clause (4) of Article 91 of the Constitution"`. -/
def pmLifetimeSecurity (heldOfficeUnderArticle91Clause4 : Bool) : Bool :=
  heldOfficeUnderArticle91Clause4

/-- **The entitlement turns on having held office under Article 91(4), not on any length
of tenure.** -/
theorem pmLifetimeSecurity_rule :
    pmLifetimeSecurity true = true ∧ pmLifetimeSecurity false = false := by
  decide +kernel

end Statutes.SpecialCourtsAndServiceLaws
