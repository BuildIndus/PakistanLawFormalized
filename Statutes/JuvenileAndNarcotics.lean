import Statutes.Source
import Statutes.LegalAge
import Statutes.CriminalProcedure

/-! # Juvenile justice, narcotics weight slabs and accountability limits

Exact quantities from the Juvenile Justice System Act, 2018 (XXII of 2018), the
Control of Narcotic Substances Act, 1997 (XXV of 1997) as consolidated with its
2020, 2022 and 2023 amendments, and the National Accountability Ordinance, 1999
(XVIII of 1999) as consolidated through Act XIV of 2026.

The model takes legally classified facts (age, maximum punishment, weight,
court opinions) as inputs. It does not weigh substances, decide whether an
offence is "serious, gruesome, brutal", compute calendar anniversaries, or
apply the inflation index that adjusts the accountability value floor. -/

namespace Statutes.JuvenileAndNarcotics

open Statutes.Succession (Frac)
open Statutes.LegalAge (AgeAtAct)

private def jjsaPdf : String :=
  "pdfs/administrator01c49d3cff67abf97e39c2e1d6dacc43-d2a8aed14b1f.pdf"

private def cnsaPdf : String :=
  "pdfs/administrator739c7aa745c5afab5decf2e100caf1c5-35de29f3a473.pdf"

private def naoPdf : String :=
  "pdfs/administrator889746414e53d53e4398264cda458947-d279754ca220.pdf"

/-! ## Constructive Boolean helpers -/

private theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

private theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

/-! # Part I — Juvenile Justice System Act, 2018 -/

def jjsaActNumberText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Title and Act number"
    pdfFile := jjsaPdf
    pdfPage := 3
    verbatim := "THE JUVENILE JUSTICE SYSTEM ACT, 2018 ACT No. XXII of" }

def jjsaChildText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 2(b)"
    pdfFile := jjsaPdf
    pdfPage := 3
    verbatim := "(b) “child” means for the purposes of this Act a person who has not attained the age of eighteen years;" }

def jjsaJuvenileText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 2(h), (l)"
    pdfFile := jjsaPdf
    pdfPage := 4
    verbatim := "(h) “juvenile” means, a child who may be dealt with for an offence in a manner which is different from an adult; | (l) “Juvenile offender” means a child who is alleged to have committed or who has been found to have committed an offence;" }

/-- A juvenile (and a juvenile offender) is by definition a *child*: a person who
has not attained eighteen years. Age is in completed years. -/
def isChild (age : AgeAtAct) : Prop :=
  age.completedYears < 18

/-- "More than sixteen years of age" (ss. 6(4), 16(2)); following
`Statutes.LegalAge`, the exact sixteenth birthday is not "more than" sixteen,
but any instant strictly after it is. "Not more than sixteen" (s. 9(6)(b)) is
its negation. -/
def moreThanSixteen (age : AgeAtAct) : Prop :=
  16 < age.completedYears ∨ (age.completedYears = 16 ∧ age.pastLastBirthday = true)

/-- The maximum punishment for the offence under the PPC or other law. Terms of
imprisonment are in months. -/
inductive MaximumPunishment where
  | imprisonmentMonths (months : Nat)
  | life
  | death
  deriving DecidableEq, Repr

def jjsaMinorOffenceText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 2(o)"
    pdfFile := jjsaPdf
    pdfPage := 4
    verbatim := "(o) “minor offence” means an offence for which maximum punishment under the Pakistan Penal Code, 1860 (XLV of 1860)or any other law for the time being in force is imprisonment up to three years with or without fine;" }

def minorOffence : MaximumPunishment → Prop
  | .imprisonmentMonths m => m ≤ 36
  | .life | .death => False

def jjsaMajorOffenceText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 2(m)"
    pdfFile := jjsaPdf
    pdfPage := 4
    verbatim := "(m) “major offence” means an offence for which punishment under the Pakistan Penal Code, 1860 (Act XIV of 1860) or any other law for the time being in force is more than three years and up to seven years imprisonment with or without fine;" }

/-- Read, like clause (o), against the maximum punishment for the offence. -/
def majorOffence : MaximumPunishment → Prop
  | .imprisonmentMonths m => 36 < m ∧ m ≤ 84
  | .life | .death => False

def jjsaHeinousOffenceText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 2(g)"
    pdfFile := jjsaPdf
    pdfPage := 3
    verbatim := "(g) “heinous offence” means an offence which is serious, gruesome, brutal, sensational in character or shocking to public morality and which is punishable under the Pakistan Penal Code, 1860 (Act XIV of 1860) or any other law for the time being in force with death or imprisonment for life or imprisonment for more than seven years with or without fine;" }

/-- The punishment limb of clause (g) only. -/
def heinousPunishmentLimb : MaximumPunishment → Prop
  | .imprisonmentMonths m => 84 < m
  | .life | .death => True

/-- Clause (g) needs both the character limb (a judicial evaluation supplied as
an input) and the punishment limb. -/
def heinousOffence (graveCharacter : Prop) (maximum : MaximumPunishment) : Prop :=
  graveCharacter ∧ heinousPunishmentLimb maximum

def jjsaDeemedBailableText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 6(1), (3)"
    pdfFile := jjsaPdf
    pdfPage := 6
    verbatim := "Notwithstanding anything contained in the Code, a juvenile accused of bailable offence shall, if already not released under section 496 of the Code, be released by the Juvenile Court on bail with or without surety unless it appears that there are reasonable grounds for believing that the release of such juvenile may bring him in association with criminals or expose him to any other danger. | (3) Where a juvenile is arrested or detained for commission of a minor or a major offence for the purposes of this Act, he shall be treated as if he was accused of commission of a bailable offence." }

/-- Section 6(3): minor and major offences are treated as bailable. -/
def treatedAsBailable (maximum : MaximumPunishment) : Prop :=
  minorOffence maximum ∨ majorOffence maximum

def jjsaHeinousBailText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 6(4)"
    pdfFile := jjsaPdf
    pdfPage := 6
    verbatim := "(4) Where a juvenile of more than sixteen years of age is arrested or detained for a heinous offence, he may not be released on bail if the Juvenile Court is of the opinion that there are reasonable grounds to believe that such juvenile is involved in commission of a heinous offence." }

/-- The section 6(4) discretion to refuse bail: applies only to a juvenile
(`isChild age`, i.e., under 18 per s. 2(b), (h)) who is more than sixteen years
of age and accused of a heinous offence. -/
def heinousBailRefusalAvailable (age : AgeAtAct) (graveCharacter : Prop)
    (maximum : MaximumPunishment) (courtFindsReasonableGrounds : Prop) : Prop :=
  isChild age ∧ moreThanSixteen age ∧ heinousOffence graveCharacter maximum ∧
    courtFindsReasonableGrounds

def jjsaBailDelayText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 6(5)"
    pdfFile := jjsaPdf
    pdfPage := 6
    verbatim := "(5) Where the Juvenile Court is of the opinion that the delay in the trial of a juvenile has not been occasioned by an act or omission of such juvenile or any other person acting on his behalf or in exercise of any right or privilege under any law for the time being in force, such juvenile shall be released on bail if he has been detained for a continuous period exceeding six months and whose trial has not been completed." }

/-- The continuous detention must strictly exceed this many months. -/
def juvenileBailDelayMonths : Nat := 6

structure JuvenileDelayFacts where
  /-- Continuous detention in months, including any fractional part; supplied by the caller. -/
  continuousDetentionMonths : Frac
  trialCompleted : Bool
  /-- Unlike CrPC s. 497, s. 6(5) needs the court's affirmative opinion that the
  delay is not attributable to the juvenile, his agent, or the exercise of a legal right. -/
  courtOpinesDelayNotAttributableToJuvenile : Bool

def juvenileBailRequiredOnDelay (facts : JuvenileDelayFacts) : Prop :=
  juvenileBailDelayMonths * facts.continuousDetentionMonths.den <
    facts.continuousDetentionMonths.num ∧
  facts.trialCompleted = false ∧
  facts.courtOpinesDelayNotAttributableToJuvenile = true

def jjsaTrialDeadlineText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 4(8), (9)"
    pdfFile := jjsaPdf
    pdfPage := 5
    verbatim := "(8) On taking cognizance of an offence, the Juvenile Court shall decide the case within six months. | (9) Where the case is not decided within six months in terms of sub-section (8), the Juvenile Court shall seek extension from the High Court concerned explaining the reasons for not being able to decide the case within prescribed time limit." }

/-- Months from cognizance, extendable only by the High Court under s. 4(9). -/
def juvenileTrialDeadlineMonths : Nat := 6

def jjsaDiversionConsentText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 9(1), (4)"
    pdfFile := jjsaPdf
    pdfPage := 7
    verbatim := "9. Disposal of cases through diversion. (1) With the consent of a juvenile or his guardian, as the case may be, the complaint against a juvenile relating to offences as specified in sub-section (6) shall be referred to the Juvenile Justice Committee for disposal of the same through diversion. | (4) The Juvenile Justice Committee shall dispose of a case, with consent of the person against whom the offence was committed, by resorting to different modes of diversion" }

def jjsaDiversionText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 9(4) proviso, 9(6)"
    pdfFile := jjsaPdf
    pdfPage := 8
    verbatim := "Provided that where the complainant is a state functionary and the offence has not been committed against a private person, the Juvenile Justice committee may dispose of the case through diversion with consent of the concerned public prosecutor. | (6) Diversion shall be exercised in the prescribed manner in cases, (a) where a juvenile is accused of commission of minor offences; and (b) where a juvenile is accused of commission of major offences and the age of the juvenile is not more than sixteen years at the time of commission of offence." }

/-- Offence-and-age eligibility for diversion under s. 9(6), restricted to a
juvenile (`isChild ageAtCommission`, i.e., under 18 per s. 2(b), (h)). Actual
exercise of diversion additionally requires consent of the juvenile or guardian
at referral (s. 9(1)) and consent of the victim (or, where the complainant is a
state functionary and no private person was wronged, the concerned public
prosecutor) at disposal by the Juvenile Justice Committee (s. 9(4) and proviso). -/
def diversionEligible (ageAtCommission : AgeAtAct) (maximum : MaximumPunishment) : Prop :=
  isChild ageAtCommission ∧
    (minorOffence maximum ∨ (majorOffence maximum ∧ ¬ moreThanSixteen ageAtCommission))

def jjsaNoDeathText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 16(1)"
    pdfFile := jjsaPdf
    pdfPage := 11
    verbatim := "(1) No person who was a juvenile offender at the time of commission of an offence shall be awarded punishment of death." }

structure SentencingFacts where
  ageAtCommission : AgeAtAct
  ageAtSentencing : AgeAtAct
  offenceMaximum : MaximumPunishment

/-- Section 16(1) looks only at age at commission, never at age at sentencing. -/
def deathSentenceNotBarredBySection16 (facts : SentencingFacts) : Prop :=
  ¬ isChild facts.ageAtCommission

def jjsaRestraintText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 16(2) and proviso"
    pdfFile := jjsaPdf
    pdfPage := 11
    verbatim := "(2) No juvenile offender shall be committed to prison, ordered to labour, put in fetters, handcuffed or given any corporal punishment at any time while in custody: Provided that if there is reasonable apprehension of the escape of the juvenile offender from custody who is more than sixteen years of age and involved in heinous offence or he is previously convicted of an offence punishable with imprisonment for life, for reasons to be recorded, he may be handcuffed or put into a solitary confinement in a Juvenile Rehabilitation Centre or observation home for a period not exceeding twenty-four hours." }

/-- The two exceptional restraint measures contemplated by the s. 16(2) proviso. -/
inductive RestraintMeasure where
  | handcuffing
  | solitaryConfinement
  deriving DecidableEq, Repr

/-- The only handcuffing or solitary confinement the s. 16(2) proviso allows:
the detainee must be a juvenile (`isChild age`) who is more than sixteen years of
age, there must be reasonable apprehension of escape, either involvement in a
heinous offence or a previous conviction of an offence punishable with
imprisonment for life, recorded reasons (`recordedReasons = true`), duration at
most 24 hours, and for solitary confinement placement in a Juvenile
Rehabilitation Centre or observation home (`inRehabOrObservationHome = true`). -/
def restraintPermitted (age : AgeAtAct) (escapeApprehension involvedInHeinous
    previousLifeConviction : Prop) (measure : RestraintMeasure)
    (recordedReasons inRehabOrObservationHome : Bool) (hours : Nat) : Prop :=
  isChild age ∧ escapeApprehension ∧ moreThanSixteen age ∧
    (involvedInHeinous ∨ previousLifeConviction) ∧
    recordedReasons = true ∧
    (measure = .solitaryConfinement → inRehabOrObservationHome = true) ∧
    hours ≤ 24

def jjsaAcquittalAppealText : StatutoryText :=
  { act := "Juvenile Justice System Act, 2018 (XXII of 2018)"
    citation := "Section 18(3)"
    pdfFile := jjsaPdf
    pdfPage := 12
    verbatim := "(3) The Government or any person aggrieved by an order of acquittal passed by the Juvenile court may, within thirty days, prefer an appeal against such order in accordance with the provisions of section 417 of the Code." }

def juvenileAcquittalAppealDays : Nat := 30

/-! ## Juvenile theorems -/

theorem child_iff_under_eighteen (age : AgeAtAct) : isChild age ↔ age.completedYears < 18 :=
  Iff.rfl

theorem child_boundary_at_eighteen :
    isChild ⟨17, true⟩ ∧ ¬ isChild ⟨18, false⟩ := by
  change 17 < 18 ∧ ¬ 18 < 18
  decide +kernel

/-- Every maximum punishment falls in exactly one of the three statutory bands. -/
theorem offence_bands_exhaustive (maximum : MaximumPunishment) :
    minorOffence maximum ∨ majorOffence maximum ∨ heinousPunishmentLimb maximum := by
  cases maximum with
  | imprisonmentMonths m =>
    change m ≤ 36 ∨ (36 < m ∧ m ≤ 84) ∨ 84 < m
    by_cases h1 : m ≤ 36
    · exact Or.inl h1
    · by_cases h2 : m ≤ 84
      · exact Or.inr (Or.inl ⟨Nat.lt_of_not_ge h1, h2⟩)
      · exact Or.inr (Or.inr (Nat.lt_of_not_ge h2))
  | life => exact Or.inr (Or.inr trivial)
  | death => exact Or.inr (Or.inr trivial)

theorem offence_bands_disjoint (maximum : MaximumPunishment) :
    ¬ (minorOffence maximum ∧ majorOffence maximum) ∧
    ¬ (minorOffence maximum ∧ heinousPunishmentLimb maximum) ∧
    ¬ (majorOffence maximum ∧ heinousPunishmentLimb maximum) := by
  cases maximum with
  | imprisonmentMonths m =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact Nat.not_le_of_gt h.2.1 h.1
    · exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (by decide +kernel : 36 ≤ 84) h.2)
        (h.1 : m ≤ 36)
    · exact Nat.not_le_of_gt h.2 h.1.2
  | life => exact ⟨fun h => h.1, fun h => h.1, fun h => h.1.elim⟩
  | death => exact ⟨fun h => h.1, fun h => h.1, fun h => h.1.elim⟩

/-- An offence punishable with more than seven years but lacking the gravity
limb of s. 2(g) is neither minor, major nor heinous: s. 6(3), 6(4) and 9(6) all
leave it untouched. -/
theorem non_heinous_serious_offence_gap (graveCharacter : Prop) (hNotGrave : ¬ graveCharacter) :
    ¬ minorOffence (.imprisonmentMonths 120) ∧ ¬ majorOffence (.imprisonmentMonths 120) ∧
      ¬ heinousOffence graveCharacter (.imprisonmentMonths 120) := by
  refine ⟨?_, ?_, fun h => hNotGrave h.1⟩
  · change ¬ 120 ≤ 36
    decide +kernel
  · change ¬ (36 < 120 ∧ 120 ≤ 84)
    decide +kernel

theorem heinous_never_treated_as_bailable (graveCharacter : Prop) (maximum : MaximumPunishment)
    (h : heinousOffence graveCharacter maximum) : ¬ treatedAsBailable maximum := by
  intro hb
  have hd := offence_bands_disjoint maximum
  cases hb with
  | inl hMinor => exact hd.2.1 ⟨hMinor, h.2⟩
  | inr hMajor => exact hd.2.2 ⟨hMajor, h.2⟩

theorem bail_refusal_unavailable_up_to_sixteen (age : AgeAtAct) (graveCharacter : Prop)
    (maximum : MaximumPunishment) (grounds : Prop) (h : ¬ moreThanSixteen age) :
    ¬ heinousBailRefusalAvailable age graveCharacter maximum grounds :=
  fun hr => h hr.2.1

theorem bail_refusal_unavailable_for_adult (age : AgeAtAct) (graveCharacter : Prop)
    (maximum : MaximumPunishment) (grounds : Prop) (h : ¬ isChild age) :
    ¬ heinousBailRefusalAvailable age graveCharacter maximum grounds :=
  fun hr => h hr.1

/-- On the sixteenth birthday itself the s. 6(4) discretion is unavailable; the next instant it is. -/
theorem more_than_sixteen_boundary :
    ¬ moreThanSixteen ⟨16, false⟩ ∧ moreThanSixteen ⟨16, true⟩ := by
  refine ⟨fun h => ?_, Or.inr ⟨rfl, rfl⟩⟩
  cases h with
  | inl h => exact Nat.lt_irrefl 16 h
  | inr h => exact Bool.noConfusion h.2

theorem heinous_never_diverted (ageAtCommission : AgeAtAct) (graveCharacter : Prop)
    (maximum : MaximumPunishment) (h : heinousOffence graveCharacter maximum) :
    ¬ diversionEligible ageAtCommission maximum := by
  intro hd
  have hdis := offence_bands_disjoint maximum
  cases hd.2 with
  | inl hMinor => exact hdis.2.1 ⟨hMinor, h.2⟩
  | inr hMajor => exact hdis.2.2 ⟨hMajor.1, h.2⟩

theorem major_offence_diversion_cut_at_sixteen (ageAtCommission : AgeAtAct) (months : Nat)
    (hMajor : majorOffence (.imprisonmentMonths months)) (hAge : moreThanSixteen ageAtCommission) :
    ¬ diversionEligible ageAtCommission (.imprisonmentMonths months) := by
  intro hd
  cases hd.2 with
  | inl hMinor => exact (offence_bands_disjoint _).1 ⟨hMinor, hMajor⟩
  | inr h => exact h.2 hAge

theorem adult_never_diverted (ageAtCommission : AgeAtAct) (maximum : MaximumPunishment)
    (hAdult : ¬ isChild ageAtCommission) :
    ¬ diversionEligible ageAtCommission maximum :=
  fun hd => hAdult hd.1

/-- A 30-year-old adult is never diversion-eligible, even for a minor offence. -/
theorem thirty_year_old_not_diverted :
    ¬ diversionEligible ⟨30, false⟩ (.imprisonmentMonths 12) :=
  adult_never_diverted _ _ (by change ¬ 30 < 18; decide +kernel)

theorem no_death_for_juvenile_offender (facts : SentencingFacts)
    (h : isChild facts.ageAtCommission) : ¬ deathSentenceNotBarredBySection16 facts :=
  fun hNot => hNot h

/-- The bar survives the offender's eighteenth birthday and a capital offence. -/
theorem no_death_even_if_adult_at_sentencing :
    ¬ deathSentenceNotBarredBySection16 ⟨⟨17, true⟩, ⟨25, true⟩, .death⟩ :=
  no_death_for_juvenile_offender _ (by change 17 < 18; decide +kernel)

theorem restraint_never_beyond_twenty_four_hours (age : AgeAtAct)
    (escape heinous previous : Prop) (measure : RestraintMeasure)
    (recordedReasons inRehabOrObservationHome : Bool) (hours : Nat) (h : 24 < hours) :
    ¬ restraintPermitted age escape heinous previous measure recordedReasons
        inRehabOrObservationHome hours :=
  fun hr => Nat.not_le_of_gt h hr.2.2.2.2.2.2

theorem restraint_never_up_to_sixteen (age : AgeAtAct) (escape heinous previous : Prop)
    (measure : RestraintMeasure) (recordedReasons inRehabOrObservationHome : Bool)
    (hours : Nat) (h : ¬ moreThanSixteen age) :
    ¬ restraintPermitted age escape heinous previous measure recordedReasons
        inRehabOrObservationHome hours :=
  fun hr => h hr.2.2.1

theorem restraint_never_for_adult (age : AgeAtAct) (escape heinous previous : Prop)
    (measure : RestraintMeasure) (recordedReasons inRehabOrObservationHome : Bool)
    (hours : Nat) (h : ¬ isChild age) :
    ¬ restraintPermitted age escape heinous previous measure recordedReasons
        inRehabOrObservationHome hours :=
  fun hr => h hr.1

theorem restraint_never_without_recorded_reasons (age : AgeAtAct)
    (escape heinous previous : Prop) (measure : RestraintMeasure)
    (inRehabOrObservationHome : Bool) (hours : Nat) :
    ¬ restraintPermitted age escape heinous previous measure false
        inRehabOrObservationHome hours :=
  fun hr => Bool.noConfusion hr.2.2.2.2.1

theorem solitary_confinement_requires_rehab_or_observation_home (age : AgeAtAct)
    (escape heinous previous : Prop) (recordedReasons : Bool) (hours : Nat) :
    ¬ restraintPermitted age escape heinous previous .solitaryConfinement recordedReasons
        false hours :=
  fun hr => Bool.noConfusion (hr.2.2.2.2.2.1 rfl)

theorem handcuffing_permitted_with_recorded_reasons :
    restraintPermitted ⟨17, false⟩ True True False .handcuffing true false 12 :=
  ⟨by change 17 < 18; decide +kernel, trivial, Or.inl (by decide +kernel),
   Or.inl trivial, rfl, fun h => RestraintMeasure.noConfusion h, by decide +kernel⟩

/-! ### Comparison with adult bail on delay, CrPC s. 497(1) -/

open Statutes.CriminalProcedure (bailDelayMonths BailDelayFacts bailRequiredOnDelay)

theorem juvenile_clock_not_longer_than_any_adult_clock
    (offence : Statutes.CriminalProcedure.BailOffenceClass)
    (accused : Statutes.CriminalProcedure.BailAccusedClass) :
    juvenileBailDelayMonths ≤ bailDelayMonths offence accused := by
  cases offence <;> cases accused <;> decide +kernel

theorem juvenile_clock_vs_adult_schedule :
    juvenileBailDelayMonths * 2 = bailDelayMonths .notPunishableWithDeath .otherPerson ∧
    juvenileBailDelayMonths = bailDelayMonths .notPunishableWithDeath .woman ∧
    juvenileBailDelayMonths * 4 = bailDelayMonths .punishableWithDeath .otherPerson ∧
    juvenileBailDelayMonths * 2 = bailDelayMonths .punishableWithDeath .woman := by
  decide +kernel

theorem juvenile_clock_strictly_shorter_except_noncapital_woman
    (offence : Statutes.CriminalProcedure.BailOffenceClass)
    (accused : Statutes.CriminalProcedure.BailAccusedClass)
    (h : ¬ (offence = .notPunishableWithDeath ∧ accused = .woman)) :
    juvenileBailDelayMonths < bailDelayMonths offence accused := by
  cases offence <;> cases accused
  · exact absurd ⟨rfl, rfl⟩ h
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Any detention long enough for an adult delay clock already exceeds the juvenile clock. -/
theorem adult_delay_threshold_implies_juvenile_threshold
    (offence : Statutes.CriminalProcedure.BailOffenceClass)
    (accused : Statutes.CriminalProcedure.BailAccusedClass) (detention : Frac)
    (h : bailDelayMonths offence accused * detention.den < detention.num) :
    juvenileBailDelayMonths * detention.den < detention.num :=
  Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right detention.den (juvenile_clock_not_longer_than_any_adult_clock offence accused)) h

/-- Seven months' detention: delay bail is due to a juvenile but not, by delay,
to an adult man accused of a non-capital non-bailable offence. -/
theorem seven_months_juvenile_vs_adult :
    juvenileBailRequiredOnDelay ⟨⟨7, 1, by decide⟩, false, true⟩ ∧
    ¬ bailRequiredOnDelay
      { offenceClass := .notPunishableWithDeath, accusedClass := .otherPerson,
        isNonBailable := true, continuousDetentionMonths := ⟨7, 1, by decide⟩,
        trialConcluded := false, courtFindsDelayCausedByAccusedOrAgent := false,
        previousConvictionPunishableWithDeathOrLife := false,
        courtFindsHardenedDesperateOrDangerous := false,
        terrorismChargePunishableWithDeathOrLife := false } := by
  refine ⟨⟨by change 6 * 1 < 7; decide +kernel, rfl, rfl⟩, fun duty => ?_⟩
  have h : 12 * 1 < 7 := duty.1
  exact absurd h (by decide +kernel)

theorem juvenile_bail_not_required_at_exact_six_months (facts : JuvenileDelayFacts)
    (h : facts.continuousDetentionMonths.num =
      juvenileBailDelayMonths * facts.continuousDetentionMonths.den) :
    ¬ juvenileBailRequiredOnDelay facts := by
  intro duty
  have exceeds := duty.1
  rw [h] at exceeds
  exact Nat.lt_irrefl _ exceeds

theorem juvenile_trial_deadline_equals_bail_clock :
    juvenileTrialDeadlineMonths = juvenileBailDelayMonths := rfl

/-! # Part II — Control of Narcotic Substances Act, 1997, section 9 -/

def cnsaLifeMeaningText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9A(3)"
    pdfFile := cnsaPdf
    pdfPage := 19
    verbatim := "(3) Notwithstanding anything contained in any other law for time being in force, imprisonment for life under this Act means imprisonment in jail for the period of twenty-five years." }

/-- A term of imprisonment. Under s. 9A(3) life means twenty-five years (300 months). -/
inductive Term where
  | months (n : Nat)
  | life
  deriving DecidableEq, Repr

def Term.toMonths : Term → Nat
  | .months n => n
  | .life => 300

/-- A fixed term printed in s. 9 is always shorter than life. -/
def Term.wf : Term → Bool
  | .months n => Nat.blt n 300
  | .life => true

structure Punishment where
  minTerm : Term
  maxTerm : Term
  /-- Minimum fine in rupees (`0` when only a ceiling is printed). -/
  minFine : Nat
  /-- Maximum fine in rupees; `none` when no ceiling is printed. -/
  maxFine : Option Nat
  deriving DecidableEq, Repr

/-- A weight-slab table: `row p b rest` applies `p` to quantities up to and
including `b`, and `rest` to larger quantities. -/
inductive Schedule where
  | last (p : Punishment)
  | row (p : Punishment) (upTo : Nat) (rest : Schedule)

def Schedule.lookup : Schedule → Nat → Punishment
  | .last p, _ => p
  | .row p upTo rest, q => if q ≤ upTo then p else rest.lookup q

def Schedule.head : Schedule → Punishment
  | .last p => p
  | .row p _ _ => p

/-- Each row's `f`-value is at most the next row's. -/
def Schedule.chainLe (f : Punishment → Nat) : Schedule → Bool
  | .last _ => true
  | .row p _ rest => Nat.ble (f p) (f rest.head) && rest.chainLe f

/-- Each row's maximum term is exactly the next row's minimum term. -/
def Schedule.chained : Schedule → Bool
  | .last _ => true
  | .row p _ rest => Nat.beq p.maxTerm.toMonths rest.head.minTerm.toMonths && rest.chained

def Schedule.all (pred : Punishment → Bool) : Schedule → Bool
  | .last p => pred p
  | .row p _ rest => pred p && rest.all pred

theorem Schedule.lookup_of_all (pred : Punishment → Bool) :
    ∀ (s : Schedule), s.all pred = true → ∀ q, pred (s.lookup q) = true
  | .last _, h, _ => h
  | .row p b rest, h, q => by
    show pred (if q ≤ b then p else rest.lookup q) = true
    by_cases hq : q ≤ b
    · rw [if_pos hq]; exact band_left h
    · rw [if_neg hq]; exact Schedule.lookup_of_all pred rest (band_right h) q

theorem Schedule.head_le_lookup (f : Punishment → Nat) :
    ∀ (s : Schedule), s.chainLe f = true → ∀ q, f s.head ≤ f (s.lookup q)
  | .last _, _, _ => Nat.le_refl _
  | .row p b rest, h, q => by
    show f p ≤ f (if q ≤ b then p else rest.lookup q)
    by_cases hq : q ≤ b
    · rw [if_pos hq]; exact Nat.le_refl _
    · rw [if_neg hq]
      exact Nat.le_trans (Nat.le_of_ble_eq_true (band_left h))
        (Schedule.head_le_lookup f rest (band_right h) q)

/-- Slab monotonicity: a larger quantity never attracts a smaller `f`-value. -/
theorem Schedule.lookup_mono (f : Punishment → Nat) :
    ∀ (s : Schedule), s.chainLe f = true →
      ∀ q₁ q₂, q₁ ≤ q₂ → f (s.lookup q₁) ≤ f (s.lookup q₂)
  | .last _, _, _, _, _ => Nat.le_refl _
  | .row p b rest, h, q₁, q₂, hq => by
    show f (if q₁ ≤ b then p else rest.lookup q₁) ≤ f (if q₂ ≤ b then p else rest.lookup q₂)
    by_cases h₁ : q₁ ≤ b
    · rw [if_pos h₁]
      by_cases h₂ : q₂ ≤ b
      · rw [if_pos h₂]; exact Nat.le_refl _
      · rw [if_neg h₂]
        exact Nat.le_trans (Nat.le_of_ble_eq_true (band_left h))
          (Schedule.head_le_lookup f rest (band_right h) q₂)
    · have h₂ : ¬ q₂ ≤ b := fun h₂ => h₁ (Nat.le_trans hq h₂)
      rw [if_neg h₁, if_neg h₂]
      exact Schedule.lookup_mono f rest (band_right h) q₁ q₂ hq

theorem Term.eq_life_of_wf {t : Term} (hwf : t.wf = true) (h : 300 ≤ t.toMonths) :
    t = .life := by
  cases t with
  | months n =>
    have hn : n + 1 ≤ 300 := Nat.le_of_ble_eq_true hwf
    exact absurd (Nat.lt_of_lt_of_le hn h) (Nat.lt_irrefl _)
  | life => rfl

/-- A life-threshold for `g` (min or max term) at quantity `X`: below it the
term is a fixed term, from it onwards the term is life. -/
theorem Schedule.life_threshold_iff (s : Schedule) (g : Punishment → Term) (X : Nat)
    (hchain : s.chainLe (fun p => (g p).toMonths) = true)
    (hwf : s.all (fun p => (g p).wf) = true)
    (hbelow : (g (s.lookup (X - 1))).toMonths < 300)
    (hat : g (s.lookup X) = .life) (q : Nat) :
    g (s.lookup q) = .life ↔ X ≤ q := by
  constructor
  · intro hlife
    apply Nat.le_of_not_gt
    intro hq
    have hmono : (g (s.lookup q)).toMonths ≤ (g (s.lookup (X - 1))).toMonths :=
      Schedule.lookup_mono _ s hchain q (X - 1) (Nat.le_pred_of_lt hq)
    rw [hlife] at hmono
    exact Nat.not_le_of_gt hbelow hmono
  · intro hq
    have hmono : (g (s.lookup X)).toMonths ≤ (g (s.lookup q)).toMonths :=
      Schedule.lookup_mono _ s hchain X q hq
    rw [hat] at hmono
    exact Term.eq_life_of_wf (Schedule.lookup_of_all _ s hwf q) hmono

/-- Helper for writing rows: terms in months, fines in rupees. -/
private def pun (minTerm maxTerm : Term) (minFine : Nat) (maxFine : Option Nat) : Punishment :=
  ⟨minTerm, maxTerm, minFine, maxFine⟩

/-! ## s. 9(1) — narcotic drugs (quantities in whole grams)

The printed rows for narcotic drugs are whole-gram ranges ("Up to 999 grams",
"1000 grams to 9999 grams"), so a quantity is supplied in whole grams. The
literal rows do not mention fractional weights such as 999.5 grams; their
placement is a question of interpretation left outside this model. -/

inductive NarcoticDrug where
  | bhang
  | poppyStraw
  | charas
  | hashishOil
  | opium
  | heroinMorphine
  | cocaine
  deriving DecidableEq, Repr

def cnsaS9IntroText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1)"
    pdfFile := cnsaPdf
    pdfPage := 12
    verbatim := "Whoever contravenes the provisions of section 6,7 and 8 regarding narcotic drugs shall be punished with punishment as given in column (3) of the TABLE below with regard to offence committed as mentioned in column (2) thereof, namely:" }

def bhangText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1), TABLE, S. No. 1"
    pdfFile := cnsaPdf
    pdfPage := 12
    verbatim := "1 Bhang (a) Up to 999 grams. imprisonment which may extend to three years but shall not be less than six months along-with fine which may be up to ten thousand rupees. (b) 1000 grams to 9999 grams. imprisonment which may extend to seven years but shall not be less than three years along-with fine which may be up to one hundred thousand rupees but not less than ten thousand rupees. (c) 10000 grams to 19999 grams. imprisonment which may extend to fourteen years but shall not be less than seven years along-with fine which may be up to two hundred thousand rupees but not less than one hundred thousand rupees. (d) 20000 grams or more. imprisonment which may extend to life imprisonment but shall not be less than fourteen years along-with fine which shall not be less than two hundred thousand rupees." }

def bhangSchedule : Schedule :=
  .row (pun (.months 6) (.months 36) 0 (some 10000)) 999 <|
  .row (pun (.months 36) (.months 84) 10000 (some 100000)) 9999 <|
  .row (pun (.months 84) (.months 168) 100000 (some 200000)) 19999 <|
  .last (pun (.months 168) .life 200000 none)

def poppyStrawText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1), TABLE, S. No. 2"
    pdfFile := cnsaPdf
    pdfPage := 12
    verbatim := "2 Post or poppy straw (a) Up to 999 grams. imprisonment which may extend to four years but shall not be less than eight months along-with fine which may be up to twenty thousand rupees. (b) 1000 grams to 9999 grams. imprisonment which may extend to eight years but shall not be less than four years along-with fine which may be up to two hundred thousand rupees but shall not be less than twenty thousand rupees. (c) 10000 grams to 14999 grams. imprisonment which may extend to fourteen years but shall not be less than eight years along-with fine which may be up to three hundred thousand rupees but not less than two hundred thousand rupees. (d) 15000 grams or more. imprisonment which may extend to life imprisonment but shall not be less than fourteen years along-with fine which shall not be less than three hundred thousand rupees." }

def poppyStrawSchedule : Schedule :=
  .row (pun (.months 8) (.months 48) 0 (some 20000)) 999 <|
  .row (pun (.months 48) (.months 96) 20000 (some 200000)) 9999 <|
  .row (pun (.months 96) (.months 168) 200000 (some 300000)) 14999 <|
  .last (pun (.months 168) .life 300000 none)

def charasText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1), TABLE, S. No. 3"
    pdfFile := cnsaPdf
    pdfPage := 13
    verbatim := "3 Charas (a) Up to 499 grams. imprisonment which may extend to five years but shall not be less than ten months along-with fine which may be up to forty thousand rupees. (b) 500 grams to 999 grams. imprisonment which may extend to nine years but shall not be less than five years along-with fine which may be up to eighty thousand rupees but not less than forty thousand rupees. (c) 1000 grams to 4999 grams. imprisonment which may extend to fourteen years but shall not be less than nine years along-with fine which may be up to four hundred thousand rupees but not less than eighty thousand rupees. (d) 5000 grams to 9999 grams. imprisonment which may extend to twenty years but shall not be less than fourteen years along-with fine which may be up to eight hundred thousand rupees but not less than four hundred thousand rupees. (e) 10000 grams or more. imprisonment which may extend to life imprisonment but shall not be less than twenty years along-with fine which shall not be less than eight hundred thousand rupees." }

def charasSchedule : Schedule :=
  .row (pun (.months 10) (.months 60) 0 (some 40000)) 499 <|
  .row (pun (.months 60) (.months 108) 40000 (some 80000)) 999 <|
  .row (pun (.months 108) (.months 168) 80000 (some 400000)) 4999 <|
  .row (pun (.months 168) (.months 240) 400000 (some 800000)) 9999 <|
  .last (pun (.months 240) .life 800000 none)

def hashishOilText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1), TABLE, S. No. 4"
    pdfFile := cnsaPdf
    pdfPage := 13
    verbatim := "4 Hashish oil and liquid Hashish (a) Up to 499 grams. imprisonment which may extend to seven years but shall not be less than fourteen months along-with fine which may be up to forty thousand rupees. (b) 500 grams to 999 grams. imprisonment which may extend to fourteen years but shall not be less than seven years along-with fine which may be up to eighty thousand rupees but not less than forty thousand rupees. (c) 1000 grams to 4999 grams. imprisonment which may extend to twenty years but shall not be less than fourteen years along-with fine which may be up to four hundred thousand rupees but not less than eighty thousand rupees. (d) 5000 grams or more. imprisonment which may extend to life imprisonment but shall not be less than twenty years along-with fine which shall not be less than four hundred thousand rupees." }

def hashishOilSchedule : Schedule :=
  .row (pun (.months 14) (.months 84) 0 (some 40000)) 499 <|
  .row (pun (.months 84) (.months 168) 40000 (some 80000)) 999 <|
  .row (pun (.months 168) (.months 240) 80000 (some 400000)) 4999 <|
  .last (pun (.months 240) .life 400000 none)

def opiumRowAText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1), TABLE, S. No. 5(a)"
    pdfFile := cnsaPdf
    pdfPage := 13
    verbatim := "5 Opium (a) Up to 499 grams. imprisonment which may extend to six years but shall not be less than one year along-with fine which may be up to fifty thousand rupees." }

def opiumRowsBToFText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1), TABLE, S. No. 5(b)–(f)"
    pdfFile := cnsaPdf
    pdfPage := 14
    verbatim := "(b) 500 grams to 999 grams. imprisonment which may extend to nine years but shall not be less than six years along-with fine which may be up to one hundred thousand rupees but not less than fifty thousand rupees. (c) 1000 grams to 2999 grams. imprisonment which may extend to twelve years but shall not be less than nine years along-with fine which may be up to three hundred thousand rupees but not less than one hundred thousand rupees. (d) 3000 grams to 4999 grams. imprisonment which may extend to fifteen years but shall not be less than twelve years along-with fine which may be up to five hundred thousand rupees but not less than three hundred thousand rupees. (e) 5000 grams to 7999 grams. imprisonment which may extend to twenty years but shall not be less than fifteen years along-with fine which may be up to eight hundred thousand rupees but not less than five hundred thousand rupees. (f) 8000 grams or more. imprisonment which may extend to life imprisonment but shall not be less than twenty years along-with fine which shall not be less than eight hundred thousand rupees." }

def opiumSchedule : Schedule :=
  .row (pun (.months 12) (.months 72) 0 (some 50000)) 499 <|
  .row (pun (.months 72) (.months 108) 50000 (some 100000)) 999 <|
  .row (pun (.months 108) (.months 144) 100000 (some 300000)) 2999 <|
  .row (pun (.months 144) (.months 180) 300000 (some 500000)) 4999 <|
  .row (pun (.months 180) (.months 240) 500000 (some 800000)) 7999 <|
  .last (pun (.months 240) .life 800000 none)

def heroinRowsAToEText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1), TABLE, S. No. 6(a)–(e)"
    pdfFile := cnsaPdf
    pdfPage := 14
    verbatim := "6 Heroin and morphine (a) Up to 99 grams. imprisonment which may extend to seven years but shall not be less than eighteen months along-with fine which may be up to twenty five thousand rupees. (b) 100 grams to 499 grams. imprisonment which may extend to ten years but shall not be less than seven years along-with fine which may be up to one hundred and twenty-five thousand rupees but not less than twenty five thousand rupees. (c) 500 grams to 1999 grams. imprisonment which may extend to fourteen years but shall not be less than ten years along-with fine which may be up to five hundred thousand rupees but not less than one hundred and twenty-five thousand rupees. (d) 2000 grams to 3999 grams. imprisonment which may extend to twenty years but shall not be less than fourteen years along-with fine which may be up to one million rupees but not less than five hundred thousand rupees. (e) 4000 grams to 5999 grams. imprisonment may be for life but shall not be less than twenty years along-with fine which may be up to one and half million rupees but shall not be less than one million rupees." }

def heroinRowFText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1), TABLE, S. No. 6(f); footnote 1"
    pdfFile := cnsaPdf
    pdfPage := 15
    verbatim := "(f) 6000 grams or more. * * * imprisonment which shall not be less than life along-with fine which may extend to two million but shall not be less than one and half million rupees. | Omitted by Act XXXVIII of 2023, s.2." }

def heroinMorphineSchedule : Schedule :=
  .row (pun (.months 18) (.months 84) 0 (some 25000)) 99 <|
  .row (pun (.months 84) (.months 120) 25000 (some 125000)) 499 <|
  .row (pun (.months 120) (.months 168) 125000 (some 500000)) 1999 <|
  .row (pun (.months 168) (.months 240) 500000 (some 1000000)) 3999 <|
  .row (pun (.months 240) .life 1000000 (some 1500000)) 5999 <|
  .last (pun .life .life 1500000 (some 2000000))

def cocaineText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1), TABLE, S. No. 7"
    pdfFile := cnsaPdf
    pdfPage := 15
    verbatim := "7 Cocaine (a) Up to 99 grams. imprisonment which may extend to seven years but shall not be less than eighteen months along-with fine up to fifty thousand rupees. (b) 100 grams to 999 grams. imprisonment which may extend to fifteen years but shall not be less than seven years along-with fine which may be up to five hundred thousand rupees but not less than fifty thousand rupees. (c) 1000 grams to 4999 grams. imprisonment which may extend to twenty years but shall not be less than fifteen years along-with fine which may be up to two million and five hundred thousand rupees but not less than five hundred thousand rupees. | (d) 5000 grams or more. * * * imprisonment for life but imprisonment shall not be less than twenty years along-with fine which shall not be less than two million and five hundred thousand rupees." }

def cocaineSchedule : Schedule :=
  .row (pun (.months 18) (.months 84) 0 (some 50000)) 99 <|
  .row (pun (.months 84) (.months 180) 50000 (some 500000)) 999 <|
  .row (pun (.months 180) (.months 240) 500000 (some 2500000)) 4999 <|
  .last (pun (.months 240) .life 2500000 none)

def narcoticSchedule : NarcoticDrug → Schedule
  | .bhang => bhangSchedule
  | .poppyStraw => poppyStrawSchedule
  | .charas => charasSchedule
  | .hashishOil => hashishOilSchedule
  | .opium => opiumSchedule
  | .heroinMorphine => heroinMorphineSchedule
  | .cocaine => cocaineSchedule

/-! ## s. 9(2) — psychotropic substances (quantities in milligrams) -/

def psychotropicRow1Text : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(2), TABLE, Sr. No. 1"
    pdfFile := cnsaPdf
    pdfPage := 15
    verbatim := "(2) Whoever contravenes the provisions of sections 6, 7 and 8 regarding psychotropic substances shall be punished with punishment as given in column (3) of the TABLE below with regard to quantity of psychotropic substances given in column (2) thereof, namely: | 1 Up to 20 grams. Imprisonment which may extend to one year but shall not be less than two months along-with fine which may be up to fifty thousand rupees." }

def psychotropicRows2To9Text : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(2), TABLE, Sr. Nos. 2–9"
    pdfFile := cnsaPdf
    pdfPage := 16
    verbatim := "2 More than 20 grams and up to 50 grams. Imprisonment which may extend to two years but shall not be less than one year along-with fine which may be up to one hundred thousand rupees. 3 More than 50-grams and up to 100 grams. Imprisonment which may extend to three years but shall not be less than two years along-with fine which may be up to two hundred thousand rupees. 4 More than 100-grams and up to 500 grams. Imprisonment which may extend to five years but shall not be less than three years along-with fine which may be up to four hundred thousand rupees. 5 More than 500-grams and up to one kilo grams. Imprisonment which may extend to seven years but shall not be less than five years along-with fine which may be up to eight hundred thousand rupees. 6 More than one kilo grams and up to two kilo grams. Imprisonment which may extend to ten years but shall not be less than seven years along-with fine which may be up to twelve hundred thousand rupees. 7 More than two kilo grams and up to three kilo grams. Imprisonment which may extend to fourteen years but shall not be less than ten years along-with fine which may be up to sixteen hundred thousand rupees. 8 More than three kilo grams and up to four kilo grams. Imprisonment which may extend to twenty years but shall not be less than fourteen years along-with fine which may be up to eighteen hundred thousand rupees. 9 Exceeding four kilo grams. Imprisonment which shall not be less than life imprisonment along-with fine which shall not be less than two million rupees." }

def psychotropicSchedule : Schedule :=
  .row (pun (.months 2) (.months 12) 0 (some 50000)) 20000 <|
  .row (pun (.months 12) (.months 24) 0 (some 100000)) 50000 <|
  .row (pun (.months 24) (.months 36) 0 (some 200000)) 100000 <|
  .row (pun (.months 36) (.months 60) 0 (some 400000)) 500000 <|
  .row (pun (.months 60) (.months 84) 0 (some 800000)) 1000000 <|
  .row (pun (.months 84) (.months 120) 0 (some 1200000)) 2000000 <|
  .row (pun (.months 120) (.months 168) 0 (some 1600000)) 3000000 <|
  .row (pun (.months 168) (.months 240) 0 (some 1800000)) 4000000 <|
  .last (pun .life .life 2000000 none)

/-! ## s. 9(3) — controlled substances (quantities in milligrams) -/

def controlledTableIText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(3), TABLE-I"
    pdfFile := cnsaPdf
    pdfPage := 17
    verbatim := "1 Up to 100 grams. Imprisonment which may extend to six months but shall not be less than two months along-with fine which may be up to twenty-five thousand rupees. 2 More than 100 grams and up to 500 grams. Imprisonment which may extend to one year but shall not be less than six months along-with fine which may be up to fifty thousand rupees. 3 More than 500 grams and up to one kilo grams. Imprisonment which may extend to three years but shall not be less than one year along-with fine which may be up to one hundred thousand rupees. 4 More than one kilo grams and up to two kilo grams. Imprisonment which may extend to five years but shall not be less than three years along-with fine which may be up to one hundred and fifty thousand rupees. 5 More than two kilo grams and up to five kilo grams. Imprisonment which may extend to seven years but shall not be less than five years along-with fine which may be up to three hundred thousand rupees. 6 More than five kilo grams and up to seven kilo grams. Imprisonment which may extend to ten years but shall not be less than seven years along-with fine which may be up to five hundred thousand rupees. 7 More than seven kilo grams and up to ten kilo grams. Imprisonment which may extend to fourteen years but shall not be less than ten years along-with fine which may be up to seven hundred thousand rupees. 8 Exceeding ten kilo grams. Imprisonment which shall not be less than life imprisonment along-with fine which may be up to one million rupees." }

def controlledTableISchedule : Schedule :=
  .row (pun (.months 2) (.months 6) 0 (some 25000)) 100000 <|
  .row (pun (.months 6) (.months 12) 0 (some 50000)) 500000 <|
  .row (pun (.months 12) (.months 36) 0 (some 100000)) 1000000 <|
  .row (pun (.months 36) (.months 60) 0 (some 150000)) 2000000 <|
  .row (pun (.months 60) (.months 84) 0 (some 300000)) 5000000 <|
  .row (pun (.months 84) (.months 120) 0 (some 500000)) 7000000 <|
  .row (pun (.months 120) (.months 168) 0 (some 700000)) 10000000 <|
  .last (pun .life .life 0 (some 1000000))

def controlledTableIIRows1To2Text : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(3), TABLE-II, Sr. Nos. 1–2"
    pdfFile := cnsaPdf
    pdfPage := 17
    verbatim := "1 Up to one kilo grams. Imprisonment which may extend to six months but shall not be less than two months along-with fine which may be up to ten thousand rupees. 2 More than one kilo grams and up to three kilo grams. Imprisonment which may extend to one year but shall not be less than six months along-with fine which may be up to fifty thousand rupees." }

def controlledTableIIRows3To8Text : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(3), TABLE-II, Sr. Nos. 3–8"
    pdfFile := cnsaPdf
    pdfPage := 18
    verbatim := "3 More than three kilo grams and up to five kilo grams. Imprisonment which may extend to three years but shall not be less than one year along-with fine which may be up to one hundred thousand rupees. 4 More than five kilo grams and up to ten kilo grams. Imprisonment which may extend to five years but shall not be less than three years along-with fine which may be up to two hundred thousand rupees. 5 More than ten kilo grams and up to twenty kilo grams. Imprisonment which may extend to seven years but shall not be less than five years along-with fine which may be up to three hundred thousand rupees. 6 More than twenty kilo grams and up to thirty kilo grams. Imprisonment which may extend to ten years but shall not be less than five years along-with fine which may be up to five hundred thousand rupees. 7 More than thirty kilo grams and up to fifty kilo grams. Imprisonment which may extend to fourteen years but shall not be less than ten years along-with fine which may be up to seven hundred thousand rupees. 8 Exceeding fifty kilo grams. Imprisonment shall not be less than life imprisonment along-with fine which may be up to one million rupees." }

def controlledTableIISchedule : Schedule :=
  .row (pun (.months 2) (.months 6) 0 (some 10000)) 1000000 <|
  .row (pun (.months 6) (.months 12) 0 (some 50000)) 3000000 <|
  .row (pun (.months 12) (.months 36) 0 (some 100000)) 5000000 <|
  .row (pun (.months 36) (.months 60) 0 (some 200000)) 10000000 <|
  .row (pun (.months 60) (.months 84) 0 (some 300000)) 20000000 <|
  .row (pun (.months 60) (.months 120) 0 (some 500000)) 30000000 <|
  .row (pun (.months 120) (.months 168) 0 (some 700000)) 50000000 <|
  .last (pun .life .life 0 (some 1000000))

/-! ## All section 9 tables -/

inductive ControlledTable where
  | tableI
  | tableII
  deriving DecidableEq, Repr

/-- Narcotic-drug quantities are whole grams; the others are milligrams. -/
inductive Section9Table where
  | narcotic (drug : NarcoticDrug)
  | psychotropic
  | controlled (table : ControlledTable)
  deriving DecidableEq, Repr

def section9Schedule : Section9Table → Schedule
  | .narcotic d => narcoticSchedule d
  | .psychotropic => psychotropicSchedule
  | .controlled .tableI => controlledTableISchedule
  | .controlled .tableII => controlledTableIISchedule

def section9Punishment (t : Section9Table) (quantity : Nat) : Punishment :=
  (section9Schedule t).lookup quantity

/-- `(minimum, maximum)` term in months; life counts as 300 under s. 9A(3). -/
def termMonths (t : Section9Table) (quantity : Nat) : Nat × Nat :=
  ((section9Punishment t quantity).minTerm.toMonths, (section9Punishment t quantity).maxTerm.toMonths)

private theorem section9_minTerm_chain (t : Section9Table) :
    (section9Schedule t).chainLe (fun p => p.minTerm.toMonths) = true := by
  cases t with
  | narcotic d => cases d <;> rfl
  | psychotropic => rfl
  | controlled c => cases c <;> rfl

private theorem section9_maxTerm_chain (t : Section9Table) :
    (section9Schedule t).chainLe (fun p => p.maxTerm.toMonths) = true := by
  cases t with
  | narcotic d => cases d <;> rfl
  | psychotropic => rfl
  | controlled c => cases c <;> rfl

private theorem section9_minFine_chain (t : Section9Table) :
    (section9Schedule t).chainLe (fun p => p.minFine) = true := by
  cases t with
  | narcotic d => cases d <;> rfl
  | psychotropic => rfl
  | controlled c => cases c <;> rfl

private theorem section9_terms_wf (t : Section9Table) :
    (section9Schedule t).all (fun p => p.minTerm.wf && p.maxTerm.wf &&
      Nat.ble p.minTerm.toMonths p.maxTerm.toMonths) = true := by
  cases t with
  | narcotic d => cases d <;> rfl
  | psychotropic => rfl
  | controlled c => cases c <;> rfl

private theorem section9_maxTerm_wf (t : Section9Table) :
    (section9Schedule t).all (fun p => p.maxTerm.wf) = true := by
  cases t with
  | narcotic d => cases d <;> rfl
  | psychotropic => rfl
  | controlled c => cases c <;> rfl

private theorem section9_minTerm_wf (t : Section9Table) :
    (section9Schedule t).all (fun p => p.minTerm.wf) = true := by
  cases t with
  | narcotic d => cases d <;> rfl
  | psychotropic => rfl
  | controlled c => cases c <;> rfl

/-! ## Section 9 theorems -/

theorem life_is_twenty_five_years : Term.life.toMonths = 25 * 12 := rfl

theorem section9_min_term_monotone (t : Section9Table) {q₁ q₂ : Nat} (h : q₁ ≤ q₂) :
    (section9Punishment t q₁).minTerm.toMonths ≤ (section9Punishment t q₂).minTerm.toMonths :=
  Schedule.lookup_mono _ _ (section9_minTerm_chain t) q₁ q₂ h

theorem section9_max_term_monotone (t : Section9Table) {q₁ q₂ : Nat} (h : q₁ ≤ q₂) :
    (section9Punishment t q₁).maxTerm.toMonths ≤ (section9Punishment t q₂).maxTerm.toMonths :=
  Schedule.lookup_mono _ _ (section9_maxTerm_chain t) q₁ q₂ h

theorem section9_min_fine_monotone (t : Section9Table) {q₁ q₂ : Nat} (h : q₁ ≤ q₂) :
    (section9Punishment t q₁).minFine ≤ (section9Punishment t q₂).minFine :=
  Schedule.lookup_mono _ _ (section9_minFine_chain t) q₁ q₂ h

/-- In every row the minimum never exceeds the maximum, and no term exceeds life. -/
theorem section9_min_le_max_le_life (t : Section9Table) (q : Nat) :
    (section9Punishment t q).minTerm.toMonths ≤ (section9Punishment t q).maxTerm.toMonths ∧
    (section9Punishment t q).maxTerm.toMonths ≤ Term.life.toMonths := by
  have h := Schedule.lookup_of_all _ _ (section9_terms_wf t) q
  refine ⟨Nat.le_of_ble_eq_true (band_right h), ?_⟩
  have hwf : (section9Punishment t q).maxTerm.wf = true := band_right (band_left h)
  revert hwf
  cases (section9Punishment t q).maxTerm with
  | months n => exact fun hwf => Nat.le_of_lt (Nat.le_of_ble_eq_true hwf)
  | life => exact fun _ => Nat.le_refl _

/-- Every narcotic-drug table is seamless: each slab's maximum term is exactly
the next slab's minimum term. -/
theorem narcotic_slabs_chained (d : NarcoticDrug) : (narcoticSchedule d).chained = true := by
  cases d <;> rfl

/-- The psychotropic and controlled tables are not seamless: a jump from 20 or
14 years to life, and in Table-II an overlap (row 5 up to 7 years, row 6 from 5 years). -/
theorem psychotropic_and_controlled_slabs_not_chained :
    psychotropicSchedule.chained = false ∧
    controlledTableISchedule.chained = false ∧
    controlledTableIISchedule.chained = false ∧
    termMonths .psychotropic 4000000 = (168, 240) ∧
    termMonths .psychotropic 4000001 = (300, 300) ∧
    termMonths (.controlled .tableII) 20000000 = (60, 84) ∧
    termMonths (.controlled .tableII) 20000001 = (60, 120) := by
  decide +kernel

theorem bhang_boundaries :
    [999, 1000, 9999, 10000, 19999, 20000].map (termMonths (.narcotic .bhang)) =
      [(6, 36), (36, 84), (36, 84), (84, 168), (84, 168), (168, 300)] := rfl

theorem poppy_straw_boundaries :
    [999, 1000, 9999, 10000, 14999, 15000].map (termMonths (.narcotic .poppyStraw)) =
      [(8, 48), (48, 96), (48, 96), (96, 168), (96, 168), (168, 300)] := rfl

theorem charas_boundaries :
    [499, 500, 999, 1000, 4999, 5000, 9999, 10000].map (termMonths (.narcotic .charas)) =
      [(10, 60), (60, 108), (60, 108), (108, 168), (108, 168), (168, 240), (168, 240),
        (240, 300)] := rfl

theorem hashish_oil_boundaries :
    [499, 500, 999, 1000, 4999, 5000].map (termMonths (.narcotic .hashishOil)) =
      [(14, 84), (84, 168), (84, 168), (168, 240), (168, 240), (240, 300)] := rfl

theorem opium_boundaries :
    [499, 500, 999, 1000, 2999, 3000, 4999, 5000, 7999, 8000].map
        (termMonths (.narcotic .opium)) =
      [(12, 72), (72, 108), (72, 108), (108, 144), (108, 144), (144, 180), (144, 180),
        (180, 240), (180, 240), (240, 300)] := rfl

theorem heroin_morphine_boundaries :
    [99, 100, 499, 500, 1999, 2000, 3999, 4000, 5999, 6000].map
        (termMonths (.narcotic .heroinMorphine)) =
      [(18, 84), (84, 120), (84, 120), (120, 168), (120, 168), (168, 240), (168, 240),
        (240, 300), (240, 300), (300, 300)] := rfl

theorem cocaine_boundaries :
    [99, 100, 999, 1000, 4999, 5000].map (termMonths (.narcotic .cocaine)) =
      [(18, 84), (84, 180), (84, 180), (180, 240), (180, 240), (240, 300)] := rfl

theorem psychotropic_boundaries :
    [20000, 20001, 50000, 50001, 100000, 100001, 500000, 500001, 1000000, 1000001,
        2000000, 2000001, 3000000, 3000001, 4000000, 4000001].map
        (termMonths .psychotropic) =
      [(2, 12), (12, 24), (12, 24), (24, 36), (24, 36), (36, 60), (36, 60), (60, 84),
        (60, 84), (84, 120), (84, 120), (120, 168), (120, 168), (168, 240), (168, 240),
        (300, 300)] := rfl

theorem controlled_table_I_boundaries :
    [100000, 100001, 500000, 500001, 1000000, 1000001, 2000000, 2000001, 5000000, 5000001,
        7000000, 7000001, 10000000, 10000001].map (termMonths (.controlled .tableI)) =
      [(2, 6), (6, 12), (6, 12), (12, 36), (12, 36), (36, 60), (36, 60), (60, 84), (60, 84),
        (84, 120), (84, 120), (120, 168), (120, 168), (300, 300)] := rfl

theorem controlled_table_II_boundaries :
    [1000000, 1000001, 3000000, 3000001, 5000000, 5000001, 10000000, 10000001, 20000000,
        20000001, 30000000, 30000001, 50000000, 50000001].map
        (termMonths (.controlled .tableII)) =
      [(2, 6), (6, 12), (6, 12), (12, 36), (12, 36), (36, 60), (36, 60), (60, 84), (60, 84),
        (60, 120), (60, 120), (120, 168), (120, 168), (300, 300)] := rfl

/-- The smallest quantity at which life imprisonment becomes the maximum. -/
def lifeAvailableFrom : Section9Table → Nat
  | .narcotic .bhang => 20000
  | .narcotic .poppyStraw => 15000
  | .narcotic .charas => 10000
  | .narcotic .hashishOil => 5000
  | .narcotic .opium => 8000
  | .narcotic .heroinMorphine => 4000
  | .narcotic .cocaine => 5000
  | .psychotropic => 4000001
  | .controlled .tableI => 10000001
  | .controlled .tableII => 50000001

private theorem life_available_below (t : Section9Table) :
    (section9Punishment t (lifeAvailableFrom t - 1)).maxTerm.toMonths < 300 := by
  cases t with
  | narcotic d => cases d <;> decide +kernel
  | psychotropic => decide +kernel
  | controlled c => cases c <;> decide +kernel

private theorem life_available_at (t : Section9Table) :
    (section9Punishment t (lifeAvailableFrom t)).maxTerm = .life := by
  cases t with
  | narcotic d => cases d <;> rfl
  | psychotropic => rfl
  | controlled c => cases c <;> rfl

/-- Under the unaggravated base table, life imprisonment is available exactly
from the printed threshold onward (the s. 9(2) repeat-offender proviso over 2 kg
and s. 9(3) repeat-offender proviso over 6 kg can trigger life earlier, and the
s. 9(1)/(2) near-school, repeat-offender, and trafficking provisos elevate the
floor to the slab maximum). -/
theorem section9_life_available_iff (t : Section9Table) (q : Nat) :
    (section9Punishment t q).maxTerm = .life ↔ lifeAvailableFrom t ≤ q :=
  Schedule.life_threshold_iff (section9Schedule t) (fun p => p.maxTerm) (lifeAvailableFrom t)
    (section9_maxTerm_chain t) (section9_maxTerm_wf t) (life_available_below t)
    (life_available_at t) q

/-- Among narcotic drugs, under the unaggravated base table, only
heroin/morphine has a mandatory-life slab (6000 g or more). -/
theorem heroin_life_mandatory_iff (q : Nat) :
    (section9Punishment (.narcotic .heroinMorphine) q).minTerm = .life ↔ 6000 ≤ q :=
  Schedule.life_threshold_iff _ (fun p => p.minTerm) 6000
    (section9_minTerm_chain (.narcotic .heroinMorphine))
    (section9_minTerm_wf (.narcotic .heroinMorphine)) (by decide +kernel) rfl q

theorem psychotropic_life_mandatory_iff (mg : Nat) :
    (section9Punishment .psychotropic mg).minTerm = .life ↔ 4000001 ≤ mg :=
  Schedule.life_threshold_iff _ (fun p => p.minTerm) 4000001
    (section9_minTerm_chain .psychotropic) (section9_minTerm_wf .psychotropic)
    (by decide +kernel) rfl mg

theorem controlled_table_I_life_mandatory_iff (mg : Nat) :
    (section9Punishment (.controlled .tableI) mg).minTerm = .life ↔ 10000001 ≤ mg :=
  Schedule.life_threshold_iff _ (fun p => p.minTerm) 10000001
    (section9_minTerm_chain (.controlled .tableI)) (section9_minTerm_wf (.controlled .tableI))
    (by decide +kernel) rfl mg

theorem controlled_table_II_life_mandatory_iff (mg : Nat) :
    (section9Punishment (.controlled .tableII) mg).minTerm = .life ↔ 50000001 ≤ mg :=
  Schedule.life_threshold_iff _ (fun p => p.minTerm) 50000001
    (section9_minTerm_chain (.controlled .tableII)) (section9_minTerm_wf (.controlled .tableII))
    (by decide +kernel) rfl mg

private def minTermNotLife (p : Punishment) : Bool :=
  match p.minTerm with
  | .life => false
  | .months _ => true

/-- Under the unaggravated base table, no narcotic drug other than
heroin/morphine carries a mandatory-life floor (however, in any slab whose base
maximum is life imprisonment, the s. 9(1) near-school and repeat-offender
provisos and the s. 9(3) cross-border trafficking proviso can trigger mandatory
life earlier). -/
theorem other_narcotics_never_mandatory_life (d : NarcoticDrug)
    (h : d ≠ .heroinMorphine) (q : Nat) :
    (section9Punishment (.narcotic d) q).minTerm ≠ .life := by
  have hall : (narcoticSchedule d).all minTermNotLife = true := by
    cases d
    case heroinMorphine => exact absurd rfl h
    all_goals rfl
  have hq : minTermNotLife ((narcoticSchedule d).lookup q) = true :=
    Schedule.lookup_of_all _ _ hall q
  intro hlife
  unfold minTermNotLife at hq
  rw [show ((narcoticSchedule d).lookup q).minTerm = .life from hlife] at hq
  exact Bool.noConfusion hq

/-! ## Section 9 provisos -/

def narcoticProvisosText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(1), provisos"
    pdfFile := cnsaPdf
    pdfPage := 15
    verbatim := "Provided that if an offence is committed relating to narcotic drug inside or near a school, college, university, educational setting or any other educational institution maximum punishment provided for that offence shall be awarded: Provided further that if any person who has previously been convicted for any offence under this Act is subsequently convicted for the offence relating to narcotic drug, he shall be convicted with maximum punishment provided for that offence." }

def traffickingProvisoText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(3), third proviso"
    pdfFile := cnsaPdf
    pdfPage := 18
    verbatim := "Provided further also that if any accused is found guilty of trafficking narcotic drug, psychotropic substance or controlled substance into Pakistan or from Pakistan, he shall be convicted with maximum punishment provided for that offence." }

structure Aggravation where
  nearEducationalInstitution : Bool
  previouslyConvictedUnderAct : Bool
  traffickingIntoOrFromPakistan : Bool
  deriving DecidableEq, Repr

def Aggravation.none : Aggravation := ⟨false, false, false⟩

/-- `(minimum, maximum)` term for a narcotic drug after the provisos. -/
def narcoticTermRange (d : NarcoticDrug) (grams : Nat) (a : Aggravation) : Term × Term :=
  if (a.nearEducationalInstitution || a.previouslyConvictedUnderAct ||
      a.traffickingIntoOrFromPakistan) = true then
    ((narcoticSchedule d).lookup grams |>.maxTerm, (narcoticSchedule d).lookup grams |>.maxTerm)
  else
    ((narcoticSchedule d).lookup grams |>.minTerm, (narcoticSchedule d).lookup grams |>.maxTerm)

def psychotropicProvisosText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(2), provisos"
    pdfFile := cnsaPdf
    pdfPage := 16
    verbatim := "Provided that if any offence is committed relating to psychotropic substance inside or near a school, college, university, educational setting or any other educational institution, he shall be punishable with maximum punishment provided for that offence: Provided further that if any person who has previously been convicted for any offence under this Act is subsequently convicted for the offence relating to psychotropic substance and quantity does not exceed two kilograms than he shall be convicted with maximum punishment provided for that offence: Provided also that if the quantity of psychotropic substance in subsequent offence exceeds two kilograms, the punishment shall not be less than life imprisonment. Provided furher that if recovered psychotropic substance is methamphetamine (ICE) given at serial number 47 of the Schedule-I to this Act and quantity exceeds four kilograms, punishment shall be life imprisonment and fine which may not be less than two and half million." }

/-- `(minimum, maximum)` term for a psychotropic substance after the s. 9(2)
and s. 9(3) third provisos. Modeling note: the s. 9(2) near-school proviso uses
the wording `"shall be punishable with maximum punishment"`, which differs
slightly from s. 9(1)'s `"maximum punishment ... shall be awarded"`; treating
both as imposing a mandatory maximum is a modeling reading of the statutory text. -/
def psychotropicTermRange (mg : Nat) (methamphetamine : Bool) (a : Aggravation) : Term × Term :=
  if (methamphetamine && Nat.blt 4000000 mg) = true ∨
      (a.previouslyConvictedUnderAct && Nat.blt 2000000 mg) = true then
    (.life, .life)
  else if (a.nearEducationalInstitution || a.previouslyConvictedUnderAct ||
      a.traffickingIntoOrFromPakistan) = true then
    (psychotropicSchedule.lookup mg |>.maxTerm, psychotropicSchedule.lookup mg |>.maxTerm)
  else
    (psychotropicSchedule.lookup mg |>.minTerm, psychotropicSchedule.lookup mg |>.maxTerm)

/-- Minimum fine in rupees after the methamphetamine (ICE) proviso. -/
def psychotropicMinFine (mg : Nat) (methamphetamine : Bool) : Nat :=
  if (methamphetamine && Nat.blt 4000000 mg) = true then 2500000
  else (psychotropicSchedule.lookup mg).minFine

def controlledProvisosText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9(3), first and second provisos"
    pdfFile := cnsaPdf
    pdfPage := 18
    verbatim := "Provided that if any person who has previously been convicted for any offence under this Act, is subsequently convicted for the offence relating to controlled substances and quantity does not exceed from six kilograms then he shall be convicted with maximum punishment provided for that offence: Provided further that when the quantity of controlled substances in subsequent offence exceeds from six kilograms the accused shall be punished not less than life imprisonment:" }

/-- Sub-section (3) has no educational-institution proviso. -/
def controlledTermRange (c : ControlledTable) (mg : Nat) (a : Aggravation) : Term × Term :=
  if (a.previouslyConvictedUnderAct && Nat.blt 6000000 mg) = true then
    (.life, .life)
  else if (a.previouslyConvictedUnderAct || a.traffickingIntoOrFromPakistan) = true then
    ((section9Schedule (.controlled c)).lookup mg |>.maxTerm,
      (section9Schedule (.controlled c)).lookup mg |>.maxTerm)
  else
    ((section9Schedule (.controlled c)).lookup mg |>.minTerm,
      (section9Schedule (.controlled c)).lookup mg |>.maxTerm)

theorem narcotic_aggravation_collapses_range (d : NarcoticDrug) (grams : Nat) (a : Aggravation)
    (h : (a.nearEducationalInstitution || a.previouslyConvictedUnderAct ||
      a.traffickingIntoOrFromPakistan) = true) :
    (narcoticTermRange d grams a).1 = (narcoticTermRange d grams a).2 := by
  unfold narcoticTermRange
  rw [if_pos h]

/-- Near a school, 4 kg of heroin attracts life, not the ordinary 20-year floor. -/
theorem heroin_four_kg_near_school_is_life :
    narcoticTermRange .heroinMorphine 4000 ⟨true, false, false⟩ = (.life, .life) ∧
    narcoticTermRange .heroinMorphine 4000 Aggravation.none = (.months 240, .life) := by
  decide +kernel

/-- A repeat psychotropic offender faces a cliff at two kilograms. -/
theorem psychotropic_repeat_offender_two_kg_cliff :
    psychotropicTermRange 2000000 false ⟨false, true, false⟩ = (.months 120, .months 120) ∧
    psychotropicTermRange 2000001 false ⟨false, true, false⟩ = (.life, .life) ∧
    psychotropicTermRange 2000001 false Aggravation.none = (.months 120, .months 168) := by
  decide +kernel

theorem methamphetamine_over_four_kg :
    psychotropicTermRange 4000001 true Aggravation.none = (.life, .life) ∧
    psychotropicMinFine 4000001 true = 2500000 ∧
    psychotropicMinFine 4000001 false = 2000000 ∧
    psychotropicMinFine 4000000 true = 0 := by
  decide +kernel

theorem controlled_repeat_offender_six_kg_cliff :
    controlledTermRange .tableI 6000000 ⟨false, true, false⟩ = (.months 120, .months 120) ∧
    controlledTermRange .tableI 6000001 ⟨false, true, false⟩ = (.life, .life) ∧
    controlledTermRange .tableI 6000001 Aggravation.none = (.months 84, .months 120) ∧
    controlledTermRange .tableII 6000001 ⟨false, true, false⟩ = (.life, .life) ∧
    controlledTermRange .tableII 6000001 Aggravation.none = (.months 36, .months 60) := by
  decide +kernel

theorem controlled_no_school_proviso (c : ControlledTable) (mg : Nat) :
    controlledTermRange c mg ⟨true, false, false⟩ = controlledTermRange c mg Aggravation.none :=
  rfl

def cnsaRemissionText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9A(1), (2) (continued on p. 19)"
    pdfFile := cnsaPdf
    pdfPage := 18
    verbatim := "9(A) (l) Notwithstanding anything contained in any other law or prison rules for the time being in force, no remissions in any sentence shall be allowed to a person, who is convicted under this Act: Provided that in case of a juvenile or female convicted and sentenced for an offence under this Act, remission, may be granted as deemed appropriate by the Federal Government. (2) Notwithstanding anything contained in any law or rules for the time being in force, neither probation in any sentence shall be allowed nor any accused convicted under this Act shall be released on parole: Provided that if the convicted accused is a juvenile or female, he can be released on probation" }

def cnsaParoleContinuationText : StatutoryText :=
  { act := "Control of Narcotic Substances Act, 1997 (XXV of 1997)"
    citation := "Section 9A(2) proviso (continuation)"
    pdfFile := cnsaPdf
    pdfPage := 19
    verbatim := "on parole as per relevant laws and rules." }

/-- Whether remission, probation or parole is legally open for a CNSA convict. -/
def cnsaRemissionOrProbationOpen (juvenile female : Bool) : Bool :=
  juvenile || female

theorem cnsa_remission_only_for_juvenile_or_female :
    cnsaRemissionOrProbationOpen true false = true ∧
    cnsaRemissionOrProbationOpen false true = true ∧
    cnsaRemissionOrProbationOpen false false = false := ⟨rfl, rfl, rfl⟩

/-! # Part III — National Accountability Ordinance, 1999 -/

def naoOrdinanceNumberText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 1"
    pdfFile := naoPdf
    pdfPage := 5
    verbatim := "This Ordinance may be called the National Accountability * Ordinance, 1999 (XVIII of 1999)." }

def naoOffenceValueText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 5(o)"
    pdfFile := naoPdf
    pdfPage := 10
    verbatim := "(o) “Offence” means the offences of corruption and corrupt practices and other offences as defined in this Ordinance of the value not less than five hundred million rupees , which shall be adjusted for each financial year starting from the 1st day of July, 2022, based on inflation index published by the Pakistan Bureau of Statistics and includes the offences specified in the Schedule to this Ordinance;" }

/-- The printed base floor in rupees; the inflation-adjusted floor for a given
financial year is supplied by the caller. -/
def naoBaseValueFloor : Nat := 500000000

/-- "Not less than" the (adjusted) floor: the floor itself qualifies. -/
def withinNaoValueFloor (valueRupees floorRupees : Nat) : Prop :=
  floorRupees ≤ valueRupees

def naoContractReportingText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 33B"
    pdfFile := naoPdf
    pdfPage := 33
    verbatim := "of the minimum monetary value of fifty million rupees or more, within such time as is reasonably practicable from the date of signing such contract." }

def naoContractReportingFloor : Nat := 50000000

def naoPunishmentText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 10(a)"
    pdfFile := naoPdf
    pdfPage := 16
    verbatim := "who commits the offence of corruption and corrupt practices shall be punishable with rigorous imprisonment for a term which may extend to fourteen years and with fine" }

def naoMaxImprisonmentYears : Nat := 14

def naoDisqualificationText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 15(a)"
    pdfFile := naoPdf
    pdfPage := 18
    verbatim := "Where an accused person is convicted of an offence under section 9, of this Ordinance he shall forthwith cease to hold public office, if any, held by him and further he shall stand disqualified for a period of ten years, to be reckoned from the date he is released after serving the sentence," }

def naoLoanBarText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 15(a) proviso, 15(b)"
    pdfFile := naoPdf
    pdfPage := 19
    verbatim := "further he shall stand disqualified for a period of ten years, to be reckoned from the date he has discharged his liabilities relating to the matter or transaction in-issue, | (b) Any person convicted of an offence under section 9 of this Ordinance shall not be allowed to apply for or be granted or allowed any financial facilities in the form of any loan or advances or other financial accommodation by any bank or financial institution owned or controlled by the Government for a period of 10 years from the date of conviction." }

def naoDisqualificationYears : Nat := 10

/-- Years after conviction at which the main s. 15(a) public-office bar (upon
conviction under s. 9) ends, given continuous post-conviction years spent in
custody before release (calendar dates are not modelled). Note: under the
s. 15(a) proviso for a s. 25 plea bargain, the 10-year bar runs instead from the
date of discharge of liabilities; and under the main s. 9 conviction limb, bail
pending appeal can separate custody time actually served from elapsed calendar
time between conviction and final release. -/
def publicOfficeBarEndsAfterConviction (yearsServedAfterConviction : Nat) : Nat :=
  yearsServedAfterConviction + naoDisqualificationYears

/-- Years after conviction at which the s. 15(b) government-credit bar ends. -/
def creditBarEndsAfterConviction : Nat := naoDisqualificationYears

def naoTrialDeadlineText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 16(a)"
    pdfFile := naoPdf
    pdfPage := 19
    verbatim := "Notwithstanding anything contained in any other law for the time being in force, an accused shall be prosecuted for an offence under this Ordinance in the Court established under this Ordinance and the case shall be disposed of within one year." }

def naoTrialDeadlineMonths : Nat := 12

def naoArrestText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 24(a)"
    pdfFile := naoPdf
    pdfPage := 25
    verbatim := "24. Arrest.-(a) The Chairman NAB may issue warrant of arrest during the course of investigation under this Ordinance, if- (i) the accused is intentionally or willfully not joining the investigation after repeated notices; (ii) the accused is attempting to abscond; (iii) there are sufficient grounds that the accused would temper with the prosecution evidence; or (iv) there is credible information regarding repetition or continuation of offence under this Ordinance." }

structure ArrestGrounds where
  /-- Section 24(a)(i): the accused is intentionally or wilfully not joining
  the investigation after repeated notices. -/
  wilfulNonAttendance : Prop
  /-- Section 24(a)(ii): the accused is attempting to abscond. -/
  attemptingToAbscond : Prop
  /-- Section 24(a)(iii): there are sufficient grounds that the accused would
  tamper with the prosecution evidence. -/
  sufficientGroundsTampering : Prop
  /-- Section 24(a)(iv): there is credible information regarding repetition or
  continuation of an offence under the Ordinance. -/
  credibleInfoOfRepetition : Prop

def arrestWarrantPermitted (g : ArrestGrounds) : Prop :=
  g.wilfulNonAttendance ∨ g.attemptingToAbscond ∨ g.sufficientGroundsTampering ∨
    g.credibleInfoOfRepetition

def naoRemandText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 24(d)"
    pdfFile := naoPdf
    pdfPage := 26
    verbatim := "produce him before, the Court within a period of twenty four hours of arrest excluding the time necessary for the journey from the place of arrest to the Court and such person shall, having regard to the facts and circumstances of the case, be liable to be detained in the custody of NAB for purpose of inquiry and investigation for a period not exceeding fourteen days." }

def nabProductionHours : Nat := 24

def nabCustodyMaxDays : Nat := 14

def nabCustodyWithinLimit (days : Nat) : Prop :=
  days ≤ nabCustodyMaxDays

def naoFreezeObjectionText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 13(a)–(c)"
    pdfFile := naoPdf
    pdfPage := 18
    verbatim := "Such claims or objection shall be made before the * Court within 14 days from the date of the order freezing such property. (b) The Court may for sufficient cause extend the time for filing such claims or objections for a period not exceeding additional 14 days." }

/-- Latest day for a freezing objection, given the extension the court grants for sufficient cause. -/
def freezeObjectionDeadlineDays (extensionDays : Nat) : Nat :=
  14 + min extensionDays 14

def naoAppealText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 32(a)"
    pdfFile := naoPdf
    pdfPage := 32
    verbatim := "aggrieved by the final judgement and order of the Court under this Ordinance may, within thirty days of the final Judgement and order of the" }

def naoSecondAppealText : StatutoryText :=
  { act := "National Accountability Ordinance, 1999 (XVIII of 1999)"
    citation := "Section 32A"
    pdfFile := naoPdf
    pdfPage := 33
    verbatim := "aggrieved by the decision made by the High Court under section 32, may prefer a second appeal to the Federal Constitutional Court within a period of thirty days." }

def naoAppealDays : Nat := 30

def naoSecondAppealDays : Nat := 30

/-! ## Accountability theorems -/

theorem nao_value_floor_boundary :
    withinNaoValueFloor 500000000 naoBaseValueFloor ∧
    ¬ withinNaoValueFloor 499999999 naoBaseValueFloor := by
  change 500000000 ≤ 500000000 ∧ ¬ 500000000 ≤ 499999999
  decide +kernel

/-- Raising the floor through inflation indexing can only remove cases. -/
theorem nao_higher_floor_narrows_jurisdiction (value floor₁ floor₂ : Nat)
    (hFloors : floor₁ ≤ floor₂) (h : withinNaoValueFloor value floor₂) :
    withinNaoValueFloor value floor₁ :=
  Nat.le_trans hFloors h

theorem nao_contract_reporting_floor_is_tenth_of_offence_floor :
    naoContractReportingFloor * 10 = naoBaseValueFloor := rfl

theorem nab_custody_limit_boundary :
    nabCustodyWithinLimit 14 ∧ ¬ nabCustodyWithinLimit 15 := by
  change 14 ≤ 14 ∧ ¬ 15 ≤ 14
  decide +kernel

theorem no_arrest_warrant_without_ground (g : ArrestGrounds)
    (h₁ : ¬ g.wilfulNonAttendance) (h₂ : ¬ g.attemptingToAbscond)
    (h₃ : ¬ g.sufficientGroundsTampering) (h₄ : ¬ g.credibleInfoOfRepetition) :
    ¬ arrestWarrantPermitted g := by
  intro h
  cases h with
  | inl h => exact h₁ h
  | inr h =>
    cases h with
    | inl h => exact h₂ h
    | inr h =>
      cases h with
      | inl h => exact h₃ h
      | inr h => exact h₄ h

theorem freeze_objection_deadline_at_most_twenty_eight_days (extensionDays : Nat) :
    freezeObjectionDeadlineDays extensionDays ≤ 28 :=
  Nat.add_le_add_left (z_min_le_right extensionDays 14) 14

/-- Under the main s. 9 conviction limb of s. 15(a) (assuming continuous
post-conviction custody without intervening bail pending appeal, and excluding
the s. 15(a) proviso for s. 25 plea bargains where the 10-year bar runs from
discharge of liabilities rather than release), the public-office bar runs from
release and therefore never ends before the s. 15(b) credit bar (which runs from
conviction), and ends strictly later whenever any post-conviction time is served. -/
theorem public_office_bar_outlasts_credit_bar (served : Nat) :
    creditBarEndsAfterConviction ≤ publicOfficeBarEndsAfterConviction served ∧
    (0 < served → creditBarEndsAfterConviction < publicOfficeBarEndsAfterConviction served) := by
  refine ⟨?_, fun h => ?_⟩
  · show 10 ≤ served + 10
    exact Nat.le_add_left 10 served
  · show 0 + 10 < served + 10
    exact Nat.add_lt_add_right h 10

/-- Under the main s. 9 conviction limb of s. 15(a), with continuous custody up
to the s. 10(a) 14-year maximum (i.e., absent bail pending appeal separating
custody time from elapsed time to release, and outside the s. 25 plea-bargain
proviso whose 10-year clock starts at discharge of liabilities), the office bar
ends at most 24 years after conviction. -/
theorem public_office_bar_horizon (served : Nat) (h : served ≤ naoMaxImprisonmentYears) :
    publicOfficeBarEndsAfterConviction served ≤ 24 :=
  Nat.add_le_add_right h 10

/-! ## Cross-statute comparisons -/

theorem nao_trial_deadline_is_twice_juvenile :
    naoTrialDeadlineMonths = 2 * juvenileTrialDeadlineMonths := rfl

theorem appeal_windows_all_thirty_days :
    naoAppealDays = 30 ∧ naoSecondAppealDays = 30 ∧ juvenileAcquittalAppealDays = 30 :=
  ⟨rfl, rfl, rfl⟩

end Statutes.JuvenileAndNarcotics
