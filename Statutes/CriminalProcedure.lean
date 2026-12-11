import Statutes.Source
import Statutes.Succession

/-! # Criminal sentencing arithmetic and bail on delay

Exact quantities from the Pakistan Penal Code, 1860 and Code of Criminal
Procedure, 1898. Injury schedules take legally classified injuries as inputs;
the bail rule takes the statutory facts as inputs. The model does not determine
those facts, turn a diyat floor into a current Gazette amount, or calculate
calendar anniversaries. -/

namespace Statutes.CriminalProcedure

open Statutes.Succession (Frac)

private def ppcPdf : String :=
  "pdfs/administratord5622ea3f15bfa00b17d2cf7770a8434-2e8ffbdbe21c.pdf"

private def crpcPdf : String :=
  "pdfs/administrator7db1e56f0f1d39a6e67573ec6b0944e2-276d35d0d3b7.pdf"

/-! ## PPC §§ 57 and 65 — Imprisonment for purposes of fraction calculations -/

inductive ImprisonmentMaximum where
  | fixedYears (years : Frac)
  | life

def lifeForFractionsText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 57"
    pdfFile := ppcPdf
    pdfPage := 41
    verbatim := "imprisonment for life shall be reckoned as equivalent to imprisonment for twenty-five years." }

/-- This equivalence is only for calculating statutory fractions, not the length of a life sentence. -/
def maximumYearsForFractions : ImprisonmentMaximum → Frac
  | .fixedYears years => years
  | .life => ⟨25, 1, by decide⟩

theorem life_for_fractions_is_twenty_five_years :
    Frac.eq (maximumYearsForFractions .life) ⟨25, 1, by decide⟩ := by decide +kernel

def fineDefaultCapText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 65"
    pdfFile := ppcPdf
    pdfPage := 41
    verbatim := "The term for which the Court directs the offender to be imprisoned in default of payment of a fine shall not exceed one-fourth of the term of imprisonment which is the maximum fixed for the offence, if the offence be punishable with imprisonment as well as fine." }

/-- The inclusive cap in years, for an offence punishable with both imprisonment and a fine. -/
def fineDefaultCap (offenceMaximum : ImprisonmentMaximum) : Frac :=
  Frac.divPos (maximumYearsForFractions offenceMaximum) 4 (by decide)

theorem fine_default_cap_is_exact_quarter (maximum : ImprisonmentMaximum) :
    Frac.eq (Frac.scaleNum 4 (fineDefaultCap maximum)) (maximumYearsForFractions maximum) := by
  dsimp only [Frac.eq, Frac.scaleNum, fineDefaultCap, Frac.divPos]
  rw [Nat.mul_comm 4, z_mul_assoc, Nat.mul_comm 4]

theorem fine_default_cap_for_life_is_twenty_five_quarters :
    Frac.eq (fineDefaultCap .life) ⟨25, 4, by decide⟩ := by decide +kernel

/-! ## PPC § 323 — Diyat floor -/

def diyatFloorText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 323(1)"
    pdfFile := ppcPdf
    pdfPage := 112
    verbatim := "The court shall, subject to the Injunctions of Islam as laid down in the Holy Quran and Sunnah and keeping in view the financial position of the convict and the heirs of the victim, fix the value of diyat which shall not be less than the value of thirty thousand six hundred and thirty grams of silver." }

/-- The diyat floor is the *value* of this weight, not a fixed currency amount. -/
def minimumDiyatSilverGrams : Nat := 30630

theorem diyat_floor_is_thirty_thousand_six_hundred_thirty_grams :
    minimumDiyatSilverGrams = 30630 := rfl

/-! ## PPC §§ 337A, 337D, 337Q–337W — Fractions of diyat for arsh -/

inductive ShajjahArshKind where
  | mudihahWithQisasNotExecutable
  | hashimah
  | munaqqilah
  | ammah
  | damighah

def shajjahDamighahText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337A(vi)"
    pdfFile := ppcPdf
    pdfPage := 116
    verbatim := "shajjah-i-damighah to any person shall be liable to arsh which shall be one-half of diyat" }

def shajjahDamighahArshRate : Frac := ⟨1, 2, by decide⟩

def shajjahArshScheduleText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337A(ii)–(v)"
    pdfFile := ppcPdf
    pdfPage := 115
    verbatim := "shajjah-i-mudihah to any person, shall, in consultation with the authorised medical officer, be punished with qisas, and if the qisas is not executable keeping in view the principles of equality in accordance with the Injunctions of Islam, the convict shall be liable to arsh which shall be five per cent of the diyat | shajjah-i-hashimah to any person, shall be liable to arsh which shall be ten per cent of the diyat | shajjah-i-munaqqilah to any person, shall be liable to arsh which shall be fifteen per cent of the diyat | shajjah-i-ammah to any person, shall be liable to arsh which shall be one-third of the diyat" }

/-- The arsh-bearing shajjah categories; khafifah instead attracts daman under § 337A(i). -/
def shajjahArshRate : ShajjahArshKind → Frac
  | .mudihahWithQisasNotExecutable => ⟨5, 100, by decide⟩
  | .hashimah => ⟨10, 100, by decide⟩
  | .munaqqilah => ⟨15, 100, by decide⟩
  | .ammah => ⟨1, 3, by decide⟩
  | .damighah => shajjahDamighahArshRate

theorem shajjah_arsh_schedule :
    Frac.eq (shajjahArshRate .mudihahWithQisasNotExecutable) ⟨1, 20, by decide⟩ ∧
    Frac.eq (shajjahArshRate .hashimah) ⟨1, 10, by decide⟩ ∧
    Frac.eq (shajjahArshRate .munaqqilah) ⟨3, 20, by decide⟩ ∧
    Frac.eq (shajjahArshRate .ammah) ⟨1, 3, by decide⟩ ∧
    Frac.eq (shajjahArshRate .damighah) ⟨1, 2, by decide⟩ := by decide +kernel

def jaifahArshText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337D"
    pdfFile := ppcPdf
    pdfPage := 116
    verbatim := "Whoever by doing any act with the intention of causing hurt to a person or with the knowledge that he is likely to cause hurt to such person, causes jaifah to such person, shall be liable to arsh which shall be one-third of the diyat" }

def jaifahArshRate : Frac := ⟨1, 3, by decide⟩

theorem jaifah_arsh_is_one_third : Frac.eq jaifahArshRate ⟨1, 3, by decide⟩ := by
  decide +kernel

def singleOrganArshText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337Q"
    pdfFile := ppcPdf
    pdfPage := 120
    verbatim := "The arsh for causing itlaf of an organ which is found singly in a human body shall be equivalent to the value of diyat." }

def singleOrganArshRate : Frac := Frac.one

theorem single_organ_arsh_is_full : Frac.eq singleOrganArshRate Frac.one := rfl

inductive PairedOrganItlaf where
  | bothOrgans
  | oneWithOtherOrganPresentAndCapable
  | onlyExistingOrCapableOrgan

def pairedOrganArshText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337R"
    pdfFile := ppcPdf
    pdfPage := 120
    verbatim := "The arsh for causing itlaf of organs found in a human body in pairs shall be equivalent to the value of diyat and if itlaf is caused to one of such organs the amount of arsh shall be one-half of the diyat : Provided that, where the victim has only one such organ or his other organ is missing or has already become incapacitated the arsh for causing itlaf of the existing or capable organ shall be equal to the value of diyat." }

def pairedOrganArshRate : PairedOrganItlaf → Frac
  | .bothOrgans => Frac.one
  | .oneWithOtherOrganPresentAndCapable => ⟨1, 2, by decide⟩
  | .onlyExistingOrCapableOrgan => Frac.one

theorem paired_organ_arsh_schedule :
    Frac.eq (pairedOrganArshRate .bothOrgans) Frac.one ∧
    Frac.eq (pairedOrganArshRate .oneWithOtherOrganPresentAndCapable) ⟨1, 2, by decide⟩ ∧
    Frac.eq (pairedOrganArshRate .onlyExistingOrCapableOrgan) Frac.one := by decide +kernel

inductive QuadruplicateOrganItlaf where
  | one | two | three | four

def quadruplicateOrganArshText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337S"
    pdfFile := ppcPdf
    pdfPage := 120
    verbatim := "one-fourth of the diyat, if the itlaf is one of such organs; (b) one­half of the diyat, if the itlaf is of two of such organs; (c) three­fourth of the diyat, if the itlaf is of three such organs; and (d) full diyat, if the itlaf is of all the four organs." }

def quadruplicateOrganArshRate : QuadruplicateOrganItlaf → Frac
  | .one => ⟨1, 4, by decide⟩
  | .two => ⟨1, 2, by decide⟩
  | .three => ⟨3, 4, by decide⟩
  | .four => Frac.one

theorem quadruplicate_organ_arsh_schedule :
    Frac.eq (quadruplicateOrganArshRate .one) ⟨1, 4, by decide⟩ ∧
    Frac.eq (quadruplicateOrganArshRate .two) ⟨1, 2, by decide⟩ ∧
    Frac.eq (quadruplicateOrganArshRate .three) ⟨3, 4, by decide⟩ ∧
    Frac.eq (quadruplicateOrganArshRate .four) Frac.one := by decide +kernel

def thumbJointArshText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337T(2), proviso"
    pdfFile := ppcPdf
    pdfPage := 121
    verbatim := "Provided that where the itlaf is of a joint of a thumb, the arsh shall be one-twentieth of the diyat." }

def thumbJointArshRate : Frac := ⟨1, 20, by decide⟩

inductive FingerItlaf where
  | wholeFingerOfHandOrFoot
  | nonThumbJoint
  | thumbJoint

def fingerArshText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337T(1)–(2)"
    pdfFile := ppcPdf
    pdfPage := 120
    verbatim := "The arsh for causing itlaf of a finger of a hand or foot shall be one-tenth of the diyat. (2) The arsh for causing itlaf of a joint of a finger shall be one-thirteenth of the diyat :" }

def fingerArshRate : FingerItlaf → Frac
  | .wholeFingerOfHandOrFoot => ⟨1, 10, by decide⟩
  | .nonThumbJoint => ⟨1, 13, by decide⟩
  | .thumbJoint => thumbJointArshRate

theorem finger_arsh_schedule :
    Frac.eq (fingerArshRate .wholeFingerOfHandOrFoot) ⟨1, 10, by decide⟩ ∧
    Frac.eq (fingerArshRate .nonThumbJoint) ⟨1, 13, by decide⟩ ∧
    Frac.eq (fingerArshRate .thumbJoint) ⟨1, 20, by decide⟩ := by decide +kernel

inductive ToothItlaf where
  | nonMilkTooth
  | milkTooth (impedesGrowthOfNewTooth : Bool)

def toothArshText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337U(1), (3)"
    pdfFile := ppcPdf
    pdfPage := 121
    verbatim := "The arsh for causing itlaf of a tooth, other than a milk tooth shall be one-twentieth of the diyat. | Where the itlaf is of a milk tooth, the accused shall be liable to daman and may also be punished with imprisonment of either description for a term which may extend to one year: Provided that, where itlaf of a milk tooth impedes the growth of a new tooth, the accused shall be liable to arsh specified in sub-section (1)." }

/-- `none` denotes the ordinary milk-tooth case, which attracts daman rather than arsh. -/
def toothArshRate : ToothItlaf → Option Frac
  | .nonMilkTooth | .milkTooth true => some ⟨1, 20, by decide⟩
  | .milkTooth false => none

def aggregateTeethArshText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337U(2)"
    pdfFile := ppcPdf
    pdfPage := 121
    verbatim := "The arsh for causing itlaf of twenty or more teeth shall be equal to the value of diyat." }

/-- The aggregate rule for qualifying teeth only; `none` leaves the per-tooth rule in place. -/
def aggregateTeethArshRate (itlafCount : Nat) : Option Frac :=
  if 20 ≤ itlafCount then some Frac.one else none

theorem per_tooth_arsh_schedule :
    toothArshRate .nonMilkTooth = some ⟨1, 20, by decide⟩ ∧
    toothArshRate (.milkTooth true) = some ⟨1, 20, by decide⟩ ∧
    toothArshRate (.milkTooth false) = none := ⟨rfl, rfl, rfl⟩

theorem twenty_or_more_teeth_arsh_is_full (count : Nat) (h : 20 ≤ count) :
    aggregateTeethArshRate count = some Frac.one := if_pos h

theorem fewer_than_twenty_teeth_have_no_aggregate_arsh_rate (count : Nat) (h : count < 20) :
    aggregateTeethArshRate count = none := if_neg (Nat.not_le_of_lt h)

inductive HairUprootingArshKind where
  | allHairInStatutoryCategory
  | oneEyebrow
  | oneEyelash

def hairArshText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337V(1)"
    pdfFile := ppcPdf
    pdfPage := 121
    verbatim := "all the hair of the head, beard, mustaches, eyebrow, eyelashes or any other part of the body shall be liable to arsh equal to diyat and may also be punished with imprisonment of either description for a term which may extend to three years as ta'zir; (b) one eyebrow shall be liable to arsh equal to one-half of the diyat ; and (c) one eyelash, shall be liable to arsh equal to one-fourth of the diyat." }

/-- Only § 337V(1) cases; other forcible removal under § 337V(2) attracts daman, not arsh. -/
def hairArshRate : HairUprootingArshKind → Frac
  | .allHairInStatutoryCategory => Frac.one
  | .oneEyebrow => ⟨1, 2, by decide⟩
  | .oneEyelash => ⟨1, 4, by decide⟩

theorem hair_arsh_schedule :
    Frac.eq (hairArshRate .allHairInStatutoryCategory) Frac.one ∧
    Frac.eq (hairArshRate .oneEyebrow) ⟨1, 2, by decide⟩ ∧
    Frac.eq (hairArshRate .oneEyelash) ⟨1, 4, by decide⟩ := by decide +kernel

inductive ArshHurtGroup where
  | distinct (rates : List Frac)
  | organIncludingParts (organRate : Frac)
  | joinedWounds (singleWoundRate : Frac)

def hurtArshMergerText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337W(1)"
    pdfFile := ppcPdf
    pdfPage := 121
    verbatim := "Where an accused causes more than one hurt, he shall be liable to arsh specified for each hurt separately: Provided that, where__ (a) hurt is caused to an organ, the accused shall be liable to arsh for causing hurt to such organ and not for arsh for causing hurt to any part of such organ; and (b) the wounds join together and form a single wound, the accused shall be liable to arsh for one wound." }

def hurtGroupArshRate : ArshHurtGroup → Frac
  | .distinct rates => Frac.sum rates
  | .organIncludingParts organRate => organRate
  | .joinedWounds singleWoundRate => singleWoundRate

theorem hurt_arsh_merger_rules (rates : List Frac) (organ wound : Frac) :
    hurtGroupArshRate (.distinct rates) = Frac.sum rates ∧
    hurtGroupArshRate (.organIncludingParts organ) = organ ∧
    hurtGroupArshRate (.joinedWounds wound) = wound := ⟨rfl, rfl, rfl⟩

def fatalArshMergerText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860"
    citation := "Section 337W(2)"
    pdfFile := ppcPdf
    pdfPage := 122
    verbatim := "Where, after causing hurt to a person, the offender causes death of such person by committing qatl liable to diyat, arsh shall merge into such diyat : Provided that the death is caused before the healing of the wound caused by such hurt." }

/-- Returns the arsh still separately payable, not the total including diyat. -/
def separateArshAfterHurt (diyatLiableQatlOfSameVictim deathBeforeHealing : Bool)
    (rate : Frac) : Frac :=
  if diyatLiableQatlOfSameVictim && deathBeforeHealing then Frac.zero else rate

theorem fatal_arsh_merger_requires_both_conditions (rate : Frac) :
    separateArshAfterHurt true true rate = Frac.zero ∧
    separateArshAfterHurt true false rate = rate ∧
    separateArshAfterHurt false true rate = rate ∧
    separateArshAfterHurt false false rate = rate := ⟨rfl, rfl, rfl, rfl⟩

/-! ## CrPC § 497(1) — Mandatory bail on delay -/

inductive BailAccusedClass where
  | woman | otherPerson

inductive BailOffenceClass where
  | notPunishableWithDeath | punishableWithDeath

def bailDelayClockText : StatutoryText :=
  { act := "Code of Criminal Procedure, 1898"
    citation := "Section 497(1), delay proviso, clauses (a) and (b)"
    pdfFile := crpcPdf
    pdfPage := 167
    verbatim := "(a) Who, being accused of any offence not punishable with death, has been detained for such offence for a continuous period exceeding one year or in case of a woman exceeding six months and whose trial for such offence has not concluded; or (b) Who, being accused of an offence punishable with death, has been detained for such offence for a continuous period exceeding two years and in case of woman exceeding one year and whose trial for such offence has not concluded:" }

/-- The continuous detention period must strictly exceed this threshold, expressed in months. -/
def bailDelayMonths : BailOffenceClass → BailAccusedClass → Nat
  | .notPunishableWithDeath, .otherPerson => 12
  | .notPunishableWithDeath, .woman => 6
  | .punishableWithDeath, .otherPerson => 24
  | .punishableWithDeath, .woman => 12

structure BailDelayFacts where
  offenceClass : BailOffenceClass
  accusedClass : BailAccusedClass
  isNonBailable : Bool
  /-- Continuous detention for the charged offence, in months including any fractional part.
  Calendar measurement is supplied by the caller, not calculated here. -/
  continuousDetentionMonths : Frac
  trialConcluded : Bool
  courtFindsDelayCausedByAccusedOrAgent : Bool
  previousConvictionPunishableWithDeathOrLife : Bool
  courtFindsHardenedDesperateOrDangerous : Bool
  terrorismChargePunishableWithDeathOrLife : Bool

def bailDelayExclusionsText : StatutoryText :=
  { act := "Code of Criminal Procedure, 1898"
    citation := "Section 497(1), proviso excluding application of the delay proviso"
    pdfFile := crpcPdf
    pdfPage := 167
    verbatim := "Provided further that the provisions of the foregoing proviso shall not apply to a previously convicted offender for an offence punishable with death or imprisonment for life or to a person who, in the opinion of the court, is a hardened, desperate or dangerous criminal or is accused of an act of terrorism punishable with death or imprisonment for life." }

def excludedFromDelayBail (facts : BailDelayFacts) : Bool :=
  facts.previousConvictionPunishableWithDeathOrLife ||
    facts.courtFindsHardenedDesperateOrDangerous ||
    facts.terrorismChargePunishableWithDeathOrLife

def bailDelayDutyText : StatutoryText :=
  { act := "Code of Criminal Procedure, 1898"
    citation := "Section 497(1), delay proviso and clauses (a) and (b)"
    pdfFile := crpcPdf
    pdfPage := 167
    verbatim := "When any person accused of any non-bailable offence | Provided further that the Court shall, except where it is of the opinion that the delay in the trial of the accused has been occasioned by an act or omission of the accused or any other person acting on his behalf, direct that any person shall be released on bail | whose trial for such offence has not concluded" }

/-- The duty created by the delay proviso, not a decision about other grounds for bail. -/
def bailRequiredOnDelay (facts : BailDelayFacts) : Prop :=
  bailDelayMonths facts.offenceClass facts.accusedClass * facts.continuousDetentionMonths.den <
    facts.continuousDetentionMonths.num ∧
  facts.isNonBailable = true ∧
  facts.trialConcluded = false ∧
  facts.courtFindsDelayCausedByAccusedOrAgent = false ∧
  excludedFromDelayBail facts = false

theorem bail_delay_clock_schedule :
    bailDelayMonths .notPunishableWithDeath .otherPerson = 12 ∧
    bailDelayMonths .notPunishableWithDeath .woman = 6 ∧
    bailDelayMonths .punishableWithDeath .otherPerson = 24 ∧
    bailDelayMonths .punishableWithDeath .woman = 12 := by decide +kernel

theorem bail_not_required_at_exact_delay_threshold (facts : BailDelayFacts)
    (h : facts.continuousDetentionMonths.num =
      bailDelayMonths facts.offenceClass facts.accusedClass * facts.continuousDetentionMonths.den) :
    ¬ bailRequiredOnDelay facts := by
  intro duty
  have exceeds := duty.1
  rw [h] at exceeds
  exact Nat.lt_irrefl _ exceeds

theorem bail_not_required_by_delay_when_excluded (facts : BailDelayFacts)
    (h : excludedFromDelayBail facts = true) : ¬ bailRequiredOnDelay facts :=
  fun duty => Bool.noConfusion (h.symm.trans duty.2.2.2.2)

end Statutes.CriminalProcedure
