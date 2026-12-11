import Statutes.Source

/-! # Pakistan Citizenship Act, 1951 (Act II of 1951)
Formalization of core acquisition, marriage-registration, dual-nationality, and
renunciation rules from the official Pakistan Code PDF (amended through Act XXVII of 2026):
1. Section 4 & Section 7 — Citizenship by birth and migration-to-India bar
2. Section 5(1)–(2) — Citizenship by descent (gender-neutral since Ord. XIII of 2000)
3. Section 10(2), (4) — Married women's right to registration
4. Section 14(1), (1A), (2), (3), (4) — Dual citizenship bar & statutory exemptions
5. Section 14A(1)–(2) — Renunciation abroad and effect on minor children

Every formalized rule sits beside its verbatim `StatutoryText`. Because the
statute amended `"father"` to `"parent"` in s. 5 (2000) while leaving gendered
text intact in ss. 4, 10(2), 14(4), and 14A(2), four exact structural gender
asymmetries follow directly from the literal text as constructive theorems. -/

namespace Statutes.Citizenship

private def citizenshipPdf : String :=
  "pdfs/administratora2b6f3407a109a491d47d649f6ff0c01-ad814b0baf45.pdf"

inductive Sex where
  | male
  | female
  deriving DecidableEq, Repr

/-! ## 1. Section 4 (Citizenship by birth) & Section 7 (Migration to India) -/

def sec4BirthText : StatutoryText :=
  { act := "Pakistan Citizenship Act, 1951 (II of 1951)"
    citation := "Section 4"
    pdfFile := citizenshipPdf
    pdfPage := 4
    verbatim := "Every person born in Pakistan after the commencement of this Act shall be a citizen of Pakistan by birth: Provided that a person shall not be such a citizen by virtue of this section if at the time of his birth __ (a) his father possesses such immunity from suit and legal process as is accorded to an envoy of an external sovereign power accredited in Pakistan and is not a citizen of Pakistan; or (b) his father is an enemy alien and the birth occurs in a place then under occupation by the enemy." }

def sec7MigrationText : StatutoryText :=
  { act := "Pakistan Citizenship Act, 1951 (II of 1951)"
    citation := "Section 7"
    pdfFile := citizenshipPdf
    pdfPage := 5
    verbatim := "Notwithstanding anything in sections 3, 4 and 6, a person who has after the first day of March, 1947, migrated from the territories now included in Pakistan to the territories now included in India shall not be a citizen of Pakistan under the provisions of these sections: Provided that nothing in this section shall apply to a person who, after having so migrated to the territories now included in India has returned to the territories now included in Pakistan under a permit for resettlement or permanent return issued by or under the authority of any law for the time being in force." }

structure BirthFacts where
  bornInPakistanAfterCommencement : Bool
  fatherForeignEnvoyNonCitizen    : Bool
  motherForeignEnvoyNonCitizen    : Bool
  fatherEnemyAlienInOccupiedPlace : Bool
  motherEnemyAlienInOccupiedPlace : Bool
  migratedToIndiaPostMar1947      : Bool
  returnedUnderPermanentPermit    : Bool
  deriving DecidableEq, Repr

/-- Section 4 read with Section 7: literal statutory text disqualifies only via
`father` in provisos (a) and (b), and disqualifies post-1 Mar 1947 migrants to
India unless they returned under a resettlement/permanent-return permit. -/
def citizenByBirth (f : BirthFacts) : Bool :=
  if !f.bornInPakistanAfterCommencement then
    false
  else if f.fatherForeignEnvoyNonCitizen then
    false
  else if f.fatherEnemyAlienInOccupiedPlace then
    false
  else if f.migratedToIndiaPostMar1947 && !f.returnedUnderPermanentPermit then
    false
  else
    true

/-- **Section 4 Literal Gender Asymmetry:** A child born in Pakistan to a foreign
diplomat mother (non-diplomat father) is a citizen by birth under the literal text
of s. 4(a), whereas an identically situated child of a foreign diplomat father is not. -/
theorem s4_diplomat_father_mother_asymmetry :
    let childOfDiplomatFather : BirthFacts :=
      { bornInPakistanAfterCommencement := true
        fatherForeignEnvoyNonCitizen := true
        motherForeignEnvoyNonCitizen := false
        fatherEnemyAlienInOccupiedPlace := false
        motherEnemyAlienInOccupiedPlace := false
        migratedToIndiaPostMar1947 := false
        returnedUnderPermanentPermit := false }
    let childOfDiplomatMother : BirthFacts :=
      { bornInPakistanAfterCommencement := true
        fatherForeignEnvoyNonCitizen := false
        motherForeignEnvoyNonCitizen := true
        fatherEnemyAlienInOccupiedPlace := false
        motherEnemyAlienInOccupiedPlace := false
        migratedToIndiaPostMar1947 := false
        returnedUnderPermanentPermit := false }
    citizenByBirth childOfDiplomatFather = false ∧
    citizenByBirth childOfDiplomatMother = true := by
  decide +kernel

/-- **Section 7 Proviso:** A resettlement/permanent-return permit completely neutralizes
the Section 7 migration-to-India bar. -/
theorem s7_return_permit_restores_birth_citizenship (f : BirthFacts)
    (hborn : f.bornInPakistanAfterCommencement = true)
    (hnoEnv : f.fatherForeignEnvoyNonCitizen = false)
    (hnoEnemy : f.fatherEnemyAlienInOccupiedPlace = false)
    (hperm : f.returnedUnderPermanentPermit = true) :
    citizenByBirth f = true := by
  dsimp only [citizenByBirth]
  rw [hborn, hnoEnv, hnoEnemy, hperm]
  cases f.migratedToIndiaPostMar1947 <;> rfl

/-! ## 2. Section 5(1)–(2) (Citizenship by descent) -/

def sec5DescentText : StatutoryText :=
  { act := "Pakistan Citizenship Act, 1951 (II of 1951)"
    citation := "Section 5(1)–(2)"
    pdfFile := citizenshipPdf
    pdfPage := 4
    verbatim := "Subject to the provisions of section 3 a person born after the commencement of this Act shall be a citizen of Pakistan by descent if his parent is a citizen of Pakistan at the time of his birth: Provided that if the parent of such person is a citizen of Pakistan by descent only, that person shall not be a citizen of Pakistan by virtue of this section unless__ (a) that person’s birth having occurred in a country outside Pakistan the birth is registered at a Pakistan Consulate or Mission in that country, or where there is no Pakistan Consulate or Mission in that country at the prescribed Consulate or Mission or at a Pakistan Consulate or Mission in the country nearest to that country; or (b) that person’s parent is, at the time of the birth, in the service of any Government in Pakistan." }

def sec5Sub2RetroText : StatutoryText :=
  { act := "Pakistan Citizenship Act, 1951 (II of 1951)"
    citation := "Section 5(2) (added by Act XXVII of 2026)"
    pdfFile := citizenshipPdf
    pdfPage := 4
    verbatim := "(2) The substitution of word “parent”, for the word “father” by the Pakistan Citizenship (Amendment) Ordinance, 2000 (XIII of 2000) shall always be deemed to have been so done on and from the commencement of this Act." }

inductive ParentCitizenshipBasis where
  | notCitizen
  | byDescentOnly
  | otherThanDescentOnly
  deriving DecidableEq, Repr

structure DescentFacts where
  bornAfterCommencement : Bool
  parentSex             : Sex
  parentBasis           : ParentCitizenshipBasis
  bornOutsideAndConsulRegistered : Bool
  parentInPakistanGovtService    : Bool
  deriving DecidableEq, Repr

/-- Section 5(1): citizenship by descent through either parent (`male` or `female`). -/
def citizenByDescent (d : DescentFacts) : Bool :=
  if !d.bornAfterCommencement then
    false
  else
    match d.parentBasis with
    | .notCitizen => false
    | .otherThanDescentOnly => true
    | .byDescentOnly =>
      d.bornOutsideAndConsulRegistered || d.parentInPakistanGovtService

/-- **Section 5 Gender Symmetry:** After Ord. XIII of 2000 (made retroactive to 1951 by
Act XXVII of 2026), citizenship by descent is provably invariant under swapping `parentSex`. -/
theorem s5_descent_gender_symmetric (d : DescentFacts) (s1 s2 : Sex) :
    citizenByDescent { d with parentSex := s1 } =
    citizenByDescent { d with parentSex := s2 } := rfl

/-- If the Pakistani parent is a citizen by descent only, lacking both consular registration
and Pakistan Government service leaves the child without s. 5 descent citizenship. -/
theorem s5_second_gen_descent_requires_condition (d : DescentFacts)
    (hdesc : d.parentBasis = .byDescentOnly)
    (hnoReg : d.bornOutsideAndConsulRegistered = false)
    (hnoSvc : d.parentInPakistanGovtService = false) :
    citizenByDescent d = false := by
  dsimp only [citizenByDescent]
  rw [hdesc, hnoReg, hnoSvc]
  cases d.bornAfterCommencement <;> rfl

/-! ## 3. Section 10(2), (4) (Married women's entitlement to registration) -/

def sec10Sub2Text : StatutoryText :=
  { act := "Pakistan Citizenship Act, 1951 (II of 1951)"
    citation := "Section 10(2)"
    pdfFile := citizenshipPdf
    pdfPage := 6
    verbatim := "(2) Subject to the provisions of sub-section (1) and sub-section (4) a woman who has been married to a citizen of Pakistan or to a person who but for his death would have been a citizen of Pakistan under section 3, 4 or 5 shall be entitled, on making application therefor to the Federal Government in the prescribed manner and, if she is an alien, on obtaining a certificate of domicile and taking the oath of allegiance in the form set out in the Schedule to this Act, to be registered as a citizen of Pakistan whether or not she has completed twentyone years of her age and is of full capacity." }

def sec10Sub4Text : StatutoryText :=
  { act := "Pakistan Citizenship Act, 1951 (II of 1951)"
    citation := "Section 10(4)"
    pdfFile := citizenshipPdf
    pdfPage := 6
    verbatim := "(4) A person who has ceased to be a citizen of Pakistan under section 14 or who has been deprived of citizenship of Pakistan under this Act shall not be entitled to be registered as a citizen thereof under this section but may be so registered with the previous consent of the Federal Government." }

structure MarriageRegistrationFacts where
  applicantSex          : Sex
  marriedToCitizen      : Bool
  appliedInPrescribedManner : Bool
  isAlien               : Bool
  hasDomicileCert       : Bool
  tookOathOfAllegiance  : Bool
  previouslyCeasedOrDeprived : Bool
  deriving DecidableEq, Repr

/-- Section 10(2) read with Section 10(4): statutory entitlement as of right to
registration as a citizen of Pakistan by marriage. -/
def entitledMarriageRegistration (m : MarriageRegistrationFacts) : Bool :=
  match m.applicantSex with
  | .male => false
  | .female =>
    if m.previouslyCeasedOrDeprived then
      false
    else if !m.marriedToCitizen || !m.appliedInPrescribedManner then
      false
    else if m.isAlien then
      m.hasDomicileCert && m.tookOathOfAllegiance
    else
      true

/-- **Section 10(2) Gender Asymmetry:** A foreign woman married to a Pakistani citizen
who completes the statutory prerequisites is entitled as of right to registration, whereas
an identically situated foreign man married to a Pakistani citizen has no s. 10(2) entitlement. -/
theorem s10_2_marriage_registration_gender_asymmetry :
    let base : MarriageRegistrationFacts :=
      { applicantSex := .female
        marriedToCitizen := true
        appliedInPrescribedManner := true
        isAlien := true
        hasDomicileCert := true
        tookOathOfAllegiance := true
        previouslyCeasedOrDeprived := false }
    entitledMarriageRegistration base = true ∧
    entitledMarriageRegistration { base with applicantSex := .male } = false := by
  decide +kernel

/-- Section 10(4): prior cessation under s. 14 or deprivation always removes as-of-right entitlement. -/
theorem s10_4_bars_as_of_right_registration (m : MarriageRegistrationFacts)
    (hprev : m.previouslyCeasedOrDeprived = true) :
    entitledMarriageRegistration m = false := by
  dsimp only [entitledMarriageRegistration]
  rw [hprev]
  cases m.applicantSex <;> rfl

/-! ## 4. Section 14(1), (1A), (2), (3), (4) (Dual citizenship bar & exemptions) -/

def sec14Sub1Text : StatutoryText :=
  { act := "Pakistan Citizenship Act, 1951 (II of 1951)"
    citation := "Section 14(1), (1A), (2)"
    pdfFile := citizenshipPdf
    pdfPage := 6
    verbatim := "(1) Subject to the provisions of this section if any person is a citizen of Pakistan under the provisions of this Act, and is at the same time a citizen or national of any other country, he shall, unless * * * he makes a declaration according to the laws of that other country renouncing his status as citizen or national thereof, cease to be a citizen of Pakistan. (1A) Nothing in sub-section (1) applies to a person who has not attained twenty-one years of his age. (2) Nothing in sub-section (1) shall apply to any person who is a subject of an acceding State so far as concerns his being a subject of that State." }

def sec14Sub4Text : StatutoryText :=
  { act := "Pakistan Citizenship Act, 1951 (II of 1951)"
    citation := "Section 14(4)"
    pdfFile := citizenshipPdf
    pdfPage := 7
    verbatim := "(4) Nothing in sub-section (1) shall apply to a female citizen of Pakistan who is married to a person who is not a citizen of Pakistan." }

structure DualCitizenshipFacts where
  sex                      : Sex
  age                      : Nat
  holdsOtherNationality    : Bool
  renouncedOther           : Bool
  otherIsAccedingState     : Bool
  otherIsNotifiedCountry   : Bool
  marriedToNonCitizen      : Bool
  deriving DecidableEq, Repr

/-- Section 14(1)–(4): whether a Pakistani citizen ceases to be a citizen due to dual nationality. -/
def ceasesCitizenshipForDual (d : DualCitizenshipFacts) : Bool :=
  if !d.holdsOtherNationality || d.renouncedOther then
    false
  else if d.age < 21 then
    false
  else if d.otherIsAccedingState || d.otherIsNotifiedCountry then
    false
  else if d.sex == .female && d.marriedToNonCitizen then
    false
  else
    true

/-- **Section 14(1A) Universal Minor Protection:** No person under age 21 ever loses
Pakistani citizenship under Section 14(1). -/
theorem s14_1A_minors_protected (d : DualCitizenshipFacts) (hage : d.age < 21) :
    ceasesCitizenshipForDual d = false := by
  dsimp only [ceasesCitizenshipForDual]
  cases d.holdsOtherNationality <;> cases d.renouncedOther
  · rfl
  · rfl
  · exact if_pos hage
  · rfl

/-- **Section 14(4) Gender Asymmetry:** An adult female Pakistani citizen married to a
non-citizen is exempt from losing citizenship upon holding a non-notified foreign
nationality, whereas an identically situated male Pakistani citizen ceases to be a citizen. -/
theorem s14_4_dual_nationality_gender_asymmetry :
    let base : DualCitizenshipFacts :=
      { sex := .female
        age := 30
        holdsOtherNationality := true
        renouncedOther := false
        otherIsAccedingState := false
        otherIsNotifiedCountry := false
        marriedToNonCitizen := true }
    ceasesCitizenshipForDual base = false ∧
    ceasesCitizenshipForDual { base with sex := .male } = true := by
  decide +kernel

/-! ## 5. Section 14A(1)–(2) (Renunciation abroad & effect on minor children) -/

def sec14ASub2Text : StatutoryText :=
  { act := "Pakistan Citizenship Act, 1951 (II of 1951)"
    citation := "Section 14A(2)"
    pdfFile := citizenshipPdf
    pdfPage := 7
    verbatim := "(2) Where a male person ceases to be a citizen of Pakistan under sub-section (1)__ (a) every such minor child of that person as is residing outside Pakistan shall thereupon cease to be a citizen of Pakistan; Provided that any such child may, within one year of his completing the age of twenty-one years, make a declaration that he wishes to resume the citizenship of Pakistan and shall upon the making of such declaration become a citizen of Pakistan; and (b) every such minor child of that person as is residing in Pakistan shall continue to be a citizen of Pakistan." }

/-- Under Section 14A(2), whether a minor child ceases to be a citizen when a parent
renounces Pakistani citizenship under Section 14A(1). -/
def minorLosesCitizenshipOnParentRenunciation (parentSex : Sex) (childResidesInPakistan : Bool) : Bool :=
  match parentSex with
  | .male => !childResidesInPakistan
  | .female => false

/-- Under the proviso to Section 14A(2)(a), a child whose citizenship ceased abroad may
resume citizenship by declaration within one year (12 months) of completing age 21. -/
def canResumeUnder14A2a (monthsAfter21 : Nat) : Bool :=
  decide (monthsAfter21 ≤ 12)

/-- **Section 14A(2) Double Asymmetry (Sex & Residence):**
1. When a father renounces under s. 14A(1), his minor child abroad loses citizenship,
   while his minor child residing in Pakistan keeps citizenship.
2. When a mother renounces under s. 14A(1), s. 14A(2) does NOT strip her minor child abroad. -/
theorem s14A_2_gender_and_residence_asymmetry :
    minorLosesCitizenshipOnParentRenunciation .male false = true ∧
    minorLosesCitizenshipOnParentRenunciation .male true = false ∧
    minorLosesCitizenshipOnParentRenunciation .female false = false ∧
    minorLosesCitizenshipOnParentRenunciation .female true = false := by
  decide +kernel

theorem s14A_2_child_in_pakistan_always_protected (s : Sex) :
    minorLosesCitizenshipOnParentRenunciation s true = false := by
  cases s <;> rfl

end Statutes.Citizenship
