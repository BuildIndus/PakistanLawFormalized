import Statutes.Source

/-! # Federal university and institute charters, A–I: governance registry

Twenty-two federal charters (alphabetical, A to I), each checked against the cited
official PDF in `src-data/`. A `StatutoryText` sits above every charter entry and
quotes the provisions behind its numbers.

Encoding conventions:
* `vcOrRectorTitle` is the title the charter gives the appointed head of the institution
  (the Vice-Chancellor-equivalent post whose appointment the `vc*` fields describe).
  Foundation University is the one charter that splits the role: s. 12 makes the
  Managing Director of Fauji Foundation the ex officio "president and chief executive
  officer", while the Rector (s. 14) is the appointed "chief academic and administrative
  officer"; the registry records the Rector.
* `vcTermYears = none` when the charter leaves the term to an appointing authority
  ("at the pleasure of", "as determined by") or states no term at all.
* `vcTermIsCeiling = true` when the stated term is an upper bound ("for a term not
  exceeding four years": AIOU s. 11(1), IIU s. 13(1)) rather than a fixed term; it
  defaults to `false`, and `vcTermYears` then holds the ceiling.
* `vcMaxTerms = some k` only when the charter itself caps re-appointment; a plain
  "renewable" or "eligible for re-appointment" gives `none`.
* `vcAgeLimit = some a` when the charter lists the chief executive among its
  "officers" and fixes a default retirement age for "an officer, teacher or other
  employee": Air University s. 38(1) and Bahria University s. 30 (sixty, "or as
  provided in [the] terms ... of appointment"), and IIU s. 36 (sixty, "where no
  direction is given" by the competent authority). It is a statutory default that the
  terms of appointment or the competent authority can displace, not a hard cap. Every
  other charter gives `none`: it either leaves the retirement age "as may be
  prescribed" or states none, except that CUST and IMST s. 33(b) set sixty for
  "an employee" only, which does not expressly reach the Vice-Chancellor.
* `fraction num den roundUp`: every fractional quorum in this registry has
  `roundUp = true`, so `minQuorum` is the least head-count reaching the fraction
  (`all_fraction_quorums_round_up`). The charters get there in three ways:
  - an express "a fraction being counted as one" (every fractional body not listed below);
  - an express "not less than fifty per cent" (Air and Bahria Boards of Governors);
  - the plain reading of a bare fraction, with no rounding words: "two-thirds of the
    total number of its members" (Daanish Senate and Executive Committee), "half of its
    total membership" (Daanish Selection Board), "one half of its membership" (FUUAST
    Senate), "one half of the total number of members" (FUUAST Academic Council) and
    "one half of the total membership" (HDIP Board of Governors). A quorum of "one
    half" of 15 cannot be met by 7 members (7 < 7.5), so these round up as well.
  `roundUp = false` (integer part) remains available in the type but is not used.
* `minMeetingsPerYear` counts only an express minimum ("at least twice in a calendar
  year" ↦ 2; "at least once in each quarter" ↦ 4; "at least once every half-calendar
  year" ↦ 2).
* `noticeDays` is the express minimum notice for a special meeting.
* `memberTermYears` is the term the charter states for the nominated or appointed
  (non-ex-officio) members. Where the stated term covers only some nominated
  categories (Air and Bahria Boards of Governors) the entry says so. It is `none` when
  no term is stated for nominated members, e.g. the AIOU Academic Council (s. 20(4)
  gives three years to members "other than nominated members") and the IIU Board of
  Trustees (s. 17(4) gives three years only to members elected in place of Founder
  Members).
* `hasCastingVote` is `true` only when the charter gives the presiding member a
  casting vote for that body.

The division used by `minQuorum` is defined here by repeated subtraction so that
every theorem stays free of axioms (`Nat` division lemmas in `Init` use `propext`). -/

namespace Statutes.FederalUniversitiesA

/-! ## Types -/

/-- How a charter fixes the quorum of a body. -/
inductive UniQuorum where
  /-- A fixed head-count ("shall be five members"). -/
  | fixedCount (n : Nat)
  /-- `num/den` of the total membership; `roundUp` when the quorum must reach the
  fraction (a fraction counts as one), `false` for the integer part. -/
  | fraction (num den : Nat) (roundUp : Bool)
  /-- More than half of the total membership. -/
  | strictMajority
  /-- The charter states no quorum and leaves procedure to the body or to rules. -/
  | delegated
  deriving Repr, DecidableEq

structure UniBodyGov where
  bodyName           : String
  quorum             : UniQuorum
  minMeetingsPerYear : Option Nat
  noticeDays         : Option Nat
  memberTermYears    : Option Nat
  hasCastingVote     : Bool
  deriving Repr

structure UniversityCharter where
  shortName       : String
  act             : String
  vcOrRectorTitle : String
  vcTermYears     : Option Nat
  /-- `true` when `vcTermYears` is a ceiling ("not exceeding"), not a fixed term. -/
  vcTermIsCeiling : Bool := false
  vcMaxTerms      : Option Nat
  /-- Statutory default retirement age that reaches the chief executive as an officer. -/
  vcAgeLimit      : Option Nat
  governingBodies : List UniBodyGov
  deriving Repr

/-! ## Exact, axiom-free quorum arithmetic -/

/-- Floor division by repeated subtraction, with `fuel` bounding the steps. -/
def divGo : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, d => if d ≤ a then divGo fuel (a - d) d + 1 else 0

/-- `⌊a / d⌋` for `0 < d` (fuel `a` is always enough). -/
def floorDiv (a d : Nat) : Nat := divGo a a d

/-- `⌈a / d⌉` for `0 < d`. -/
def ceilDiv (a d : Nat) : Nat := floorDiv (a + d - 1) d

theorem divGo_le {d : Nat} :
    ∀ (fuel a t : Nat), a < d * (t + 1) → divGo fuel a d ≤ t := by
  intro fuel
  induction fuel with
  | zero => intro a t _; exact Nat.zero_le t
  | succ fuel ih =>
    intro a t ha
    change (if d ≤ a then divGo fuel (a - d) d + 1 else 0) ≤ t
    by_cases h : d ≤ a
    · rw [if_pos h]
      cases t with
      | zero =>
        rw [Nat.zero_add, Nat.mul_one] at ha
        exact absurd (Nat.lt_of_le_of_lt h ha) (Nat.lt_irrefl d)
      | succ t =>
        have h1 : a - d + d < d * (t + 1) + d := by
          rw [z_sub_add_cancel h, ← Nat.mul_succ]; exact ha
        exact Nat.succ_le_succ (ih (a - d) t (Nat.lt_of_add_lt_add_right h1))
    · rw [if_neg h]; exact Nat.zero_le t

theorem divGo_gt {d : Nat} (hd : 0 < d) :
    ∀ (fuel a : Nat), a ≤ fuel → a < d * (divGo fuel a d + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a ha
    have h0 : a = 0 := Nat.le_antisymm ha (Nat.zero_le a)
    rw [h0]
    change 0 < d * (0 + 1)
    rw [Nat.zero_add, Nat.mul_one]; exact hd
  | succ fuel ih =>
    intro a ha
    change a < d * ((if d ≤ a then divGo fuel (a - d) d + 1 else 0) + 1)
    by_cases h : d ≤ a
    · rw [if_pos h]
      have h2 : a - d + d ≤ fuel + d := by
        rw [z_sub_add_cancel h]
        exact Nat.le_trans ha (Nat.add_le_add_left hd fuel)
      have h3 := ih (a - d) (z_le_of_add_le_add_right h2)
      have h4 : a - d + d < d * (divGo fuel (a - d) d + 1) + d := Nat.add_lt_add_right h3 d
      rw [z_sub_add_cancel h, ← Nat.mul_succ] at h4
      exact h4
    · rw [if_neg h, Nat.zero_add, Nat.mul_one]
      exact Nat.lt_of_not_le h

theorem divGo_mul_le {d : Nat} :
    ∀ (fuel a : Nat), d * divGo fuel a d ≤ a := by
  intro fuel
  induction fuel with
  | zero => intro a; rw [divGo, Nat.mul_zero]; exact Nat.zero_le a
  | succ fuel ih =>
    intro a
    change d * (if d ≤ a then divGo fuel (a - d) d + 1 else 0) ≤ a
    by_cases h : d ≤ a
    · rw [if_pos h, Nat.mul_succ]
      have h1 : d * divGo fuel (a - d) d + d ≤ a - d + d := Nat.add_le_add_right (ih (a - d)) d
      rw [z_sub_add_cancel h] at h1
      exact h1
    · rw [if_neg h, Nat.mul_zero]; exact Nat.zero_le a

/-- `floorDiv a d` is the exact floor: `d * q ≤ a < d * (q + 1)`. -/
theorem floorDiv_spec {a d : Nat} (hd : 0 < d) :
    d * floorDiv a d ≤ a ∧ a < d * (floorDiv a d + 1) :=
  ⟨divGo_mul_le a a, divGo_gt hd a a (Nat.le_refl a)⟩

theorem floorDiv_le {a d t : Nat} (h : a < d * (t + 1)) : floorDiv a d ≤ t :=
  divGo_le a a t h

/-- `ceilDiv a d` covers `a`: `a ≤ d * ⌈a/d⌉`. -/
theorem ceilDiv_covers {a d : Nat} (hd : 0 < d) : a ≤ d * ceilDiv a d := by
  have h1 : a + d - 1 < d * (floorDiv (a + d - 1) d + 1) := (floorDiv_spec hd).2
  have hpos : 1 ≤ a + d := Nat.le_trans hd (Nat.le_add_left d a)
  have h2 : a + d - 1 + 1 ≤ d * floorDiv (a + d - 1) d + d := by
    rw [← Nat.mul_succ]; exact h1
  rw [z_sub_add_cancel hpos] at h2
  exact z_le_of_add_le_add_right h2

theorem ceilDiv_le {a d t : Nat} (hd : 0 < d) (h : a ≤ d * t) : ceilDiv a d ≤ t := by
  apply floorDiv_le
  have hpos : 0 < a + d := Nat.lt_of_lt_of_le hd (Nat.le_add_left d a)
  have h1 : a + d - 1 < a + d := Nat.sub_lt hpos (Nat.succ_pos 0)
  rw [Nat.mul_succ]
  exact Nat.lt_of_lt_of_le h1 (Nat.add_le_add_right h d)

/-- Least number of members present that satisfies the quorum rule, for a body with
`total` members; `none` when the charter delegates the rule (or `den = 0`). For
`.fraction _ _ false` it is instead the integer part of the fraction, which can fall
short of it; no body in `universitiesA` uses that form. -/
def minQuorum : UniQuorum → Nat → Option Nat
  | .fixedCount n, _ => some n
  | .fraction _ 0 _, _ => none
  | .fraction num (den + 1) up, total =>
      some (if up then ceilDiv (num * total) (den + 1) else floorDiv (num * total) (den + 1))
  | .strictMajority, total => some (floorDiv total 2 + 1)
  | .delegated, _ => none

/-- Longest total service the charter itself permits: term × maximum number of terms. -/
def vcMaxServiceYears (u : UniversityCharter) : Option Nat :=
  match u.vcTermYears, u.vcMaxTerms with
  | some t, some k => some (t * k)
  | _, _ => none

/-- Parameter sanity: counts and numerators positive, fractions at most one. -/
def UniQuorum.wellFormed : UniQuorum → Bool
  | .fixedCount n => decide (0 < n)
  | .fraction num den _ => decide (0 < num) && decide (num ≤ den)
  | .strictMajority => true
  | .delegated => true

/-- Propositional form of `wellFormed`. -/
def UniQuorum.Positive : UniQuorum → Prop
  | .fixedCount n => 0 < n
  | .fraction num den _ => 0 < num ∧ num ≤ den
  | .strictMajority => True
  | .delegated => True

private def mkBody (name : String) (q : UniQuorum) (meetings notice term : Option Nat)
    (casting : Bool) : UniBodyGov :=
  { bodyName := name, quorum := q, minMeetingsPerYear := meetings, noticeDays := notice,
    memberTermYears := term, hasCastingVote := casting }

/-! ## Primary-source PDFs -/

private def akuebPdf : String := "pdfs/administrator2a937858d3c97702ba755b24bb70c4f2-2b4d2380b45a.pdf"
private def airPdf : String := "pdfs/administrator23cf8531c1bb18ee9791c55a73748fda-3fedf6dd476e.pdf"
private def akhuwatPdf : String := "pdfs/administrator1f0b61aaf52a8870f8f9c9837ecc0e50-87dc0440e204.pdf"
private def alKaramPdf : String := "pdfs/administrator792213881845fc71ad1e6983cb723f8b-d96cd7e5b250.pdf"
private def aiouPdf : String := "pdfs/administratord8815b237f5842a0cef72b22d5a68ee4-f751a125477e.pdf"
private def bahriaPdf : String := "pdfs/administratora9a889fd2717536c4cc270839ca38769-ebc13fac107f.pdf"
private def custPdf : String := "pdfs/administrator88bd9d9de4d7aa091b67981fa2189f64-f989aa1c1cea.pdf"
private def comsatsPdf : String := "pdfs/administratorae6b8c3e354c954c321cb9a4a1204e0e-4737ba03edd2.pdf"
private def daanishPdf : String := "pdfs/administrator5d7215e2631234e006e740071b45e5c3-16c5d2011e97.pdf"
private def darulMadinaPdf : String := "pdfs/administrator2eb2a776b40c7f4ec10940a4de8742ad-f7794504e45e.pdf"
private def fuuastPdf : String := "pdfs/administratorc0e306e33d61e1f5fe31b0f820b97d40-2f59710db8a3.pdf"
private def ziauddinPdf : String := "pdfs/administrator0553a7ca4c41f239356e75edcca41eaf-670bec4ca256.pdf"
private def foundationPdf : String := "pdfs/administrator2e6ebef43d33da1a8915d99eb7ffb20b-a59de61c4eb3.pdf"
private def ghurkiPdf : String := "pdfs/administrator3f2868107e872ea1a7435c39e716ec87-1f3354820b61.pdf"
private def hitmsPdf : String := "pdfs/administratorf8f2245fac1149c28664595da275b9a6-e7870660fbf5.pdf"
private def hdipPdf : String := "pdfs/administrator13c9ec82b8724e13e6f1c993f195adfa-8d4108b88034.pdf"
private def ibadatPdf : String := "pdfs/administrator06ff5878213a3c5b56044561e421cb16-568ac1c0f555.pdf"
private def iacPdf : String := "pdfs/administrator407b4d9c6181f1596944fef629ae34f7-6201012d89e2.pdf"
private def imstPdf : String := "pdfs/administratorb8221b3ce3f9ccbd35f8be44cda65fc0-c6577c2a9b32.pdf"
private def istbPdf : String := "pdfs/administrator14111a4cbdb3e4aba1573d603880a59b-e9ee3e24effd.pdf"
private def istPdf : String := "pdfs/administrator0623f55058482349713f7f082aed9d9f-c1721bf3a6ca.pdf"
private def iiuPdf : String := "pdfs/administrator20fdf57154a60334611d239e58068a11-3bcd3be57a8d.pdf"

/-! ## 1. Agha Khan University Examination Board Ordinance, 2002 -/

def akuebHeadText : StatutoryText :=
  { act := "Agha Khan University Examination Board Ordinance, 2002"
    citation := "Sections 5(1), 5(2)"
    pdfFile := akuebPdf
    pdfPage := 4
    verbatim := "There shall be a Board of Director of the Examination Board, or its equivalent, which shall be subject to the supervision of the Board of Trustees. | There shall be a head of the Examination Board to be appointed by the Chief Executive Officer of the University on such terms and condition as determined by him in accordance with a process approved by the Board of Trustees." }

def akuebRegulationsText : StatutoryText :=
  { act := "Agha Khan University Examination Board Ordinance, 2002"
    citation := "Section 10(2)"
    pdfFile := akuebPdf
    pdfPage := 5
    verbatim := "The Board of Directors of the Examination Board may make regulations not inconsistent with the provisions of this Ordinance or the rules made thereunder." }

def akuEB : UniversityCharter :=
  { shortName := "AKU-EB"
    act := "Agha Khan University Examination Board Ordinance, 2002"
    vcOrRectorTitle := "Head of the Examination Board"
    vcTermYears := none, vcMaxTerms := none, vcAgeLimit := none
    governingBodies := [mkBody "Board of Directors" .delegated none none none false] }

/-! ## 2. Air University Ordinance, 2002 -/

def airVcText : StatutoryText :=
  { act := "Air University Ordinance, 2002"
    citation := "Section 10(2)"
    pdfFile := airPdf
    pdfPage := 8
    verbatim := "The Vice-Chancellor shall hold office for a term of four years and shall be eligible for re-appointment for a similar term or such shorter period and on the same or varied terms and conditions as the Board may determine." }

def airBoardText : StatutoryText :=
  { act := "Air University Ordinance, 2002"
    citation := "Section 19(2)(xi), (xii)"
    pdfFile := airPdf
    pdfPage := 11
    verbatim := "three nominees from distinguished and eminent scholars or scientists as nominated by the Chairman of the Board for a period of two years | three nominees from industrial or financial sector as nominated by the Chairman of the Board for a period of two years." }

def airBoardMeetingsText : StatutoryText :=
  { act := "Air University Ordinance, 2002"
    citation := "Section 21(1)–(3)"
    pdfFile := airPdf
    pdfPage := 13
    verbatim := "The Board shall meet at least once during a year for a regular or scheduled meeting | Not less than ten clear days' notice of a special meeting shall be given to the members of the Board | The quorum for a Meeting of the Board shall not be less than fifty percent of its members." }

def airAcademicText : StatutoryText :=
  { act := "Air University Ordinance, 2002"
    citation := "Section 24(2)"
    pdfFile := airPdf
    pdfPage := 14
    verbatim := "in addition to two eminent scholars nominated for a period of two years by the Chairman of the Board." }

def airAcademicQuorumText : StatutoryText :=
  { act := "Air University Ordinance, 2002"
    citation := "Section 24(5)"
    pdfFile := airPdf
    pdfPage := 15
    verbatim := "The quorum for a meeting of the Academic Council shall be one third of the total number of members, a fraction being counted as one." }

def airOfficersText : StatutoryText :=
  { act := "Air University Ordinance, 2002"
    citation := "Section 16"
    pdfFile := airPdf
    pdfPage := 9
    verbatim := "The following shall be the officers of the University, namely:—" }

def airRetirementText : StatutoryText :=
  { act := "Air University Ordinance, 2002"
    citation := "Section 38(1)"
    pdfFile := airPdf
    pdfPage := 18
    verbatim := "An officer, teacher or other employee of the University shall retire from service on attaining the age of sixty years or as provided in his terms and conditions of appointment." }

/-- Air University. `vcAgeLimit = some 60`: the Vice-Chancellor is an officer of the
University (s. 16(iii)), and s. 38(1) retires an officer at sixty "or as provided in his
terms and conditions of appointment", so sixty is a statutory default that the Board's
terms of appointment (s. 10(1)) can vary. Board of Governors `memberTermYears = some 2`
covers the two-year nominees of s. 19(2)(xi) and (xii) (scholars or scientists, and the
industrial or financial sector); the other nominated or appointed members (the judge
of clause (ii), clauses (v) and (vi), and the Chancellor's appointees under s. 19(4))
have no stated term. -/
def airUniversity : UniversityCharter :=
  { shortName := "Air University"
    act := "Air University Ordinance, 2002"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := some 60
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 50 100 true) (some 1) (some 10) (some 2) false,
        mkBody "Academic Council" (.fraction 1 3 true) none none (some 2) false ] }

/-! ## 3. Akhuwat Institute Kasur Act, 2026 -/

def akhuwatRectorText : StatutoryText :=
  { act := "Akhuwat Institute Kasur Act, 2026"
    citation := "Section 13(2)"
    pdfFile := akhuwatPdf
    pdfPage := 13
    verbatim := "The Rector shall be appointed for a renewable tenure of four years on terms and conditions prescribed by Statutes." }

def akhuwatDirectorsText : StatutoryText :=
  { act := "Akhuwat Institute Kasur Act, 2026"
    citation := "Section 25(2), (4), (5)"
    pdfFile := akhuwatPdf
    pdfPage := 22
    verbatim := "The Board of Directors shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board of Directors shall be two-thirds of its membership, a fraction being counted as one." }

def akhuwatGovernorsText : StatutoryText :=
  { act := "Akhuwat Institute Kasur Act, 2026"
    citation := "Section 28(3), (5), (6)"
    pdfFile := akhuwatPdf
    pdfPage := 24
    verbatim := "Members of the Board of Governors, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Board of Governors shall be one-half of the total number of members, a fraction being counted as one. | The Board of Governors shall meet at least once in each quarter of the year." }

def akhuwatAcademicText : StatutoryText :=
  { act := "Akhuwat Institute Kasur Act, 2026"
    citation := "Section 30(3), (4)"
    pdfFile := akhuwatPdf
    pdfPage := 26
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter." }

def akhuwatAcademicQuorumText : StatutoryText :=
  { act := "Akhuwat Institute Kasur Act, 2026"
    citation := "Section 30(5)"
    pdfFile := akhuwatPdf
    pdfPage := 27
    verbatim := "The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def akhuwatDisciplineText : StatutoryText :=
  { act := "Akhuwat Institute Kasur Act, 2026"
    citation := "Discipline Committee, sub-sections (2), (3)"
    pdfFile := akhuwatPdf
    pdfPage := 33
    verbatim := "The term of office of the members of the Committee, other than ex-officio members, shall be two years. | The quorum for a meeting of the Discipline Committee shall be two-third of the total number of members, fraction being counted as one." }

def akhuwat : UniversityCharter :=
  { shortName := "Akhuwat Institute Kasur"
    act := "Akhuwat Institute Kasur Act, 2026"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Directors" (.fraction 2 3 true) (some 2) none none true,
        mkBody "Board of Governors" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Discipline Committee" (.fraction 2 3 true) none none (some 2) false ] }

/-! ## 4. Al-Karam International Institute Act, 2021 -/

def alKaramVcText : StatutoryText :=
  { act := "Al-Karam International Institute Act, 2021"
    citation := "Section 13(7)"
    pdfFile := alKaramPdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed under the statutes." }

def alKaramSenateText : StatutoryText :=
  { act := "Al-Karam International Institute Act, 2021"
    citation := "Section 18(5), (7), (11), (12)"
    pdfFile := alKaramPdf
    pdfPage := 16
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for three years | The Senate shall meet at least twice in a calendar year. | in the event of the members being evenly divided on any matter, the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two thirds of its membership, a fraction being counted as one." }

def alKaramSyndicateText : StatutoryText :=
  { act := "Al-Karam International Institute Act, 2021"
    citation := "Section 21(2), (4), (5)"
    pdfFile := alKaramPdf
    pdfPage := 18
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for a term of three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def alKaramAcademicText : StatutoryText :=
  { act := "Al-Karam International Institute Act, 2021"
    citation := "Section 23(4)–(6)"
    pdfFile := alKaramPdf
    pdfPage := 20
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def alKaramSelectionText : StatutoryText :=
  { act := "Al-Karam International Institute Act, 2021"
    citation := "Schedule, Selection Board, paras (3), (4)"
    pdfFile := alKaramPdf
    pdfPage := 29
    verbatim := "The members of the Selection Board other than ex-officio members, should hold office for three years. | The quorum for a meeting of the Selection Board shall be five members." }

def alKaramFinanceText : StatutoryText :=
  { act := "Al-Karam International Institute Act, 2021"
    citation := "Schedule, Finance and Planning Committee, paras (2), (3)"
    pdfFile := alKaramPdf
    pdfPage := 30
    verbatim := "The quorum for a meeting of the Finance and Planning Committee shall be five members. | The term of office of the members, other than ex-officio members, shall be three years." }

def alKaram : UniversityCharter :=
  { shortName := "Al-Karam International Institute"
    act := "Al-Karam International Institute Act, 2021"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Senate" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Selection Board" (.fixedCount 5) none none (some 3) false,
        mkBody "Finance and Planning Committee" (.fixedCount 5) none none (some 3) false ] }

/-! ## 5. Allama Iqbal Open University Act, 1974 -/

def aiouVcText : StatutoryText :=
  { act := "Allama Iqbal Open University Act, 1974"
    citation := "Section 11(1)"
    pdfFile := aiouPdf
    pdfPage := 10
    verbatim := "The Vice-Chancellor shall be appointed by the Chancellor on such terms and conditions as the Chancellor may determine for a term not exceeding four years." }

def aiouExecutiveText : StatutoryText :=
  { act := "Allama Iqbal Open University Act, 1974"
    citation := "Section 18(2), (3)"
    pdfFile := aiouPdf
    pdfPage := 13
    verbatim := "The members of the Executive Council, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Executive Council shall be one third of the total number of members, a fraction being counted as one." }

def aiouAcademicText : StatutoryText :=
  { act := "Allama Iqbal Open University Act, 1974"
    citation := "Section 20(4), (5)"
    pdfFile := aiouPdf
    pdfPage := 16
    verbatim := "The members of the Academic Council, other than nominated members, shall hold office for three years. | The quorum for a meeting of the Academic Council shall be one-third of the total number of members, a fraction being counted as one." }

def aiouSelectionText : StatutoryText :=
  { act := "Allama Iqbal Open University Act, 1974"
    citation := "Schedule, Selection Board, paras (2), (3)"
    pdfFile := aiouPdf
    pdfPage := 27
    verbatim := "shall be two years. | The quorum for a meeting of the Selection Board shall be three." }

def aiouFinanceText : StatutoryText :=
  { act := "Allama Iqbal Open University Act, 1974"
    citation := "Schedule, Finance Committee, paras (2), (3)"
    pdfFile := aiouPdf
    pdfPage := 28
    verbatim := "The terms of office of the members other than the ex-officio members shall be three years. | The quorum for a meeting of the Finance Committee shall be three." }

/-- AIOU. The Vice-Chancellor's term is a ceiling, "a term not exceeding four years"
(s. 11(1)), hence `vcTermIsCeiling = true`. Academic Council `memberTermYears = none`:
s. 20(4) gives three years to the members "other than nominated members", so it says
nothing about the three members nominated by the Pro-Chancellor (s. 20(1)(viii)). -/
def aiou : UniversityCharter :=
  { shortName := "AIOU"
    act := "Allama Iqbal Open University Act, 1974"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4, vcTermIsCeiling := true, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Executive Council" (.fraction 1 3 true) none none (some 3) false,
        mkBody "Academic Council" (.fraction 1 3 true) none none none false,
        mkBody "Selection Board" (.fixedCount 3) none none (some 2) false,
        mkBody "Finance Committee" (.fixedCount 3) none none (some 3) false ] }

/-! ## 6. Bahria University Ordinance, 2000 -/

def bahriaRectorText : StatutoryText :=
  { act := "Bahria University Ordinance, 2000"
    citation := "Section 9(2)"
    pdfFile := bahriaPdf
    pdfPage := 8
    verbatim := "The Rector shall hold office for a term of three years and shall be eligible for reappointment for a similar term or such shorter period on such terms and conditions as the Board may determine." }

def bahriaBoardText : StatutoryText :=
  { act := "Bahria University Ordinance, 2000"
    citation := "Section 16(1)(ix), (xii)"
    pdfFile := bahriaPdf
    pdfPage := 10
    verbatim := "Vice Chancellor or Rector of a recognized Pakistani University nominated by the Chancellor for a period of two years; | two nominees from the industrial or financial sector nominated by the Board of Governors for a period of two years" }

def bahriaBoardMeetingsText : StatutoryText :=
  { act := "Bahria University Ordinance, 2000"
    citation := "Section 17(1)–(3)"
    pdfFile := bahriaPdf
    pdfPage := 12
    verbatim := "The Board shall meet at least twice during a year for regular or scheduled meetings | Not less than ten clear days' notice of a special meeting shall be given to the members of the Board | The quorum for a meeting of the Board shall not be less than fifty per cent of its members." }

def bahriaAcademicText : StatutoryText :=
  { act := "Bahria University Ordinance, 2000"
    citation := "Academic Council, sub-section (2)"
    pdfFile := bahriaPdf
    pdfPage := 13
    verbatim := "in addition to two eminent scholars nominated for a period of two years by the Board. The Director of Examinations and Academic Affairs shall act as Secretary of the Academic Council which shall frame its own rules of business." }

def bahriaOfficersText : StatutoryText :=
  { act := "Bahria University Ordinance, 2000"
    citation := "Section 6(a)–(c)"
    pdfFile := bahriaPdf
    pdfPage := 7
    verbatim := "The following shall be the officers of the University, namely:— (a) the Chancellor; (b) the Pro-Chancellor; (c) the Rector;" }

def bahriaRetirementText : StatutoryText :=
  { act := "Bahria University Ordinance, 2000"
    citation := "Section 30"
    pdfFile := bahriaPdf
    pdfPage := 17
    verbatim := "An officer, teacher or other employee of the University shall retire from service on attaining the age of sixty years or as provided in the terms of appointment" }

/-- Bahria University. `vcAgeLimit = some 60`: the Rector is an officer of the
University (s. 6(c)), and s. 30 retires an officer at sixty "or as provided in the
terms of appointment", so sixty is a statutory default that the Board's terms (s. 9(2))
can vary. Board of Governors `memberTermYears = some 2` covers the two-year nominees
of s. 16(1)(ix) and (xii) (a Vice-Chancellor or Rector of another university, and the
industrial or financial sector); the other nominated or appointed members (clauses
(iii) and (xiii), and the Chancellor's appointees under s. 16(3)) have no stated term. -/
def bahria : UniversityCharter :=
  { shortName := "Bahria University"
    act := "Bahria University Ordinance, 2000"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 3, vcMaxTerms := none, vcAgeLimit := some 60
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 50 100 true) (some 2) (some 10) (some 2) false,
        mkBody "Academic Council" .delegated none none (some 2) false ] }

/-! ## 7. Capital University of Science and Technology Act, 2015 -/

def custVcText : StatutoryText :=
  { act := "Capital University of Science and Technology Act, 2015"
    citation := "Vice-Chancellor, sub-section (4)"
    pdfFile := custPdf
    pdfPage := 13
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by statute." }

def custBoardText : StatutoryText :=
  { act := "Capital University of Science and Technology Act, 2015"
    citation := "Section 19(4), (5), (9), (10)"
    pdfFile := custPdf
    pdfPage := 17
    verbatim := "Members of the Board, other than ex-officio members, shall hold office for three years. | The Board shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board shall be two thirds of its membership, a fraction being counted as one." }

def custExecutiveText : StatutoryText :=
  { act := "Capital University of Science and Technology Act, 2015"
    citation := "Section 21(2), (4)"
    pdfFile := custPdf
    pdfPage := 19
    verbatim := "Members of the Executive Committee, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Executive Committee shall be one-half of the total number of members, a fraction being counted as one." }

def custExecutiveMeetingsText : StatutoryText :=
  { act := "Capital University of Science and Technology Act, 2015"
    citation := "Section 21(5)"
    pdfFile := custPdf
    pdfPage := 20
    verbatim := "The Executive Committee shall meet at least once in each quarter of the year." }

def custAcademicText : StatutoryText :=
  { act := "Capital University of Science and Technology Act, 2015"
    citation := "Section 23(3)–(5)"
    pdfFile := custPdf
    pdfPage := 21
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def cust : UniversityCharter :=
  { shortName := "CUST"
    act := "Capital University of Science and Technology Act, 2015"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Executive Committee" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 8. COMSATS University Islamabad Act, 2018 -/

def comsatsRectorText : StatutoryText :=
  { act := "COMSATS University Islamabad Act, 2018"
    citation := "Rector, sub-section (4)"
    pdfFile := comsatsPdf
    pdfPage := 13
    verbatim := "shall be appointed for a renewable tenure of five years on terms and conditions prescribed by Statute." }

def comsatsSenateText : StatutoryText :=
  { act := "COMSATS University Islamabad Act, 2018"
    citation := "Senate, sub-sections (4), (5), (9)"
    pdfFile := comsatsPdf
    pdfPage := 18
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for three years. | The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote." }

def comsatsSenateQuorumText : StatutoryText :=
  { act := "COMSATS University Islamabad Act, 2018"
    citation := "Senate, sub-section (10)"
    pdfFile := comsatsPdf
    pdfPage := 19
    verbatim := "The quorum for a meeting of the Senate shall be two thirds of its membership, a fraction being counted as one." }

def comsatsSyndicateText : StatutoryText :=
  { act := "COMSATS University Islamabad Act, 2018"
    citation := "Syndicate, sub-sections (2), (4), (5)"
    pdfFile := comsatsPdf
    pdfPage := 21
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def comsatsAcademicText : StatutoryText :=
  { act := "COMSATS University Islamabad Act, 2018"
    citation := "Academic Council, sub-sections (3)–(5)"
    pdfFile := comsatsPdf
    pdfPage := 23
    verbatim := "Member of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once it each quarter. | The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

def comsats : UniversityCharter :=
  { shortName := "COMSATS University Islamabad"
    act := "COMSATS University Islamabad Act, 2018"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 5, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Senate" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 9. Daanish University Islamabad Act, 2026 -/

def daanishRectorText : StatutoryText :=
  { act := "Daanish University Islamabad Act, 2026"
    citation := "Rector, sub-section (2)"
    pdfFile := daanishPdf
    pdfPage := 12
    verbatim := "The Rector shall be appointed for a term of four years on such terms and conditions as may be prescribed by the Statutes, and may, upon a resolution of the Senate supporting such renewal, be re-appointed once only for a further term of four years." }

def daanishSenateTermText : StatutoryText :=
  { act := "Daanish University Islamabad Act, 2026"
    citation := "Senate, sub-section (2)"
    pdfFile := daanishPdf
    pdfPage := 14
    verbatim := "The nominated members of the Senate shall hold office for a period of four years" }

def daanishSenateText : StatutoryText :=
  { act := "Daanish University Islamabad Act, 2026"
    citation := "Senate, sub-sections (5), (6)"
    pdfFile := daanishPdf
    pdfPage := 15
    verbatim := "The quorum for a meeting of the Senate shall be two-thirds of the total number of its members. Every member shall have one vote. In the event of a tie, the Chairman shall have and may exercise a second or casting vote. | The Senate shall meet at least twice in a calendar year." }

def daanishExecutiveText : StatutoryText :=
  { act := "Daanish University Islamabad Act, 2026"
    citation := "Executive Committee, sub-sections (1)–(4)"
    pdfFile := daanishPdf
    pdfPage := 17
    verbatim := "shall hold office for a term of four years and shall not be eligible for re-appointment. | but shall meet at least once in every quarter of the calendar year. | The quorum for a meeting of the Executive Committee shall be two-third of the total number of its members. | Every member of the Executive Committee shall have one vote and, in the case of an equality of votes, the Chair shall have and may exercise a second or casting vote." }

def daanishAcademicText : StatutoryText :=
  { act := "Daanish University Islamabad Act, 2026"
    citation := "Academic Council, sub-sections (3)–(5)"
    pdfFile := daanishPdf
    pdfPage := 18
    verbatim := "Members of the Academic Council shall hold office for four years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def daanishSelectionText : StatutoryText :=
  { act := "Daanish University Islamabad Act, 2026"
    citation := "Statutes, Selection Board, clauses (a), (b)"
    pdfFile := daanishPdf
    pdfPage := 26
    verbatim := "Member of Board shall hold office for four (04) years; | The quorum for a meeting of the Selection Board shall be half of its total membership;" }

/-- Daanish University. The Senate and Executive Committee quorums ("two-thirds" /
"two-third of the total number of its members") and the Selection Board quorum ("half
of its total membership") carry no "fraction being counted as one" words; read plainly
they require at least that fraction of the members, so they round up (`roundUp = true`). -/
def daanish : UniversityCharter :=
  { shortName := "Daanish University Islamabad"
    act := "Daanish University Islamabad Act, 2026"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := some 2, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Senate" (.fraction 2 3 true) (some 2) none (some 4) true,
        mkBody "Executive Committee" (.fraction 2 3 true) (some 4) none (some 4) true,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 4) false,
        mkBody "Selection Board" (.fraction 1 2 true) none none (some 4) false ] }

/-! ## 10. Dar-ul-Madina International University Islamabad Act, 2013 -/

def darulMadinaVcText : StatutoryText :=
  { act := "Dar-ul-Madina International University Islamabad Act, 2013"
    citation := "Section 13(4)"
    pdfFile := darulMadinaPdf
    pdfPage := 13
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure as determined by the Board of trustees on terms and conditions prescribed by statutes." }

def darulMadinaBoardText : StatutoryText :=
  { act := "Dar-ul-Madina International University Islamabad Act, 2013"
    citation := "Board, sub-sections (4), (5), (9), (10)"
    pdfFile := darulMadinaPdf
    pdfPage := 17
    verbatim := "Members of the Board, other than ex officio members, shall hold office for three years. | The Board shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter, the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board shall be two thirds of its membership, a fraction being counted as one." }

def darulMadinaExecutiveText : StatutoryText :=
  { act := "Dar-ul-Madina International University Islamabad Act, 2013"
    citation := "Executive Committee, sub-sections (2), (4), (5)"
    pdfFile := darulMadinaPdf
    pdfPage := 19
    verbatim := "Members of the Executive Committee, other than ex officio members, shall hold office for three years. | The quorum for a meeting of the Executive Committee shall be one-half of the total number of members, a fraction being counted as one. | The Executive Committee shall meet at least once in each quarter of the year." }

def darulMadinaAcademicText : StatutoryText :=
  { act := "Dar-ul-Madina International University Islamabad Act, 2013"
    citation := "Academic Council, sub-sections (3)–(5)"
    pdfFile := darulMadinaPdf
    pdfPage := 21
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

def darulMadinaFinanceText : StatutoryText :=
  { act := "Dar-ul-Madina International University Islamabad Act, 2013"
    citation := "Finance and Planning Committee"
    pdfFile := darulMadinaPdf
    pdfPage := 26
    verbatim := "The quorum of the meeting shall be five and term of nominated members will be three years." }

def darulMadina : UniversityCharter :=
  { shortName := "Dar-ul-Madina International University"
    act := "Dar-ul-Madina International University Islamabad Act, 2013"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := none, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Executive Committee" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Finance and Planning Committee" (.fixedCount 5) none none (some 3) false ] }

/-! ## 11. Federal Urdu University of Arts, Sciences and Technology, Islamabad Ordinance, 2002 -/

def fuuastVcText : StatutoryText :=
  { act := "Federal Urdu University of Arts, Sciences and Technology, Islamabad Ordinance, 2002"
    citation := "Vice-Chancellor, sub-section (4)"
    pdfFile := fuuastPdf
    pdfPage := 13
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by Statute." }

def fuuastSenateText : StatutoryText :=
  { act := "Federal Urdu University of Arts, Sciences and Technology, Islamabad Ordinance, 2002"
    citation := "Section 17(4), (5), (8)"
    pdfFile := fuuastPdf
    pdfPage := 17
    verbatim := "Members of the Senate, other than ex officio members, shall hold office for three years: | The Senate shall meet at least twice in a calendar year. | The quorum for a meeting of the Senate shall be one half of its membership." }

def fuuastSyndicateText : StatutoryText :=
  { act := "Federal Urdu University of Arts, Sciences and Technology, Islamabad Ordinance, 2002"
    citation := "Syndicate, sub-sections (2)–(4)"
    pdfFile := fuuastPdf
    pdfPage := 19
    verbatim := "Members of the Syndicate, other than ex officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def fuuastAcademicText : StatutoryText :=
  { act := "Federal Urdu University of Arts, Sciences and Technology, Islamabad Ordinance, 2002"
    citation := "Academic Council, sub-sections (3)–(5)"
    pdfFile := fuuastPdf
    pdfPage := 21
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members." }

/-- FUUAST. The Senate ("one half of its membership") and Academic Council ("one half of
the total number of members") quorums carry no "fraction being counted as one" words,
unlike the Syndicate's; read plainly they still require at least half the members, so
all three bodies round up (`roundUp = true`). -/
def fuuast : UniversityCharter :=
  { shortName := "FUUAST"
    act := "Federal Urdu University of Arts, Sciences and Technology, Islamabad Ordinance, 2002"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Senate" (.fraction 1 2 true) (some 2) none (some 3) false,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 12. Federal Ziauddin University Act, 2024 -/

def ziauddinVcText : StatutoryText :=
  { act := "Federal Ziauddin University Act, 2024"
    citation := "Section 12(1)"
    pdfFile := ziauddinPdf
    pdfPage := 9
    verbatim := "The Vice Chancellor shall be appointed by the Chancellor on such terms and conditions as may be determined by the Chancellor and shall hold office during the pleasure of the Chancellor." }

def ziauddinGoverningTermText : StatutoryText :=
  { act := "Federal Ziauddin University Act, 2024"
    citation := "Section 18(2)"
    pdfFile := ziauddinPdf
    pdfPage := 11
    verbatim := "A nominated member shall hold office for a term of two years, and shall be eligible for re-nomination." }

def ziauddinGoverningText : StatutoryText :=
  { act := "Federal Ziauddin University Act, 2024"
    citation := "Sections 20(1)–(4), 21(2), 21(4)"
    pdfFile := ziauddinPdf
    pdfPage := 13
    verbatim := "The Governing Body shall meet at least twice in a year | Not less than ten clear days’ notice of a special meeting shall be given to the members | The quorum for a meeting shall be one third of the members, a fraction being counted as one. | if the members are equally divided the Chairman shall have and exercise a casting vote. | A nominated member shall hold office for a term of two years and shall be eligible for re-nomination. | The quorum for a meeting of the Council shall be one third of the total number of members, a fraction being counted as one." }

def ziauddinSelectionText : StatutoryText :=
  { act := "Federal Ziauddin University Act, 2024"
    citation := "Selection Board, sub-sections (2), (3)"
    pdfFile := ziauddinPdf
    pdfPage := 16
    verbatim := "The members of the Selection Board, other than ex-officio members shall hold office for three years. | The quorum for a meeting of Selection Board, shall be four members." }

def ziauddinFinanceText : StatutoryText :=
  { act := "Federal Ziauddin University Act, 2024"
    citation := "Finance and Planning Committee, clause (b)"
    pdfFile := ziauddinPdf
    pdfPage := 17
    verbatim := "The quorum for a meeting of the Finance and Planning Committee shall be three members." }

def ziauddin : UniversityCharter :=
  { shortName := "Federal Ziauddin University"
    act := "Federal Ziauddin University Act, 2024"
    vcOrRectorTitle := "Vice Chancellor"
    vcTermYears := none, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Governing Body" (.fraction 1 3 true) (some 2) (some 10) (some 2) true,
        mkBody "Academic Council" (.fraction 1 3 true) none none (some 2) false,
        mkBody "Selection Board" (.fixedCount 4) none none (some 3) false,
        mkBody "Finance and Planning Committee" (.fixedCount 3) none none none false ] }

/-! ## 13. Foundation University Ordinance, 2002 -/

def foundationRectorText : StatutoryText :=
  { act := "Foundation University Ordinance, 2002"
    citation := "Section 14(1)"
    pdfFile := foundationPdf
    pdfPage := 8
    verbatim := "shall be appointed by the Chancellor on the recommendation of the President on such terms and conditions as he may determine." }

def foundationPresidentText : StatutoryText :=
  { act := "Foundation University Ordinance, 2002"
    citation := "Sections 12, 14(3)"
    pdfFile := foundationPdf
    pdfPage := 8
    verbatim := "The Managing Director of Fauji Foundation shall be the ex-officio president and chief executive officer of the University. | The Rector shall be the chief academic and administrative officer of the University" }

def foundationBoardText : StatutoryText :=
  { act := "Foundation University Ordinance, 2002"
    citation := "Section 17(1)–(4)"
    pdfFile := foundationPdf
    pdfPage := 10
    verbatim := "The Board shall meet at least twice year | not less than ten clear days notice shall be given to the members of the Board | The quorum for a meeting of the Board shall be one-half of its members, fraction being counted as one. | If the members are equally divided, the Chairman shall have the power to exercise a casting vote." }

def foundationAcademicText : StatutoryText :=
  { act := "Foundation University Ordinance, 2002"
    citation := "Section 19(3), (4)"
    pdfFile := foundationPdf
    pdfPage := 12
    verbatim := "Members appointed by nomination shall hold office for three years. | the quorum for a meeting of the Academic Council shall be one-third of the total number of members, a fraction being counted as one." }

def foundationSelectionText : StatutoryText :=
  { act := "Foundation University Ordinance, 2002"
    citation := "Statutes, Selection Board, paras (3), (4)"
    pdfFile := foundationPdf
    pdfPage := 16
    verbatim := "The members other than ex-officio members shall hold office for three years. | quorum for a meeting of the Selection Board shall be four." }

def foundationFinanceText : StatutoryText :=
  { act := "Foundation University Ordinance, 2002"
    citation := "Statutes, Finance and Planning Committee, paras (2), (3)"
    pdfFile := foundationPdf
    pdfPage := 17
    verbatim := "The term of office of the nominated members shall be three years. | The quorum for a meeting of the Finance and Planning Committee shall be five members." }

def foundationDisciplineText : StatutoryText :=
  { act := "Foundation University Ordinance, 2002"
    citation := "Statutes, Discipline Committee, paras (3), (e)"
    pdfFile := foundationPdf
    pdfPage := 18
    verbatim := "shall be two years. | The quorum for a meeting of the Discipline Committee shall be four." }

/-- Foundation University. Section 12 makes the Managing Director of Fauji Foundation the
ex officio President and "chief executive officer" of the University; the Rector, whom
the Chancellor appoints on the President's recommendation on terms he determines
(s. 14(1)), is the "chief academic and administrative officer" (s. 14(3)). The `vc*`
fields describe the Rector, the only appointed head; the President's office is ex
officio and has no term of its own. -/
def foundation : UniversityCharter :=
  { shortName := "Foundation University"
    act := "Foundation University Ordinance, 2002"
    vcOrRectorTitle := "Rector"
    vcTermYears := none, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 1 2 true) (some 2) (some 10) none true,
        mkBody "Academic Council" (.fraction 1 3 true) none none (some 3) false,
        mkBody "Selection Board" (.fixedCount 4) none none (some 3) false,
        mkBody "Finance and Planning Committee" (.fixedCount 5) none none (some 3) false,
        mkBody "Discipline Committee" (.fixedCount 4) none none (some 2) false ] }

/-! ## 14. Ghurki Institute of Science and Technology Act, 2026 -/

def ghurkiRectorText : StatutoryText :=
  { act := "Ghurki Institute of Science and Technology Act, 2026"
    citation := "Section 14(4)"
    pdfFile := ghurkiPdf
    pdfPage := 14
    verbatim := "The term of an incumbent Rector shall be renewed by the Chancellor on receipt of a resolution of the Board in support of such renewal:" }

def ghurkiBoardTermText : StatutoryText :=
  { act := "Ghurki Institute of Science and Technology Act, 2026"
    citation := "Board, sub-section (4)"
    pdfFile := ghurkiPdf
    pdfPage := 18
    verbatim := "Members of the Board, other than ex-officio members, shall hold office for three years:" }

def ghurkiBoardText : StatutoryText :=
  { act := "Ghurki Institute of Science and Technology Act, 2026"
    citation := "Board, sub-sections (5), (9), (10)"
    pdfFile := ghurkiPdf
    pdfPage := 19
    verbatim := "The Board shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board shall be two-thirds of its membership, a fraction being counted as one." }

def ghurkiExecutiveText : StatutoryText :=
  { act := "Ghurki Institute of Science and Technology Act, 2026"
    citation := "Executive Committee, sub-sections (2), (4), (5)"
    pdfFile := ghurkiPdf
    pdfPage := 21
    verbatim := "Members of the Executive Committee, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Executive Committee shall be one-half of the total number of members, a fraction being counted as one. | The Executive Committee shall meet at least once in each quarter of the year." }

def ghurkiAcademicText : StatutoryText :=
  { act := "Ghurki Institute of Science and Technology Act, 2026"
    citation := "Academic Council, sub-sections (3), (4)"
    pdfFile := ghurkiPdf
    pdfPage := 23
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter." }

def ghurkiAcademicQuorumText : StatutoryText :=
  { act := "Ghurki Institute of Science and Technology Act, 2026"
    citation := "Academic Council, sub-section (5)"
    pdfFile := ghurkiPdf
    pdfPage := 24
    verbatim := "The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def ghurki : UniversityCharter :=
  { shortName := "Ghurki Institute of Science and Technology"
    act := "Ghurki Institute of Science and Technology Act, 2026"
    vcOrRectorTitle := "Rector"
    vcTermYears := none, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Executive Committee" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 15. Hyderabad Institute for Technology and Management Sciences Act, 2021 -/

def hitmsRectorText : StatutoryText :=
  { act := "Hyderabad Institute for Technology and Management Sciences Act, 2021"
    citation := "Rector, sub-section (3)"
    pdfFile := hitmsPdf
    pdfPage := 12
    verbatim := "The Rector shall be appointed for a tenure of four years on such terms and conditions as may be prescribed by Statues. The incumbent Rector shall not be allowed any extension in his tenure but subject to eligibility he may again compete for the seat of Rector" }

def hitmsBoardText : StatutoryText :=
  { act := "Hyderabad Institute for Technology and Management Sciences Act, 2021"
    citation := "Section 19(3), (4), (6), (8), (9)"
    pdfFile := hitmsPdf
    pdfPage := 16
    verbatim := "The members of the Board, other than ex-officio members, shall hold office for three years: | The Board shall meet at least twice in a calendar year | Not less than seven clear days’ notice of a special meeting shall be given to the members of the Board | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board shall be two-third of its membership, a fraction being counted as one." }

def hitmsAcademicText : StatutoryText :=
  { act := "Hyderabad Institute for Technology and Management Sciences Act, 2021"
    citation := "Academic Council, sub-sections (2)–(4)"
    pdfFile := hitmsPdf
    pdfPage := 18
    verbatim := "The Academic Council shall meet at least once in each quarter. | The quorum for meeting of the Academic Council shall be two third on the total number of members, a fraction being counted as one. | The members, other than ex-officio members, shall hold office for three years." }

def hitmsSelectionText : StatutoryText :=
  { act := "Hyderabad Institute for Technology and Management Sciences Act, 2021"
    citation := "Statutes, Selection Board, paras (2), (3)"
    pdfFile := hitmsPdf
    pdfPage := 27
    verbatim := "The members mentioned in clause (e) and (f) of sub-paragraph (1) shall hold office for two years. | The quorum of Selection Board shall be two-third of the total number of members, fraction being counted as one." }

def hitms : UniversityCharter :=
  { shortName := "HITMS"
    act := "Hyderabad Institute for Technology and Management Sciences Act, 2021"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board" (.fraction 2 3 true) (some 2) (some 7) (some 3) true,
        mkBody "Academic Council" (.fraction 2 3 true) (some 4) none (some 3) false,
        mkBody "Selection Board" (.fraction 2 3 true) none none (some 2) false ] }

/-! ## 16. Hydrocarbon Development Institute of Pakistan Act, 2006 -/

def hdipBoardTermText : StatutoryText :=
  { act := "Hydrocarbon Development Institute of Pakistan Act, 2006"
    citation := "Section 5(2)"
    pdfFile := hdipPdf
    pdfPage := 6
    verbatim := "A member, other than an ex officio member, shall hold office for a period of three years at a time and shall hold office during the pleasure of the Federal Government." }

def hdipBoardText : StatutoryText :=
  { act := "Hydrocarbon Development Institute of Pakistan Act, 2006"
    citation := "Sections 7(1), 7(2), 8(1)"
    pdfFile := hdipPdf
    pdfPage := 7
    verbatim := "The Board of Governors shall meet at least once every half-calendar year. | The quorum of a meeting of the Board of Governors shall be one half of the total membership. The decisions in the meeting shall be taken by a majority vote and in case of equality of votes the Chairman shall have a casting vote in addition to his own vote as a member. | He shall be appointed to work on full time basis by the Federal Government on such terms and conditions as it may deem appropriate." }

/-- HDIP. The Board of Governors quorum is "one half of the total membership" with no
"fraction being counted as one" words; read plainly it requires at least half the
members, so it rounds up (`roundUp = true`). -/
def hdip : UniversityCharter :=
  { shortName := "HDIP"
    act := "Hydrocarbon Development Institute of Pakistan Act, 2006"
    vcOrRectorTitle := "Director-General"
    vcTermYears := none, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 1 2 true) (some 2) none (some 3) true ] }

/-! ## 17. Ibadat International University, Islamabad Act, 2021 -/

def ibadatRectorText : StatutoryText :=
  { act := "Ibadat International University, Islamabad Act, 2021"
    citation := "Rector, sub-section (4)"
    pdfFile := ibadatPdf
    pdfPage := 13
    verbatim := "The Rector shall be appointed for a renewable tenure of four (04) years on terms and conditions prescribed by Statute. The tenure of an incumbent Rector shall be renewed by the Chairman on receipt of a resolution of the Board of Governors in support of such renewal only once:" }

def ibadatBoardText : StatutoryText :=
  { act := "Ibadat International University, Islamabad Act, 2021"
    citation := "Board of Governors, sub-sections (4), (5), (9), (10)"
    pdfFile := ibadatPdf
    pdfPage := 20
    verbatim := "Members of the Board of Governors, other than ex-officio members, shall hold office for three years. | The Board of Governors shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board of Governors shall be two thirds of its membership, a fraction being counted as one." }

def ibadatExecutiveText : StatutoryText :=
  { act := "Ibadat International University, Islamabad Act, 2021"
    citation := "Executive Committee, sub-sections (2), (4), (5)"
    pdfFile := ibadatPdf
    pdfPage := 22
    verbatim := "Members of the Executive Committee, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Executive Committee shall be one-half of the total number of members, a fraction being counted as one. | The Executive Committee shall meet at least once in each quarterof the year." }

def ibadatAcademicText : StatutoryText :=
  { act := "Ibadat International University, Islamabad Act, 2021"
    citation := "Academic Council, sub-sections (3), (4)"
    pdfFile := ibadatPdf
    pdfPage := 24
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter." }

def ibadatAcademicQuorumText : StatutoryText :=
  { act := "Ibadat International University, Islamabad Act, 2021"
    citation := "Academic Council, sub-section (5)"
    pdfFile := ibadatPdf
    pdfPage := 25
    verbatim := "The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def ibadat : UniversityCharter :=
  { shortName := "Ibadat International University"
    act := "Ibadat International University, Islamabad Act, 2021"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := some 2, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Executive Committee" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 18. Institute for Art and Culture Act, 2018 -/

def iacVcText : StatutoryText :=
  { act := "Institute For Art and Culture Act, 2018"
    citation := "Vice-Chancellor, sub-section (4)"
    pdfFile := iacPdf
    pdfPage := 13
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by Statute." }

def iacSenateTermText : StatutoryText :=
  { act := "Institute For Art and Culture Act, 2018"
    citation := "Senate, sub-section (4)"
    pdfFile := iacPdf
    pdfPage := 17
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for three years." }

def iacSenateText : StatutoryText :=
  { act := "Institute For Art and Culture Act, 2018"
    citation := "Senate, sub-sections (5), (9), (10)"
    pdfFile := iacPdf
    pdfPage := 18
    verbatim := "The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two thirds of its membership, a fraction being counted as one." }

def iacSyndicateText : StatutoryText :=
  { act := "Institute For Art and Culture Act, 2018"
    citation := "Syndicate, sub-sections (2), (4), (5)"
    pdfFile := iacPdf
    pdfPage := 20
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def iacAcademicText : StatutoryText :=
  { act := "Institute For Art and Culture Act, 2018"
    citation := "Academic Council, sub-sections (3)–(5)"
    pdfFile := iacPdf
    pdfPage := 22
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def iac : UniversityCharter :=
  { shortName := "Institute for Art and Culture"
    act := "Institute For Art and Culture Act, 2018"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Senate" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 19. Institute of Management, Sciences and Technology Act, 2026 -/

def imstVcText : StatutoryText :=
  { act := "Institute of Management, Sciences and Technology Act, 2026"
    citation := "Vice-Chancellor, sub-section (4)"
    pdfFile := imstPdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by statute." }

def imstBoardTermText : StatutoryText :=
  { act := "Institute of Management, Sciences and Technology Act, 2026"
    citation := "Section 19(4), (5)"
    pdfFile := imstPdf
    pdfPage := 16
    verbatim := "Members of the Board, other than ex-officio members, shall hold office for three years. | The Board shall meet at least twice in a calendar year." }

def imstBoardText : StatutoryText :=
  { act := "Institute of Management, Sciences and Technology Act, 2026"
    citation := "Section 19(9), (10)"
    pdfFile := imstPdf
    pdfPage := 17
    verbatim := "In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board shall be two thirds of its membership, a fraction being counted as one." }

def imstExecutiveTermText : StatutoryText :=
  { act := "Institute of Management, Sciences and Technology Act, 2026"
    citation := "Section 21(2)"
    pdfFile := imstPdf
    pdfPage := 18
    verbatim := "Members of the Executive Committee, other than ex-officio members, shall hold office for three years." }

def imstExecutiveText : StatutoryText :=
  { act := "Institute of Management, Sciences and Technology Act, 2026"
    citation := "Section 21(4), (5)"
    pdfFile := imstPdf
    pdfPage := 19
    verbatim := "The quorum for a meeting of the Executive Committee shall be one-half of the total number of members, a fraction being counted as one. | The Executive Committee shall meet at least once in each quarter of the year." }

def imstAcademicText : StatutoryText :=
  { act := "Institute of Management, Sciences and Technology Act, 2026"
    citation := "Section 23(3)–(5)"
    pdfFile := imstPdf
    pdfPage := 21
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def imst : UniversityCharter :=
  { shortName := "IMST"
    act := "Institute of Management, Sciences and Technology Act, 2026"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Executive Committee" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 20. Institute of Science and Technology Bahawalpur Act, 2018 -/

def istbRectorText : StatutoryText :=
  { act := "Institute Of Science And Technology Bahawalpur Act, 2018"
    citation := "Rector, sub-section (3)"
    pdfFile := istbPdf
    pdfPage := 12
    verbatim := "The Rector shall be appointed for a tenure of four years on such terms and conditions as may be prescribed by Statues. The incumbent Rector shall not be allowed any extension in his tenure but subject to eligibility he may again compete for the seat of Rector" }

def istbBoardText : StatutoryText :=
  { act := "Institute Of Science And Technology Bahawalpur Act, 2018"
    citation := "Section 19(3), (4), (6)"
    pdfFile := istbPdf
    pdfPage := 16
    verbatim := "Chairperson and the members of the Board, other than ex-officio members, shall hold office for three years: | The Board shall meet at least twice in a calendar year | Not less than seven clear days’ notice of a special meeting shall be given to the members of the Board" }

def istbBoardQuorumText : StatutoryText :=
  { act := "Institute Of Science And Technology Bahawalpur Act, 2018"
    citation := "Section 19(8), (9)"
    pdfFile := istbPdf
    pdfPage := 17
    verbatim := "In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board shall be two-third of its membership, a fraction being counted as one." }

def istbAcademicText : StatutoryText :=
  { act := "Institute Of Science And Technology Bahawalpur Act, 2018"
    citation := "Section 21(2)–(4)"
    pdfFile := istbPdf
    pdfPage := 19
    verbatim := "The Academic Council shall meet at least once in each quarter. | The quorum for meeting of the Academic Council shall be two-third on the total number of members, a fraction being counted as one. | The members, other than ex-officio members, shall bold office for three years." }

def istBahawalpur : UniversityCharter :=
  { shortName := "IST Bahawalpur"
    act := "Institute Of Science And Technology Bahawalpur Act, 2018"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board" (.fraction 2 3 true) (some 2) (some 7) (some 3) true,
        mkBody "Academic Council" (.fraction 2 3 true) (some 4) none (some 3) false ] }

/-! ## 21. Institute of Space Technology Act, 2010 -/

def istVcText : StatutoryText :=
  { act := "Institute of Space Technology Act, 2010"
    citation := "Vice-Chancellor, sub-section (4)"
    pdfFile := istPdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by statutes." }

def istSenateText : StatutoryText :=
  { act := "Institute of Space Technology Act, 2010"
    citation := "Section 16(4), (5), (9), (10)"
    pdfFile := istPdf
    pdfPage := 16
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for a period of three years. | The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-thirds of its membership, a fraction being counted as one." }

def istSyndicateText : StatutoryText :=
  { act := "Institute of Space Technology Act, 2010"
    citation := "Section 19(2), (4), (5)"
    pdfFile := istPdf
    pdfPage := 18
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for a period of three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def istAcademicText : StatutoryText :=
  { act := "Institute of Space Technology Act, 2010"
    citation := "Academic Council, sub-sections (3)–(5)"
    pdfFile := istPdf
    pdfPage := 20
    verbatim := "Members of the Academic Council, other than ex-officio member shall hold office for a period of three years. | The Academic Council shall meet at least once in each quarter of the year. | The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

def ist : UniversityCharter :=
  { shortName := "Institute of Space Technology"
    act := "Institute of Space Technology Act, 2010"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Senate" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 22. International Islamic University Ordinance, 1985 -/

def iiuPresidentText : StatutoryText :=
  { act := "International Islamic University Ordinance, 1985"
    citation := "Section 13(1)"
    pdfFile := iiuPdf
    pdfPage := 10
    verbatim := "The President shall be appointed by the Board of Trustees, out of a panel to be recommended by the Rector, on such terms and conditions as the Board of Trustees may determine and shall hold office during the pleasure of the Board of Trustees for a term not exceeding four years." }

def iiuOfficersText : StatutoryText :=
  { act := "International Islamic University Ordinance, 1985"
    citation := "Section 8(iii), (iv)"
    pdfFile := iiuPdf
    pdfPage := 8
    verbatim := "The following shall be the officers of the University, | (iii) the Rector | (iv) the President" }

def iiuTrusteesTermText : StatutoryText :=
  { act := "International Islamic University Ordinance, 1985"
    citation := "Section 17(4)"
    pdfFile := iiuPdf
    pdfPage := 13
    verbatim := "Whenever there is a vacancy in the list of Founder Members, the Board of Trustees shall elect an ordinary member in his place who shall hold office for three years from the date of his appointment." }

def iiuTrusteesText : StatutoryText :=
  { act := "International Islamic University Ordinance, 1985"
    citation := "Section 18(1)–(3), (5)"
    pdfFile := iiuPdf
    pdfPage := 14
    verbatim := "The Board shall meet at least once during a year for regular or scheduled meetings | Not less than ten clear days, notice of a special meeting shall be given to the members of the Board of Trustees | The quorum for a meeting of the Board of Trustees shall be one-third of its members, a fraction being counted as one. | In the case of equality of votes, the Chairman shall have a second or casting vote." }

def iiuGovernorsText : StatutoryText :=
  { act := "International Islamic University Ordinance, 1985"
    citation := "Sections 19(2), 20(1)–(3)"
    pdfFile := iiuPdf
    pdfPage := 15
    verbatim := "The members other than ex-Officio members, shall hold office for two years. | The Board shall ordinarily meet once in three months but a special meeting may be called by the Rector at any time. | Not less than ten clear days notice of a special meeting shall be given to the members of the Board of Governors. | The quorum for a meeting of the Board of Governors shall be one-half of its members, a fraction being counted as one." }

def iiuAcademicText : StatutoryText :=
  { act := "International Islamic University Ordinance, 1985"
    citation := "Section 22(3)"
    pdfFile := iiuPdf
    pdfPage := 16
    verbatim := "The quorum for a meeting of the Academic Council shall be one-half of the total number, of members a fraction being counted as one." }

def iiuSelectionText : StatutoryText :=
  { act := "International Islamic University Ordinance, 1985"
    citation := "Statutes, Selection Board, paras (2), (3)"
    pdfFile := iiuPdf
    pdfPage := 24
    verbatim := "The members of the Selection Board, other than ex-officio members, shall hold office for two years. | The quorum for a meeting of the Selection Board shall be six." }

def iiuFinanceText : StatutoryText :=
  { act := "International Islamic University Ordinance, 1985"
    citation := "Statutes, Finance and Planning Committee, paras (2), (3); University Discipline Committee, para (3)"
    pdfFile := iiuPdf
    pdfPage := 25
    verbatim := "The term of office of the members of the Committee, other than the ex-officio members, shall be two years. | The quorum for a meeting of the Finance and Planning Committee shall be four. | The term of office of the members of the Committee shall be two years." }

def iiuDisciplineText : StatutoryText :=
  { act := "International Islamic University Ordinance, 1985"
    citation := "Statutes, University Discipline Committee, para (4)"
    pdfFile := iiuPdf
    pdfPage := 26
    verbatim := "The quorum for a meeting of the University Discipline Committee shall be three." }

def iiuRetirementText : StatutoryText :=
  { act := "International Islamic University Ordinance, 1985"
    citation := "Section 36"
    pdfFile := iiuPdf
    pdfPage := 19
    verbatim := "An officer, Teacher or other employee of the University shall retire from service.__ | (ii) where no direction is given under clause (1), on the completion of sixty years of his age." }

/-- International Islamic University. The President holds office "during the pleasure of
the Board of Trustees for a term not exceeding four years" (s. 13(1)): four years is a
ceiling, hence `vcTermIsCeiling = true`. `vcAgeLimit = some 60`: the President is an
officer (s. 8(iv)), and s. 36 retires an officer at sixty "where no direction is given"
by the competent authority, so sixty is a statutory default. Board of Trustees
`memberTermYears = none`: the only stated term is three years for an ordinary member
elected in place of a Founder Member (s. 17(4)). -/
def iiu : UniversityCharter :=
  { shortName := "International Islamic University"
    act := "International Islamic University Ordinance, 1985"
    vcOrRectorTitle := "President"
    vcTermYears := some 4, vcTermIsCeiling := true, vcMaxTerms := none, vcAgeLimit := some 60
    governingBodies :=
      [ mkBody "Board of Trustees" (.fraction 1 3 true) (some 1) (some 10) none true,
        mkBody "Board of Governors" (.fraction 1 2 true) none (some 10) (some 2) false,
        mkBody "Academic Council" (.fraction 1 2 true) none none none false,
        mkBody "Selection Board" (.fixedCount 6) none none (some 2) false,
        mkBody "Finance and Planning Committee" (.fixedCount 4) none none (some 2) false,
        mkBody "University Discipline Committee" (.fixedCount 3) none none (some 2) false ] }

/-! ## The registry -/

def universitiesA : List UniversityCharter :=
  [ akuEB, airUniversity, akhuwat, alKaram, aiou, bahria, cust, comsats, daanish,
    darulMadina, fuuast, ziauddin, foundation, ghurki, hitms, hdip, ibadat, iac, imst,
    istBahawalpur, ist, iiu ]

/-! ## Generic list lemma (axiom-free) -/

theorem all_mem_of_all {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.all p = true → ∀ x, x ∈ l → p x = true
  | [], _, _, hx => nomatch hx
  | a :: l, h, x, hx => by
    have h' : (p a && l.all p) = true := h
    cases hpa : p a with
    | false => rw [hpa] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hpa] at h'
      cases hx with
      | head => exact hpa
      | tail _ hm => exact all_mem_of_all h' x hm

/-! ## Universal quorum theorems -/

/-- For any fraction of at most one, the computed quorum never exceeds the membership. -/
theorem quorum_le_total_for_valid_fractions (num den total k : Nat) (up : Bool)
    (hnd : num ≤ den) (h : minQuorum (.fraction num den up) total = some k) : k ≤ total := by
  cases den with
  | zero => exact Option.noConfusion h
  | succ d =>
    have hk := (Option.some.inj h).symm
    rw [hk]
    have hmul : num * total ≤ (d + 1) * total := Nat.mul_le_mul_right total hnd
    cases up with
    | true => exact ceilDiv_le (Nat.succ_pos d) hmul
    | false =>
      apply floorDiv_le
      rw [Nat.mul_succ]
      exact Nat.lt_of_le_of_lt hmul (Nat.lt_add_of_pos_right (Nat.succ_pos d))

/-- A rounded-up fractional quorum really reaches the fraction: `num/den ≤ k/total`. -/
theorem roundUp_quorum_reaches_fraction (num den total k : Nat)
    (h : minQuorum (.fraction num den true) total = some k) : num * total ≤ den * k := by
  cases den with
  | zero => exact Option.noConfusion h
  | succ d =>
    have hk := (Option.some.inj h).symm
    rw [hk]
    exact ceilDiv_covers (Nat.succ_pos d)

/-- A rounded-up quorum is the least such count: one fewer member falls short. -/
theorem roundUp_quorum_is_least (num den total k : Nat)
    (h : minQuorum (.fraction num den true) total = some k) :
    den * (k - 1) < num * total ∨ k = 0 := by
  cases den with
  | zero => exact Option.noConfusion h
  | succ d =>
    have hk := (Option.some.inj h).symm
    cases k with
    | zero => exact Or.inr rfl
    | succ k =>
      apply Or.inl
      rw [Nat.succ_sub_one]
      have hs := (floorDiv_spec (a := num * total + (d + 1) - 1) (Nat.succ_pos d)).1
      change (d + 1) * floorDiv (num * total + (d + 1) - 1) (d + 1) ≤ _ at hs
      have hk' : floorDiv (num * total + (d + 1) - 1) (d + 1) = k + 1 := hk.symm
      rw [hk', Nat.mul_succ] at hs
      -- hs : (d+1)*k + (d+1) ≤ num*total + (d+1) - 1 = num*total + d
      have he : num * total + (d + 1) - 1 = num * total + d := rfl
      rw [he] at hs
      exact Nat.lt_of_succ_le (z_le_of_add_le_add_right (c := d) (by
        rw [Nat.succ_add]; exact hs))

/-- A truncated fractional quorum never overshoots the fraction: `k/total ≤ num/den`. -/
theorem floor_quorum_within_fraction (num den total k : Nat)
    (h : minQuorum (.fraction num den false) total = some k) : den * k ≤ num * total := by
  cases den with
  | zero => exact Option.noConfusion h
  | succ d =>
    have hk := (Option.some.inj h).symm
    rw [hk]
    exact (floorDiv_spec (Nat.succ_pos d)).1

/-- A strict-majority quorum is more than half the membership. -/
theorem strictMajority_exceeds_half (total k : Nat)
    (h : minQuorum .strictMajority total = some k) : total < 2 * k := by
  have hk := (Option.some.inj h).symm
  rw [hk]
  exact (floorDiv_spec (Nat.succ_pos 1)).2

theorem delegated_quorum_none (total : Nat) : minQuorum .delegated total = none := rfl

theorem fixedCount_quorum (n total : Nat) : minQuorum (.fixedCount n) total = some n := rfl

theorem wellFormed_positive : ∀ q : UniQuorum, q.wellFormed = true → q.Positive
  | .fixedCount n, h => show 0 < n from of_decide_eq_true h
  | .fraction num den _, h => by
    have h' : (decide (0 < num) && decide (num ≤ den)) = true := h
    cases h1 : decide (0 < num) with
    | false => rw [h1] at h'; exact Bool.noConfusion h'
    | true =>
      rw [h1] at h'
      exact show 0 < num ∧ num ≤ den from ⟨of_decide_eq_true h1, of_decide_eq_true h'⟩
  | .strictMajority, _ => True.intro
  | .delegated, _ => True.intro

/-! ## Registry-wide theorems -/

theorem universitiesA_count : universitiesA.length = 22 := rfl

theorem universitiesA_body_count :
    (universitiesA.map (fun u => u.governingBodies.length)).foldl (· + ·) 0 = 71 := rfl

private def quorumsCheck : Bool :=
  universitiesA.all (fun u => u.governingBodies.all (fun b => b.quorum.wellFormed))

private theorem quorumsCheck_true : quorumsCheck = true := rfl

/-- Every quorum in the registry has positive parameters and a fraction of at most one. -/
theorem all_body_quorums_positive :
    ∀ u, u ∈ universitiesA → ∀ b, b ∈ u.governingBodies → b.quorum.Positive := by
  intro u hu b hb
  have hu' := all_mem_of_all quorumsCheck_true u hu
  exact wellFormed_positive b.quorum (all_mem_of_all hu' b hb)

/-- Every fractional quorum in the registry is at most the full membership, at every size. -/
theorem registry_fraction_quorums_le_total :
    ∀ u, u ∈ universitiesA → ∀ b, b ∈ u.governingBodies →
      ∀ num den up, b.quorum = .fraction num den up →
      ∀ total k, minQuorum b.quorum total = some k → k ≤ total := by
  intro u hu b hb num den up hq total k h
  have hp := all_body_quorums_positive u hu b hb
  rw [hq] at hp h
  exact quorum_le_total_for_valid_fractions num den total k up hp.2 h

/-- `false` exactly for a fractional quorum that takes the integer part. -/
def UniQuorum.roundsUp : UniQuorum → Bool
  | .fraction _ _ up => up
  | _ => true

private theorem roundsUpCheck :
    universitiesA.all (fun u => u.governingBodies.all (fun b => b.quorum.roundsUp)) = true := rfl

/-- Every fractional quorum in the registry rounds up: whether the charter says "a
fraction being counted as one", "not less than", or states a bare fraction, the quorum
must reach the fraction. -/
theorem all_fraction_quorums_round_up :
    ∀ u, u ∈ universitiesA → ∀ b, b ∈ u.governingBodies →
      ∀ num den up, b.quorum = .fraction num den up → up = true := by
  intro u hu b hb num den up hq
  have h := all_mem_of_all (all_mem_of_all roundsUpCheck u hu) b hb
  rw [hq] at h
  exact h

/-- For every fractional body in the registry and every membership size, `minQuorum` is
exactly the least head-count that reaches the fraction, as its docstring says. -/
theorem registry_fraction_quorums_least :
    ∀ u, u ∈ universitiesA → ∀ b, b ∈ u.governingBodies →
      ∀ num den up, b.quorum = .fraction num den up →
      ∀ total k, minQuorum b.quorum total = some k →
        num * total ≤ den * k ∧ (den * (k - 1) < num * total ∨ k = 0) := by
  intro u hu b hb num den up hq total k h
  have hup := all_fraction_quorums_round_up u hu b hb num den up hq
  rw [hq, hup] at h
  exact ⟨roundUp_quorum_reaches_fraction num den total k h,
    roundUp_quorum_is_least num den total k h⟩

private def vcTermOk (u : UniversityCharter) : Bool :=
  match u.vcTermYears with
  | some t => decide (0 < t)
  | none => true

private theorem vcTermsCheck : universitiesA.all vcTermOk = true := rfl

theorem all_vc_terms_positive :
    ∀ u, u ∈ universitiesA → ∀ t, u.vcTermYears = some t → 0 < t := by
  intro u hu t ht
  have h := all_mem_of_all vcTermsCheck u hu
  unfold vcTermOk at h
  rw [ht] at h
  exact of_decide_eq_true h

private def vcMaxTermsOk (u : UniversityCharter) : Bool :=
  match u.vcMaxTerms with
  | some k => decide (1 < k)
  | none => true

private theorem vcMaxTermsCheck : universitiesA.all vcMaxTermsOk = true := rfl

/-- Wherever a charter caps re-appointment, it still allows more than one term. -/
theorem all_vc_term_caps_allow_renewal :
    ∀ u, u ∈ universitiesA → ∀ k, u.vcMaxTerms = some k → 1 < k := by
  intro u hu k hk
  have h := all_mem_of_all vcMaxTermsCheck u hu
  unfold vcMaxTermsOk at h
  rw [hk] at h
  exact of_decide_eq_true h

private def vcAgeOk (u : UniversityCharter) : Bool :=
  match u.vcAgeLimit with
  | some a => decide (a = 60)
  | none => true

private theorem vcAgeCheck : universitiesA.all vcAgeOk = true := rfl

/-- Every statutory age limit in the registry is the sixty-year default. -/
theorem vc_age_limits_are_sixty :
    ∀ u, u ∈ universitiesA → ∀ a, u.vcAgeLimit = some a → a = 60 := by
  intro u hu a ha
  have h := all_mem_of_all vcAgeCheck u hu
  unfold vcAgeOk at h
  rw [ha] at h
  exact of_decide_eq_true h

/-- Exactly three charters reach the chief executive with a default retirement age of
sixty (Air s. 38(1), Bahria s. 30, IIU s. 36); the other nineteen set none. -/
theorem vc_age_limit_charters :
    (universitiesA.filter (fun u => u.vcAgeLimit.isSome)).map
        (fun u => (u.shortName, u.vcAgeLimit)) =
      [ ("Air University", some 60), ("Bahria University", some 60),
        ("International Islamic University", some 60) ] ∧
    (universitiesA.filter (fun u => u.vcAgeLimit.isNone)).length = 19 :=
  ⟨rfl, rfl⟩

/-! ## Registry summary -/

/-- `(short name, chief-executive title, term, term is a ceiling, maximum service,
number of bodies)`. -/
def govSummary (u : UniversityCharter) :
    String × String × Option Nat × Bool × Option Nat × Nat :=
  (u.shortName, u.vcOrRectorTitle, u.vcTermYears, u.vcTermIsCeiling, vcMaxServiceYears u,
    u.governingBodies.length)

theorem registry_summary :
    universitiesA.map govSummary =
      [ ("AKU-EB", "Head of the Examination Board", none, false, none, 1),
        ("Air University", "Vice-Chancellor", some 4, false, none, 2),
        ("Akhuwat Institute Kasur", "Rector", some 4, false, none, 4),
        ("Al-Karam International Institute", "Vice-Chancellor", some 5, false, none, 5),
        ("AIOU", "Vice-Chancellor", some 4, true, none, 4),
        ("Bahria University", "Rector", some 3, false, none, 2),
        ("CUST", "Vice-Chancellor", some 5, false, none, 3),
        ("COMSATS University Islamabad", "Rector", some 5, false, none, 3),
        ("Daanish University Islamabad", "Rector", some 4, false, some 8, 4),
        ("Dar-ul-Madina International University", "Vice-Chancellor", none, false, none, 4),
        ("FUUAST", "Vice-Chancellor", some 5, false, none, 3),
        ("Federal Ziauddin University", "Vice Chancellor", none, false, none, 4),
        ("Foundation University", "Rector", none, false, none, 5),
        ("Ghurki Institute of Science and Technology", "Rector", none, false, none, 3),
        ("HITMS", "Rector", some 4, false, none, 3),
        ("HDIP", "Director-General", none, false, none, 1),
        ("Ibadat International University", "Rector", some 4, false, some 8, 3),
        ("Institute for Art and Culture", "Vice-Chancellor", some 5, false, none, 3),
        ("IMST", "Vice-Chancellor", some 5, false, none, 3),
        ("IST Bahawalpur", "Rector", some 4, false, none, 2),
        ("Institute of Space Technology", "Vice-Chancellor", some 5, false, none, 3),
        ("International Islamic University", "President", some 4, true, none, 6) ] := rfl

/-- Term lengths: seven fixed five-year, six fixed four-year, two capped at "not exceeding
 four years" (AIOU, IIU), one fixed three-year, six left open. -/
theorem vc_term_distribution :
    (universitiesA.filter (fun u => u.vcTermYears == some 5 && !u.vcTermIsCeiling)).length = 7 ∧
    (universitiesA.filter (fun u => u.vcTermYears == some 4 && !u.vcTermIsCeiling)).length = 6 ∧
    (universitiesA.filter (fun u => u.vcTermYears == some 4 && u.vcTermIsCeiling)).map
        (fun u => u.shortName) = ["AIOU", "International Islamic University"] ∧
    (universitiesA.filter (fun u => u.vcTermYears == some 3 && !u.vcTermIsCeiling)).length = 1 ∧
    (universitiesA.filter (fun u => u.vcTermYears.isNone)).length = 6 ∧
    (universitiesA.filter (fun u => u.vcTermIsCeiling)).length = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Only Daanish and Ibadat cap re-appointment, both at two four-year terms. -/
theorem capped_vc_service :
    (universitiesA.filter (fun u => (vcMaxServiceYears u).isSome)).map govSummary =
      [ ("Daanish University Islamabad", "Rector", some 4, false, some 8, 4),
        ("Ibadat International University", "Rector", some 4, false, some 8, 3) ] := rfl

/-- Bodies whose quorum the charter leaves undetermined. -/
theorem delegated_quorum_bodies :
    (universitiesA.flatMap (fun u =>
      (u.governingBodies.filter (fun b => b.quorum == .delegated)).map
        (fun b => (u.shortName, b.bodyName)))) =
      [ ("AKU-EB", "Board of Directors"), ("Bahria University", "Academic Council") ] := rfl

/-- Bodies with a casting vote for the presiding member. -/
theorem casting_vote_bodies_count :
    (universitiesA.flatMap (fun u =>
      u.governingBodies.filter (fun b => b.hasCastingVote))).length = 18 := rfl

/-! ## Per-charter quorum checks
Quorum of every body at an illustrative membership of 15 (`none` = delegated). -/

def bodyQuorums (u : UniversityCharter) (total : Nat) : List (String × Option Nat) :=
  u.governingBodies.map (fun b => (b.bodyName, minQuorum b.quorum total))

theorem akuEB_quorums_15 : bodyQuorums akuEB 15 = [("Board of Directors", none)] := rfl

theorem airUniversity_quorums_15 :
    bodyQuorums airUniversity 15 = [("Board of Governors", some 8), ("Academic Council", some 5)] :=
  rfl

theorem akhuwat_quorums_15 :
    bodyQuorums akhuwat 15 =
      [("Board of Directors", some 10), ("Board of Governors", some 8),
       ("Academic Council", some 8), ("Discipline Committee", some 10)] := rfl

theorem alKaram_quorums_15 :
    bodyQuorums alKaram 15 =
      [("Senate", some 10), ("Syndicate", some 8), ("Academic Council", some 8),
       ("Selection Board", some 5), ("Finance and Planning Committee", some 5)] := rfl

theorem aiou_quorums_15 :
    bodyQuorums aiou 15 =
      [("Executive Council", some 5), ("Academic Council", some 5),
       ("Selection Board", some 3), ("Finance Committee", some 3)] := rfl

theorem bahria_quorums_15 :
    bodyQuorums bahria 15 = [("Board of Governors", some 8), ("Academic Council", none)] := rfl

theorem cust_quorums_15 :
    bodyQuorums cust 15 =
      [("Board of Governors", some 10), ("Executive Committee", some 8),
       ("Academic Council", some 8)] := rfl

theorem comsats_quorums_15 :
    bodyQuorums comsats 15 =
      [("Senate", some 10), ("Syndicate", some 8), ("Academic Council", some 8)] := rfl

theorem daanish_quorums_15 :
    bodyQuorums daanish 15 =
      [("Senate", some 10), ("Executive Committee", some 10), ("Academic Council", some 8),
       ("Selection Board", some 8)] := rfl

theorem darulMadina_quorums_15 :
    bodyQuorums darulMadina 15 =
      [("Board", some 10), ("Executive Committee", some 8), ("Academic Council", some 8),
       ("Finance and Planning Committee", some 5)] := rfl

theorem fuuast_quorums_15 :
    bodyQuorums fuuast 15 =
      [("Senate", some 8), ("Syndicate", some 8), ("Academic Council", some 8)] := rfl

theorem ziauddin_quorums_15 :
    bodyQuorums ziauddin 15 =
      [("Governing Body", some 5), ("Academic Council", some 5), ("Selection Board", some 4),
       ("Finance and Planning Committee", some 3)] := rfl

theorem foundation_quorums_15 :
    bodyQuorums foundation 15 =
      [("Board of Governors", some 8), ("Academic Council", some 5), ("Selection Board", some 4),
       ("Finance and Planning Committee", some 5), ("Discipline Committee", some 4)] := rfl

theorem ghurki_quorums_15 :
    bodyQuorums ghurki 15 =
      [("Board", some 10), ("Executive Committee", some 8), ("Academic Council", some 8)] := rfl

theorem hitms_quorums_15 :
    bodyQuorums hitms 15 =
      [("Board", some 10), ("Academic Council", some 10), ("Selection Board", some 10)] := rfl

theorem hdip_quorums_15 : bodyQuorums hdip 15 = [("Board of Governors", some 8)] := rfl

theorem ibadat_quorums_15 :
    bodyQuorums ibadat 15 =
      [("Board of Governors", some 10), ("Executive Committee", some 8),
       ("Academic Council", some 8)] := rfl

theorem iac_quorums_15 :
    bodyQuorums iac 15 =
      [("Senate", some 10), ("Syndicate", some 8), ("Academic Council", some 8)] := rfl

theorem imst_quorums_15 :
    bodyQuorums imst 15 =
      [("Board of Governors", some 10), ("Executive Committee", some 8),
       ("Academic Council", some 8)] := rfl

theorem istBahawalpur_quorums_15 :
    bodyQuorums istBahawalpur 15 = [("Board", some 10), ("Academic Council", some 10)] := rfl

theorem ist_quorums_15 :
    bodyQuorums ist 15 =
      [("Senate", some 10), ("Syndicate", some 8), ("Academic Council", some 8)] := rfl

theorem iiu_quorums_15 :
    bodyQuorums iiu 15 =
      [("Board of Trustees", some 5), ("Board of Governors", some 8), ("Academic Council", some 8),
       ("Selection Board", some 6), ("Finance and Planning Committee", some 4),
       ("University Discipline Committee", some 3)] := rfl

/-- FUUAST's Senate ("one half of its membership") and Syndicate ("one-half ..., a
fraction being counted as one") both need 8 of 15: the integer part, 7, falls short of
half (`2 * 7 < 15`). -/
theorem fuuast_half_quorums_agree :
    minQuorum (.fraction 1 2 true) 15 = some 8 ∧
    minQuorum (.fraction 1 2 false) 15 = some 7 ∧ 2 * 7 < 1 * 15 :=
  ⟨rfl, rfl, by decide⟩

end Statutes.FederalUniversitiesA
