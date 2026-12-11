import Statutes.Source

/-! # Federal university, institute and academy charters (Part D, final batch)

Twenty federal charters, each modelled from its official PDF in `src-data/pdfs/`.
Every number in an entry is backed by the `StatutoryText` quotes placed directly above it.

Conventions:
* `none` means the charter itself fixes no number (it is left to statutes, to an appointing
  authority's discretion, or to the pleasure of a superior authority);
* `UniQuorum.delegated` means the charter creates the body but fixes no quorum;
* `UniQuorum.fraction num den roundUp`: every fractional quorum in this registry has
  `roundUp = true`, so `minQuorum` is the least head-count that reaches the fraction
  (`all_fraction_quorums_round_up`). The charters get there in two ways:
  - an express rounding clause, "a fraction being counted as one" (QAU Academic Council:
    "fractions being counted as one"; Sir Syed Board of Trustees: "a fraction being taken as
    one"), for every fractional body not listed below;
  - the plain reading of a bare fraction with no rounding words (`silent_rounding_bodies`):
    SZABMU Finance and Planning Committee ("one-third of the total number of its members",
    First Statute 13(3)), SASSI Board of Advanced Studies ("one half of total number of
    members", s. 23) and IIIP Academic Council ("one half of the total number of members",
    s. 24(3)). A quorum of one-third of 13 is not met by 4 (4 < 13/3), and one-half of 11 is
    not met by 5 (5 < 5.5), so these round up as well; floor division would even give a
    quorum of zero for a two-member body (`silent_fraction_floor_can_be_zero`).
  `roundUp = false` (integer part) remains available in the type but is not used;
* a quorum rule may carry a further composition condition that the numeric model does not
  record: PIEAS Board ("not less than four" of the quorum must be nominated members), Pir Roshan Selection
  Board (eight "including at least one expert") and SZABMU Discipline Committee (three
  "including its chairman");
* `noticeDays` is only ever the notice for a *special* meeting: no charter here fixes notice
  for ordinary meetings;
* `memberTermYears` is the term of the non-ex-officio (nominated, elected or appointed) members;
* `vcTermIsCeiling = true` when the stated term is an upper bound ("for a term not exceeding
  four years": QAU s. 12(1), Women's University s. 12(1)) rather than a fixed term; it
  defaults to `false`, and `vcTermYears` then holds the ceiling;
* `vcMaxTerms = none` with a term recorded means the charter sets no cap on renewal;
* `vcAgeLimit = some a` when the charter lists the head among its officers and fixes a default
  retirement age for "an officer, teacher or other employee": PIDE ss. 7(c), 34(2) (sixty, "or
  tenure of service as may be prescribed") and Women's University ss. 2(h), 8(1)(iii), 35(ii)
  (sixty, "where no direction is given" by the competent authority). It is a statutory default
  that prescribed tenure or the competent authority can displace, not a hard cap. Every other
  charter gives `none`; SZABMU s. 36 sets sixty for "An officer, other than the
  Vice-Chancellor", so it does not reach the head.

Three charters are degree-awarding or repeal instruments that create no governing body
(Pakistan Military Academy 1959, Pakistan Naval Academy 1965, PIMS Act 2023); they are kept in
the registry with `none` and `[]` (see `degree_only_or_repeal_instruments`). -/

namespace Statutes.FederalUniversitiesD

/-! ## Model -/

inductive UniQuorum where
  | fixedCount (n : Nat)
  | fraction (num den : Nat) (roundUp : Bool)
  | strictMajority
  | delegated
  deriving Repr, DecidableEq

structure UniBodyGov where
  bodyName : String
  quorum : UniQuorum
  minMeetingsPerYear : Option Nat
  noticeDays : Option Nat
  memberTermYears : Option Nat
  hasCastingVote : Bool
  deriving Repr, DecidableEq

structure UniversityCharter where
  shortName : String
  act : String
  vcOrRectorTitle : String
  vcTermYears : Option Nat
  /-- `true` when `vcTermYears` is a ceiling ("not exceeding"), not a fixed term. -/
  vcTermIsCeiling : Bool := false
  vcMaxTerms : Option Nat
  /-- Statutory default retirement age that reaches the head as an officer. -/
  vcAgeLimit : Option Nat
  governingBodies : List UniBodyGov
  deriving Repr, DecidableEq

/-- Members needed for a quorum of a body of `total` members; `none` when the charter fixes
no quorum. A fraction with `roundUp = true` gives the ceiling `⌈num * total / den⌉`, the least
head-count reaching the fraction; every fractional body in the registry uses it. The
`roundUp = false` branch (the floor) is kept only for contrast and is not used by any body. -/
def minQuorum : UniQuorum → Nat → Option Nat
  | .fixedCount n, _ => some n
  | .fraction num den true, total => some ((num * total + den - 1) / den)
  | .fraction num den false, total => some (num * total / den)
  | .strictMajority, total => some (total / 2 + 1)
  | .delegated, _ => none

/-- Total years of service under a capped renewal rule; `none` if the term or cap is open. -/
def vcMaxServiceYears (u : UniversityCharter) : Option Nat :=
  match u.vcTermYears, u.vcMaxTerms with
  | some t, some m => some (t * m)
  | _, _ => none

/-- A quorum rule that is non-trivial: a positive count, or a proper positive fraction. -/
def UniQuorum.WellFormed : UniQuorum → Prop
  | .fixedCount n => 0 < n
  | .fraction num den _ => 0 < num ∧ num ≤ den ∧ 0 < den
  | .strictMajority => True
  | .delegated => True

instance (q : UniQuorum) : Decidable q.WellFormed := by
  cases q <;> unfold UniQuorum.WellFormed <;> infer_instance

/-- An optional statutory number that, when present, is positive. -/
def OptPos : Option Nat → Prop
  | none => True
  | some n => 0 < n

instance (o : Option Nat) : Decidable (OptPos o) := by
  cases o <;> unfold OptPos <;> infer_instance

/-- An optional statutory number that, when present, equals `k`. -/
def OptIs (k : Nat) : Option Nat → Prop
  | none => True
  | some n => n = k

instance (k : Nat) (o : Option Nat) : Decidable (OptIs k o) := by
  cases o <;> unfold OptIs <;> infer_instance

private def pidePdf : String :=
  "pdfs/administratore1d6a955eee64852e9bd13f7509108b0-2487b03e0961.pdf"
private def pieasPdf : String :=
  "pdfs/administrator5041ac28656c3fb28458b9dea67d7702-acdb07fbbbc2.pdf"
private def pifdPdf : String :=
  "pdfs/administrator38f3ee7a40f2e730cc326044d3663f6e-284e263718ee.pdf"
private def piiaPdf : String :=
  "pdfs/administratorc81ef5362bee2815d083a885428b4b77-0fa908d46324.pdf"
private def pimsPdf : String :=
  "pdfs/administrator4a1549c164c64f2d84833c569b39f51a-9625847e1c03.pdf"
private def pirrqaPdf : String :=
  "pdfs/administrator02afd897f3862814d8ae948ec5c28831-5071b63e4cb6.pdf"
private def pmaPdf : String :=
  "pdfs/administrator9dbf323a5be197b865503ff4b065b406-4cb92ecf52d2.pdf"
private def pnaPdf : String :=
  "pdfs/administratorc04aa67560932d925c97aff042760b51-81ae024bf40d.pdf"
private def pirRoshanPdf : String :=
  "pdfs/administrator14031b72f07213abbb0f589e9fa828ce-0fad382075a6.pdf"
private def qauPdf : String :=
  "pdfs/administratord0007923181eb87781034d5da4a5f22e-de31f7ad8ee6.pdf"
private def riphahPdf : String :=
  "pdfs/administrator334aec13c36c8e00cf6dd554e19d5c87-a09fe5e33480.pdf"
private def szabmuPdf : String :=
  "pdfs/administrator3795f7a79b11ba6af248fef2414f03ec-099907361e84.pdf"
private def shifaPdf : String :=
  "pdfs/administrator800fdf5642f76d4d6089aef317dcfe07-1c40ed4801dd.pdf"
private def sirSyedPdf : String :=
  "pdfs/administrator1d0120b69942dcdc390a1f54f206a8d7-b5ee063b9f74.pdf"
private def smartPdf : String :=
  "pdfs/administrator5f288779d3a1932171f8771d3201b30f-295f4e20eb44.pdf"
private def sassiPdf : String :=
  "pdfs/administrator98fec75e8dfca29cddd392ba8bd347da-17cad1fd915f.pdf"
private def iiipPdf : String :=
  "pdfs/administrator1a8d8d18072acb14cd47ef645d99a48c-e3060a7640c7.pdf"
private def uoiPdf : String :=
  "pdfs/administratorfbc482b745272e5b8bf08598877c654d-ce85d9d66a24.pdf"
private def vuPdf : String :=
  "pdfs/administrator62bcb80284934e856a3268cc9a9c4bab-fb6baae58fc2.pdf"
private def womensPdf : String :=
  "pdfs/administrator5d3f29ab30222e9f556d9a02bf22d823-da8a8c499510.pdf"

/-! ## 1. Pakistan Institute of Development Economics Act, 2010 -/

def pideVcText : StatutoryText :=
  { act := "Pakistan Institute of Development Economics Act, 2010"
    citation := "Section 12(4)"
    pdfFile := pidePdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a period of five years on terms and conditions prescribed by statutes." }

def pideSenateText : StatutoryText :=
  { act := "Pakistan Institute of Development Economics Act, 2010"
    citation := "Section 17(3), (4), (8), (9)"
    pdfFile := pidePdf
    pdfPage := 16
    verbatim := "Members of the Senate, other than ex officio members, shall hold office for four years. | The Senate shall meet at least once in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-thirds of its membership, a fraction being counted as one." }

def pideSyndicateText : StatutoryText :=
  { act := "Pakistan Institute of Development Economics Act, 2010"
    citation := "Section 20(2), (4), (5)"
    pdfFile := pidePdf
    pdfPage := 18
    verbatim := "Members of the Syndicate, other than ex officio members, shall hold office for a period of three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def pideAcademicCouncilText : StatutoryText :=
  { act := "Pakistan Institute of Development Economics Act, 2010"
    citation := "Section 22(3)–(5)"
    pdfFile := pidePdf
    pdfPage := 20
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least three time a year. | The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

def pideOfficersText : StatutoryText :=
  { act := "Pakistan Institute of Development Economics Act, 2010"
    citation := "Section 7(c)"
    pdfFile := pidePdf
    pdfPage := 9
    verbatim := "The following shall be the principal officers of the Institute, | (c) the Vice-Chancellor;" }

def pideRetirementText : StatutoryText :=
  { act := "Pakistan Institute of Development Economics Act, 2010"
    citation := "Section 34(2)"
    pdfFile := pidePdf
    pdfPage := 25
    verbatim := "An officer, teacher or other employee of the Institute shall retire from service on the attainment of sixty years age or tenure of service as may be prescribed." }

/-- The Vice-Chancellor is appointed by the Patron; the Act sets no renewal rule or cap.
`vcAgeLimit = some 60`: the Vice-Chancellor is a principal officer (s. 7(c)), and s. 34(2)
retires "An officer" at sixty "or tenure of service as may be prescribed", so sixty is a
statutory default that prescribed tenure can vary, not a hard cap. -/
def pide : UniversityCharter :=
  { shortName := "PIDE"
    act := "Pakistan Institute of Development Economics Act, 2010"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5
    vcMaxTerms := none
    vcAgeLimit := some 60
    governingBodies :=
      [ { bodyName := "Senate", quorum := .fraction 2 3 true, minMeetingsPerYear := some 1,
          noticeDays := none, memberTermYears := some 4, hasCastingVote := true },
        { bodyName := "Syndicate", quorum := .fraction 1 2 true, minMeetingsPerYear := some 4,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 3, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false } ] }

/-! ## 2. Pakistan Institute of Engineering and Applied Sciences Ordinance, 2000 -/

def pieasRectorText : StatutoryText :=
  { act := "The Pakistan Institute of Engineering and Applied Sciences Ordinance, 2000"
    citation := "Section 7(1)–(3)"
    pdfFile := pieasPdf
    pdfPage := 6
    verbatim := "appoint an educationist of distinction as Rector for such period and on such terms and conditions as he may determine. | (2) The Rector shall be the executive and academic head of the Institute and shall exercise general control and supervision over its affairs. (3) The Rector shall be the executive and academic head of the Institute and shall exercise general control and supervision over its affairs." }

def pieasBoardTermText : StatutoryText :=
  { act := "The Pakistan Institute of Engineering and Applied Sciences Ordinance, 2000"
    citation := "Section 9(5)"
    pdfFile := pieasPdf
    pdfPage := 7
    verbatim := "A nominated member of the Board shall, unless the Chairman, with the approval of the Commission, terminates his membership earlier, hold office for a term of three years and shall be eligible for renomination on the expiry of his term." }

def pieasBoardMeetingsText : StatutoryText :=
  { act := "The Pakistan Institute of Engineering and Applied Sciences Ordinance, 2000"
    citation := "Section 11(1), (3), (4)"
    pdfFile := pieasPdf
    pdfPage := 8
    verbatim := "The Board shall meet at least twice in a year on dates to be fixed by the Chairman: | The quorum for a meeting of the Board shall be one half of its members, a fraction being counted as one, and out of which not less than four shall be the nominated members. | if the members are equally divided, the Presiding Officer of the Board shall have and exercise a casting vote." }

/-- The Rector's period is left to the Chancellor. Section 7(2) and 7(3) are verbatim
duplicates in the official text. The Board quorum carries a further condition (at least four
nominated members present) that the `fraction` rule alone does not capture. -/
def pieas : UniversityCharter :=
  { shortName := "PIEAS"
    act := "The Pakistan Institute of Engineering and Applied Sciences Ordinance, 2000"
    vcOrRectorTitle := "Rector"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 2, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := true } ] }

/-! ## 3. Pakistan Institute of Fashion and Design Act, 2011 -/

def pifdVcText : StatutoryText :=
  { act := "The Pakistan Institute of Fashion and Design Act, 2011"
    citation := "Section 11(4)"
    pdfFile := pifdPdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by statute." }

def pifdSenateTermText : StatutoryText :=
  { act := "The Pakistan Institute of Fashion and Design Act, 2011"
    citation := "Section 16(4)"
    pdfFile := pifdPdf
    pdfPage := 16
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for three years." }

def pifdSenateText : StatutoryText :=
  { act := "The Pakistan Institute of Fashion and Design Act, 2011"
    citation := "Section 16(5), (9), (10)"
    pdfFile := pifdPdf
    pdfPage := 17
    verbatim := "The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be twothirds of its membership, a fraction being counted as one." }

def pifdSyndicateText : StatutoryText :=
  { act := "The Pakistan Institute of Fashion and Design Act, 2011"
    citation := "Section 19(3), (5), (6)"
    pdfFile := pifdPdf
    pdfPage := 19
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-third of the total number of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def pifdAcademicCouncilText : StatutoryText :=
  { act := "The Pakistan Institute of Fashion and Design Act, 2011"
    citation := "Section 21(3)–(5)"
    pdfFile := pifdPdf
    pdfPage := 21
    verbatim := "Members of the Academic Council, other than the ex-officio members, shall hold office for three years. | The Academic Council shall meet at least once in each quarter of the year. | The quorum for meetings of the Academic Council shall be one-third of the total number of members, a fraction being counted as one." }

/-- Renewable with no cap. Section 19(5) repeats "the total number of" in the official text. -/
def pifd : UniversityCharter :=
  { shortName := "PIFD"
    act := "The Pakistan Institute of Fashion and Design Act, 2011"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Senate", quorum := .fraction 2 3 true, minMeetingsPerYear := some 2,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := true },
        { bodyName := "Syndicate", quorum := .fraction 1 3 true, minMeetingsPerYear := some 4,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 3 true,
          minMeetingsPerYear := some 4, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false } ] }

/-! ## 4. Pakistan Institute of International Affairs (Administration) Ordinance, 1980 -/

def piiaText : StatutoryText :=
  { act := "The Pakistan Institute of International Affairs (Administration) Ordinance, 1980"
    citation := "Section 5(1), (2), (5)"
    pdfFile := piiaPdf
    pdfPage := 3
    verbatim := "The Federal Government shall appoint an Administrator for the administration of the affairs of the Institute. | To aid and advise the Administrator in the performance of his functions, the Federal Government shall constitute a Managing Committee consisting of such persons as it may appoint to be members thereof. | The Administrator and a member of the Managing Committee shall hold office during the pleasure of the Federal Government." }

/-- An administration (takeover) Ordinance: no university head and no fixed term; the
Administrator and the advisory Managing Committee serve at the Federal Government's pleasure,
and no quorum or meeting rule is fixed. -/
def piia : UniversityCharter :=
  { shortName := "PIIA"
    act := "The Pakistan Institute of International Affairs (Administration) Ordinance, 1980"
    vcOrRectorTitle := "Administrator"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Managing Committee", quorum := .delegated, minMeetingsPerYear := none,
          noticeDays := none, memberTermYears := none, hasCastingVote := false } ] }

/-! ## 5. Pakistan Institute of Medical Sciences (PIMS) Act, 2023 -/

def pimsHeadText : StatutoryText :=
  { act := "The Pakistan Institute of Medical Sciences (PIMS) Act, 2023"
    citation := "Sections 2(c), 3"
    pdfFile := pimsPdf
    pdfPage := 2
    verbatim := "means a teaching hospital as notified by the Federal Government or any authority authorized by it in this behalf, headed by an Executive Director, to be appointed by the Government in accordance with the provisions contained in the Civil Servants Act, 1973 | The Government can engage highly skilled clinical medical professionals up to sixty five years of age" }

def pimsRepealText : StatutoryText :=
  { act := "The Pakistan Institute of Medical Sciences (PIMS) Act, 2023"
    citation := "Section 6(2)"
    pdfFile := pimsPdf
    pdfPage := 3
    verbatim := "The Board formed pursuant to the repealed Act shall stands dissolved upon the commencement of this Act." }

/-- A repeal Act: it dissolves the Board of the Federal Medical Teaching Institutes Act, 2021
and creates no body. The hospital head is an Executive Director under the civil-service law;
the only age figure (sixty-five) is for engaging super-specialist clinicians, not the head. -/
def pims : UniversityCharter :=
  { shortName := "PIMS"
    act := "The Pakistan Institute of Medical Sciences (PIMS) Act, 2023"
    vcOrRectorTitle := "Executive Director (hospital; no university head created)"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies := [] }

/-! ## 6. Pakistan Institute of Research and Registration of Quality Assurance Act, 2023 -/

def pirrqaVcText : StatutoryText :=
  { act := "The Pakistan Institute of Research and Registration of Quality Assurance Act, 2023"
    citation := "Section 13(4)"
    pdfFile := pirrqaPdf
    pdfPage := 13
    verbatim := "The Vice-Chancellor shall be appointed for n renewable tenure of four years on terms and conditions prescribed by statute." }

def pirrqaBoardTermText : StatutoryText :=
  { act := "The Pakistan Institute of Research and Registration of Quality Assurance Act, 2023"
    citation := "Section 19(4), (5)"
    pdfFile := pirrqaPdf
    pdfPage := 17
    verbatim := "Members of the Board of Governors, other than ex-officio members, shall hold office for three years. | The Board of Governors shall meet at least twice in a calendar year." }

def pirrqaBoardQuorumText : StatutoryText :=
  { act := "The Pakistan Institute of Research and Registration of Quality Assurance Act, 2023"
    citation := "Section 19(9), (10)"
    pdfFile := pirrqaPdf
    pdfPage := 18
    verbatim := "In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board of Governors shall be two thirds of its membership, a fraction being counted as one." }

def pirrqaSyndicateText : StatutoryText :=
  { act := "The Pakistan Institute of Research and Registration of Quality Assurance Act, 2023"
    citation := "Section 21(2), (4), (5)"
    pdfFile := pirrqaPdf
    pdfPage := 20
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def pirrqaAcademicCouncilText : StatutoryText :=
  { act := "The Pakistan Institute of Research and Registration of Quality Assurance Act, 2023"
    citation := "Section 26(3)–(5)"
    pdfFile := pirrqaPdf
    pdfPage := 25
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

/-- Renewable with no cap; the official text reads "for n renewable tenure". -/
def pirrqa : UniversityCharter :=
  { shortName := "PIRRQA"
    act := "The Pakistan Institute of Research and Registration of Quality Assurance Act, 2023"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors", quorum := .fraction 2 3 true,
          minMeetingsPerYear := some 2, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := true },
        { bodyName := "Syndicate", quorum := .fraction 1 2 true, minMeetingsPerYear := some 4,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 4, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false } ] }

/-! ## 7. Pakistan Military Academy (Degrees and Certificates) Ordinance, 1959 -/

def pmaText : StatutoryText :=
  { act := "The Pakistan Military Academy (Degrees and Certificates) Ordinance, 1959"
    citation := "Sections 3(1), 4"
    pdfFile := pmaPdf
    pdfPage := 2
    verbatim := "The Academy shall have the power to confer a degree on, or grant a certificate to, any gentleman cadet of the Academy on his successful completion of the appropriate course at the Academy | The Academy may, with the previous approval in writing of the Federal Government, make Regulations for carrying out the purposes of this Ordinance." }

/-- Degree-awarding power only: no head, no Board, no quorum. -/
def pma : UniversityCharter :=
  { shortName := "PMA Kakul"
    act := "The Pakistan Military Academy (Degrees and Certificates) Ordinance, 1959"
    vcOrRectorTitle := "none (degree-awarding Ordinance only)"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies := [] }

/-! ## 8. Pakistan Naval Academy (Award of Degrees) Ordinance, 1965 -/

def pnaText : StatutoryText :=
  { act := "The Pakistan Naval Academy (Award of Degrees) Ordinance, 1965"
    citation := "Sections 3, 4"
    pdfFile := pnaPdf
    pdfPage := 2
    verbatim := "The Pakistan Naval Academy shall have the power to confer the degree of the Bachelor of Science or Bachelor of Arts | The Pakistan Naval Academy may, with the previous approval in writing of the Federal Government, make regulations for carrying out the purposes of this Ordinance." }

/-- Degree-awarding power only. The substituted section 3 has an unmatched closing
parenthesis after "Naval and Management Sciences". -/
def pna : UniversityCharter :=
  { shortName := "PNA"
    act := "The Pakistan Naval Academy (Award of Degrees) Ordinance, 1965"
    vcOrRectorTitle := "none (degree-awarding Ordinance only)"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies := [] }

/-! ## 9. Pir Roshan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023 -/

def pirRoshanRectorFirstText : StatutoryText :=
  { act := "Pir Roshan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023"
    citation := "Section 12(5)"
    pdfFile := pirRoshanPdf
    pdfPage := 11
    verbatim := "The Rector shall be appointed for a period of four (04) years on terms and conditions prescribed by Statutes." }

def pirRoshanRectorText : StatutoryText :=
  { act := "Pir Roshan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023"
    citation := "Section 14(4)"
    pdfFile := pirRoshanPdf
    pdfPage := 13
    verbatim := "The Rector shall be appointed for a renewable tenure of four years on terms and conditions prescribed by Statutes. The tenure of an incumbent Rector shall be renewed once by the Chancellor on receipt of a resolution of the Board of Governors (BoG) in support of such renewal" }

def pirRoshanBoardText : StatutoryText :=
  { act := "Pir Roshan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023"
    citation := "Section 25(3), (4), (7), (8)"
    pdfFile := pirRoshanPdf
    pdfPage := 21
    verbatim := "Further, the members appointed to the Board of Governors (BoG) may not serve for two consecutive terms. | The Board of Governors (BoG) shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter, the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board of Governors (BoG) shall be two third of its membership, a fraction being counted as one." }

def pirRoshanSyndicateText : StatutoryText :=
  { act := "Pir Roshan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023"
    citation := "Section 28(2), (4), (5)"
    pdfFile := pirRoshanPdf
    pdfPage := 23
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def pirRoshanAcademicCouncilText : StatutoryText :=
  { act := "Pir Roshan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023"
    citation := "Section 30(2), (3)"
    pdfFile := pirRoshanPdf
    pdfPage := 25
    verbatim := "A member of the Academic Council appointed by nomination shall hold office for three years. | The quorum for a meeting of the Academic Council shall be one third of the total number of members, a fraction being counted as one." }

def pirRoshanSelectionBoardText : StatutoryText :=
  { act := "Pir Roshan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023"
    citation := "Schedule (First Statutes), Statute 5(2), (3)"
    pdfFile := pirRoshanPdf
    pdfPage := 35
    verbatim := "The members, other than ex-officio members, shall hold office for a period of three years. | Eight (08) members including at least one expert shall constitute the Quorum for a meeting of the Selection Board." }

/-- The only charter in this batch that caps renewal: four years, "renewed once" (two terms).
The four-year term is enacted twice, in sections 12(5) and 14(4). Board members "may not
serve for two consecutive terms", yet the Act fixes no Board term, hence `none`. The
Selection Board quorum is eight members "including at least one expert" (First Statute 5(3));
the model records the count of eight, not the expert condition. -/
def pirRoshan : UniversityCharter :=
  { shortName := "Pir Roshan IPST"
    act := "Pir Roshan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4
    vcMaxTerms := some 2
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors", quorum := .fraction 2 3 true,
          minMeetingsPerYear := some 2, noticeDays := none, memberTermYears := none,
          hasCastingVote := true },
        { bodyName := "Syndicate", quorum := .fraction 1 2 true, minMeetingsPerYear := some 4,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 3 true,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Selection Board", quorum := .fixedCount 8, minMeetingsPerYear := none,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false } ] }

/-! ## 10. Quaid-e-Azam University Act, 1973 -/

def qauVcText : StatutoryText :=
  { act := "The Quaid-e-Azam University Act, 1973"
    citation := "Section 12(1)"
    pdfFile := qauPdf
    pdfPage := 10
    verbatim := "The Vice-Chancellor shall be appointed by the Chancellor on such terms and conditions as the Chancellor may determine and shall hold office during the pleasure of the Chancellor for a term not exceeding four years." }

def qauSenateOmittedText : StatutoryText :=
  { act := "The Quaid-e-Azam University Act, 1973"
    citation := "Sections 19, 20 (omitted 1985)"
    pdfFile := qauPdf
    pdfPage := 12
    verbatim := "The Senate. Omitted by the Quaid-e-Azam University (Amdt.) Ordinance, 1985" }

def qauSyndicateText : StatutoryText :=
  { act := "The Quaid-e-Azam University Act, 1973"
    citation := "Section 21(2), (3)"
    pdfFile := qauPdf
    pdfPage := 13
    verbatim := "The members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one half of the total number of members, a fraction being counted as one." }

def qauAcademicCouncilText : StatutoryText :=
  { act := "The Quaid-e-Azam University Act, 1973"
    citation := "Section 23(2), (3)"
    pdfFile := qauPdf
    pdfPage := 16
    verbatim := "Members appointed by nomination or election shall hold office for three years. | The quorum for a meeting of the Academic Council shall be one-third of the total number of members, fractions being counted as one." }

def qauFinanceText : StatutoryText :=
  { act := "The Quaid-e-Azam University Act, 1973"
    citation := "Schedule (First Statutes), Statute 8(1)(ii), (2), (3)"
    pdfFile := qauPdf
    pdfPage := 29
    verbatim := "one member of the Senate, to be appointed by the Senate | The term of office of the members other than the Vice-Chancellor and the Treasurer shall be three years. | The quorum for a meeting of the Finance and Planning Committee shall be three." }

def qauDisciplineText : StatutoryText :=
  { act := "The Quaid-e-Azam University Act, 1973"
    citation := "Schedule (First Statutes), Statute 10(2), (3)"
    pdfFile := qauPdf
    pdfPage := 30
    verbatim := "The term of office of the members of the Committee, other than ex-officio members, shall be two years. | The quorum for a meeting of the Discipline Committee shall be four." }

/-- The four years are a ceiling ("not exceeding"), held at the Chancellor's pleasure, hence
`vcTermIsCeiling = true`. The Senate (sections 19–20) was omitted in 1985, yet First Statute
8(1)(ii) still seats "one member of the Senate, to be appointed by the Senate" on the Finance
and Planning Committee. -/
def qau : UniversityCharter :=
  { shortName := "QAU"
    act := "The Quaid-e-Azam University Act, 1973"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcTermIsCeiling := true
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Syndicate", quorum := .fraction 1 2 true, minMeetingsPerYear := none,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 3 true,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Finance and Planning Committee", quorum := .fixedCount 3,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Discipline Committee", quorum := .fixedCount 4,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 2,
          hasCastingVote := false } ] }

/-! ## 11. Riphah International University Ordinance, 2002 -/

def riphahVcText : StatutoryText :=
  { act := "The Riphah International University Ordinance, 2002"
    citation := "Section 12(1)"
    pdfFile := riphahPdf
    pdfPage := 7
    verbatim := "recommendation of the Board for a period of four years and on such terms and conditions as the Chancellor may determine." }

def riphahBoardTermText : StatutoryText :=
  { act := "The Riphah International University Ordinance, 2002"
    citation := "Section 13(2)"
    pdfFile := riphahPdf
    pdfPage := 9
    verbatim := "Members of the Board, other than ex officio members, shall hold office for three years, from the date of appointment." }

def riphahBoardMeetingsText : StatutoryText :=
  { act := "The Riphah International University Ordinance, 2002"
    citation := "Section 15(1)–(3), (5)"
    pdfFile := riphahPdf
    pdfPage := 10
    verbatim := "The Board shall meet at least twice in a year | In the case of a special meeting not less than ten clear days notice shall be given to the members of the Board | The quorum for a meeting of the Board shall be one half of its members a fraction being counted as one. | In case of equality of votes the Chairman of the Board shall have, and exercise, a casting vote." }

def riphahAcademicCouncilText : StatutoryText :=
  { act := "The Riphah International University Ordinance, 2002"
    citation := "Section 18(2), (3)"
    pdfFile := riphahPdf
    pdfPage := 11
    verbatim := "Members, other than ex-officio members, shall hold office for three years from the date of appointment. | The quorum for a meeting of the Academic Council shall be one-third of the total number of members, a fraction being counted as one." }

def riphahSelectionBoardText : StatutoryText :=
  { act := "The Riphah International University Ordinance, 2002"
    citation := "Schedule (First Statutes), Statute 8(3), (4)"
    pdfFile := riphahPdf
    pdfPage := 18
    verbatim := "The members, other than ex-officio members, shall hold office for three years from the date of appointment. | The quorum for a meeting of the Selection Board shall be four members." }

def riphahFinanceText : StatutoryText :=
  { act := "The Riphah International University Ordinance, 2002"
    citation := "Schedule (First Statutes), Statute 10(2), (3)"
    pdfFile := riphahPdf
    pdfPage := 19
    verbatim := "The term of office of members, other than ex officio, shall be three years from the date of appointment. | The quorum for a meeting of the Finance and Planning Committee shall be five members." }

/-- The Ordinance sets the four-year period and no renewal rule. -/
def riphah : UniversityCharter :=
  { shortName := "Riphah"
    act := "The Riphah International University Ordinance, 2002"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 2, noticeDays := some 10, memberTermYears := some 3,
          hasCastingVote := true },
        { bodyName := "Academic Council", quorum := .fraction 1 3 true,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Selection Board", quorum := .fixedCount 4, minMeetingsPerYear := none,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Finance and Planning Committee", quorum := .fixedCount 5,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false } ] }

/-! ## 12. Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013 -/

def szabmuVcText : StatutoryText :=
  { act := "The Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013"
    citation := "Section 12(6), (8)"
    pdfFile := szabmuPdf
    pdfPage := 11
    verbatim := "The Chancellor shall appoint the Vice-Chancellor for each term of four years but he shall serve during the pleasure of the Chancellor. | The incumbent Vice-Chancellor shall not be allowed any extension in his tenure but subject to eligibility he may again compete for the post of the Vice-Chancellor accordance with the procedure prescribed by or under this section." }

def szabmuSenateTermText : StatutoryText :=
  { act := "The Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013"
    citation := "Section 21(3), (5)"
    pdfFile := szabmuPdf
    pdfPage := 16
    verbatim := "The members of the Senate, other than ex-officio members, shall hold office for a period of three years. | The Senate shall meet at least twice each year on dates to be fixed by the Vice-Chancellor with the consent of the Chancellor." }

def szabmuSenateQuorumText : StatutoryText :=
  { act := "The Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013"
    citation := "Section 21(6)"
    pdfFile := szabmuPdf
    pdfPage := 17
    verbatim := "The quorum for the meeting of the Senate shall be one-third of the total number of its members, a fraction being counted as one." }

def szabmuSyndicateText : StatutoryText :=
  { act := "The Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013"
    citation := "Section 24(2), (3)"
    pdfFile := szabmuPdf
    pdfPage := 18
    verbatim := "the members of the Syndicate, other than ex-officio members, shall hold office for a period of three years. | the quorum for a meeting of the Syndicate shall be one-third of the total number of its members, a fraction being counted as one." }

def szabmuAcademicCouncilText : StatutoryText :=
  { act := "The Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013"
    citation := "Section 26(2), (3)"
    pdfFile := szabmuPdf
    pdfPage := 20
    verbatim := "The members as may be appointed by nomination shall hold office for three years. | The quorum for a meeting of the Academic Council shall be one-third of the total number of its members, a fraction being counted as one." }

def szabmuFinanceText : StatutoryText :=
  { act := "The Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013"
    citation := "Schedule (First Statutes), Statute 13(2), (3)"
    pdfFile := szabmuPdf
    pdfPage := 30
    verbatim := "The term of office of the members of the Finance and Planning Committee, other than the ex-officio members, shall be three years. | The quorum for a meeting of the Finance and Planning Committee shall be one-third of the total number of its members." }

def szabmuDisciplineText : StatutoryText :=
  { act := "The Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013"
    citation := "Schedule (First Statutes), Statute 15(2), (3)"
    pdfFile := szabmuPdf
    pdfPage := 31
    verbatim := "the term of office of the members of the Discipline Committee, other than ex-officio members, shall be two years. | The quorum for a meeting of the Discipline Committee shall be three members including its chairman." }

def szabmuRetirementText : StatutoryText :=
  { act := "The Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013"
    citation := "Section 36"
    pdfFile := szabmuPdf
    pdfPage := 24
    verbatim := "An officer, other than the Vice-Chancellor, teacher or other employee of the University shall have the right to retire from service" }

/-- Four years per term at the Chancellor's pleasure; no extension, but the incumbent may
compete again, so the number of terms is uncapped. The Finance and Planning Committee quorum
is a bare "one-third of the total number of its members" with no rounding clause; on its plain
reading at least one-third must be present, so it rounds up (`roundUp = true`) like the
Senate, Syndicate and Academic Council, which say "a fraction being counted as one". The
Discipline Committee quorum is three members "including its chairman" (First Statute 15(3));
the model records the count of three, not the chairman condition. `vcAgeLimit = none`:
section 36 sets its retirement rule for "An officer, other than the Vice-Chancellor". -/
def szabmu : UniversityCharter :=
  { shortName := "SZABMU"
    act := "The Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Senate", quorum := .fraction 1 3 true, minMeetingsPerYear := some 2,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Syndicate", quorum := .fraction 1 3 true, minMeetingsPerYear := none,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 3 true,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Finance and Planning Committee", quorum := .fraction 1 3 true,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Discipline Committee", quorum := .fixedCount 3,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 2,
          hasCastingVote := false } ] }

/-! ## 13. Shifa Tameer-e-Millat University Act, 2012 -/

def shifaVcText : StatutoryText :=
  { act := "The Shifa Tameer-e-Millat University Act, 2012"
    citation := "Section 11(4)"
    pdfFile := shifaPdf
    pdfPage := 11
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by statute." }

def shifaSenateText : StatutoryText :=
  { act := "The Shifa Tameer-e-Millat University Act, 2012"
    citation := "Section 16(4), (5), (8), (9)"
    pdfFile := shifaPdf
    pdfPage := 15
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for a period of three years. | The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-thirds of its membership, a fraction being counted as one." }

def shifaSyndicateTermText : StatutoryText :=
  { act := "The Shifa Tameer-e-Millat University Act, 2012"
    citation := "Section 19(2)"
    pdfFile := shifaPdf
    pdfPage := 17
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for a period of three years." }

def shifaSyndicateText : StatutoryText :=
  { act := "The Shifa Tameer-e-Millat University Act, 2012"
    citation := "Section 19(4), (5)"
    pdfFile := shifaPdf
    pdfPage := 18
    verbatim := "The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def shifaAcademicCouncilText : StatutoryText :=
  { act := "The Shifa Tameer-e-Millat University Act, 2012"
    citation := "Section 21(3)–(5)"
    pdfFile := shifaPdf
    pdfPage := 20
    verbatim := "Members of the Academic Council, other than ex-oficio members, shall hold office for a period of three years. | The Academic Council shall meet at least once in each quarter of the year. | The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

def shifa : UniversityCharter :=
  { shortName := "STMU"
    act := "The Shifa Tameer-e-Millat University Act, 2012"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Senate", quorum := .fraction 2 3 true, minMeetingsPerYear := some 2,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := true },
        { bodyName := "Syndicate", quorum := .fraction 1 2 true, minMeetingsPerYear := some 4,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 4, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false } ] }

/-! ## 14. Sir Syed CASE Institute of Technology, Islamabad Act, 2018 -/

def sirSyedVcFirstText : StatutoryText :=
  { act := "The Sir Syed CASE (Center for Advanced Studies in Engineering) Institute of Technology, Islamabad Act, 2018"
    citation := "Section 10(1)"
    pdfFile := sirSyedPdf
    pdfPage := 10
    verbatim := "The Vice-Chancellor shall be appointed for a period of four years on such terms and conditions as the Chancellor may prescribe, and shall be eligible for re-appointment." }

def sirSyedVcText : StatutoryText :=
  { act := "The Sir Syed CASE (Center for Advanced Studies in Engineering) Institute of Technology, Islamabad Act, 2018"
    citation := "Section 10(11)"
    pdfFile := sirSyedPdf
    pdfPage := 11
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of four years on terms and conditions prescribed by Statute." }

def sirSyedTrusteesText : StatutoryText :=
  { act := "The Sir Syed CASE (Center for Advanced Studies in Engineering) Institute of Technology, Islamabad Act, 2018"
    citation := "Section 15(1), (2), (4), (6)(e)"
    pdfFile := sirSyedPdf
    pdfPage := 14
    verbatim := "There shall be a Board of Trustees consisting of five members. | Members shall be appointed for the period of four years and shall be eligible for re-appointment. | The quorum for the meetings shall be one half of the total members, a fraction being taken as one. | The Board of Trustees shall meet at least twice a year on dates to be fixed by the Chairperson. | a resolution is passed by rest of the four members for his removal from Board of Trustees." }

def sirSyedBoardTermText : StatutoryText :=
  { act := "The Sir Syed CASE (Center for Advanced Studies in Engineering) Institute of Technology, Islamabad Act, 2018"
    citation := "Section 17(2)"
    pdfFile := sirSyedPdf
    pdfPage := 15
    verbatim := "The members of the Board of Governors, other than the Vice-Chancellor, shall hold office for a term of three years" }

def sirSyedBoardMeetingsText : StatutoryText :=
  { act := "The Sir Syed CASE (Center for Advanced Studies in Engineering) Institute of Technology, Islamabad Act, 2018"
    citation := "Section 18(1), (3)–(5)"
    pdfFile := sirSyedPdf
    pdfPage := 16
    verbatim := "The Board of Governors shall meet at least twice during a year on dates to be fixed by the Vice-Chancellor. | In case of a special meeting, not less than ten clear days' notice of a special meeting shall be given to the members of the Board of Governors | if the members are equally divided, the Chairperson shall have the power to exercise a second or casting vote. | The quorum for a meeting of the Board of Governors shall be one half of its membership, a fraction being counted as one." }

def sirSyedAcademicCouncilText : StatutoryText :=
  { act := "The Sir Syed CASE (Center for Advanced Studies in Engineering) Institute of Technology, Islamabad Act, 2018"
    citation := "Section 20(2), (3)"
    pdfFile := sirSyedPdf
    pdfPage := 17
    verbatim := "Members of the Academic Council appointed by nomination shall hold office for three years. | The Academic Council shall meet at least two times in a year." }

def sirSyedSelectionBoardText : StatutoryText :=
  { act := "The Sir Syed CASE (Center for Advanced Studies in Engineering) Institute of Technology, Islamabad Act, 2018"
    citation := "Schedule (Statutes), Statute 7(2), (3)"
    pdfFile := sirSyedPdf
    pdfPage := 25
    verbatim := "The members of the Selection Board, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Selection Board shall be four members." }

/-- Section 10(1) ("eligible for re-appointment") and 10(11) ("renewable tenure") both fix
the same four-year term. The Act fixes no Academic Council quorum, hence `.delegated`. The
Board of Trustees has exactly five members. Section 15(6) lets a trustee be removed on
grounds (a)–(d), joined by "or", but clause (d) ends "; and" and clause (e) (acting to harm
the Institute's reputation or interest) closes with "and a resolution is passed by rest of the
four members for his removal". The text is ambiguous whether that resolution (unanimity of the
other four trustees) is required for every ground or only for clause (e); removal is not
encoded. -/
def sirSyedCase : UniversityCharter :=
  { shortName := "Sir Syed CASE IT"
    act := "The Sir Syed CASE (Center for Advanced Studies in Engineering) Institute of Technology, Islamabad Act, 2018"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Trustees", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 2, noticeDays := none, memberTermYears := some 4,
          hasCastingVote := false },
        { bodyName := "Board of Governors", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 2, noticeDays := some 10, memberTermYears := some 3,
          hasCastingVote := true },
        { bodyName := "Academic Council", quorum := .delegated, minMeetingsPerYear := some 2,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Selection Board", quorum := .fixedCount 4, minMeetingsPerYear := none,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false } ] }

/-! ## 15. Smart Institute of Sciences & Technology Act, 2022 -/

def smartVcText : StatutoryText :=
  { act := "The Smart Institute of Sciences & Technology Act, 2022"
    citation := "Section 13(4)"
    pdfFile := smartPdf
    pdfPage := 13
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of four years on terms and conditions prescribed by statute." }

def smartBoardText : StatutoryText :=
  { act := "The Smart Institute of Sciences & Technology Act, 2022"
    citation := "Section 19(4), (5), (9), (10)"
    pdfFile := smartPdf
    pdfPage := 17
    verbatim := "Members of the Board of Governors, other than ex-officio members, shall hold office for three years. | The Board of Governors shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board of Governors shall be two-thirds of its membership, a fraction being counted as one." }

def smartSyndicateText : StatutoryText :=
  { act := "The Smart Institute of Sciences & Technology Act, 2022"
    citation := "Section 21(2), (4)"
    pdfFile := smartPdf
    pdfPage := 19
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one." }

def smartSyndicateMeetingsText : StatutoryText :=
  { act := "The Smart Institute of Sciences & Technology Act, 2022"
    citation := "Section 21(5)"
    pdfFile := smartPdf
    pdfPage := 20
    verbatim := "The Syndicate shall meet at least once in each quarter of the year." }

def smartAcademicCouncilText : StatutoryText :=
  { act := "The Smart Institute of Sciences & Technology Act, 2022"
    citation := "Section 26(3)–(5)"
    pdfFile := smartPdf
    pdfPage := 24
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def smart : UniversityCharter :=
  { shortName := "Smart IST"
    act := "The Smart Institute of Sciences & Technology Act, 2022"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors", quorum := .fraction 2 3 true,
          minMeetingsPerYear := some 2, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := true },
        { bodyName := "Syndicate", quorum := .fraction 1 2 true, minMeetingsPerYear := some 4,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 4, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false } ] }

/-! ## 16. South Asian Strategic Stability Institute University Islamabad Act, 2013 -/

def sassiPatronText : StatutoryText :=
  { act := "The South Asian Strategic Stability Institute University Islamabad Act, 2013"
    citation := "Section 10"
    pdfFile := sassiPdf
    pdfPage := 10
    verbatim := "The Patron may be appointed for a fixed period of time two years and can be extended for another term of same length." }

def sassiVcText : StatutoryText :=
  { act := "The South Asian Strategic Stability Institute University Islamabad Act, 2013"
    citation := "Section 13(6)"
    pdfFile := sassiPdf
    pdfPage := 11
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by statutes." }

def sassiVcRemovalText : StatutoryText :=
  { act := "The South Asian Strategic Stability Institute University Islamabad Act, 2013"
    citation := "Section 13(7)"
    pdfFile := sassiPdf
    pdfPage := 12
    verbatim := "The Board may, pursuant to a resolution in this behalf passed by simple majority vote of its membership, and on the final recommendation of the board of trustees recommend to the Chancellor the removal of the Vice-Chancellor" }

def sassiBoardCapText : StatutoryText :=
  { act := "The South Asian Strategic Stability Institute University Islamabad Act, 2013"
    citation := "Section 19(2)"
    pdfFile := sassiPdf
    pdfPage := 16
    verbatim := "subject to the condition that total membership of the Board does not exceed twenty-one" }

def sassiBoardText : StatutoryText :=
  { act := "The South Asian Strategic Stability Institute University Islamabad Act, 2013"
    citation := "Section 19(3), (4), (5), (9), (10)"
    pdfFile := sassiPdf
    pdfPage := 17
    verbatim := "the Chairman of the Board will be permanent member of the Board of Governor with veto powers. | Members of the Board, other than ex officio members, shall hold office for three years. | The Board shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter, the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board shall be two thirds of its membership, a fraction being counted as one." }

def sassiExecutiveTermText : StatutoryText :=
  { act := "The South Asian Strategic Stability Institute University Islamabad Act, 2013"
    citation := "Section 21(2)"
    pdfFile := sassiPdf
    pdfPage := 19
    verbatim := "Members of the Executive Committee, other than ex officio members, shall hold office for three years." }

def sassiExecutiveText : StatutoryText :=
  { act := "The South Asian Strategic Stability Institute University Islamabad Act, 2013"
    citation := "Section 21(4), (5)"
    pdfFile := sassiPdf
    pdfPage := 20
    verbatim := "The quorum for a meeting of the Executive Committee shall be one-half of the total number of members, a fraction being counted as one. | The Executive Committee shall meet at least once in each quarter of the year." }

def sassiAdvancedStudiesText : StatutoryText :=
  { act := "The South Asian Strategic Stability Institute University Islamabad Act, 2013"
    citation := "Section 23"
    pdfFile := sassiPdf
    pdfPage := 23
    verbatim := "Term of the members of board of advance studies other than the ex-officio member shall be three years and the quorum will be one half of total number of members." }

def sassiFinanceText : StatutoryText :=
  { act := "The South Asian Strategic Stability Institute University Islamabad Act, 2013"
    citation := "Section 30(1)"
    pdfFile := sassiPdf
    pdfPage := 25
    verbatim := "The quorum of the meeting shall be five and the term of nominated members will be three years." }

/-- Renewable with no cap. The Board Chairman holds a "veto" alongside the presiding
member's casting vote, removal of the Vice-Chancellor needs only a simple majority of the
membership (plus the trustees' recommendation), and the Board may not exceed twenty-one
members. The Board of Advanced Studies quorum is a bare "one half of total number of members"
(s. 23) with no rounding clause; on its plain reading at least half must be present, so it
rounds up (`roundUp = true`). -/
def sassi : UniversityCharter :=
  { shortName := "SASSI University"
    act := "The South Asian Strategic Stability Institute University Islamabad Act, 2013"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors", quorum := .fraction 2 3 true,
          minMeetingsPerYear := some 2, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := true },
        { bodyName := "Executive Committee", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 4, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Board of Advanced Studies", quorum := .fraction 1 2 true,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Finance and Planning Committee", quorum := .fixedCount 5,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false } ] }

/-! ## 17. The International Islamic Institute for Peace (IIIP) Act, 2024 -/

def iiipVcText : StatutoryText :=
  { act := "The International Islamic Institute for Peace (IIIP) Act, 2024"
    citation := "Section 12(2)"
    pdfFile := iiipPdf
    pdfPage := 11
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of four years on terms and conditions prescribed by statute." }

def iiipBoardText : StatutoryText :=
  { act := "The International Islamic Institute for Peace (IIIP) Act, 2024"
    citation := "Sections 20(5)–(8), 22(2)"
    pdfFile := iiipPdf
    pdfPage := 16
    verbatim := "The Board shall meet at least two times in a year on the dates to be fixed by the Chancellor; | Not less than ten clear days notice of a special meeting shall be given to the members | The quorum for a meeting of the Board shall be one-half of its members, a fraction being counted as one. | if the members are equally divided the-Chairperson of the Board shall have and exercise a casting vote. | Members of the Syndicate, other than ex-officio members, shall hold office for three years." }

def iiipSyndicateText : StatutoryText :=
  { act := "The International Islamic Institute for Peace (IIIP) Act, 2024"
    citation := "Section 22(3), (4)"
    pdfFile := iiipPdf
    pdfPage := 17
    verbatim := "The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def iiipAcademicCouncilText : StatutoryText :=
  { act := "The International Islamic Institute for Peace (IIIP) Act, 2024"
    citation := "Section 24(2), (3)"
    pdfFile := iiipPdf
    pdfPage := 18
    verbatim := "A nominated member shall hold office for a renewable term of three years. | The quorum for a meeting of the Academic Council shall be one half of the total number of members of the Academic Council." }

def iiipSelectionBoardText : StatutoryText :=
  { act := "The International Islamic Institute for Peace (IIIP) Act, 2024"
    citation := "Schedule (First Statutes), Statute 8(3), (4)"
    pdfFile := iiipPdf
    pdfPage := 25
    verbatim := "The members other than ex-officio members shall hold office for a period of three years. | Four members of the Selection Board shall constitute the quorum for a meeting of the Selection Board." }

def iiipFinanceText : StatutoryText :=
  { act := "The International Islamic Institute for Peace (IIIP) Act, 2024"
    citation := "Schedule (First Statutes), Statute 10(2), (3)"
    pdfFile := iiipPdf
    pdfPage := 26
    verbatim := "The term of office of the nominated members shall be three years. | Five members of the Finance and Planning Committee, shall constitute the quorum for a meeting of the Finance and Planning Committee." }

/-- The apex body is a "Board of Directors"; the Act fixes no term for its members. The
Academic Council quorum is a bare "one half of the total number of members" (s. 24(3)) with
no rounding clause; on its plain reading at least half must be present, so it rounds up
(`roundUp = true`). -/
def iiip : UniversityCharter :=
  { shortName := "IIIP"
    act := "The International Islamic Institute for Peace (IIIP) Act, 2024"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Directors", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 2, noticeDays := some 10, memberTermYears := none,
          hasCastingVote := true },
        { bodyName := "Syndicate", quorum := .fraction 1 2 true, minMeetingsPerYear := some 4,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 2 true,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Selection Board", quorum := .fixedCount 4, minMeetingsPerYear := none,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Finance and Planning Committee", quorum := .fixedCount 5,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false } ] }

/-! ## 18. University of Islamabad Act, 2021 -/

def uoiVcText : StatutoryText :=
  { act := "The University of Islamabad Act, 2021"
    citation := "Section 12(4)"
    pdfFile := uoiPdf
    pdfPage := 13
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by Statutes." }

def uoiBoardTermText : StatutoryText :=
  { act := "The University of Islamabad Act, 2021"
    citation := "Section 17(4), (5)"
    pdfFile := uoiPdf
    pdfPage := 17
    verbatim := "Members of the Board of Governors, other than ex-officio members, shall hold office for three years. | The Board of Governors shall meet at least twice in a calendar year." }

def uoiBoardQuorumText : StatutoryText :=
  { act := "The University of Islamabad Act, 2021"
    citation := "Section 17(8), (9)"
    pdfFile := uoiPdf
    pdfPage := 18
    verbatim := "In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board of Governors shall be two thirds of its membership, a fraction being counted as one." }

def uoiExecutiveText : StatutoryText :=
  { act := "The University of Islamabad Act, 2021"
    citation := "Section 20(2), (4), (5)"
    pdfFile := uoiPdf
    pdfPage := 20
    verbatim := "Members of the Executive Committee, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Executive Committee shall be one-half of the total number of members, a fraction being counted as one. | The Executive Committee shall meet at least once in each quarter of the year." }

def uoiAcademicCouncilText : StatutoryText :=
  { act := "The University of Islamabad Act, 2021"
    citation := "Section 22(3)–(5)"
    pdfFile := uoiPdf
    pdfPage := 22
    verbatim := "Members of the Academic Council other than ex-officio shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def uoi : UniversityCharter :=
  { shortName := "University of Islamabad"
    act := "The University of Islamabad Act, 2021"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors", quorum := .fraction 2 3 true,
          minMeetingsPerYear := some 2, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := true },
        { bodyName := "Executive Committee", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 4, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 4, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false } ] }

/-! ## 19. Virtual University Ordinance, 2002 -/

def vuRectorText : StatutoryText :=
  { act := "Virtual University Ordinance, 2002"
    citation := "Section 10(2)"
    pdfFile := vuPdf
    pdfPage := 9
    verbatim := "The Rector shall hold office for four years and shall be eligible for reappointment" }

def vuBoardTermText : StatutoryText :=
  { act := "Virtual University Ordinance, 2002"
    citation := "Section 18(2)"
    pdfFile := vuPdf
    pdfPage := 13
    verbatim := "The Members of the Board other than ex-officio members shall hold office for a term of three years and shall be eligible for re-appointment" }

def vuBoardMeetingsText : StatutoryText :=
  { act := "Virtual University Ordinance, 2002"
    citation := "Section 20(1), (3)–(5)"
    pdfFile := vuPdf
    pdfPage := 14
    verbatim := "The Board shall meet at least twice a year on dates to be fixed by the Rector. | In the case of a special meeting not less than ten clear days notice shall be given to the members of the Board | The quorum for a meeting of the Board shall be one half of its members, a fraction being counted as one. | If the members are equally divided, the Chairperson of the Board shall have and exercise a casting vote." }

def vuExecutiveText : StatutoryText :=
  { act := "Virtual University Ordinance, 2002"
    citation := "Section 21(2), (4)"
    pdfFile := vuPdf
    pdfPage := 15
    verbatim := "The quorum for the meeting of the Council shall be one half of total number of the members, a fraction being counted as one. | The Council shall meet at least twice in a year on dates to be fixed by the Chairperson." }

def vuAcademicCouncilText : StatutoryText :=
  { act := "Virtual University Ordinance, 2002"
    citation := "Section 23(3), (4)"
    pdfFile := vuPdf
    pdfPage := 16
    verbatim := "Members appointed by nomination shall hold office for a term of three years. | The quorum for a meeting of the Academic Council shall be one third of the total number of members, a fraction being counted as one." }

def vuSelectionBoardText : StatutoryText :=
  { act := "Virtual University Ordinance, 2002"
    citation := "Schedule (First Statutes), Statute 8(3), (4)"
    pdfFile := vuPdf
    pdfPage := 24
    verbatim := "The members other than ex-officio members shall hold office for free years. | The quorum for a meeting of the Selection Board shall be four." }

def vuFinanceText : StatutoryText :=
  { act := "Virtual University Ordinance, 2002"
    citation := "Schedule (First Statutes), Statutes 10(2), (3), 11"
    pdfFile := vuPdf
    pdfPage := 25
    verbatim := "The term of office of the nominated members shall be three years. | The quorum for a meeting of the Finance and Planning Committee shall be four members. | Functions of the Finance and Planning Council" }

/-- Four years, re-appointable without cap. The Selection Board term reads "for free years"
(evidently "three"), so no number is recorded. The Executive Council's member term is not
fixed. The First Statutes name the finance body inconsistently: Statute 10's heading and
10(1) say "Finance and Planning Council", 10(3) (the quorum) says "Finance and Planning
Committee", and Statute 11's heading says "Council" again (pp. 24–25). The registry uses
"Committee", the name in the quorum provision. -/
def vu : UniversityCharter :=
  { shortName := "Virtual University"
    act := "Virtual University Ordinance, 2002"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 2, noticeDays := some 10, memberTermYears := some 3,
          hasCastingVote := true },
        { bodyName := "Executive Council", quorum := .fraction 1 2 true,
          minMeetingsPerYear := some 2, noticeDays := none, memberTermYears := none,
          hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 3 true,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Selection Board", quorum := .fixedCount 4, minMeetingsPerYear := none,
          noticeDays := none, memberTermYears := none, hasCastingVote := false },
        { bodyName := "Finance and Planning Committee", quorum := .fixedCount 4,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false } ] }

/-! ## 20. Women's University Ordinance, 1985 -/

def womensVcText : StatutoryText :=
  { act := "The Women's University Ordinance, 1985"
    citation := "Section 12(1)"
    pdfFile := womensPdf
    pdfPage := 10
    verbatim := "The Vice-Chancellor shall be appointed by the Chancellor on such terms and conditions as the Chancellor may determine, and shall hold office during the pleasure of the Chancellor for a term not exceeding four years." }

def womensSyndicateText : StatutoryText :=
  { act := "The Women's University Ordinance, 1985"
    citation := "Section 17(2), (3)"
    pdfFile := womensPdf
    pdfPage := 12
    verbatim := "The members of the Syndicate, other than the ex-officio members, shall hold office for three years. | The number of members to constitute the quorum for a meeting of the Syndicate §hall be seven." }

def womensAcademicCouncilText : StatutoryText :=
  { act := "The Women's University Ordinance, 1985"
    citation := "Section 19(2), (3)"
    pdfFile := womensPdf
    pdfPage := 14
    verbatim := "The members of the Academic Council, other than ex-officio members, shall hold office for three years; | The number of members to constitute the quorum for a meeting of the Academic Council shall be one-third of the total number of members, a fraction being counted as one." }

def womensSelectionText : StatutoryText :=
  { act := "The Women's University Ordinance, 1985"
    citation := "Schedule (First Statutes), Statute 5(2), (3)"
    pdfFile := womensPdf
    pdfPage := 26
    verbatim := "The terms of office of members of the Selection Committee, other than ex officio members, shall be two years. | The quorum for the meetings of the Selection Committee shall be six," }

def womensFinanceText : StatutoryText :=
  { act := "The Women's University Ordinance, 1985"
    citation := "Schedule (First Statutes), Statute 7(2), (3)"
    pdfFile := womensPdf
    pdfPage := 27
    verbatim := "The term of office of the members of the Finance and Planning Committee, other than ex officio members, shall be two years. | The quorum for the meetings of the Finance and Planning Committee shall be five." }

def womensDisciplineCompositionText : StatutoryText :=
  { act := "The Women's University Ordinance, 1985"
    citation := "Schedule (First Statutes), Statute 10(1)"
    pdfFile := womensPdf
    pdfPage := 27
    verbatim := "Each University college shall constitute a Discipline Committee comprising Director, two Senior Teachers and Incharge of Student's. Affairs of the University college." }

def womensDisciplineText : StatutoryText :=
  { act := "The Women's University Ordinance, 1985"
    citation := "Schedule (First Statutes), Statute 10(2), (3)"
    pdfFile := womensPdf
    pdfPage := 28
    verbatim := "The term of office of the members of the Discipline Committee, other than ex-officio members, shall be two years. | The quorum for the meetings of the Discipline Committee shall be three." }

def womensOfficerDefText : StatutoryText :=
  { act := "The Women's University Ordinance, 1985"
    citation := "Section 2(h)"
    pdfFile := womensPdf
    pdfPage := 5
    verbatim := "“Officer” means an officer of the University specified in section 8;" }

def womensOfficersText : StatutoryText :=
  { act := "The Women's University Ordinance, 1985"
    citation := "Section 8(1)(iii)"
    pdfFile := womensPdf
    pdfPage := 8
    verbatim := "The following shall be the officers of the University namely: | (iii) the Vice-Chancellor ;" }

def womensRetirementText : StatutoryText :=
  { act := "The Women's University Ordinance, 1985"
    citation := "Section 35(i), (ii)"
    pdfFile := womensPdf
    pdfPage := 21
    verbatim := "An officer, Teacher or employee of the University shall retire from service: | as the competent authority may, in the public interest, direct ; or | where no direction is given under clause (i), on the completion of sixty years of his or her age." }

/-- Four years is a ceiling ("not exceeding"), at the Chancellor's pleasure, hence
`vcTermIsCeiling = true`. `vcAgeLimit = some 60`: the Vice-Chancellor is an officer
(ss. 2(h), 8(1)(iii)), and s. 35(ii) retires an officer at sixty "where no direction is given
under clause (i)", so sixty is a statutory default that the competent authority can displace,
not a hard cap. The Syndicate quorum is a flat seven, and the official text prints "§hall".
Each college Discipline Committee has four named members (Statute 10(1)) and a quorum of
three. -/
def womens : UniversityCharter :=
  { shortName := "Women's University"
    act := "The Women's University Ordinance, 1985"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcTermIsCeiling := true
    vcMaxTerms := none
    vcAgeLimit := some 60
    governingBodies :=
      [ { bodyName := "Syndicate", quorum := .fixedCount 7, minMeetingsPerYear := none,
          noticeDays := none, memberTermYears := some 3, hasCastingVote := false },
        { bodyName := "Academic Council", quorum := .fraction 1 3 true,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 3,
          hasCastingVote := false },
        { bodyName := "Selection Committee", quorum := .fixedCount 6,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 2,
          hasCastingVote := false },
        { bodyName := "Finance and Planning Committee", quorum := .fixedCount 5,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 2,
          hasCastingVote := false },
        { bodyName := "Discipline Committee", quorum := .fixedCount 3,
          minMeetingsPerYear := none, noticeDays := none, memberTermYears := some 2,
          hasCastingVote := false } ] }

/-! ## Registry -/

def universitiesD : List UniversityCharter :=
  [pide, pieas, pifd, piia, pims, pirrqa, pma, pna, pirRoshan, qau,
   riphah, szabmu, shifa, sirSyedCase, smart, sassi, iiip, uoi, vu, womens]

theorem universitiesD_count : universitiesD.length = 20 := rfl

theorem universitiesD_body_count :
    (universitiesD.map (fun u => u.governingBodies.length)).sum = 60 := by
  decide +kernel

theorem universitiesD_short_names_distinct : (universitiesD.map (·.shortName)).Nodup := by
  decide +kernel

/-! ## Constructive division lemmas -/

private theorem div_go_le (d : Nat) (hd : 0 < d) :
    ∀ fuel a t (ha : a < fuel), a < d * (t + 1) → Nat.div.go d hd fuel a ha ≤ t := by
  intro fuel
  induction fuel with
  | zero => intro a t ha; exact absurd ha (Nat.not_lt_zero a)
  | succ f ih =>
    intro a t ha h
    change (if h : d ≤ a then Nat.div.go d hd f (a - d) _ + 1 else 0) ≤ t
    by_cases hda : d ≤ a
    · rw [dif_pos hda]
      cases t with
      | zero =>
        rw [Nat.zero_add, Nat.mul_one] at h
        exact absurd hda (Nat.not_le_of_lt h)
      | succ t =>
        apply Nat.succ_le_succ
        apply ih
        have h1 : a - d + d < d * (t + 1) + d := by
          rw [z_sub_add_cancel hda]
          rw [Nat.mul_succ] at h
          exact h
        exact Nat.lt_of_add_lt_add_right h1
    · rw [dif_neg hda]
      exact Nat.zero_le t

theorem z_div_le_of_lt_mul {a d t : Nat} (h : a < d * (t + 1)) : a / d ≤ t := by
  change a.div d ≤ t
  rw [Nat.div.eq_def]
  by_cases hd : 0 < d
  · rw [dif_pos hd]
    exact div_go_le d hd (a + 1) a t (Nat.lt_succ_self a) h
  · rw [dif_neg hd]
    exact Nat.zero_le t

theorem z_one_le_div {a d : Nat} (hd : 0 < d) (h : d ≤ a) : 1 ≤ a / d := by
  change 1 ≤ a.div d
  rw [Nat.div.eq_def, dif_pos hd]
  change 1 ≤ (if h : d ≤ a then Nat.div.go d hd a (a - d) _ + 1 else 0)
  rw [dif_pos h]
  exact Nat.succ_le_succ (Nat.zero_le _)

/-! ## Universal quorum theorems -/

/-- A "fraction counted as one" quorum of a proper fraction never exceeds the membership. -/
theorem ceil_quorum_le_total (num den total : Nat) (hd : 0 < den) (h : num ≤ den) :
    (num * total + den - 1) / den ≤ total := by
  apply z_div_le_of_lt_mul
  have h1 : num * total + den ≤ den * total + den :=
    Nat.add_le_add_right (Nat.mul_le_mul_right total h) den
  have h2 : num * total + den - 1 ≤ den * total + den - 1 := Nat.sub_le_sub_right h1 1
  have h3 : den * total + den - 1 < den * total + den :=
    Nat.sub_lt (Nat.lt_of_lt_of_le hd (Nat.le_add_left den _)) Nat.one_pos
  rw [Nat.mul_succ]
  exact Nat.lt_of_le_of_lt h2 h3

/-- The silent (floor) reading never asks for more members than the rounded-up reading. -/
theorem floor_quorum_le_ceil (num den total : Nat) (hd : 0 < den) :
    num * total / den ≤ (num * total + den - 1) / den := by
  apply z_div_le_div_right den
  have h : num * total + 1 ≤ num * total + den := Nat.add_le_add_left hd _
  exact Nat.sub_le_sub_right h 1

theorem quorum_le_total_for_valid_fractions (num den total : Nat) (roundUp : Bool) (q : Nat)
    (hd : 0 < den) (h : num ≤ den)
    (hq : minQuorum (.fraction num den roundUp) total = some q) : q ≤ total := by
  cases roundUp with
  | true =>
    cases hq
    exact ceil_quorum_le_total num den total hd h
  | false =>
    cases hq
    exact Nat.le_trans (floor_quorum_le_ceil num den total hd) (ceil_quorum_le_total num den total hd h)

/-- A rounded-up quorum of a non-empty body is at least one member. -/
theorem ceil_quorum_positive (num den total : Nat) (hn : 0 < num) (hd : 0 < den)
    (ht : 0 < total) : 0 < (num * total + den - 1) / den := by
  apply z_one_le_div hd
  have hp : 1 ≤ num * total := Nat.mul_le_mul hn ht
  have h : den + 1 ≤ num * total + den := by
    rw [Nat.add_comm den 1]
    exact Nat.add_le_add_right hp den
  exact Nat.sub_le_sub_right h 1

/-! ## Registry-wide theorems -/

/-- Every quorum rule in the registry is well formed: each fixed count is positive and each
fraction is a proper positive fraction (`0 < num ≤ den`). A `.strictMajority` rule is always
well formed, and a `.delegated` body (the charter fixes no quorum) is vacuously so; the
positivity content is therefore about the non-delegated bodies. -/
theorem all_body_quorums_positive :
    ∀ u ∈ universitiesD, ∀ b ∈ u.governingBodies, b.quorum.WellFormed := by
  decide +kernel

/-- `false` exactly for a fractional quorum that takes the integer part (floor). -/
def UniQuorum.roundsUp : UniQuorum → Bool
  | .fraction _ _ up => up
  | _ => true

private theorem roundsUpCheck :
    ∀ u ∈ universitiesD, ∀ b ∈ u.governingBodies, b.quorum.roundsUp = true := by
  decide +kernel

/-- Every fractional quorum in the registry rounds up: whether the charter says "a fraction
being counted as one" or states a bare fraction (`silent_rounding_bodies`), the quorum must
reach the fraction. -/
theorem all_fraction_quorums_round_up :
    ∀ u ∈ universitiesD, ∀ b ∈ u.governingBodies,
      ∀ num den up, b.quorum = .fraction num den up → up = true := by
  intro u hu b hb num den up hq
  have h := roundsUpCheck u hu b hb
  rw [hq] at h
  exact h

theorem registry_vc_terms_optpos : ∀ u ∈ universitiesD, OptPos u.vcTermYears := by
  decide +kernel

theorem all_vc_terms_positive :
    ∀ u ∈ universitiesD, ∀ t, u.vcTermYears = some t → 0 < t := by
  intro u hu t ht
  have h := registry_vc_terms_optpos u hu
  rw [ht] at h
  exact h

theorem all_member_terms_positive :
    ∀ u ∈ universitiesD, ∀ b ∈ u.governingBodies, OptPos b.memberTermYears := by
  decide +kernel

theorem all_meeting_minimums_positive :
    ∀ u ∈ universitiesD, ∀ b ∈ u.governingBodies, OptPos b.minMeetingsPerYear := by
  decide +kernel

/-- Every *fraction* quorum in the registry is attainable: computed by `minQuorum`, it never
exceeds the body's membership, whatever that membership is. This covers fraction quorums
only. A fixed count is not bounded by the membership (the Women's University Syndicate's
seven exceeds `total` whenever `total < 7`), and any further composition condition, such as
the PIEAS Board's "not less than four" nominated members, lies outside this numeric bound. -/
theorem registry_fraction_quorums_le_total :
    ∀ u ∈ universitiesD, ∀ b ∈ u.governingBodies, ∀ num den r,
      b.quorum = .fraction num den r →
      ∀ total q, minQuorum b.quorum total = some q → q ≤ total := by
  intro u hu b hb num den r hbq total q hq
  have hw := all_body_quorums_positive u hu b hb
  rw [hbq] at hw hq
  exact quorum_le_total_for_valid_fractions num den total r q hw.2.2 hw.2.1 hq

/-- Every rounded-up fraction quorum in the registry (that is, every fraction quorum, by
`all_fraction_quorums_round_up`) needs at least one member present. -/
theorem registry_rounded_quorums_positive :
    ∀ u ∈ universitiesD, ∀ b ∈ u.governingBodies, ∀ num den,
      b.quorum = .fraction num den true →
      ∀ total q, 0 < total → minQuorum b.quorum total = some q → 0 < q := by
  intro u hu b hb num den hbq total q ht hq
  have hw := all_body_quorums_positive u hu b hb
  rw [hbq] at hw hq
  cases hq
  exact ceil_quorum_positive num den total hw.1 hw.2.2 ht

/-- Every head with a stated term in this batch has four or five years. For QAU and the
Women's University (`vcTermIsCeiling = true`) the four years are a ceiling ("a term not
exceeding four years"), not a fixed term; see `vc_term_distribution`. -/
theorem registry_vc_terms_four_or_five :
    ∀ u ∈ universitiesD, ∀ t, u.vcTermYears = some t → t = 4 ∨ t = 5 := by
  have h : ∀ u ∈ universitiesD, (OptIs 4 u.vcTermYears ∨ OptIs 5 u.vcTermYears) := by
    decide +kernel
  intro u hu t ht
  have h' := h u hu
  rw [ht] at h'
  exact h'

/-- Term lengths: five fixed five-year terms, eight fixed four-year terms, two four-year
ceilings (QAU, Women's University: "not exceeding four years") and five charters with no
stated term. -/
theorem vc_term_distribution :
    (universitiesD.filter (fun u => u.vcTermYears == some 5 && !u.vcTermIsCeiling)).length = 5 ∧
    (universitiesD.filter (fun u => u.vcTermYears == some 4 && !u.vcTermIsCeiling)).length = 8 ∧
    (universitiesD.filter (fun u => u.vcTermYears == some 4 && u.vcTermIsCeiling)).map
        (·.shortName) = ["QAU", "Women's University"] ∧
    (universitiesD.filter (fun u => u.vcTermYears.isNone)).length = 5 ∧
    (universitiesD.filter (·.vcTermIsCeiling)).length = 2 := by
  decide +kernel

/-- An optional age limit that, when present, is sixty. -/
private def vcAgeOk (u : UniversityCharter) : Bool :=
  match u.vcAgeLimit with
  | some a => decide (a = 60)
  | none => true

private theorem vcAgeCheck : ∀ u ∈ universitiesD, vcAgeOk u = true := by
  decide +kernel

/-- Every statutory age limit in the registry is the sixty-year default. -/
theorem vc_age_limits_are_sixty :
    ∀ u ∈ universitiesD, ∀ a, u.vcAgeLimit = some a → a = 60 := by
  intro u hu a ha
  have h := vcAgeCheck u hu
  unfold vcAgeOk at h
  rw [ha] at h
  exact of_decide_eq_true h

/-- Exactly two charters reach the head with a default retirement age of sixty (PIDE
ss. 7(c), 34(2); Women's University ss. 8(1)(iii), 35(ii)); the other eighteen set none. -/
theorem vc_age_limit_charters :
    (universitiesD.filter (·.vcAgeLimit.isSome)).map (fun u => (u.shortName, u.vcAgeLimit))
      = [("PIDE", some 60), ("Women's University", some 60)] ∧
    (universitiesD.filter (·.vcAgeLimit.isNone)).length = 18 := by
  decide +kernel

/-- Wherever notice is fixed, it is ten clear days for a special meeting. -/
theorem all_notice_periods_ten_days :
    ∀ u ∈ universitiesD, ∀ b ∈ u.governingBodies, OptIs 10 b.noticeDays := by
  decide +kernel

/-- The charters (not bodies) that fix a special-meeting notice for some body, and the body in
each: a single Board per charter (for Sir Syed CASE IT the Board of Governors, not the apex
Board of Trustees). -/
theorem charters_with_special_meeting_notice :
    (universitiesD.filter (fun u => u.governingBodies.any (·.noticeDays.isSome))).map
      (·.shortName) = ["Riphah", "Sir Syed CASE IT", "IIIP", "Virtual University"] ∧
    universitiesD.flatMap (fun u => (u.governingBodies.filter (·.noticeDays.isSome)).map
      (fun b => (u.shortName, b.bodyName)))
      = [("Riphah", "Board of Governors"), ("Sir Syed CASE IT", "Board of Governors"),
         ("IIIP", "Board of Directors"), ("Virtual University", "Board of Governors")] := by
  decide +kernel

/-- Thirteen bodies grant a casting vote, at most one per charter. -/
theorem casting_vote_bodies_count :
    (universitiesD.map (fun u => (u.governingBodies.filter (·.hasCastingVote)).length)).sum
      = 13 := by
  decide +kernel

theorem at_most_one_casting_vote_body :
    ∀ u ∈ universitiesD, (u.governingBodies.filter (·.hasCastingVote)).length ≤ 1 := by
  decide +kernel

/-! ## Head-of-institution comparisons -/

/-- Only the Pir Roshan Act caps renewals of the head's term. -/
theorem only_pir_roshan_caps_head_terms :
    (universitiesD.filter (·.vcMaxTerms.isSome)).map (·.shortName) = ["Pir Roshan IPST"] := by
  decide +kernel

theorem pir_roshan_max_service : vcMaxServiceYears pirRoshan = some 8 := rfl

theorem max_service_only_for_pir_roshan :
    ∀ u ∈ universitiesD, u ≠ pirRoshan → vcMaxServiceYears u = none := by
  decide +kernel

theorem five_year_heads :
    (universitiesD.filter (·.vcTermYears == some 5)).map (·.shortName)
      = ["PIDE", "PIFD", "STMU", "SASSI University", "University of Islamabad"] := by
  decide +kernel

theorem charters_without_head_term :
    (universitiesD.filter (·.vcTermYears.isNone)).map (·.shortName)
      = ["PIEAS", "PIIA", "PIMS", "PMA Kakul", "PNA"] := by
  decide +kernel

/-- The 1959, 1965 and 2023 instruments create no governing body and no head's term. -/
theorem degree_only_or_repeal_instruments :
    (universitiesD.filter (·.governingBodies.isEmpty)).map (·.shortName)
      = ["PIMS", "PMA Kakul", "PNA"] := by
  decide +kernel

theorem rector_titled_heads :
    (universitiesD.filter (·.vcOrRectorTitle == "Rector")).map (·.shortName)
      = ["PIEAS", "Pir Roshan IPST", "Virtual University"] := by
  decide +kernel

/-! ## Apex-body comparisons -/

/-- Charters whose first (apex) body needs two-thirds of its membership. -/
theorem two_thirds_apex_bodies :
    (universitiesD.filter (fun u => (u.governingBodies.head?.map (·.quorum)) ==
        some (.fraction 2 3 true))).map (·.shortName)
      = ["PIDE", "PIFD", "PIRRQA", "Pir Roshan IPST", "STMU", "Smart IST", "SASSI University",
         "University of Islamabad"] := by
  decide +kernel

/-- The quorum the registry records for body `body` of charter `short`, if both exist. -/
def bodyQuorum (short body : String) : Option UniQuorum :=
  (universitiesD.find? (·.shortName == short)).bind fun u =>
    (u.governingBodies.find? (·.bodyName == body)).map (·.quorum)

/-- The three modelled bodies whose charter states a bare fraction with no rounding clause
(SZABMU First Statute 13(3), SASSI s. 23, IIIP s. 24(3)). On the plain reading the quorum is
*at least* that fraction of the membership, so each is recorded as rounding up. This list
summarizes the bodies modelled in `universitiesD`, not every sub-committee in every First
Schedule. -/
theorem silent_rounding_bodies :
    [("SZABMU", "Finance and Planning Committee"),
     ("SASSI University", "Board of Advanced Studies"),
     ("IIIP", "Academic Council")].map (fun p => bodyQuorum p.1 p.2)
      = [some (.fraction 1 3 true), some (.fraction 1 2 true), some (.fraction 1 2 true)] := by
  decide +kernel

/-- Why floor division is the wrong reading of a bare fraction: it falls short of the
fraction the charter demands. One-third of 13 floors to 4, but `3 * 4 < 13`; one-half of 11
floors to 5, but `2 * 5 < 11`; one-half of 25 floors to 12, but `2 * 12 < 25`. The ceiling
(5, 6 and 13) reaches the fraction in each case. -/
theorem floor_misses_bare_fraction :
    minQuorum (.fraction 1 3 false) 13 = some 4 ∧ 3 * 4 < 1 * 13 ∧
    minQuorum (.fraction 1 3 true) 13 = some 5 ∧ 1 * 13 ≤ 3 * 5 ∧
    minQuorum (.fraction 1 2 false) 11 = some 5 ∧ 2 * 5 < 1 * 11 ∧
    minQuorum (.fraction 1 2 true) 11 = some 6 ∧ 1 * 11 ≤ 2 * 6 ∧
    minQuorum (.fraction 1 2 false) 25 = some 12 ∧ 2 * 12 < 1 * 25 ∧
    minQuorum (.fraction 1 2 true) 25 = some 13 ∧ 1 * 25 ≤ 2 * 13 := by
  decide +kernel

/-- Floor division can even make a bare one-third quorum of a two-member committee zero,
which is why the registry reads bare fractions as ceilings: the plain reading requires one.
For the SZABMU Finance and Planning Committee as modelled, a two-member body needs one. -/
theorem silent_fraction_floor_can_be_zero :
    minQuorum (.fraction 1 3 false) 2 = some 0 ∧ minQuorum (.fraction 1 3 true) 2 = some 1 ∧
    (bodyQuorum "SZABMU" "Finance and Planning Committee").map (fun q => minQuorum q 2)
      = some (some 1) := by
  decide +kernel

/-- For every membership up to 60, a two-thirds quorum is at least a one-half quorum, which
is at least a one-third quorum (all rounded up). -/
theorem quorum_fraction_ordering :
    ∀ n, n < 61 →
      (n + 2) / 3 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ (2 * n + 2) / 3 := by
  decide +kernel

/-! ## Per-charter checks -/

/-- PIDE Senate (the first body in `pide.governingBodies`): two-thirds of 30 is 20; the
Syndicate meets each quarter. -/
theorem pide_checks :
    (pide.governingBodies.head?.map (fun b => minQuorum b.quorum 30)) = some (some 20) ∧
    (pide.governingBodies.map (·.minMeetingsPerYear)) = [some 1, some 4, some 3] :=
  ⟨rfl, rfl⟩

/-- Sir Syed CASE Board of Trustees: five members, half rounded up is three. -/
theorem sir_syed_trustees_quorum :
    (sirSyedCase.governingBodies.head?.map (fun b => minQuorum b.quorum 5)) = some (some 3) :=
  rfl

/-- SASSI Board at its statutory cap of twenty-one members needs fourteen. -/
theorem sassi_board_quorum_at_cap :
    (sassi.governingBodies.head?.map (fun b => minQuorum b.quorum 21)) = some (some 14) :=
  rfl

/-- Women's University Syndicate: seven, whatever the membership. -/
theorem womens_syndicate_flat_seven (total : Nat) :
    (womens.governingBodies.head?.map (fun b => minQuorum b.quorum total)) = some (some 7) :=
  rfl

/-- Women's University college Discipline Committee (as recorded in
`womens.governingBodies`): three of its four named members (Statute 10(1), (3)). -/
theorem womens_discipline_three_of_four :
    (bodyQuorum "Women's University" "Discipline Committee").map (fun q => minQuorum q 4)
      = some (some 3) ∧ 3 < 4 := by
  decide +kernel

/-- QAU's Senate is gone, so its Syndicate is the apex body, with no meeting minimum. -/
theorem qau_apex_is_syndicate :
    (qau.governingBodies.head?.map (fun b => (b.bodyName, b.minMeetingsPerYear)))
      = some ("Syndicate", none) := rfl

/-- QAU and the Women's University: the four years are a ceiling ("not exceeding") held at
pleasure; both have no casting-vote body. -/
theorem pleasure_heads_no_casting_vote :
    qau.vcTermYears = some 4 ∧ womens.vcTermYears = some 4 ∧
    qau.vcTermIsCeiling = true ∧ womens.vcTermIsCeiling = true ∧
    qau.governingBodies.all (!·.hasCastingVote) = true ∧
    womens.governingBodies.all (!·.hasCastingVote) = true := by
  decide +kernel

/-- PIEAS Board with 18 members needs nine, of whom "not less than four" must be nominated
members (s. 11(3)); the model records only the count. -/
theorem pieas_board_quorum_of_18 :
    (pieas.governingBodies.head?.map (fun b => minQuorum b.quorum 18)) = some (some 9) := rfl

/-- A flat-count quorum, if any, is at most `k`. -/
def FixedAtMost (k : Nat) : UniQuorum → Prop
  | .fixedCount n => n ≤ k
  | _ => True

instance (k : Nat) (q : UniQuorum) : Decidable (FixedAtMost k q) := by
  cases q <;> unfold FixedAtMost <;> infer_instance

/-- Pir Roshan's eight-member Selection Board quorum (eight "including at least one expert",
First Statute 5(3); the expert condition is not modelled) is the largest flat quorum among the
bodies modelled in `universitiesD`; this is not a census of every sub-committee in every First
Schedule. -/
theorem largest_fixed_quorum :
    ∀ u ∈ universitiesD, ∀ b ∈ u.governingBodies, ∀ n,
      b.quorum = .fixedCount n → n ≤ 8 := by
  have h : ∀ u ∈ universitiesD, ∀ b ∈ u.governingBodies, FixedAtMost 8 b.quorum := by
    decide +kernel
  intro u hu b hb n hq
  have h' := h u hu b hb
  rw [hq] at h'
  exact h'

/-- SZABMU: every fraction quorum is one-third. -/
theorem szabmu_all_one_third :
    szabmu.governingBodies.all (fun b => match b.quorum with
      | .fraction 1 3 _ => true
      | .fixedCount _ => true
      | _ => false) = true := by
  decide +kernel

end Statutes.FederalUniversitiesD
