import Statutes.Source

/-! # Federal personal-law marriage, divorce and NADRA succession clocks

Exact ages, notice windows and waiting periods printed in five federal
statutes, each anchored to the official PDF in `src-data/pdfs/`:

* Hindu Marriage Act, 2017 (VII of 2017);
* Christian Marriage Act, 1872 (XV of 1872);
* Divorce Act, 1869 (IV of 1869);
* Parsi Marriage and Divorce Act, 1936 (III of 1936);
* Letters of Administration and Succession Certificates Act, 2020 (VI of 2020).

Units are stated per rule. Ages and long periods are completed years or
completed calendar months, and the short notice clocks are whole days. Where a
provision says "more than" a period on a lower bound, the strict comparison over
completed units is conservative: it does not capture a fraction of the next unit.
For strict age floors and upper-bound anniversaries (Christian s. 60, Hindu
s. 15(2), and Parsi s. 32), explicit anniversary flags (`pastBirthday` /
`extraDays`) distinguish an exact anniversary from days strictly past it. These
rules classify the printed numerical conditions only. They do not decide
capacity, cruelty, condonation, collusion or any other matter the court or
officer must find. -/

namespace Statutes.PersonalMarriage

private def hinduPdf : String :=
  "pdfs/administrator8cf3b3c8dbef7ea138cd39d37850f2fc-db844ee4d417.pdf"

private def christianPdf : String :=
  "pdfs/administrator3a246ebbf45c2f156b8ad52f83024d36-a491bd4e946e.pdf"

private def divorcePdf : String :=
  "pdfs/administrator5e93fac2df76e6993f8c8e739c827420-5c49e7308b8e.pdf"

private def parsiPdf : String :=
  "pdfs/administrator71b03c0461fc9cbbb7b0cad08bdcb03f-3de0f2a80051.pdf"

private def loaPdf : String :=
  "pdfs/administrator6b6614c9d7ca507df639b8ebf467feb6-a36955264926.pdf"

private def hinduAct : String := "Hindu Marriage Act, 2017 (VII of 2017)"
private def christianAct : String := "Christian Marriage Act, 1872 (XV of 1872)"
private def divorceAct : String := "Divorce Act, 1869 (IV of 1869)"
private def parsiAct : String := "Parsi Marriage and Divorce Act, 1936 (III of 1936)"
private def loaAct : String :=
  "Letters of Administration and Succession Certificates Act, 2020 (VI of 2020)"

inductive Sex where
  | male
  | female
  deriving DecidableEq, Repr

/-- How a decree of divorce, dissolution or nullity stands on appeal.
`decreeSetAside` means an appeal ended with no dissolution or nullity, so
there is no decree from which liberty to remarry can run. -/
inductive AppealStatus where
  | notPresented
  | pending
  | dismissed
  | dissolvedOnAppeal
  | decreeSetAside
  deriving DecidableEq, Repr

/-! ## Hindu Marriage Act, 2017 -/

def hinduSec4Text : StatutoryText :=
  { act := hinduAct
    citation := "Section 4(a)–(d)"
    pdfFile := hinduPdf
    pdfPage := 4
    verbatim := "4. Conditions for a Hindu marriage.—A Hindu marriage shall be solemnized, if the following conditions are fulfilled, namely: — (a) at the time of marriage, the parties are of sound mind and capable of giving a valid consent; (b) both the parties are not below the age of eighteen years; (c) the parties to the marriage are not within the degrees of prohibited relationship; and (d) neither party has a spouse living at the time of marriage:" }

def hinduMinMarriageAge : Nat := 18

/-- Section 4(b), with both ages in completed years at the time of marriage. -/
def hinduAgeConditionMet (age₁ age₂ : Nat) : Prop :=
  hinduMinMarriageAge ≤ age₁ ∧ hinduMinMarriageAge ≤ age₂

/-- Clauses (a)–(d) of section 4 of the Hindu Marriage Act, 2017. Clause `.d`
represents a breach of section 4(d) *after* applying its proviso (under which
clause (d) does not apply where a living female spouse cannot conceive a child
and is medically declared to be so). -/
inductive HinduSec4Clause where
  | a
  | b
  | c
  | d
  deriving DecidableEq, Repr

inductive HinduNullity where
  | void
  | voidable
  | noNullityGround
  deriving DecidableEq, Repr

def hinduSec10Text : StatutoryText :=
  { act := hinduAct
    citation := "Section 10"
    pdfFile := hinduPdf
    pdfPage := 5
    verbatim := "10. Void marriage.—Any Hindu marriage solemnized after commencement of this Act may, on a petition to the Court presented by either party to the marriage or their real parents, be declared null and void on the conditions specified in clauses (c) and (d) of section 4." }

def hinduSec11Text : StatutoryText :=
  { act := hinduAct
    citation := "Section 11(1)(b)"
    pdfFile := hinduPdf
    pdfPage := 5
    verbatim := "(b) the marriage has been solemnized in contravention of the condition specified in clause (b) of section 4; or" }

/-- Nullity consequence of breaching a single clause of section 4 on a
post-commencement Hindu marriage under sections 10 and 11(1)(b) (note that
section 10 applies only to marriages solemnized after commencement of the Act,
whereas section 11 applies whether solemnized before or after commencement).
Clause `.d` reflects section 4(d) after applying its medically declared
infertility proviso. Section 4(a) has no direct nullity entry in either section;
forced or fraudulent consent is a separate section 11(1)(c) ground. -/
def hinduNullityFor : HinduSec4Clause → HinduNullity
  | .a => .noNullityGround
  | .b => .voidable
  | .c => .void
  | .d => .void

def hinduSec6Text : StatutoryText :=
  { act := hinduAct
    citation := "Section 6(1)"
    pdfFile := hinduPdf
    pdfPage := 4
    verbatim := "6. Registration of Hindu marriages.—(1) The solemnization of every Hindu marriage shall be registered in accordance with the provisions of this Act. Such registration shall take place within a period of fifteen days of solemnization of Hindu marriage." }

/-- Section 6(1), in whole days after solemnization. -/
def hinduRegistrationTimely (daysAfterSolemnization : Nat) : Prop :=
  daysAfterSolemnization ≤ 15

def hinduSec12DesertionText : StatutoryText :=
  { act := hinduAct
    citation := "Section 12(1)(a)(ii)"
    pdfFile := hinduPdf
    pdfPage := 6
    verbatim := "(ii) has deserted the petitioner for continuous period of not less than two years immediately proceeding the presentation of the petition:" }

/-- Section 12(1)(a)(ii): completed years of continuous desertion immediately
preceding the petition. -/
def hinduDesertionGround (yearsDeserted : Nat) : Prop :=
  2 ≤ yearsDeserted

def hinduSec12NoResumptionText : StatutoryText :=
  { act := hinduAct
    citation := "Section 12(1)(b)"
    pdfFile := hinduPdf
    pdfPage := 7
    verbatim := "(b) that there has been no resumption of cohabitation as between the parties to the marriage for a period of more than one year after he passing of decree for judicial separation or order of restitution of conjugal rights passed by the Court." }

/-- Section 12(1)(b), in completed months after the decree or order. -/
def hinduNoResumptionGround (monthsAfterDecree : Nat) (cohabitationResumed : Bool) : Prop :=
  cohabitationResumed = false ∧ 12 < monthsAfterDecree

def hinduSec12WifeText : StatutoryText :=
  { act := hinduAct
    citation := "Section 12(2)(b)–(d)"
    pdfFile := hinduPdf
    pdfPage := 7
    verbatim := "(b) that the husband has neglected or has failed to provide for her maintenance for a period of two years; (c) that the husband has been sentenced to imprisonment for a period of four years or upwards; or (d) that her marriage, whether consummated or not, was solemnized before she attained the age of eighteen years and she has repudiated the marriage before attaining that age;" }

def hinduMaintenanceGround (yearsWithoutMaintenance : Nat) : Prop :=
  2 ≤ yearsWithoutMaintenance

/-- Section 12(2)(c): the length of the sentence imposed, in years. -/
def hinduImprisonmentGround (sentenceYears : Nat) : Prop :=
  4 ≤ sentenceYears

/-- Section 12(2)(d) (option of puberty), with ages in completed years. -/
def hinduRepudiationGround (ageAtMarriage ageAtRepudiation : Nat) : Prop :=
  ageAtMarriage < 18 ∧ ageAtRepudiation < 18

def hinduSec15Text : StatutoryText :=
  { act := hinduAct
    citation := "Section 15(1)–(2)"
    pdfFile := hinduPdf
    pdfPage := 8
    verbatim := "on the ground that they have been living separately for a period of one year or more, that they have not been able to live together and they have mutually agreed that the marriage should be terminated. (2) On the decision by both the parties made not earlier than six months after the date of the presentation of the petition referred to in sub-section (1) and not later than eighteen months after the said date," }

/-- Section 15(1): completed years of living separately before a joint petition. -/
def hinduMutualConsentPetitionGround (yearsSeparate : Nat) : Prop :=
  1 ≤ yearsSeparate

/-- Section 15(2): completed calendar months from presentation of the joint
petition to the parties' confirming decision, with `extraDays = true` when the
decision falls strictly past that monthly anniversary. An exact 18-month
anniversary (`18`, `extraDays = false`) is timely; 18 months plus any extra
days (`18`, `extraDays = true`) is later than eighteen months and fails. -/
def hinduMutualConsentDecisionTimely (monthsAfterPetition : Nat) (extraDays : Bool := false) :
    Prop :=
  6 ≤ monthsAfterPetition ∧
    (monthsAfterPetition < 18 ∨ (monthsAfterPetition = 18 ∧ extraDays = false))

def hinduSec16Text : StatutoryText :=
  { act := hinduAct
    citation := "Section 16"
    pdfFile := hinduPdf
    pdfPage := 8
    verbatim := "16. Separated person may marry again.—When a Hindu marriage has been annulled or terminated by a decree of nullity or decree of termination, as the case may be and the time for appeal has expired or an appeal has been preferred but has been dismissed, it shall be lawful for either party to the marriage so terminated to marry again after expiry of six months from final decision." }

/-- Section 16: both the appeal condition and six months from final decision. -/
def hinduMayRemarry (monthsAfterFinalDecision : Nat) (appealTimeExpiredOrDismissed : Bool) :
    Prop :=
  appealTimeExpiredOrDismissed = true ∧ 6 ≤ monthsAfterFinalDecision

def hinduSec17Text : StatutoryText :=
  { act := hinduAct
    citation := "Section 17"
    pdfFile := hinduPdf
    pdfPage := 8
    verbatim := "17. Hindu widows are entitled to remarry.—A Hindu widow shall have right to re-marry of her own will and consent after the death of her husband provided a period of six months has lapsed after the husband’s death." }

def hinduWidowMayRemarry (monthsAfterHusbandsDeath : Nat) : Prop :=
  6 ≤ monthsAfterHusbandsDeath

/-! ## Christian Marriage Act, 1872 -/

def christianSec3MinorText : StatutoryText :=
  { act := christianAct
    citation := "Section 3, definition of “minor”"
    pdfFile := christianPdf
    pdfPage := 6
    verbatim := "“minor” means a person who has not completed the age of twenty-one years and who is not a widower or a widow;" }

def christianMinor (completedYears : Nat) (widowed : Bool) : Prop :=
  completedYears < 21 ∧ widowed = false

def christianSec17Text : StatutoryText :=
  { act := christianAct
    citation := "Section 17, proviso (1)"
    pdfFile := christianPdf
    pdfPage := 10
    verbatim := "Proviso. Provided− (1) that no such certificate shall be issued until the expiration of four days after the date of the receipt of the notice by such Minister;" }

def christianSec22Text : StatutoryText :=
  { act := christianAct
    citation := "Section 22"
    pdfFile := christianPdf
    pdfPage := 11
    verbatim := "22. Issue of certificate in case of minority. When either of the persons intending marriage is a minor, and the Minister is not satisfied that the consent of the person whose consent to such marriage is required by section 19 has been obtained, such Minister shall not issue such certificate until the expiration of fourteen days after the receipt by him of the notice of marriage." }

/-- Part III (licensed Minister): whole days after receipt of notice before the
certificate may issue, under sections 17 proviso (1) and 22. Section 22 extends
the wait to fourteen days when the Minister is not satisfied that required
section 19 consent has been obtained; it does not substitute for or waive
missing required consent under sections 18(b)–19 (nor override a prohibition
under sections 20–21). -/
def christianMinisterWaitDays (minor consentShownToMinister : Bool) : Nat :=
  if minor && !consentShownToMinister then 14 else 4

def christianSec41Text : StatutoryText :=
  { act := christianAct
    citation := "Section 41, provisos"
    pdfFile := christianPdf
    pdfPage := 14
    verbatim := "that four days after the receipt of the notice have expired; and further, that where, by such oath, it appears that one of the parties intending marriage is a minor, fourteen days after the entry of such notice have expired." }

/-- Part V (Marriage Registrar): the minimum whole days under section 41. For a
minor the fourteen days run from entry of the notice, which section 40 requires
forthwith; consent does not shorten this period. -/
def christianRegistrarWaitDays (minor : Bool) : Nat :=
  if minor then 14 else 4

def christianSec26Text : StatutoryText :=
  { act := christianAct
    citation := "Section 26"
    pdfFile := christianPdf
    pdfPage := 11
    verbatim := "26. Certificate void if marriage not solemnized within two months. Whenever a marriage is not solemnized within two months after the date of the certificate issued by such Minister as aforesaid, such certificate and all proceedings (if any) thereon shall be void, and no person shall proceed to solemnized the said marriage until new notice has been given and a certificate thereof issued in manner aforesaid." }

def christianSec52Text : StatutoryText :=
  { act := christianAct
    citation := "Section 52"
    pdfFile := christianPdf
    pdfPage := 17
    verbatim := "52. When marriage not had within two months after notice, new notice required. Whenever a marriage is not solemnized within two months after the copy of the notice bas been entered by the Marriage Registrar, as required by section 40, the notice and the certificate, if any, issued thereupon, and all other proceedings thereupon, shall be void;" }

/-- Sections 26 and 52, in completed calendar months from the Minister's
certificate (Part III) or from entry of the notice (Part V). An exact
two-month anniversary is not distinguished from later days in that month. -/
def christianProceedingsLive (completedMonths : Nat) : Prop :=
  completedMonths < 2

def christianSec60Text : StatutoryText :=
  { act := christianAct
    citation := "Section 60(1)"
    pdfFile := christianPdf
    pdfPage := 18
    verbatim := "(1) the age of the man intending to be married shall exceed *sixteen years, and the age of the woman intending to be married shall exceed *thirteen years;" }

def christianSec60IctFootnoteText : StatutoryText :=
  { act := christianAct
    citation := "Section 60(1), footnote * (Act No. XIV of 2024, s. 2)"
    pdfFile := christianPdf
    pdfPage := 18
    verbatim := "Thus, the sub-section (1) to the extent of Islamabad Capital Territory reads as under : “(1) the age of the man intending to be married shall exceed eighteen years, and the age of the woman intending to be married shall exceed eighteen years;”." }

/-- Age for section 60. `pastBirthday` is false exactly on a birthday, so an
age "exceeds" `n` years only strictly after the `n`th birthday. -/
structure ExactAge where
  completedYears : Nat
  pastBirthday : Bool
  deriving DecidableEq, Repr

def ExactAge.exceeds (age : ExactAge) (n : Nat) : Prop :=
  n < age.completedYears ∨ (n = age.completedYears ∧ age.pastBirthday = true)

/-- The section 60(1) floor printed in the PDF, or its ICT reading per the footnote. -/
def christianSec60Floor (ict : Bool) (sex : Sex) : Nat :=
  if ict then 18 else
    match sex with
    | .male => 16
    | .female => 13

def christianSec60AgeMet (ict : Bool) (sex : Sex) (age : ExactAge) : Prop :=
  age.exceeds (christianSec60Floor ict sex)

def christianSec60ProvisoText : StatutoryText :=
  { act := christianAct
    citation := "Section 60, proviso"
    pdfFile := christianPdf
    pdfPage := 19
    verbatim := "Provided that no marriage shall be certified under this Part when either of the parties intending to be married has not completed his or her eighteenth year, unless such consent as is mentioned in section 19 has been given to the intended marriage, or unless it appears that there is no person living authorized to give such consent." }

/-- Under the section 60 proviso, a party below the completed eighteenth year
needs section 19 consent (absent the no-living-guardian exception). -/
def christianSec60ConsentNeeded (completedYears : Nat) : Prop :=
  completedYears < 18

/-! ## Divorce Act, 1869 -/

def divorceSec3MinorChildrenText : StatutoryText :=
  { act := divorceAct
    citation := "Section 3(5)"
    pdfFile := divorcePdf
    pdfPage := 6
    verbatim := "(5) “Minor children”. “minor children” means, in the case of sons of Pakistani fathers, boys who have not completed the age of sixteen years, and, in the case of daughters of Pakistani fathers, girls who have not completed the age of thirteen years : in other cases it means unmarried children who have not completed the age of eighteen years :" }

def divorceMinorChild (pakistaniFather : Bool) (sex : Sex) (unmarried : Bool)
    (completedYears : Nat) : Prop :=
  if pakistaniFather then
    match sex with
    | .male => completedYears < 16
    | .female => completedYears < 13
  else unmarried = true ∧ completedYears < 18

def divorceSec10Text : StatutoryText :=
  { act := divorceAct
    citation := "Section 10, second paragraph (last ground)"
    pdfFile := divorcePdf
    pdfPage := 7
    verbatim := "or of adultery coupled with desertion, without reasonable excuse, for two years or upwards." }

def divorceSec22Text : StatutoryText :=
  { act := divorceAct
    citation := "Section 22"
    pdfFile := divorcePdf
    pdfPage := 9
    verbatim := "No decree shall hereafter be made for a divorce a mensa et toro, but the husband or wife may obtain a decree of judicial separation, on the ground of adultery, or cruelty, or desertion without reasonable excuse for two years or upwards," }

/-- The desertion period shared by section 10 (with adultery, wife's petition)
and section 22 (judicial separation), in completed years. -/
def divorceDesertionPeriodMet (yearsDeserted : Nat) : Prop :=
  2 ≤ yearsDeserted

def divorceSec16Text : StatutoryText :=
  { act := divorceAct
    citation := "Sections 16–17"
    pdfFile := divorcePdf
    pdfPage := 8
    verbatim := "16. Decrees for dissolution to be nisi. Omitted by the Divorce (Amdt.) Act, 1975 (IV of 1976), s. 11. 17. Confirmation of decree for dissolution by District Judge. Omitted by the Divorce (Amdt.) Act 1975 (IV of 1976), s. 11." }

/-- With sections 16 and 17 omitted there is no nisi stage: the decree of
section 14 is the decree from which section 57 counts. -/
def divorceNisiPeriodMonths : Option Nat := none

def divorceSec36Text : StatutoryText :=
  { act := divorceAct
    citation := "Section 36, proviso"
    pdfFile := divorcePdf
    pdfPage := 12
    verbatim := "Provided that alimony pending the suit shall in no case exceed one-fifth of the husband’s average net income for the three years next preceding the date of the order," }

/-- `annualAward` and `threeYearNetIncome` are in the same currency; the cap is
one-fifth of the three-year annual average. -/
def divorceAlimonyPendenteLiteWithinCap (annualAward threeYearNetIncome : Nat) : Prop :=
  15 * annualAward ≤ threeYearNetIncome

def divorceSec57Text : StatutoryText :=
  { act := divorceAct
    citation := "Section 57"
    pdfFile := divorcePdf
    pdfPage := 15
    verbatim := "57. Liberty to parties to marry again.— After the expiry of six months from the date of a decree for the dissolution of a marriage, or, where an appeal has been presented against any such decree, after the dismissal of such appeal or the declaration of the marriage as dissolved as a result of such appeal, but not sooner, it shall be lawful for the parties to the marriage to marry again as if the prior marriage had been dissolved by death." }

/-- Section 57, in completed calendar months from the decree. Where an appeal
was presented, the printed trigger is the appeal's outcome alone. -/
def divorceMayRemarry (monthsAfterDecree : Nat) : AppealStatus → Prop
  | .notPresented => 6 ≤ monthsAfterDecree
  | .pending => False
  | .dismissed => True
  | .dissolvedOnAppeal => True
  | .decreeSetAside => False

/-! ## Parsi Marriage and Divorce Act, 1936 -/

def parsiSec3Text : StatutoryText :=
  { act := parsiAct
    citation := "Section 3(c)"
    pdfFile := parsiPdf
    pdfPage := 5
    verbatim := "(c) in the case of any Parsi (whether such Parsi has changed his or her religion or domicile or not) who has not completed the age of twenty-one years, the consent of his or her father or guardian has not been previously given to such marriage." }

def parsiConsentRequired (completedYears : Nat) : Prop :=
  completedYears < 21

def parsiSec31Text : StatutoryText :=
  { act := parsiAct
    citation := "Section 31"
    pdfFile := parsiPdf
    pdfPage := 9
    verbatim := "31. Suits for dissolution. If a husband or wife shall have been continually absent from his or her wife or husband for the space of seven years, and shall not have been heard of as being alive within that time by those persons who would have naturally heard of him or her, had he or she been alive, the marriage of such husband or wife may, at the instance of either party thereto, be dissolved." }

/-- Section 31: encodes the numerical time and not-heard-of-as-alive components
(seven years' continuous absence without being heard of as alive by persons who
would naturally have heard). -/
def parsiAbsenceGround (yearsAbsent : Nat) (heardOfAsAlive : Bool) : Prop :=
  7 ≤ yearsAbsent ∧ heardOfAsAlive = false

def parsiSec32aText : StatutoryText :=
  { act := parsiAct
    citation := "Section 32(a)"
    pdfFile := parsiPdf
    pdfPage := 9
    verbatim := "(a) that the marriage has not been consummated within one year after its solemnization owing to the willful refusal of the defendant to consummate it ;" }

/-- Section 32(a): encodes only the numerical time component (one completed year
after solemnization without consummation); it does not decide whether
non-consummation was owing to the defendant's wilful refusal to consummate. -/
def parsiNonConsummationGround (yearsAfterMarriage : Nat) (consummatedWithinYear : Bool) :
    Prop :=
  1 ≤ yearsAfterMarriage ∧ consummatedWithinYear = false

def parsiSec32bText : StatutoryText :=
  { act := parsiAct
    citation := "Section 32(b), proviso"
    pdfFile := parsiPdf
    pdfPage := 9
    verbatim := "Provided that divorce shall not be granted on this ground, unless the plaintiff (1) was ignorant of the fact at the time of the marriage, and (2) has filed the suit within three years from the date of the marriage;" }

def parsiSec32cdText : StatutoryText :=
  { act := parsiAct
    citation := "Section 32(c)–(d), provisos"
    pdfFile := parsiPdf
    pdfPage := 9
    verbatim := "Provided that divorce shall not be granted on this ground, unless (1) the plaintiff was at the time of the marriage ignorant of the fact alleged, (2) the suit has been filed within two years of the date of marriage, and (3) marital intercourse has not taken place after the plaintiff came to know of the fact ; (d) that the defendant has since the marriage committed adultery or fornication or bigamy or rape or an unnatural offence: Provided that divorce shall not be granted on this ground if the suit has been filed more than two years after the plaintiff came to know of the fact ;" }

def parsiSec32eText : StatutoryText :=
  { act := parsiAct
    citation := "Section 32(e), proviso"
    pdfFile := parsiPdf
    pdfPage := 9
    verbatim := "Provided that divorce shall not be granted on this ground if the suit has been filed more than two years (i) after the infliction of the grievous hurt, or (ii) after the plaintiff came to know of the infection, or (iii) after the last act of compulsory prostitution ;" }

def parsiSec32jText : StatutoryText :=
  { act := parsiAct
    citation := "Section 32(j), proviso"
    pdfFile := parsiPdf
    pdfPage := 10
    verbatim := "(j) that the defendant has ceased to be a Parsi: Provided that divorce shall not be granted on this around if the suit has been filed more than two years after the plaintiff came to know of the fact." }

/-- Section 32 grounds that carry a filing limitation in their proviso. -/
inductive ParsiTimedGround where
  | unsoundMind
  | pregnancy
  | adulteryEtc
  | grievousHurtEtc
  | ceasedToBeParsi
  deriving DecidableEq, Repr

/-- Completed years allowed between the proviso's starting point (marriage,
knowledge, infliction or last act) and filing. -/
def parsiFilingLimitYears : ParsiTimedGround → Nat
  | .unsoundMind => 3
  | .pregnancy => 2
  | .adulteryEtc => 2
  | .grievousHurtEtc => 2
  | .ceasedToBeParsi => 2

/-- Section 32(b)–(e), (j) filing timeliness: `yearsBeforeFiling` completed
years plus `extraDays = true` when filing falls strictly past that anniversary.
An exact 2- or 3-year anniversary (`extraDays = false`) is timely; any extra
day beyond the limit (`extraDays = true`) is barred. -/
def parsiSuitTimely (ground : ParsiTimedGround) (yearsBeforeFiling : Nat)
    (extraDays : Bool := false) : Prop :=
  yearsBeforeFiling < parsiFilingLimitYears ground ∨
    (yearsBeforeFiling = parsiFilingLimitYears ground ∧ extraDays = false)

def parsiSec32fText : StatutoryText :=
  { act := parsiAct
    citation := "Section 32(f)"
    pdfFile := parsiPdf
    pdfPage := 9
    verbatim := "(f) that the defendant is undergoing a sentence of imprisonment for seven years or more for an offence as defined in the Pakistan Penal Code (XLV of 1860) :" }

def parsiSec32fProvisoText : StatutoryText :=
  { act := parsiAct
    citation := "Section 32(f), proviso"
    pdfFile := parsiPdf
    pdfPage := 10
    verbatim := "Provided that divorce shall not be granted on this ground, unless the defendant has prior to the filing of the suit undergone at least one year’s imprisonment out of the said period;" }

/-- Section 32(f) and proviso: encodes only the numerical sentence-length (at
least seven years) and prior-imprisonment (at least one year served prior to
filing) components; it does not decide whether the offence is under the
Pakistan Penal Code or whether the defendant is still currently undergoing the
sentence when the suit is filed. -/
def parsiImprisonmentGround (sentenceYears yearsServedBeforeSuit : Nat) : Prop :=
  7 ≤ sentenceYears ∧ 1 ≤ yearsServedBeforeSuit

def parsiSec32ghiText : StatutoryText :=
  { act := parsiAct
    citation := "Section 32(g)–(i)"
    pdfFile := parsiPdf
    pdfPage := 10
    verbatim := "(g) that the defendant has deserted the plaintiff for at least three years ; (h) that a decree or order for judicial separation has been passed against the defendant, or an order has been passed against the defendant by a Magistrate awarding separate maintenance to the plaintiff, and the parties have not had marital intercourse for three years or more since such decree or order ; (i) that the defendant has failed to comply with a decree for restitution of conjugal rights for a year or more ; and" }

/-- Section 32(g): encodes only the numerical time component (at least three
years of desertion), not the substantive elements of desertion. -/
def parsiDesertionGround (yearsDeserted : Nat) : Prop :=
  3 ≤ yearsDeserted

/-- Section 32(h): encodes only the numerical time component (three years or
more without marital intercourse since the decree or Magistrate's order), not
the existence or validity of that decree or order. -/
def parsiSeparationGround (yearsWithoutIntercourse : Nat) : Prop :=
  3 ≤ yearsWithoutIntercourse

/-- Section 32(i): encodes only the numerical time component (one year or more
of noncompliance with a decree for restitution of conjugal rights), not the
underlying decree or failure to comply. -/
def parsiRestitutionGround (yearsOfNoncompliance : Nat) : Prop :=
  1 ≤ yearsOfNoncompliance

def parsiSec38Text : StatutoryText :=
  { act := parsiAct
    citation := "Section 38"
    pdfFile := parsiPdf
    pdfPage := 11
    verbatim := "Notwithstanding anything hereinbefore contained, no suit shall be brought in any Court to enforce any marriage or any contract connected with or arising out of any marriage, if, at the date of the institution of the suit, the husband shall not have completed the age of sixteen years, or the wife shall not have completed the age of fourteen years." }

def parsiEnforcementSuitBarred (husbandYears wifeYears : Nat) : Prop :=
  husbandYears < 16 ∨ wifeYears < 14

def parsiSec39Text : StatutoryText :=
  { act := parsiAct
    citation := "Section 39"
    pdfFile := parsiPdf
    pdfPage := 11
    verbatim := "the Court, on the application of the wife, may order the husband to pay her monthly or weekly during the suit such sum not exceeding one-fifth of her husband’s net income as the Court, considering the circumstances of the parties, shall think reasonable." }

/-- Award and net income measured over the same period. -/
def parsiAlimonyPendenteLiteWithinCap (award netIncome : Nat) : Prop :=
  5 * award ≤ netIncome

def parsiSec47Text : StatutoryText :=
  { act := parsiAct
    citation := "Section 47, proviso"
    pdfFile := parsiPdf
    pdfPage := 12
    verbatim := "Provided that such appeal shall be instituted within three calendar months after the decision appealed from shall have been pronounced." }

def parsiSec48Text : StatutoryText :=
  { act := parsiAct
    citation := "Section 48"
    pdfFile := parsiPdf
    pdfPage := 12
    verbatim := "48. Liberty to parties to marry again. When the time hereby limited for appealing against any decree granting a divorce or annulling or dissolving a marriage shall have expired, and no appeal shall have been presented against such decree, or when any such appeal shall have been dismissed, or when in the result of any appeal a divorce has been granted or a marriage has been declared to be annulled or dissolved, but not sooner, it shall be lawful for the respective parties thereto to marry again, as if the prior marriage had been terminated by death." }

/-- Sections 47–48, in completed calendar months after the decree. -/
def parsiMayRemarry (monthsAfterDecree : Nat) : AppealStatus → Prop
  | .notPresented => 3 ≤ monthsAfterDecree
  | .pending => False
  | .dismissed => True
  | .dissolvedOnAppeal => True
  | .decreeSetAside => False

/-! ## Letters of Administration and Succession Certificates Act, 2020 -/

def loaSec2bText : StatutoryText :=
  { act := loaAct
    citation := "Section 2(b)"
    pdfFile := loaPdf
    pdfPage := 2
    verbatim := "(b) “factual controversy” includes an objection by legal heirs or by any claimant of legal heirship, any dispute which may arise in establishing the identity of legal heirs which is not resolvable by the Authority or any situation, matter or event requiring adjudication or recording of evidence or where at least one of the legal heirs is a minor;" }

/-- The four limbs of section 2(b). The definition says "includes", so this is
sufficient for a factual controversy, not exhaustive. -/
def loaFactualControversy (heirOrClaimantObjection unresolvableIdentityDispute
    needsAdjudicationOrEvidence minorHeir : Bool) : Bool :=
  heirOrClaimantObjection || unresolvableIdentityDispute || needsAdjudicationOrEvidence ||
    minorHeir

def loaSec5bText : StatutoryText :=
  { act := loaAct
    citation := "Section 5(b)"
    pdfFile := loaPdf
    pdfPage := 3
    verbatim := "(b) process and assess the applications by way of a summary enquiry as prescribed, and in case of any factual controversy amongst the legal heirs decline to assess the applications for filing afresh before the appropriate forum in accordance with the provisions of the Succession Act, 1925 (XXXIX of 1925) or any other applicable law;" }

/-- Section 5(b): the Succession Facilitation Unit's statutory duty to decline
assessment when a factual controversy exists. This statutory duty is distinct
from actual declination under section 10: while an application remains pending
before the Authority, section 10 still bars court jurisdiction until the
Authority actually declines to process it. -/
def loaAuthorityMustDecline (factualControversy : Bool) : Prop :=
  factualControversy = true

def loaSec6Text : StatutoryText :=
  { act := loaAct
    citation := "Section 6(4)–(5)"
    pdfFile := loaPdf
    pdfPage := 4
    verbatim := "(4) Upon receipt of the application, a notice to the general public shall be published on a web portal to be maintained by the Authority and in one English language and one Urdu language daily newspaper of wide circulation. (5) Where no objection or claim is received within fourteen days of the publication of notice, the Authority shall, in any of its notified office, obtain the bio-metric verification of the applicant and all the legal heirs:" }

def loaObjectionWindowDays : Nat := 14

/-- Section 6(5): `daysAfterPublication` counts full days elapsed since
publication of the section 6(4) public notice, so biometric verification is
reached once 14 full days have elapsed without any objection or claim. -/
def loaBiometricStageReached (daysAfterPublication : Nat) (objectionOrClaimInWindow : Bool) :
    Prop :=
  loaObjectionWindowDays ≤ daysAfterPublication ∧ objectionOrClaimInWindow = false

def loaSec8Text : StatutoryText :=
  { act := loaAct
    citation := "Section 8"
    pdfFile := loaPdf
    pdfPage := 4
    verbatim := "8. Objection to the Letters of Administration and Succession Certificates.—Any person objecting to Letters of Administration or Succession Certificates, as the case may be, after the issuance of the Letters of Administration or Succession Certificates by the Authority, may seek remedies available under any other applicable law." }

def loaSec10Text : StatutoryText :=
  { act := loaAct
    citation := "Section 10"
    pdfFile := loaPdf
    pdfPage := 5
    verbatim := "10. Bar of jurisdiction.—No court shall exercise jurisdiction till such time the Authority declines to process application for issuance of the Letters of Administration or Succession Certificates by the Legal heirs." }

/-- Section 10: pre-issuance court jurisdiction opens only once the Authority
actually declines to process the application (`authorityDeclined = true`), not
while an application is merely pending despite a factual controversy. After
issuance, section 8 separately preserves remedies under other applicable law. -/
def loaCourtMayExerciseJurisdiction (authorityDeclined : Bool) : Prop :=
  authorityDeclined = true

/-! ## Constructive consequences of the printed numbers -/

/-- Under section 4(b) both parties must have completed eighteen years. -/
theorem hindu_age_condition_iff (age₁ age₂ : Nat) :
    hinduAgeConditionMet age₁ age₂ ↔ 18 ≤ age₁ ∧ 18 ≤ age₂ :=
  Iff.rfl

/-- Breach of clause `(b)` alone on a post-commencement Hindu marriage makes the
marriage voidable under section 11(1)(b), not void under section 10 (where no
void ground under clauses `(c)` or `(d)` also applies). -/
theorem hindu_underage_marriage_voidable_not_void :
    hinduNullityFor .b = .voidable ∧ hinduNullityFor .b ≠ .void :=
  ⟨rfl, fun h => HinduNullity.noConfusion h⟩

/-- The section 12(2)(d) option of puberty is available only for a marriage
that breached section 4(b), and that marriage is also voidable under section 11. -/
theorem hindu_repudiation_implies_age_breach (ageAtMarriage ageAtRepudiation otherAge : Nat)
    (h : hinduRepudiationGround ageAtMarriage ageAtRepudiation) :
    ¬ hinduAgeConditionMet ageAtMarriage otherAge ∧ hinduNullityFor .b = .voidable :=
  ⟨fun hAge => Nat.not_le_of_gt h.1 hAge.1, rfl⟩

/-- Section 15(2) admits a decision from exact month 6 through the exact
18-month anniversary (`extraDays = false`), rejects month 5 (even with extra
days), and rejects 18 months plus any extra days (`extraDays = true`) or month 19. -/
theorem hindu_mutual_consent_window_bounds :
    ¬ hinduMutualConsentDecisionTimely 5 false ∧
      ¬ hinduMutualConsentDecisionTimely 5 true ∧
      hinduMutualConsentDecisionTimely 6 false ∧
      hinduMutualConsentDecisionTimely 17 true ∧
      hinduMutualConsentDecisionTimely 18 false ∧
      ¬ hinduMutualConsentDecisionTimely 18 true ∧
      ¬ hinduMutualConsentDecisionTimely 19 false := by
  change ¬ (6 ≤ 5 ∧ (5 < 18 ∨ (5 = 18 ∧ false = false))) ∧
    ¬ (6 ≤ 5 ∧ (5 < 18 ∨ (5 = 18 ∧ true = false))) ∧
    (6 ≤ 6 ∧ (6 < 18 ∨ (6 = 18 ∧ false = false))) ∧
    (6 ≤ 17 ∧ (17 < 18 ∨ (17 = 18 ∧ true = false))) ∧
    (6 ≤ 18 ∧ (18 < 18 ∨ (18 = 18 ∧ false = false))) ∧
    ¬ (6 ≤ 18 ∧ (18 < 18 ∨ (18 = 18 ∧ true = false))) ∧
    ¬ (6 ≤ 19 ∧ (19 < 18 ∨ (19 = 18 ∧ false = false)))
  decide +kernel

/-- Through the mutual-consent route, if the decree follows the decision and
remarriage is counted from that decree, no party may remarry until at least
twelve months after the joint petition: six under section 15(2) plus six under
section 16. -/
theorem hindu_mutual_consent_remarriage_not_before_twelve_months
    (decisionMonth decreeMonth remarriageMonth : Nat)
    (decisionExtraDays appealSettled : Bool)
    (hDecision : hinduMutualConsentDecisionTimely decisionMonth decisionExtraDays)
    (hDecree : decisionMonth ≤ decreeMonth)
    (hRemarry : hinduMayRemarry (remarriageMonth - decreeMonth) appealSettled) :
    12 ≤ remarriageMonth := by
  have hSix : 6 ≤ remarriageMonth - decreeMonth := hRemarry.2
  have hLe : decreeMonth ≤ remarriageMonth := by
    cases Nat.le_total decreeMonth remarriageMonth with
    | inl h => exact h
    | inr h =>
      have hZero : remarriageMonth - decreeMonth ≤ 0 := by
        have := Nat.sub_le_sub_right h decreeMonth
        rw [Nat.sub_self] at this
        exact this
      exact absurd (Nat.le_trans hSix hZero) (by decide +kernel)
  have hSum : 6 + 6 ≤ decreeMonth + (remarriageMonth - decreeMonth) :=
    Nat.add_le_add (Nat.le_trans hDecision.1 hDecree) hSix
  rw [Nat.add_comm decreeMonth, z_sub_add_cancel hLe] at hSum
  exact hSum

/-- Section 16 requires six months even after the appeal is disposed of, and
section 17 sets the same six months for a widow. -/
theorem hindu_remarriage_six_months (appealSettled : Bool) :
    ¬ hinduMayRemarry 5 appealSettled ∧ hinduMayRemarry 6 true ∧
      ¬ hinduMayRemarry 100 false ∧ ¬ hinduWidowMayRemarry 5 ∧ hinduWidowMayRemarry 6 := by
  refine ⟨fun h => ?_, ⟨rfl, by decide +kernel⟩, fun h => ?_, ?_, ?_⟩
  · exact absurd h.2 (by decide +kernel)
  · exact Bool.noConfusion h.1
  · change ¬ 6 ≤ 5
    decide +kernel
  · change 6 ≤ 6
    decide +kernel

/-- Registration on day 15 is timely under section 6(1); day 16 is late. -/
theorem hindu_registration_fifteen_days :
    hinduRegistrationTimely 15 ∧ ¬ hinduRegistrationTimely 16 := by
  change 15 ≤ 15 ∧ ¬ 16 ≤ 15
  decide +kernel

/-- In Part III, a minor whose consent is shown waits only four days; under
Part V, every minor waits fourteen days. -/
theorem christian_registrar_minor_wait_ignores_consent :
    christianMinisterWaitDays true true = 4 ∧ christianMinisterWaitDays true false = 14 ∧
      christianRegistrarWaitDays true = 14 ∧ christianRegistrarWaitDays false = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Under the Part III (licensed Minister) and Part V (Marriage Registrar) notice
clocks, every waiting period is between four and fourteen days. (Part VI
section 60 for Native Christians dispenses with Part III preliminary notice;
and under Part III, section 22's 14-day wait does not substitute for missing
required section 19 consent.) -/
theorem christian_wait_days_bounds (minor consent : Bool) :
    4 ≤ christianMinisterWaitDays minor consent ∧ christianMinisterWaitDays minor consent ≤ 14 ∧
      4 ≤ christianRegistrarWaitDays minor ∧ christianRegistrarWaitDays minor ≤ 14 := by
  cases minor <;> cases consent <;> decide +kernel

/-- Certificates and notices remain usable in completed months 0 and 1 only. -/
theorem christian_two_month_expiry :
    christianProceedingsLive 1 ∧ ¬ christianProceedingsLive 2 := by
  change 1 < 2 ∧ ¬ 2 < 2
  decide +kernel

/-- The ICT reading of section 60(1) is at least as strict as the printed one. -/
theorem christian_sec60_ict_implies_printed (sex : Sex) (age : ExactAge)
    (h : christianSec60AgeMet true sex age) : christianSec60AgeMet false sex age := by
  have hFloor : christianSec60Floor false sex ≤ 18 := by
    cases sex <;> decide +kernel
  change 18 < age.completedYears ∨ (18 = age.completedYears ∧ age.pastBirthday = true) at h
  change christianSec60Floor false sex < age.completedYears ∨
    (christianSec60Floor false sex = age.completedYears ∧ age.pastBirthday = true)
  cases h with
  | inl hlt => exact Or.inl (Nat.lt_of_le_of_lt hFloor hlt)
  | inr heq =>
    cases Nat.lt_or_eq_of_le hFloor with
    | inl hlt => exact Or.inl (heq.1 ▸ hlt)
    | inr hEq => exact Or.inr ⟨hEq.trans heq.1, heq.2⟩

/-- A woman of fourteen meets the printed section 60(1) age but not the ICT
age, and still needs section 19 consent under the proviso. -/
theorem christian_sec60_female_fourteen :
    christianSec60AgeMet false .female ⟨14, false⟩ ∧
      ¬ christianSec60AgeMet true .female ⟨14, false⟩ ∧ christianSec60ConsentNeeded 14 := by
  change (13 < 14 ∨ (13 = 14 ∧ false = true)) ∧ ¬ (18 < 14 ∨ (18 = 14 ∧ false = true)) ∧
    14 < 18
  decide +kernel

/-- Exactly on the eighteenth birthday the ICT reading is not yet met, since the
age must exceed eighteen years. -/
theorem christian_sec60_ict_exact_birthday :
    ¬ christianSec60AgeMet true .male ⟨18, false⟩ ∧ christianSec60AgeMet true .male ⟨18, true⟩ := by
  change ¬ (18 < 18 ∨ (18 = 18 ∧ false = true)) ∧ (18 < 18 ∨ (18 = 18 ∧ true = true))
  decide +kernel

/-- An unwidowed person aged 18, 19 or 20 is a minor under section 3 but needs
no section 19 consent for Part VI certification under the section 60 proviso. -/
theorem christian_minor_but_no_part_vi_consent (age : Nat) (h : 18 ≤ age ∧ age < 21) :
    christianMinor age false ∧ ¬ christianSec60ConsentNeeded age :=
  ⟨⟨h.2, rfl⟩, Nat.not_lt_of_ge h.1⟩

/-- Section 57: absent an appeal, liberty to remarry starts at six months. -/
theorem divorce_remarriage_no_appeal_iff (months : Nat) :
    divorceMayRemarry months .notPresented ↔ 6 ≤ months :=
  Iff.rfl

/-- A pending appeal blocks remarriage however long since the decree. -/
theorem divorce_pending_appeal_blocks (months : Nat) : ¬ divorceMayRemarry months .pending :=
  fun h => h

/-- The Divorce Act copy has no decree-nisi stage: sections 16 and 17 are omitted. -/
theorem divorce_no_nisi_period : divorceNisiPeriodMonths = none :=
  rfl

/-- Desertion under the Divorce Act (two years) and Hindu section 12(1)(a)(ii)
(two years) coincide. -/
theorem divorce_and_hindu_desertion_agree (years : Nat) :
    divorceDesertionPeriodMet years ↔ hinduDesertionGround years :=
  Iff.rfl

/-- Section 3(5): a Pakistani father's daughter of 13 is no longer a minor
child, but a child of another father is until 18 if unmarried. -/
theorem divorce_minor_child_thresholds :
    ¬ divorceMinorChild true .female true 13 ∧ divorceMinorChild true .male true 15 ∧
      divorceMinorChild false .female true 17 ∧ ¬ divorceMinorChild false .female false 12 := by
  change ¬ 13 < 13 ∧ 15 < 16 ∧ (true = true ∧ 17 < 18) ∧ ¬ (false = true ∧ 12 < 18)
  decide +kernel

private theorem mul_le_mul_left_iff (k a b : Nat) (hk : 0 < k) : k * a ≤ k * b ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_mul_le_mul_left h hk, Nat.mul_le_mul_left k⟩

/-- With constant annual income, the Divorce Act cap (one-fifth of the
three-year average) and the Parsi cap (one-fifth of net income) coincide. -/
theorem alimony_caps_agree_for_constant_income (annualAward annualIncome : Nat) :
    divorceAlimonyPendenteLiteWithinCap annualAward (3 * annualIncome) ↔
      parsiAlimonyPendenteLiteWithinCap annualAward annualIncome := by
  change 15 * annualAward ≤ 3 * annualIncome ↔ 5 * annualAward ≤ annualIncome
  have h15 : 15 * annualAward = 3 * (5 * annualAward) := by
    rw [← z_mul_assoc]
  rw [h15]
  exact mul_le_mul_left_iff 3 (5 * annualAward) annualIncome (by decide +kernel)

/-- Parsi desertion (three years) implies the two-year Hindu and Divorce Act
periods, but two years is enough only for the latter two. -/
theorem parsi_desertion_strictest (years : Nat) (h : parsiDesertionGround years) :
    hinduDesertionGround years ∧ divorceDesertionPeriodMet years := by
  have h2 : 2 ≤ years := Nat.le_trans (by decide +kernel) h
  exact ⟨h2, h2⟩

theorem desertion_two_years_not_parsi :
    hinduDesertionGround 2 ∧ divorceDesertionPeriodMet 2 ∧ ¬ parsiDesertionGround 2 := by
  change 2 ≤ 2 ∧ 2 ≤ 2 ∧ ¬ 3 ≤ 2
  decide +kernel

/-- A Parsi imprisonment ground also satisfies the Hindu sentence length. -/
theorem parsi_imprisonment_implies_hindu (sentence served : Nat)
    (h : parsiImprisonmentGround sentence served) : hinduImprisonmentGround sentence :=
  Nat.le_trans (by decide +kernel : 4 ≤ 7) h.1

/-- Sentences of four to six years ground a Hindu wife's petition but never a
Parsi divorce, regardless of time served. -/
theorem imprisonment_gap (sentence served : Nat) (h : 4 ≤ sentence ∧ sentence < 7) :
    hinduImprisonmentGround sentence ∧ ¬ parsiImprisonmentGround sentence served :=
  ⟨h.1, fun hp => Nat.not_le_of_gt h.2 hp.1⟩

/-- A seven-year sentence does not ground a Parsi divorce until a year is served. -/
theorem parsi_imprisonment_needs_year_served :
    ¬ parsiImprisonmentGround 7 0 ∧ parsiImprisonmentGround 7 1 := by
  change ¬ (7 ≤ 7 ∧ 1 ≤ 0) ∧ (7 ≤ 7 ∧ 1 ≤ 1)
  decide +kernel

theorem parsi_absence_seven_years :
    ¬ parsiAbsenceGround 6 false ∧ parsiAbsenceGround 7 false ∧ ¬ parsiAbsenceGround 7 true := by
  change ¬ (7 ≤ 6 ∧ false = false) ∧ (7 ≤ 7 ∧ false = false) ∧ ¬ (7 ≤ 7 ∧ true = false)
  decide +kernel

/-- Every section 32 filing limitation is two or three years; only unsoundness
of mind has three. -/
theorem parsi_filing_limits (g : ParsiTimedGround) :
    2 ≤ parsiFilingLimitYears g ∧ parsiFilingLimitYears g ≤ 3 ∧
      (parsiFilingLimitYears g = 3 ↔ g = .unsoundMind) := by
  cases g <;> decide +kernel

/-- Exact upper-bound anniversary behavior for every section 32 timed ground:
any completed-year count below the limit is timely even with extra days; an
exact 2- or 3-year anniversary (`extraDays = false`) is timely; any extra day
beyond the anniversary (`extraDays = true`) or any strictly greater year count
is barred. -/
theorem parsi_suit_timely_exact_boundaries (g : ParsiTimedGround) :
    parsiSuitTimely g (parsiFilingLimitYears g) false ∧
      ¬ parsiSuitTimely g (parsiFilingLimitYears g) true ∧
      parsiSuitTimely g (parsiFilingLimitYears g - 1) true ∧
      ¬ parsiSuitTimely g (parsiFilingLimitYears g + 1) false ∧
      (∀ y, y < parsiFilingLimitYears g → parsiSuitTimely g y true) ∧
      (∀ y extra, parsiFilingLimitYears g < y → ¬ parsiSuitTimely g y extra) := by
  refine ⟨Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_, fun y hy => Or.inl hy, ?_⟩
  · intro h
    cases h with
    | inl hlt => exact Nat.lt_irrefl _ hlt
    | inr heq => exact Bool.noConfusion heq.2
  · cases g <;> (change _ < _ ∨ (_ = _ ∧ true = false); decide +kernel)
  · intro h
    cases h with
    | inl hlt => exact Nat.not_lt_of_ge (Nat.le_succ _) hlt
    | inr heq => exact Nat.ne_of_gt (Nat.lt_succ_self _) heq.1
  · intro y extra hgt h
    cases h with
    | inl hlt => exact Nat.lt_irrefl _ (Nat.lt_trans hgt hlt)
    | inr heq => exact Nat.lt_irrefl _ (heq.1 ▸ hgt)

/-- Concrete exact-anniversary witnesses for the 3-year (`unsoundMind`) and
2-year (`adulteryEtc`) section 32 provisos: exact anniversaries pass, while
adding extra days past the 2- or 3-year anniversary fails. -/
theorem parsi_suit_timely_anniversary_witnesses :
    parsiSuitTimely .unsoundMind 2 true ∧
      parsiSuitTimely .unsoundMind 3 false ∧
      ¬ parsiSuitTimely .unsoundMind 3 true ∧
      parsiSuitTimely .adulteryEtc 1 true ∧
      parsiSuitTimely .adulteryEtc 2 false ∧
      ¬ parsiSuitTimely .adulteryEtc 2 true := by
  change (2 < 3 ∨ (2 = 3 ∧ true = false)) ∧
    (3 < 3 ∨ (3 = 3 ∧ false = false)) ∧
    ¬ (3 < 3 ∨ (3 = 3 ∧ true = false)) ∧
    (1 < 2 ∨ (1 = 2 ∧ true = false)) ∧
    (2 < 2 ∨ (2 = 2 ∧ false = false)) ∧
    ¬ (2 < 2 ∨ (2 = 2 ∧ true = false))
  decide +kernel

/-- The Parsi consent age under section 3(c) equals the Christian section 3
minority age for an unwidowed person. -/
theorem parsi_consent_age_matches_christian_minor (age : Nat) :
    parsiConsentRequired age ↔ christianMinor age false :=
  ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩

/-- Any party below the section 38 enforcement ages is also below the
section 3(c) consent age. -/
theorem parsi_sec38_bar_implies_consent_age (husband wife : Nat)
    (h : parsiEnforcementSuitBarred husband wife) :
    parsiConsentRequired husband ∨ parsiConsentRequired wife := by
  cases h with
  | inl hh => exact Or.inl (Nat.lt_trans hh (by decide +kernel))
  | inr hw => exact Or.inr (Nat.lt_trans hw (by decide +kernel))

/-- Without an appeal, Parsi parties may remarry at three months, three months
before Divorce Act or Hindu parties. -/
theorem remarriage_without_appeal_three_months :
    parsiMayRemarry 3 .notPresented ∧ ¬ divorceMayRemarry 3 .notPresented ∧
      ¬ hinduMayRemarry 3 true := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · change 3 ≤ 3
    decide +kernel
  · change ¬ 6 ≤ 3
    decide +kernel
  · exact absurd h.2 (by decide +kernel)

/-- Once an appeal is dismissed, Parsi and Divorce Act parties may remarry at
once, while Hindu parties still wait six months from the final decision. -/
theorem remarriage_after_dismissed_appeal :
    parsiMayRemarry 0 .dismissed ∧ divorceMayRemarry 0 .dismissed ∧ ¬ hinduMayRemarry 0 true :=
  ⟨trivial, trivial, fun h => absurd h.2 (by decide +kernel)⟩

/-- Parsi liberty to remarry, with or without an appeal, is never later than
the Divorce Act's. -/
theorem divorce_remarriage_implies_parsi (months : Nat) (s : AppealStatus)
    (h : divorceMayRemarry months s) : parsiMayRemarry months s := by
  cases s with
  | notPresented => exact Nat.le_trans (by decide +kernel : 3 ≤ 6) h
  | pending => exact h
  | dismissed => exact h
  | dissolvedOnAppeal => exact h
  | decreeSetAside => exact h

/-- Under section 2(b) a minor legal heir always creates a factual controversy,
triggering the Succession Facilitation Unit's statutory duty under section 5(b)
to decline assessment. That statutory duty does not itself confer court
jurisdiction while an application remains pending: under section 10, court
jurisdiction stays barred until the Authority actually declines
(`authorityDeclined = false`), and opens once the Authority actually declines
under section 5(b) (`authorityDeclined = true`). After issuance, section 8
separately preserves remedies available under any other applicable law. -/
theorem loa_minor_heir_routes_to_court (objection identity adjudication authorityDeclined : Bool) :
    loaFactualControversy objection identity adjudication true = true ∧
      loaAuthorityMustDecline (loaFactualControversy objection identity adjudication true) ∧
      ¬ loaCourtMayExerciseJurisdiction false ∧
      (authorityDeclined = true → loaCourtMayExerciseJurisdiction authorityDeclined) := by
  cases objection <;> cases identity <;> cases adjudication <;>
    exact ⟨rfl, rfl, fun h => Bool.noConfusion h, fun h => h⟩

/-- Section 6(5): `14` means 14 full days have elapsed since publication of the
public notice; biometric verification cannot be reached before 14 full days have
elapsed nor if an objection or claim is received within that window, and is
reached once 14 full days have elapsed with no objection or claim. -/
theorem loa_biometric_stage_bounds (days : Nat) :
    (days < 14 → ¬ loaBiometricStageReached days false) ∧
      ¬ loaBiometricStageReached days true ∧ loaBiometricStageReached 14 false := by
  refine ⟨fun hd h => Nat.not_le_of_gt hd h.1, fun h => Bool.noConfusion h.2, ?_⟩
  change 14 ≤ 14 ∧ false = false
  decide +kernel

/-- Without an actual decline by the Authority under section 10, no court may
exercise jurisdiction (even while an application with a factual controversy is
still pending). -/
theorem loa_court_barred_until_decline : ¬ loaCourtMayExerciseJurisdiction false :=
  fun h => Bool.noConfusion h

end Statutes.PersonalMarriage
