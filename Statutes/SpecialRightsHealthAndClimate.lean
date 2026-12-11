import Statutes.Source

/-! # Special rights, health, climate, maritime-environment, IP and international-law statutes

Exact statutory thresholds, clocks, compositions and penalty bands from ten federal
instruments, each quoted from the cited official PDF in `src-data/pdfs/`:

1. **Transplantation of Human Organs and Tissues Act, 2010 (VI of 2010)**: living and
   posthumous donors at least 18 (stem cells between siblings have no age limit),
   close-blood-relative list including the spouse, the Evaluation Committee route for a
   non-close blood relative (closed to foreign recipients of Pakistani donors), recognized
   hospital and donor/recipient explanation requirements (ss. 6(4), 7(1)-(2)), Evaluation
   Committees for institutions with at least 25 transplants a year, the 10-seat Monitoring
   Authority, the conjunctive 10 years **and** Rs. 1,000,000 bands (ss. 10, 11) with mandatory
   reporting to PMDC (s. 10(2)), the disjunctive 3 years / Rs. 300,000 residual band (s. 12),
   and cognizance only on a written complaint with 15-day prescribed notice for aggrieved
   persons (s. 14(2)).
2. **Employment of Children Act, 1991 (V of 1991)**: child under 14 completed years,
   adolescent from 14 to under 18, Part III coverage (ss. 6, 9(3)), at most 3 hours of work
   per period and before a 1-hour rest interval (s. 7(2)), the 7-hour spread including rest
   and all waiting time (s. 7(3)), the 7 p.m. to 8 a.m. ban, the weekly holiday, the 30-day
   notice, Schedule thresholds (over 50 volts, 15 kg and above, 2 metres or more), and the
   first-offence, repeat-offence (6 months to 2 years, imprisonment only) and minor bands.
3. **Right to Free and Compulsory Education Act, 2012 (XXIV of 2012)** (Islamabad Capital
   Territory only): ages 5 to 16, the 10% disadvantaged-children neighbourhood admission in
   unaided schools (s. 10(b), not s. 13) and pre-school proviso, proportional free places in
   aided schools, capitation fee (20 times the fee) and screening (Rs. 50,000 / Rs. 100,000)
   fines, registration fines, School Management Committee shares (exact one-third women),
   distinct base and continuing post-conviction fines (s. 16(5)-(6)), and compounding capped at
   50% of the maximum fine.
4. **Pakistan Climate Change Act, 2017 (X of 2017)**: Council appointees (at most 30, at least
   20 non-officials), 3-year term for non-ex-officio members, at least 2 meetings a year, an
   Authority of 5 named offices plus one member per province, 15 years' relevant experience
   with a distinguished service record. The Act fixes **no quorum** for either body and no term
   for Authority members.
5. **Protection of Breast-feeding and Child Nutrition Ordinance, 2002 (XCIII of 2002)**: the
   infant (to 12 months) and young-child (12 months to 2 years) definitions, which overlap at
   exactly 12 months, infant-formula (to 6 months) and follow-up formula (over 6 months up to
   24 months), Board shares, the 180-day label transition, s. 17 bands (fine floor Rs. 50,000)
   and the 30-day High Court appeal with Limitation Act ss. 5 and 12.
6. **Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026
   (XLIX of 2026)**: applies to ships of 500 gross tonnage and above, the new-ship dates (6 and
   30 months), inventory certificate validity (at most 5 years, extension at most 3 months only
   when not in the survey port at expiry, and s. 8(2) cessation conditions), ready-for-recycling
   certificates (s. 8(3)-(5)), quarterly reporting, and the Schedule-I USD/PKR fine ceilings and
   oil-spill notice tiers (tiers 1-3 with 12/24/24-hour triggers).
7. **Registered Layout-Designs of Integrated Circuits Ordinance, 2000 (XLIX of 2000)**:
   protection runs from first commercial exploitation to the end of the tenth calendar year,
   with a 2-year filing window, an ordinary 3-year transfer window (extendable by the Controller
   under s. 18(2)), a fine floor of Rs. 200,000 with no ceiling, and a 2-month appeal from the
   Controller.
8. **Publication of Laws of Pakistan Act, 2016 (XIII of 2016)** (as amended by Act XXIII of
   2022): registration/review/certification gates (ss. 1(4), 3-4) and litho-process ban
   (s. 15(1)), 3-month review from the later of submission and full fee, plus 3 months on
   extension; three 2-month updating duties under s. 15(3A); the 6-seat appellate committee with
   a quorum of half (a fraction counted as one); penalties of Rs. 50,000 / Rs. 100,000 and
   fine-only offences of Rs. 300,000 / Rs. 100,000; and a 15-day appeal.
9. **Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act,
   2011 (XVII of 2011)**: qualifying foreign awards (s. 2(e)) from 14 July 2005 (s. 1(4)), the
   stay application (s. 4(1)) and mandatory referral (s. 4(2)), Art. IV documents (s. 5),
   exhaustive refusal grounds of New York Convention Art. V(1)(a)-(e) and V(2)(a)-(b), and
   Art. VI adjournment/security discretion.
10. **State Immunity Ordinance, 1981 (VI of 1981)**: general immunity, the exceptions in
    ss. 4-12 (including s. 4(4)-(5) intervention/counterclaim limits and s. 10(2) arbitration
    agreement proviso), the 2-month service-to-proceedings clock (s. 13(2)), the 2-month delay
    before the set-aside clock runs (s. 13(5)), and execution only against property in or
    intended for commercial use (never central-bank/monetary-authority property, s. 15(4)) or
    with specific written consent that is more than a mere submission (s. 14(2)-(3)).

Time is kept in the statutory unit (hours, minutes, days, months or years). A clock predicate
compares an elapsed count with the limit; it does not implement a calendar. Every formalized
rule sits directly below its verbatim `StatutoryText`. -/

namespace Statutes.SpecialRightsHealthAndClimate

private def thotPdf : String :=
  "pdfs/administratorbe77783ceab978073f40c8a2ee985043-387e716d9840.pdf"
private def ecaPdf : String :=
  "pdfs/administratorbce84c6cf30cb149d8820a00cd175b08-d3f4fa4d5d11.pdf"
private def rfcePdf : String :=
  "pdfs/administrator16a64f92734a087c34a808294e416e15-99331c85b972.pdf"
private def climatePdf : String :=
  "pdfs/administrator35e25fe56389d477d508cdf8a693e868-0c3d7903709c.pdf"
private def breastPdf : String :=
  "pdfs/administrator76bb3bc870eb85a67d7de975303d9b7f-1ebb66917314.pdf"
private def shipsPdf : String :=
  "pdfs/administrator8bc5ee9c387dacd8cf8e21ae7f5acc05-49e845c66d83.pdf"
private def layoutPdf : String :=
  "pdfs/administrator47ec7e7d3843370d9621a07ae60ed9a4-625609d37819.pdf"
private def publicationPdf : String :=
  "pdfs/administrator2c06120ab1557a3a4d49b5cab1c70811-da65a54c2749.pdf"
private def arbitrationPdf : String :=
  "pdfs/administrator1b1941b93a9c3b995b38b93cdca874fe-eff433e869c8.pdf"
private def immunityPdf : String :=
  "pdfs/administratore76fcf01a8103c67d13c638ef9545317-ea8bd2cd98c9.pdf"

/-! ## Shared clock and punishment machinery -/

/-- An act done `elapsed` units after its trigger is within an inclusive limit of `limit` units. -/
def withinLimit (elapsed limit : Nat) : Bool :=
  decide (elapsed ≤ limit)

/-- The last permitted unit is `limit` itself; `limit + 1` is late. -/
theorem withinLimit_boundary (limit : Nat) :
    withinLimit limit limit = true ∧ withinLimit (limit + 1) limit = false :=
  ⟨decide_eq_true (Nat.le_refl limit),
   decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self limit))⟩

/-- Acting earlier never makes a timely act late. -/
theorem withinLimit_earlier {e₁ e₂ limit : Nat} (hle : e₁ ≤ e₂)
    (h : withinLimit e₂ limit = true) : withinLimit e₁ limit = true :=
  decide_eq_true (Nat.le_trans hle (of_decide_eq_true h))

/-- How a section combines imprisonment and fine.
* `both`: "imprisonment ... and with fine"; both must be imposed.
* `eitherOrBoth`: "imprisonment ... or with fine ... or with both".
* `fineOnly` and `imprisonmentOnly`: the section names one punishment only. -/
inductive Combination where
  | both
  | eitherOrBoth
  | fineOnly
  | imprisonmentOnly
  deriving DecidableEq, Repr

/-- A statutory punishment band. Terms are in months; fines in the currency unit of the
section. `maxFine = none` means the section sets no fine ceiling. A ceiling of "may extend to"
has floor `0`, but an imposed term or fine must still be positive. -/
structure Punishment where
  minTermMonths : Nat
  maxTermMonths : Nat
  minFine : Nat
  maxFine : Option Nat
  combination : Combination
  deriving DecidableEq, Repr

def termInBand (p : Punishment) (termMonths : Nat) : Bool :=
  decide (0 < termMonths) && decide (p.minTermMonths ≤ termMonths) &&
    decide (termMonths ≤ p.maxTermMonths)

def fineInBand (p : Punishment) (fine : Nat) : Bool :=
  decide (0 < fine) && decide (p.minFine ≤ fine) &&
    (match p.maxFine with
     | some m => decide (fine ≤ m)
     | none => true)

/-- A sentence of `termMonths` months and a fine of `fine` (either may be `0` = not imposed)
is lawful under the band. -/
def lawfulSentence (p : Punishment) (termMonths fine : Nat) : Bool :=
  match p.combination with
  | .both => termInBand p termMonths && fineInBand p fine
  | .eitherOrBoth =>
      (termInBand p termMonths || termMonths == 0) && (fineInBand p fine || fine == 0) &&
        !(termMonths == 0 && fine == 0)
  | .fineOnly => termMonths == 0 && fineInBand p fine
  | .imprisonmentOnly => termInBand p termMonths && fine == 0

/-- No band ever permits imposing nothing. -/
theorem lawfulSentence_nothing (p : Punishment) : lawfulSentence p 0 0 = false := by
  unfold lawfulSentence termInBand fineInBand
  cases p.combination <;> rfl

/-- Under a conjunctive (`both`) band, a fine without imprisonment is unlawful. -/
theorem lawfulSentence_both_needs_term (p : Punishment) (h : p.combination = .both)
    (fine : Nat) : lawfulSentence p 0 fine = false := by
  unfold lawfulSentence
  rw [h]
  rfl

/-- Under a conjunctive (`both`) band, imprisonment without a fine is unlawful. -/
theorem lawfulSentence_both_needs_fine (p : Punishment) (h : p.combination = .both)
    (termMonths : Nat) : lawfulSentence p termMonths 0 = false := by
  unfold lawfulSentence
  rw [h]
  unfold fineInBand
  cases termInBand p termMonths <;> rfl

/-- Under an imprisonment-only band, a fine-only sentence is unlawful. -/
theorem lawfulSentence_imprisonmentOnly_needs_term (p : Punishment)
    (h : p.combination = .imprisonmentOnly) (fine : Nat) : lawfulSentence p 0 fine = false := by
  unfold lawfulSentence
  rw [h]
  rfl

/-- Under a fine-only band, any imprisonment is unlawful. -/
theorem lawfulSentence_fineOnly_no_term (p : Punishment) (h : p.combination = .fineOnly)
    (termMonths fine : Nat) (ht : 0 < termMonths) :
    lawfulSentence p termMonths fine = false := by
  unfold lawfulSentence
  rw [h]
  cases termMonths with
  | zero => exact absurd ht (Nat.lt_irrefl 0)
  | succ n => rfl

/-! ## 1. Transplantation of Human Organs and Tissues Act, 2010 -/

def thotLivingDonorText : StatutoryText :=
  { act := "Transplantation of Human Organs and Tissues Act, 2010"
    citation := "Section 3(1)-(2)"
    pdfFile := thotPdf
    pdfPage := 3
    verbatim := "a living donor who is not less than eighteen years of age, may during his lifetime voluntarily donate any organ or tissue of his body to any other living person genetically and legally related, who is a close blood relative | In the case of regenerative tissue, i.e. stem cells, there is no restriction of age between siblings. | means parent, son, daughter, sister, brother and includes spouse: | Provided that transplantation shall be voluntary, genuinely motivated and without any duress or coercion. | In case of non-availability of a donor as explained under sub-section (1), the Evaluation Committee may allow donation by a non-close blood relative, after satisfying itself that such donation is voluntary." }

def thotForeignRecipientText : StatutoryText :=
  { act := "Transplantation of Human Organs and Tissues Act, 2010"
    citation := "Sections 6(4), 7(1)-(2)"
    pdfFile := thotPdf
    pdfPage := 5
    verbatim := "No hospital or medical institution shall carry out transplantation of human organs and tissues unless it is recognized as provided in sub-section (3). | No transplantation of a human organ and tissue from a donor other than defined in sub-section (1) of section 3 shall be carried out without prior permission of the appropriate Evaluation Committee and only at such medical institutions and hospitals which have been notified under sub-section (3) of section (6), provided that such donation by Pakistani citizens shall not be permissible to citizens of other countries. | no transplantation team of a recognized medical institution or hospital shall undertake the removal or transplantation of any human organ or tissue from a living donor unless they have explained the effects, complications and hazards connected with the removal of organ or tissue for transplantation to the donor and its outcome in the recipient respectively in such manner as may be prescribed." }

/-- The donor's relation to the recipient. `nonCloseBloodRelative` is the s. 3(2) class. -/
inductive DonorRelation where
  | parent | son | daughter | sister | brother | spouse | nonCloseBloodRelative
  deriving DecidableEq, Repr

def DonorRelation.isClose : DonorRelation → Bool
  | .nonCloseBloodRelative => false
  | _ => true

def DonorRelation.isSibling : DonorRelation → Bool
  | .sister | .brother => true
  | _ => false

inductive DonatedMaterial where
  | organOrTissue
  | regenerativeStemCells
  deriving DecidableEq, Repr

structure LivingDonation where
  donorAgeYears : Nat
  relation : DonorRelation
  material : DonatedMaterial
  /-- Voluntary, genuinely motivated and without duress or coercion (s. 3(1) proviso). -/
  voluntary : Bool
  /-- Transplantation carried out at a medical institution or hospital recognized and notified
  under s. 6(3) (required by ss. 6(4), 7(1)). -/
  recognizedOrNotifiedInstitution : Bool
  /-- Transplantation team has explained the effects, complications and hazards to the donor and
  the outcome in the recipient in the prescribed manner (s. 7(2)). -/
  risksAndOutcomeExplained : Bool
  /-- A close-blood-relative donor is available (s. 3(2) applies only when none is). -/
  closeDonorAvailable : Bool
  /-- Prior Evaluation Committee permission (ss. 3(2), 7(1)). -/
  committeeAllows : Bool
  /-- A Pakistani donor giving to a citizen of another country (s. 7(1) proviso). -/
  pakistaniToForeigner : Bool
  deriving DecidableEq, Repr

/-- The 18-year floor, lifted only for stem cells between siblings. The Act states the floor
for the s. 3(1) donor; this model keeps it for the s. 3(2) substitute donor, who replaces the
s. 3(1) donor only as to relationship. -/
def thotDonorAgeOk (d : LivingDonation) : Bool :=
  decide (18 ≤ d.donorAgeYears) ||
    (d.material == .regenerativeStemCells && d.relation.isSibling)

/-- Living-donor transplantation gate under ss. 3(1)-(2), 6(4) and 7(1)-(2): checks voluntary
consent, donor age eligibility, recognized/notified institution (ss. 6(4), 7(1)), prescribed
donor-risk and recipient-outcome explanation (s. 7(2)), and the close-relative or approved
non-close-relative route. Note: s. 6(1) additionally requires recognized professionals and s. 9
restricts removal to therapeutic purposes. -/
def thotLivingDonationPermitted (d : LivingDonation) : Bool :=
  d.voluntary && thotDonorAgeOk d &&
    d.recognizedOrNotifiedInstitution && d.risksAndOutcomeExplained &&
    (d.relation.isClose ||
      (!d.closeDonorAvailable && d.committeeAllows && !d.pakistaniToForeigner))

def thotExampleDonation (age : Nat) (r : DonorRelation) (m : DonatedMaterial) : LivingDonation :=
  { donorAgeYears := age, relation := r, material := m, voluntary := true,
    recognizedOrNotifiedInstitution := true, risksAndOutcomeExplained := true,
    closeDonorAvailable := false, committeeAllows := true, pakistaniToForeigner := false }

theorem thot_living_age_boundary :
    thotLivingDonationPermitted (thotExampleDonation 18 .son .organOrTissue) = true ∧
    thotLivingDonationPermitted (thotExampleDonation 17 .son .organOrTissue) = false := by
  decide +kernel

/-- Stem cells between siblings: no age restriction; between parent and child the floor stays. -/
theorem thot_stem_cell_sibling_exception :
    thotLivingDonationPermitted (thotExampleDonation 9 .brother .regenerativeStemCells) = true ∧
    thotLivingDonationPermitted (thotExampleDonation 9 .son .regenerativeStemCells) = false := by
  decide +kernel

theorem thot_spouse_is_close : DonorRelation.isClose .spouse = true := rfl

/-- Involuntary donation is never permitted. -/
theorem thot_involuntary_rejected (d : LivingDonation) (h : d.voluntary = false) :
    thotLivingDonationPermitted d = false := by
  unfold thotLivingDonationPermitted
  rw [h]
  rfl

/-- Sections 6(4) and 7(1)-(2): an unrecognized hospital or omitted donor/recipient explanation
always bars living-donor transplantation, even for an adult close blood relative. -/
theorem thot_institution_and_explanation_required (d : LivingDonation) :
    (d.recognizedOrNotifiedInstitution = false → thotLivingDonationPermitted d = false) ∧
    (d.risksAndOutcomeExplained = false → thotLivingDonationPermitted d = false) := by
  constructor
  · intro h
    unfold thotLivingDonationPermitted
    rw [h]
    cases d.voluntary <;> cases thotDonorAgeOk d <;> rfl
  · intro h
    unfold thotLivingDonationPermitted
    rw [h]
    cases d.voluntary <;> cases thotDonorAgeOk d <;> cases d.recognizedOrNotifiedInstitution <;> rfl

/-- The non-close route is closed while a close donor is available, and closed to foreign
recipients of Pakistani donors. -/
theorem thot_nonclose_route_limits :
    thotLivingDonationPermitted
      { thotExampleDonation 30 .nonCloseBloodRelative .organOrTissue with
        closeDonorAvailable := true } = false ∧
    thotLivingDonationPermitted
      { thotExampleDonation 30 .nonCloseBloodRelative .organOrTissue with
        pakistaniToForeigner := true } = false ∧
    thotLivingDonationPermitted
      { thotExampleDonation 30 .nonCloseBloodRelative .organOrTissue with
        committeeAllows := false } = false ∧
    thotLivingDonationPermitted (thotExampleDonation 30 .nonCloseBloodRelative .organOrTissue)
      = true := by
  decide +kernel

def thotPosthumousText : StatutoryText :=
  { act := "Transplantation of Human Organs and Tissues Act, 2010"
    citation := "Section 4(1), (3)"
    pdfFile := thotPdf
    pdfPage := 3
    verbatim := "Any person who is not less than eighteen years of age may before his death, in writing duly signed and verified by the respective Evaluation Committee, donate any of his organ or tissue for transplantation | after an intense search for their relatives within twenty-four hours. | may be revoked at any time during the lifetime of the donor in the presence of two witnesses." }

def thotPosthumousDonorAgeOk (ageYears : Nat) : Bool := decide (18 ≤ ageYears)

/-- Revocation during the donor's lifetime in the presence of two witnesses. -/
def thotRevocationValid (donorAlive : Bool) (witnesses : Nat) : Bool :=
  donorAlive && decide (2 ≤ witnesses)

/-- Hours of the relatives search for unclaimed brain-dead patients (s. 4(1)). -/
def thotUnclaimedSearchHours : Nat := 24

theorem thot_posthumous_boundaries :
    thotPosthumousDonorAgeOk 18 = true ∧ thotPosthumousDonorAgeOk 17 = false ∧
    thotRevocationValid true 2 = true ∧ thotRevocationValid true 1 = false ∧
    thotRevocationValid false 5 = false := by
  decide +kernel

def thotEvaluationCommitteeText : StatutoryText :=
  { act := "Transplantation of Human Organs and Tissues Act, 2010"
    citation := "Section 5(1)"
    pdfFile := thotPdf
    pdfPage := 4
    verbatim := "which shall consist of a surgical specialist, a medical specialist, a transplant specialist, a nephrologist, and a neurophysician and an intensivist where available and two local notables having a good record of social service. | The Evaluation Committee shall be established for every medical institution and hospital where at least twenty-five transplants are being carried out annually." }

def thotCommitteeMandatory (annualTransplants : Nat) : Bool := decide (25 ≤ annualTransplants)

/-- Five named specialists, the intensivist where available, and two local notables. -/
def thotCommitteeSize (intensivistAvailable : Bool) : Nat :=
  5 + (if intensivistAvailable then 1 else 0) + 2

theorem thot_committee_facts :
    thotCommitteeMandatory 25 = true ∧ thotCommitteeMandatory 24 = false ∧
    thotCommitteeSize true = 8 ∧ thotCommitteeSize false = 7 := by
  decide +kernel

def thotMonitoringAuthorityText : StatutoryText :=
  { act := "Transplantation of Human Organs and Tissues Act, 2010"
    citation := "Section 8(1)"
    pdfFile := thotPdf
    pdfPage := 5
    verbatim := "(i) Minister for Health Chairman | (ii) Secretary Ministry of Health Member/ Secretary | (iii) Surgeon General, Pakistan Army Member | (iv) President, Transplantation Society of Pakistan Member | (v) Executive Director, Pakistan Medical Research Council Member | (vi) President, Ophthalmological Society of Pakistan Member | (vii) President, Pakistan Medical Association of Pakistan Member | (viii) President, Pakistan Society of Gastroenterology Member | (ix) Surgical Transplant Specialist Member | (x) Any other outstanding Medical Specialist whom Member" }

inductive AuthorityRole where
  | chairman | memberSecretary | member
  deriving DecidableEq, Repr

/-- The roles of entries (i) to (x), in order. -/
def thotMonitoringAuthority : List AuthorityRole :=
  [.chairman, .memberSecretary, .member, .member, .member, .member, .member, .member,
   .member, .member]

theorem thot_monitoring_authority_size :
    thotMonitoringAuthority.length = 10 ∧
    (thotMonitoringAuthority.filter (· == .chairman)).length = 1 := by
  decide +kernel

def thotUnauthorisedRemovalText : StatutoryText :=
  { act := "Transplantation of Human Organs and Tissues Act, 2010"
    citation := "Section 10(1)-(2)"
    pdfFile := thotPdf
    pdfPage := 6
    verbatim := "in the removal of any human organ without authority, shall be punished with imprisonment for a term which may extend to ten years and with fine which may extend to one million rupees. | his name shall also be reported to the Pakistan Medical and Dental Council for appropriate action including removal of his name from the register of the Council for a period of three years for the first offence and permanently for subsequent offence." }

/-- Section 10(1): imprisonment up to 10 years **and** fine up to Rs. 1,000,000. -/
def thotS10 : Punishment :=
  { minTermMonths := 0, maxTermMonths := 120, minFine := 0, maxFine := some 1000000,
    combination := .both }

/-- Section 10(2): PMDC's statutory deregistration duration scale (`some 3` years for a first
offence, `none` = permanent for a subsequent offence) upon mandatory reporting of a convicted
registered medical practitioner to the Pakistan Medical and Dental Council for appropriate
action (not automatic deregistration by the criminal court). -/
def thotDeregistrationYears (priorConvictions : Nat) : Option Nat :=
  if priorConvictions = 0 then some 3 else none

def thotCommercialDealingText : StatutoryText :=
  { act := "Transplantation of Human Organs and Tissues Act, 2010"
    citation := "Section 11"
    pdfFile := thotPdf
    pdfPage := 7
    verbatim := "(c) offers to supply any human organ for payment; or | shall be punished with imprisonment for a term which may extend to ten years and with fine which may extend to one million rupees." }

/-- Section 11: the same conjunctive 10 years / Rs. 1,000,000 band. -/
def thotS11 : Punishment := thotS10

theorem thot_organ_trafficking_band :
    lawfulSentence thotS11 120 1000000 = true ∧
    lawfulSentence thotS11 121 1000000 = false ∧
    lawfulSentence thotS11 120 1000001 = false ∧
    lawfulSentence thotS11 120 0 = false ∧
    lawfulSentence thotS11 0 1000000 = false := by
  decide +kernel

theorem thot_deregistration :
    thotDeregistrationYears 0 = some 3 ∧ thotDeregistrationYears 1 = none := by
  decide +kernel

def thotResidualOffenceText : StatutoryText :=
  { act := "Transplantation of Human Organs and Tissues Act, 2010"
    citation := "Section 12"
    pdfFile := thotPdf
    pdfPage := 7
    verbatim := "shall be punished with imprisonment for a term which may extend to three years or with fine which may extend to three hundred thousand rupees or with both." }

def thotS12 : Punishment :=
  { minTermMonths := 0, maxTermMonths := 36, minFine := 0, maxFine := some 300000,
    combination := .eitherOrBoth }

theorem thot_residual_band :
    lawfulSentence thotS12 0 300000 = true ∧ lawfulSentence thotS12 36 0 = true ∧
    lawfulSentence thotS12 36 300000 = true ∧ lawfulSentence thotS12 37 0 = false ∧
    lawfulSentence thotS12 0 300001 = false := by
  decide +kernel

def thotCognizanceText : StatutoryText :=
  { act := "Transplantation of Human Organs and Tissues Act, 2010"
    citation := "Section 14(2), (4)"
    pdfFile := thotPdf
    pdfPage := 8
    verbatim := "No Court shall take cognizance of an offence under this Act except on a complaint in writing made by | (a) the Monitoring Authority or its Secretary; or | (b) an aggrieved person who has given notice of not less than fifteen days, in such manner as may be prescribed, to the Monitoring Authority, of the alleged offence and of his intention to lodge a complaint. | the offences punishable under this Act shall be non-bailable." }

/-- Section 14(2): a court may take cognizance only on a **complaint in writing** made by
either (a) the Monitoring Authority or its Secretary, or (b) an aggrieved person who has given
at least 15 days' notice to the Monitoring Authority in the prescribed manner of the alleged
offence and of his intention to lodge a complaint. -/
def thotCognizable (complaintInWriting byAuthority aggrievedPrescribedNotice : Bool)
    (daysSinceAggrievedNotice : Option Nat) : Bool :=
  complaintInWriting &&
    (byAuthority ||
      (aggrievedPrescribedNotice &&
        match daysSinceAggrievedNotice with
        | some d => decide (15 ≤ d)
        | none => false))

theorem thot_cognizance_notice_boundary :
    thotCognizable true false true (some 15) = true ∧
    thotCognizable true false true (some 14) = false ∧
    thotCognizable true false false (some 20) = false ∧
    thotCognizable true false true none = false ∧
    thotCognizable true true false none = true ∧
    thotCognizable false true false none = false := by
  decide +kernel

/-- Without a complaint in writing, no court may take cognizance under s. 14(2). -/
theorem thot_oral_complaint_barred (byAuth presc : Bool) (days : Option Nat) :
    thotCognizable false byAuth presc days = false := rfl

/-! ## 2. Employment of Children Act, 1991 -/

def ecaAgeText : StatutoryText :=
  { act := "Employment of Children Act, 1991"
    citation := "Section 2(i), (iii)"
    pdfFile := ecaPdf
    pdfPage := 3
    verbatim := "means a person who has completed his fourteenth but has not completed his eighteenth year | means a person who has not completed his fourteenth year of age" }

inductive EcaAgeClass where
  | child | adolescent | adult
  deriving DecidableEq, Repr

/-- Classification by completed years of age. -/
def ecaAgeClass (completedYears : Nat) : EcaAgeClass :=
  if completedYears < 14 then .child
  else if completedYears < 18 then .adolescent
  else .adult

theorem eca_age_boundaries :
    ecaAgeClass 13 = .child ∧ ecaAgeClass 14 = .adolescent ∧
    ecaAgeClass 17 = .adolescent ∧ ecaAgeClass 18 = .adult := by
  decide +kernel

def ecaProhibitionText : StatutoryText :=
  { act := "Employment of Children Act, 1991"
    citation := "Sections 3, 4"
    pdfFile := ecaPdf
    pdfPage := 4
    verbatim := "No child shall be employed or permitted to work in any of the occupations set forth in Part I of the Schedule or in any workshop wherein any of the processes set forth in Part II of that Schedule is carried on: | Provided that nothing in this section shall apply to any establishment wherein such process is carried on by the occupier with the help of his family or to any school established, assisted or recognized by Government. | the Schedule shall be deemed to have been amended accordingly three months after the date of the notification." }

/-- Section 3 is breached by employing a child in a Schedule occupation or process, outside the
family and Government-school proviso. -/
def ecaS3Breach (completedYears : Nat) (scheduled familyOrGovtSchool : Bool) : Bool :=
  ecaAgeClass completedYears == .child && scheduled && !familyOrGovtSchool

/-- A Schedule addition takes effect 3 months after its notification. -/
def ecaScheduleAmendmentInForce (monthsSinceNotification : Nat) : Bool :=
  decide (3 ≤ monthsSinceNotification)

theorem eca_s3_scope :
    ecaS3Breach 13 true false = true ∧ ecaS3Breach 14 true false = false ∧
    ecaS3Breach 13 true true = false ∧
    ecaScheduleAmendmentInForce 3 = true ∧ ecaScheduleAmendmentInForce 2 = false := by
  decide +kernel

def ecaScheduleThresholdsText : StatutoryText :=
  { act := "Employment of Children Act, 1991"
    citation := "Schedule, Part II, item (3)"
    pdfFile := ecaPdf
    pdfPage := 10
    verbatim := "(3) Work with live electrical wires over 50 volts." }

def ecaLiveWireProcess (volts : Nat) : Bool := decide (50 < volts)

def ecaScheduleWeightHeightText : StatutoryText :=
  { act := "Employment of Children Act, 1991"
    citation := "Schedule, Part II, items (16), (18)"
    pdfFile := ecaPdf
    pdfPage := 11
    verbatim := "(16) Lifting and carrying of heavy weight (15 Kg and above) specially in transport industry. | (18) Working two meters or more above the floor." }

def ecaHeavyWeightProcess (kg : Nat) : Bool := decide (15 ≤ kg)

def ecaHeightProcess (centimetres : Nat) : Bool := decide (200 ≤ centimetres)

theorem eca_schedule_boundaries :
    ecaLiveWireProcess 50 = false ∧ ecaLiveWireProcess 51 = true ∧
    ecaHeavyWeightProcess 15 = true ∧ ecaHeavyWeightProcess 14 = false ∧
    ecaHeightProcess 200 = true ∧ ecaHeightProcess 199 = false := by
  decide +kernel

def ecaCommitteeText : StatutoryText :=
  { act := "Employment of Children Act, 1991"
    citation := "Section 5(2)"
    pdfFile := ecaPdf
    pdfPage := 5
    verbatim := "The Committee shall consist of a Chairman and 10 other experts of high moral standing and recognized competence." }

def ecaCommitteeSize : Nat := 1 + 10

def ecaHoursText : StatutoryText :=
  { act := "Employment of Children Act, 1991"
    citation := "Sections 6, 7(2)-(6)"
    pdfFile := ecaPdf
    pdfPage := 5
    verbatim := "The provisions of this Part shall apply to an establishment or a class of establishments in which none of the occupations or processes referred to in section 3 is carried on. | The period of work on each day shall be so fixed that no period shall exceed three hours and that no child shall work for more than three hours before he has an interval of at least one hour for rest. | The period of work of a child shall be so arranged that inclusive of the interval for rest, under sub-section (2), it shall not exceed seven hours, including the time spent in waiting for work on any day. | No child shall be permitted or required to work between 7.00 p.m. to 8.00 a.m. | No child shall be required or permitted to work overtime. | No child shall be required or permitted to work in any establishment on any day on which he has already been working in another establishment." }

def ecaPartIIIExemptionText : StatutoryText :=
  { act := "Employment of Children Act, 1991"
    citation := "Section 9(2)-(3)"
    pdfFile := ecaPdf
    pdfPage := 6
    verbatim := "within a period of thirty days from the date of such employment, send to the Inspector | Nothing in sections 7, 8 and 9 shall apply to any establishment wherein any process is carried on by the occupier with the aid of his family or to any school established, assisted or recognized by Government." }

/-- Part III (ss. 7-9) applies to establishments where none of the s. 3 occupations/processes is
carried on (s. 6), excluding family establishments and Government-established, assisted or
recognized schools (s. 9(3)). -/
def ecaPartIIICovered (hasSection3Process familyOrGovtSchool : Bool) : Bool :=
  !hasSection3Process && !familyOrGovtSchool

/-- A period of work, in minutes after midnight (a "day" begins at midnight, s. 2(iv)). -/
structure WorkPeriod where
  startMin : Nat
  stopMin : Nat
  deriving DecidableEq, Repr

def WorkPeriod.ok (p : WorkPeriod) : Bool :=
  decide (p.startMin < p.stopMin) && decide (p.stopMin - p.startMin ≤ 180)

/-- Helper tracking the previous period's end minute and cumulative work minutes since the last
rest interval of at least 1 hour (60 minutes) under s. 7(2). -/
def ecaPeriodsOkFrom (prevStop workedSinceRest : Nat) : List WorkPeriod → Bool
  | [] => true
  | q :: rest =>
      q.ok && decide (prevStop ≤ q.startMin) &&
        let dur := q.stopMin - q.startMin
        let nextWorked := if prevStop + 60 ≤ q.startMin then dur else workedSinceRest + dur
        decide (nextWorked ≤ 180) && ecaPeriodsOkFrom q.stopMin nextWorked rest

/-- Section 7(2): each work period is positive and at most 3 hours (180 min), periods are
chronological and non-overlapping, and cumulative work before an interval of at least 1 hour
(60 min) for rest never exceeds 3 hours (180 min). Two 1-hour blocks separated by 30 minutes
(2 hours total ≤ 3 hours) are therefore lawful, while two 2-hour blocks separated by 30 minutes
(4 hours > 3 hours without a 1-hour rest) are unlawful. -/
def ecaPeriodsOk : List WorkPeriod → Bool
  | [] => true
  | p :: rest => p.ok && ecaPeriodsOkFrom p.stopMin (p.stopMin - p.startMin) rest

def ecaLastStop : List WorkPeriod → Nat
  | [] => 0
  | [p] => p.stopMin
  | _ :: q :: rest => ecaLastStop (q :: rest)

/-- Section 7(3): spread from first start to last stop (which includes intermediate rest and
waiting intervals) plus any time spent waiting for work before the first period or after the
last period must not exceed 7 hours (420 minutes). -/
def ecaSpreadOk (ps : List WorkPeriod) (waitingMinutesBeforeOrAfter : Nat) : Bool :=
  match ps with
  | [] => decide (waitingMinutesBeforeOrAfter ≤ 420)
  | p :: rest =>
      decide ((ecaLastStop (p :: rest) - p.startMin) + waitingMinutesBeforeOrAfter ≤ 420)

/-- Work only from 8.00 a.m. (minute 480) to 7.00 p.m. (minute 1140). -/
def ecaDaytimeOk (ps : List WorkPeriod) : Bool :=
  ps.all (fun p => decide (480 ≤ p.startMin) && decide (p.stopMin ≤ 1140))

structure ChildWorkDay where
  periods : List WorkPeriod
  /-- Minutes spent waiting for work before the first period or after the last period (s. 7(3);
  waiting/rest between periods is already inside `lastStop - firstStart`). -/
  waitingMinutesBeforeOrAfter : Nat
  overtime : Bool
  alreadyWorkedElsewhere : Bool
  deriving DecidableEq, Repr

/-- Section 7(2)-(6) for a child working in a Part III covered establishment (`ecaPartIIICovered`;
s. 3 establishments are separately prohibited for children, and family establishments and
Government-established/assisted/recognized schools are exempt under s. 9(3); s. 7(1) leaves
additional hour limits to the rules). -/
def ecaChildDayLawful (d : ChildWorkDay) : Bool :=
  ecaPeriodsOk d.periods && ecaSpreadOk d.periods d.waitingMinutesBeforeOrAfter &&
    ecaDaytimeOk d.periods && !d.overtime && !d.alreadyWorkedElsewhere

def ecaDay (ps : List WorkPeriod) (waitingMinutesBeforeOrAfter : Nat := 0) : ChildWorkDay :=
  { periods := ps, waitingMinutesBeforeOrAfter := waitingMinutesBeforeOrAfter,
    overtime := false, alreadyWorkedElsewhere := false }

/-- 8-11 a.m. and 12-3 p.m.: a 7-hour spread with a 1-hour rest is lawful. -/
theorem eca_seven_hour_spread_lawful :
    ecaChildDayLawful (ecaDay [⟨480, 660⟩, ⟨720, 900⟩]) = true := by
  decide +kernel

theorem eca_hours_boundaries :
    ecaChildDayLawful (ecaDay [⟨480, 661⟩]) = false ∧
    ecaChildDayLawful (ecaDay [⟨480, 660⟩, ⟨719, 840⟩]) = false ∧
    ecaChildDayLawful (ecaDay [⟨480, 540⟩, ⟨570, 630⟩]) = true ∧
    ecaChildDayLawful (ecaDay [⟨480, 600⟩, ⟨630, 750⟩]) = false ∧
    ecaChildDayLawful (ecaDay [⟨480, 600⟩, ⟨550, 620⟩]) = false ∧
    ecaChildDayLawful (ecaDay [⟨480, 660⟩, ⟨720, 901⟩]) = false ∧
    ecaChildDayLawful (ecaDay [⟨480, 660⟩, ⟨720, 900⟩] 1) = false ∧
    ecaChildDayLawful (ecaDay [⟨480, 600⟩, ⟨660, 780⟩] 120) = true ∧
    ecaChildDayLawful (ecaDay [⟨480, 600⟩, ⟨660, 780⟩] 121) = false ∧
    ecaChildDayLawful (ecaDay [⟨479, 600⟩]) = false ∧
    ecaChildDayLawful (ecaDay [⟨1000, 1140⟩]) = true ∧
    ecaChildDayLawful (ecaDay [⟨1000, 1141⟩]) = false ∧
    ecaPartIIICovered false false = true ∧
    ecaPartIIICovered true false = false ∧
    ecaPartIIICovered false true = false := by
  decide +kernel

theorem eca_overtime_and_second_establishment :
    ecaChildDayLawful { ecaDay [⟨480, 600⟩] with overtime := true } = false ∧
    ecaChildDayLawful { ecaDay [⟨480, 600⟩] with alreadyWorkedElsewhere := true } = false := by
  decide +kernel

def ecaHolidayNoticeText : StatutoryText :=
  { act := "Employment of Children Act, 1991"
    citation := "Sections 8, 9(1)"
    pdfFile := ecaPdf
    pdfPage := 5
    verbatim := "Every child employed in an establishment shall be allowed in each week, a holiday of one whole day | the day so specified shall not be altered by the occupier more than once in three months. | shall, within a period of thirty days from such commencement, send to the Inspector" }

/-- Weekly holiday: one whole day in each week. -/
def ecaWeeklyHolidayOk (wholeHolidayDaysInWeek : Nat) : Bool := decide (1 ≤ wholeHolidayDaysInWeek)

/-- Altering the specified day is allowed only if no alteration occurred in the preceding three
months (counted in whole months). -/
def ecaHolidayAlterationAllowed (monthsSincePreviousAlteration : Option Nat) : Bool :=
  match monthsSincePreviousAlteration with
  | none => true
  | some m => decide (3 ≤ m)

def ecaNoticeTimely (daysSinceEmployment : Nat) : Bool := withinLimit daysSinceEmployment 30

theorem eca_holiday_and_notice :
    ecaWeeklyHolidayOk 0 = false ∧ ecaWeeklyHolidayOk 1 = true ∧
    ecaHolidayAlterationAllowed (some 2) = false ∧ ecaHolidayAlterationAllowed (some 3) = true ∧
    ecaNoticeTimely 30 = true ∧ ecaNoticeTimely 31 = false := by
  decide +kernel

def ecaFirstOffenceText : StatutoryText :=
  { act := "Employment of Children Act, 1991"
    citation := "Section 14(1)"
    pdfFile := ecaPdf
    pdfPage := 7
    verbatim := "Whoever employs any child or permits any child to work in contravention of the provisions of section 3 shall be punishable with imprisonment for a term which may extend to one year or with fine which may extend to twenty thousand rupees or with both." }

def ecaS14First : Punishment :=
  { minTermMonths := 0, maxTermMonths := 12, minFine := 0, maxFine := some 20000,
    combination := .eitherOrBoth }

def ecaRepeatAndMinorText : StatutoryText :=
  { act := "Employment of Children Act, 1991"
    citation := "Section 14(2)-(3)"
    pdfFile := ecaPdf
    pdfPage := 8
    verbatim := "Whoever, having been convicted of an offence under section 3, comments a like offence afterwards, he shall be punishable with imprisonment for a term which shall not be less than six months but which may extend to two years. | shall be punishable with simple imprisonment which may extend to one month or with fine which may extend to ten thousand rupees or with both." }

/-- Section 14(2) ("comments" [sic]): 6 months to 2 years, imprisonment only. -/
def ecaS14Repeat : Punishment :=
  { minTermMonths := 6, maxTermMonths := 24, minFine := 0, maxFine := some 0,
    combination := .imprisonmentOnly }

/-- Section 14(3): simple imprisonment up to 1 month or fine up to Rs. 10,000 or both. -/
def ecaS14Minor : Punishment :=
  { minTermMonths := 0, maxTermMonths := 1, minFine := 0, maxFine := some 10000,
    combination := .eitherOrBoth }

/-- Section 3 offence band selected by prior s. 3 convictions. -/
def ecaS3Band (priorS3Convictions : Nat) : Punishment :=
  if priorS3Convictions = 0 then ecaS14First else ecaS14Repeat

theorem eca_penalty_bands :
    lawfulSentence (ecaS3Band 0) 0 20000 = true ∧
    lawfulSentence (ecaS3Band 0) 12 20000 = true ∧
    lawfulSentence (ecaS3Band 0) 13 0 = false ∧
    lawfulSentence (ecaS3Band 1) 0 20000 = false ∧
    lawfulSentence (ecaS3Band 1) 5 0 = false ∧
    lawfulSentence (ecaS3Band 1) 6 0 = true ∧
    lawfulSentence (ecaS3Band 1) 24 0 = true ∧
    lawfulSentence (ecaS3Band 1) 25 0 = false ∧
    lawfulSentence ecaS14Minor 1 10000 = true ∧
    lawfulSentence ecaS14Minor 2 0 = false := by
  decide +kernel

/-- A repeat s. 3 offender cannot be let off with a fine alone. -/
theorem eca_repeat_no_fine_only (fine : Nat) : lawfulSentence (ecaS3Band 1) 0 fine = false :=
  lawfulSentence_imprisonmentOnly_needs_term ecaS14Repeat rfl fine

/-! ## 3. Right to Free and Compulsory Education Act, 2012 (Islamabad Capital Territory) -/

private theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

def rfceAgeText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Long title; sections 1(2), 2(c)"
    pdfFile := rfcePdf
    pdfPage := 3
    verbatim := "An Act to provide for free and compulsory education to all children of the age of five to sixteen years | (2) It shall extend to the Islamabad Capital Territory. | means a child including a child with special education needs, male or female, of the age of five to sixteen years of age" }

/-- "Five to sixteen years", read inclusively in completed years. -/
def rfceChild (ageYears : Nat) : Bool := decide (5 ≤ ageYears) && decide (ageYears ≤ 16)

theorem rfce_age_band :
    rfceChild 4 = false ∧ rfceChild 5 = true ∧ rfceChild 16 = true ∧ rfceChild 17 = false := by
  decide +kernel

def rfceFreePlacesText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Section 10(a)-(b)"
    pdfFile := rfcePdf
    pdfPage := 6
    verbatim := "(a) specified in sub-clauses (i) and (ii) of clause (k) of section 2, shall provide free education to such proportion of children admitted therein as its annual aid or grant so received bears to its annual recurring expenses | (b) in sub-clause (iii) of clause (k) of section 2, shall admit in class I and then in every class, to the extent of at ten percent of the strength of that class, disadvantaged children in the neighbourhood and provide free education till the educational level of that school" }

def rfcePreschoolProvisoText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Section 10 proviso"
    pdfFile := rfcePdf
    pdfPage := 7
    verbatim := "Provided that where a school specified in clause (b), imparts pre-school education, the provisions of clauses (a) and (b) shall apply for admission to such preschool education." }

/-- Section 10(a): numeric proportion check that free places in an aided school (s. 2(k)(i)-(ii))
are at least `admitted × aid / recurring expenses`; expenses must be positive for the ratio to
exist. Under the s. 10 proviso, clauses (a) and (b) also extend to pre-school admission where a
clause (b) school imparts pre-school education. -/
def rfceAidedShareMet (admitted freePlaces annualAid annualExpenses : Nat) : Bool :=
  decide (0 < annualExpenses) && decide (admitted * annualAid ≤ freePlaces * annualExpenses)

/-- Section 10(b) ("to the extent of at ten percent" [sic]): numeric class-strength check that
admitted disadvantaged children make up at least 10% of the class (starting in class I and then
in every class). Substantively, s. 10(b) further requires that those disadvantaged children be
from the **neighbourhood** and receive **free education till the educational level of that
school** (and by the s. 10 proviso, the rule also applies to pre-school admission where the
school imparts pre-school education). The 10% quota is in s. 10(b); s. 13 deals with denial of
admission and expulsion and carries only disciplinary consequences. -/
def rfceUnaidedQuotaMet (classStrength disadvantaged : Nat) : Bool :=
  decide (classStrength * 10 ≤ disadvantaged * 100)

theorem rfce_quota_rounds_up :
    rfceUnaidedQuotaMet 40 4 = true ∧ rfceUnaidedQuotaMet 41 4 = false ∧
    rfceUnaidedQuotaMet 41 5 = true := by
  decide +kernel

theorem rfce_aided_share :
    rfceAidedShareMet 100 25 1 4 = true ∧ rfceAidedShareMet 100 24 1 4 = false ∧
    rfceAidedShareMet 100 100 1 0 = false := by
  decide +kernel

def rfceCapitationScreeningText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Section 11(2)(a)-(b)"
    pdfFile := rfcePdf
    pdfPage := 7
    verbatim := "(a) receives capitation fee, shall be punishable with fine which may extend to twenty times the capitation fee charged for the first contravention and fifty thousand rupees for each subsequent contravention | (b) subjects a child or parent to screening procedure, shall be punishable with fine which may extend to fifty thousand rupees for the first contravention and one hundred thousand rupees for each subsequent contravention." }

def rfceCapitationFineCap (feeCharged priorContraventions : Nat) : Nat :=
  if priorContraventions = 0 then 20 * feeCharged else 50000

def rfceScreeningFineCap (priorContraventions : Nat) : Nat :=
  if priorContraventions = 0 then 50000 else 100000

/-- Anomaly: above a Rs. 2,500 fee, the first-contravention ceiling (20 times the fee) exceeds
the fixed Rs. 50,000 ceiling for each subsequent contravention. -/
theorem rfce_capitation_subsequent_can_be_lower :
    rfceCapitationFineCap 2500 0 = rfceCapitationFineCap 2500 1 ∧
    rfceCapitationFineCap 10000 0 = 200000 ∧ rfceCapitationFineCap 10000 1 = 50000 ∧
    rfceScreeningFineCap 0 = 50000 ∧ rfceScreeningFineCap 3 = 100000 := by
  decide +kernel

def rfceRegistrationText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Sections 14(5), 15(2)"
    pdfFile := rfcePdf
    pdfPage := 8
    verbatim := "Any person who establishes or runs a school without obtaining certificate of registration, or continues to run a school after withdrawal of registration, shall be liable to fine which may extend to two hundred thousand rupees and in case of continuing contraventions, to a fine of twenty five thousand rupees for each day during which such contravention continues. | it shall take steps to conform to prescribed norms and standards at its own expense, within a period of two years." }

/-- Ceiling of Rs. 200,000, plus a daily fine stated as Rs. 25,000 (not "may extend to"). -/
def rfceUnregisteredFineMax (continuingDays : Nat) : Nat := 200000 + 25000 * continuingDays

def rfceNormsDeadlineYears : Nat := 2

theorem rfce_unregistered_fine :
    rfceUnregisteredFineMax 0 = 200000 ∧ rfceUnregisteredFineMax 4 = 300000 := by
  decide +kernel

def rfceSmcText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Section 16(1)"
    pdfFile := rfcePdf
    pdfPage := 8
    verbatim := "Every school, other than a school specified in sub-clause (iii) of clause (k) of section 2, shall constitute a School Management Committee consisting of the representatives of the appropriate government, teachers, parents of children admitted in such school: | Provided that at-least two-thirds of members of such Committee shall be parents: | Provided further that one-third of members of such Committee shall be women." }

/-- Section 16(1) numeric share check for a School Management Committee (required for every
school **other than** an unaided private school under s. 2(k)(iii), and substantively composed
of representatives of the appropriate government, teachers, and parents of admitted children):
* parents must be **at least** two-thirds (`2 * members ≤ 3 * parents`);
* the second proviso states `"one-third of members of such Committee shall be women"` (without
  `"at-least"` or a fraction-rounding rule), modeled literally as exact one-third
  (`3 * women = members`, rejecting e.g. 4 women out of 9; if a non-multiple-of-3 committee size
  were constituted, the Act states no rounding rule). -/
def rfceSmcCompositionOk (members parents women : Nat) : Bool :=
  decide (0 < members) && decide (parents ≤ members) && decide (women ≤ members) &&
    decide (2 * members ≤ 3 * parents) && decide (3 * women = members)

theorem rfce_smc_shares :
    rfceSmcCompositionOk 9 6 3 = true ∧ rfceSmcCompositionOk 9 5 3 = false ∧
    rfceSmcCompositionOk 9 6 2 = false ∧ rfceSmcCompositionOk 9 6 4 = false ∧
    rfceSmcCompositionOk 10 7 4 = false ∧ rfceSmcCompositionOk 12 8 4 = true := by
  decide +kernel

/-- Under exact one-third, a compliant SMC always satisfies `3 * women = members`. -/
theorem rfce_smc_women_exact_third {m p w : Nat} (h : rfceSmcCompositionOk m p w = true) :
    3 * w = m :=
  of_decide_eq_true (z_and_right h)

def rfceParentEmployerText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Section 16(5)-(6)"
    pdfFile := rfcePdf
    pdfPage := 9
    verbatim := "shall on conviction be punishable with fine which may extend to five thousand rupees and with further fine which may extend to five hundred rupees for every day after the conviction for which the failure continues or with imprisonment which may extend to three month or with both. | shall on conviction, be punishable with fine which may extend to fifty thousand rupees or with imprisonment which may extend to six month or with both and with a further fine which may extend to one thousand rupees for every day after the conviction for which the non-attendance at a school continues." }

/-- Section 16(5) base conviction band for a parent disobeying an attendance order: imprisonment
up to 3 months, base fine up to Rs. 5,000, or both. -/
def rfceS16ParentBase : Punishment :=
  { minTermMonths := 0, maxTermMonths := 3, minFine := 0,
    maxFine := some 5000, combination := .eitherOrBoth }

/-- Section 16(6) base conviction band for an employer continuing to employ a child after SMC
warning: imprisonment up to 6 months, base fine up to Rs. 50,000, or both. -/
def rfceS16EmployerBase : Punishment :=
  { minTermMonths := 0, maxTermMonths := 6, minFine := 0,
    maxFine := some 50000, combination := .eitherOrBoth }

/-- Continuing post-conviction further fine check (kept strictly distinct from the base fine):
when `daysAfterConviction = 0`, no continuing fine applies (`continuingFine = 0`); when
`daysAfterConviction > 0`, a positive continuing fine ("and with [a] further fine") up to
`dailyCap * daysAfterConviction` must be imposed. -/
def rfceContinuingFineLawful (dailyCap daysAfterConviction continuingFine : Nat) : Bool :=
  if daysAfterConviction = 0 then
    continuingFine == 0
  else
    decide (0 < continuingFine) && decide (continuingFine ≤ dailyCap * daysAfterConviction)

/-- Section 16(5): parent sentence keeping base punishment (`rfceS16ParentBase`) and continuing
post-conviction daily fine (up to Rs. 500/day) distinct. -/
def rfceS16ParentSentenceOk (daysAfterConviction termMonths baseFine continuingFine : Nat) : Bool :=
  lawfulSentence rfceS16ParentBase termMonths baseFine &&
    rfceContinuingFineLawful 500 daysAfterConviction continuingFine

/-- Section 16(6): employer sentence keeping base punishment (`rfceS16EmployerBase`) and
continuing post-conviction daily fine (up to Rs. 1,000/day) distinct. -/
def rfceS16EmployerSentenceOk (daysAfterConviction termMonths baseFine continuingFine : Nat) :
    Bool :=
  lawfulSentence rfceS16EmployerBase termMonths baseFine &&
    rfceContinuingFineLawful 1000 daysAfterConviction continuingFine

theorem rfce_attendance_bands :
    rfceS16ParentSentenceOk 0 0 5000 0 = true ∧
    rfceS16ParentSentenceOk 0 0 5001 0 = false ∧
    rfceS16ParentSentenceOk 0 0 5000 100 = false ∧
    rfceS16ParentSentenceOk 10 3 5000 5000 = true ∧
    rfceS16ParentSentenceOk 10 3 5001 100 = false ∧
    rfceS16ParentSentenceOk 10 3 0 0 = false ∧
    rfceS16ParentSentenceOk 10 0 1 0 = false ∧
    rfceS16ParentSentenceOk 10 0 0 1 = false ∧
    rfceS16ParentSentenceOk 10 4 0 500 = false ∧
    rfceS16EmployerSentenceOk 0 6 50000 0 = true ∧
    rfceS16EmployerSentenceOk 5 0 50000 5000 = true ∧
    rfceS16EmployerSentenceOk 5 0 50000 5001 = false ∧
    rfceS16EmployerSentenceOk 5 6 0 0 = false ∧
    rfceS16EmployerSentenceOk 5 0 50001 100 = false := by
  decide +kernel

/-- Whenever post-conviction contravention continues (`0 < days`), a `0` continuing fine is
unlawful under both s. 16(5) and s. 16(6). -/
theorem rfce_continuing_fine_required (days term baseFine : Nat) (hd : 0 < days) :
    rfceS16ParentSentenceOk days term baseFine 0 = false ∧
    rfceS16EmployerSentenceOk days term baseFine 0 = false := by
  cases days with
  | zero => exact absurd hd (Nat.lt_irrefl 0)
  | succ d =>
    constructor
    · unfold rfceS16ParentSentenceOk rfceContinuingFineLawful
      cases lawfulSentence rfceS16ParentBase term baseFine <;> rfl
    · unfold rfceS16EmployerSentenceOk rfceContinuingFineLawful
      cases lawfulSentence rfceS16EmployerBase term baseFine <;> rfl

def rfceTeacherQualificationText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Section 17(2)"
    pdfFile := rfcePdf
    pdfPage := 9
    verbatim := "relax the prescribed qualifications, for a period not exceeding two years: | shall acquire such qualifications within a period of two years." }

def rfceRelaxationOk (months : Nat) : Bool := withinLimit months 24

def rfceVacancyText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Section 19(1)-(2)"
    pdfFile := rfcePdf
    pdfPage := 10
    verbatim := "prescribed pupil-teacher ratio, is maintained in each school within one year from the date of commencement of this Act. | vacancies of teachers in a school shall not exceed ten per cent of the total sanctioned strength and such vacancy shall be filled within four months." }

def rfceVacanciesOk (vacancies sanctioned : Nat) : Bool :=
  decide (vacancies * 100 ≤ sanctioned * 10)

def rfceVacancyFilledTimely (monthsOpen : Nat) : Bool := withinLimit monthsOpen 4

theorem rfce_teacher_limits :
    rfceRelaxationOk 24 = true ∧ rfceRelaxationOk 25 = false ∧
    rfceVacanciesOk 3 30 = true ∧ rfceVacanciesOk 4 30 = false ∧
    rfceVacancyFilledTimely 4 = true ∧ rfceVacancyFilledTimely 5 = false := by
  decide +kernel

def rfceComplaintCouncilText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Sections 20(3), 21(2), 22(1), 24(1)-(2)"
    pdfFile := rfcePdf
    pdfPage := 11
    verbatim := "the appropriate government shall decide the matter within the period of one month | The school may require the parent of a student to cause the student to undergo medical or dental inspection | and a person who fails without reasonable excuse to comply with the requirement shall be guilty of an offence and shall, on conviction, be liable to a fine not exceeding five thousand rupees. | consisting of such number of members, not exceeding nine, | unless the educational institution has been registered or a provisional certificate of registration has been issued. | be liable to a fine not exceeding one hundred thousand rupees or to imprisonment for a term not exceeding one year or to both." }

def rfceComplaintDecidedTimely (months : Nat) : Bool := withinLimit months 1

def rfceCouncilSizeOk (members : Nat) : Bool := decide (0 < members) && decide (members ≤ 9)

/-- Section 21(2) offence gate: liability arises only where the school required medical or dental
inspection of the student and the parent failed to comply **without reasonable excuse**. -/
def rfceS21Offence (schoolRequired parentFailed reasonableExcuse : Bool) : Bool :=
  schoolRequired && parentFailed && !reasonableExcuse

/-- Section 21(2) penalty band: fine up to Rs. 5,000 on conviction of a s. 21(2) offence. -/
def rfceS21 : Punishment :=
  { minTermMonths := 0, maxTermMonths := 0, minFine := 0, maxFine := some 5000,
    combination := .fineOnly }

/-- Section 24(1) promotion gate: promoting an educational institution is lawful if it has been
registered **or** a provisional certificate of registration has been issued. -/
def rfceS24PromotionAllowed (registered provisionalCertificate : Bool) : Bool :=
  registered || provisionalCertificate

/-- Section 24(2) penalty band: promoting an institution that has neither registration nor a
provisional certificate of registration (s. 24(1)). -/
def rfceS24 : Punishment :=
  { minTermMonths := 0, maxTermMonths := 12, minFine := 0, maxFine := some 100000,
    combination := .eitherOrBoth }

theorem rfce_misc_limits :
    rfceCouncilSizeOk 9 = true ∧ rfceCouncilSizeOk 10 = false ∧
    rfceS21Offence true true false = true ∧
    rfceS21Offence true true true = false ∧
    rfceS21Offence false true false = false ∧
    rfceS24PromotionAllowed true false = true ∧
    rfceS24PromotionAllowed false true = true ∧
    rfceS24PromotionAllowed false false = false ∧
    lawfulSentence rfceS21 0 5000 = true ∧ lawfulSentence rfceS21 1 5000 = false ∧
    lawfulSentence rfceS24 12 100000 = true ∧ lawfulSentence rfceS24 13 0 = false := by
  decide +kernel

def rfceCompoundingText : StatutoryText :=
  { act := "Right to Free and Compulsory Education Act, 2012"
    citation := "Section 26(1)-(3)"
    pdfFile := rfcePdf
    pdfPage := 12
    verbatim := "No prosecution for offences punishable under this Act shall be instituted except upon a complaint with the previous sanction of the appropriate Government. | (2) All the offences under this Act are bailable and compoundable. | which shall not exceed fifty per centum of the amount of the maximum fine to which the person would have been liable if he had been convicted of the offence." }

/-- A composition sum of at most half the maximum fine. -/
def rfceCompoundingOk (sum maxFine : Nat) : Bool := decide (2 * sum ≤ maxFine)

theorem rfce_compounding_boundary :
    rfceCompoundingOk 50000 100000 = true ∧ rfceCompoundingOk 50001 100000 = false ∧
    rfceCompoundingOk 100000 (rfceCapitationFineCap 10000 0) = true := by
  decide +kernel

/-- A permitted composition sum never exceeds the maximum fine itself. -/
theorem rfce_compounding_below_max {sum maxFine : Nat} (h : rfceCompoundingOk sum maxFine = true) :
    sum ≤ maxFine :=
  Nat.le_trans (Nat.le_add_right sum sum)
    (by rw [← Nat.two_mul]; exact of_decide_eq_true h)

/-! ## 4. Pakistan Climate Change Act, 2017 -/

def pccaCouncilAppointeesText : StatutoryText :=
  { act := "Pakistan Climate Change Act, 2017"
    citation := "Section 3(1)(d)"
    pdfFile := climatePdf
    pdfPage := 4
    verbatim := "(d) such other persons not exceeding thirty as the Prime Minister may appoint, of which at least twenty shall be non-officials, including representatives of the Chambers of Commerce and Industry, non-governmental organizations concerned with climate change, the environment and development and scientists, researchers, technical experts and educationists" }

/-- Numeric count check under s. 3(1)(d) (at most 30 Prime Minister appointees, of whom at least
20 must be non-officials); does not verify representation of the named constituency categories
(Chambers of Commerce and Industry, climate/environment/development NGOs, scientists,
researchers, technical experts and educationists). -/
def pccaAppointeesOk (appointees nonOfficials : Nat) : Bool :=
  decide (appointees ≤ 30) && decide (20 ≤ nonOfficials) && decide (nonOfficials ≤ appointees)

/-- The non-official floor forces at least 20 such appointees. -/
theorem pcca_appointees_at_least_twenty {a n : Nat} (h : pccaAppointeesOk a n = true) :
    20 ≤ a :=
  Nat.le_trans (of_decide_eq_true (z_and_right (z_and_left h))) (of_decide_eq_true (z_and_right h))

theorem pcca_appointees_boundaries :
    pccaAppointeesOk 30 20 = true ∧ pccaAppointeesOk 31 25 = false ∧
    pccaAppointeesOk 30 19 = false := by
  decide +kernel

def pccaCouncilTermMeetingsText : StatutoryText :=
  { act := "Pakistan Climate Change Act, 2017"
    citation := "Section 3(4)-(5)"
    pdfFile := climatePdf
    pdfPage := 5
    verbatim := "(4) Members of the Council, other than ex-officio members, shall be appointed in accordance with the prescribed procedure and shall hold office for a term of three years. | (5) The Council shall hold meetings as and when necessary, but not less than two meetings shall be held in a year." }

/-- Section 3(4): three-year term of office for **non-ex-officio** members of the Council
(ex-officio members hold seats by virtue of office). -/
def pccaCouncilTermYears : Nat := 3

def pccaMeetingsOk (meetingsInYear : Nat) : Bool := decide (2 ≤ meetingsInYear)

theorem pcca_meetings_boundary : pccaMeetingsOk 2 = true ∧ pccaMeetingsOk 1 = false := by
  decide +kernel

def pccaAuthorityText : StatutoryText :=
  { act := "Pakistan Climate Change Act, 2017"
    citation := "Section 6(1)"
    pdfFile := climatePdf
    pdfPage := 6
    verbatim := "(1) The Authority shall comprise the Chairperson, Member (Adaptation), Member (Mitigation), Member (Climate Finance), Member (Coordination) and one Member from each province to be nominated by the respective Provincial Ministers-in-charge." }

/-- Five named offices plus one member per province; the Act does not state the number of
provinces (four under Article 1 of the Constitution gives 9). -/
def pccaAuthoritySize (provinces : Nat) : Nat := 5 + provinces

theorem pcca_authority_four_provinces : pccaAuthoritySize 4 = 9 := rfl

def pccaAuthorityQualificationText : StatutoryText :=
  { act := "Pakistan Climate Change Act, 2017"
    citation := "Section 6(3)-(5)"
    pdfFile := climatePdf
    pdfPage := 7
    verbatim := "The Chairperson and members shall be scientists, academicians, professionals, serving or retired government servants, industrialists, agriculturists or other technocrats with at least fifteen year’s experience in fields related to climate change and the environment, with a distinguished service record. | (4) If the office of the Chairperson falls vacant for any reason, the senior-most member shall act as Chairperson till such time as his successor is appointed. | (5) The Authority shall be properly constituted notwithstanding a vacancy in the office of the Chairperson or any member." }

/-- Section 6(3) duration floor: at least 15 years of experience **in fields related to climate
change and the environment** (to be read alongside the statutory professional categories and
**distinguished service record** requirement in `pccaMemberQualified`). -/
def pccaExperienceOk (relevantClimateEnvYears : Nat) : Bool := decide (15 ≤ relevantClimateEnvYears)

/-- Section 6(3) full qualification gate: eligible statutory category, at least 15 years of
relevant climate-change/environment experience, and a distinguished service record. -/
def pccaMemberQualified (relevantClimateEnvYears : Nat)
    (eligibleCategory distinguishedServiceRecord : Bool) : Bool :=
  eligibleCategory && pccaExperienceOk relevantClimateEnvYears && distinguishedServiceRecord

theorem pcca_experience_boundary :
    pccaExperienceOk 15 = true ∧ pccaExperienceOk 14 = false ∧
    pccaMemberQualified 15 true true = true ∧
    pccaMemberQualified 15 true false = false ∧
    pccaMemberQualified 15 false true = false := by
  decide +kernel

def pccaScheduleText : StatutoryText :=
  { act := "Pakistan Climate Change Act, 2017"
    citation := "Schedule"
    pdfFile := climatePdf
    pdfPage := 12
    verbatim := "1. United Nations Framework Convention on Climate Change (UNFCCC), Rio De Janeiro, 1992 | 2. Kyoto Protocol to the UNFCCC, 1997 | 3. The Paris Agreement, 2015 | 4. Any other agreement relating to climate change to which Pakistan is a signatory." }

inductive ClimateAgreement where
  | unfccc1992 | kyoto1997 | paris2015 | otherSigned
  deriving DecidableEq, Repr

def pccaSchedule : List ClimateAgreement := [.unfccc1992, .kyoto1997, .paris2015, .otherSigned]

theorem pcca_schedule_four_entries : pccaSchedule.length = 4 := rfl

/-! ## 5. Protection of Breast-feeding and Child Nutrition Ordinance, 2002 -/

def pbfAgeText : StatutoryText :=
  { act := "Protection of Breast-feeding and Child Nutrition Ordinance, 2002"
    citation := "Section 2(a)-(b)"
    pdfFile := breastPdf
    pdfPage := 3
    verbatim := "means a child up to the age of twelve months | mans a child from the age of twelve months up to the age of two years" }

/-- "Up to" read inclusively, in completed months. -/
def pbfInfant (months : Nat) : Bool := decide (months ≤ 12)

def pbfYoungChild (months : Nat) : Bool := decide (12 ≤ months) && decide (months ≤ 24)

/-- Anomaly: on the inclusive reading of "up to", a child of exactly 12 months is both an
infant and a young child. -/
theorem pbf_infant_young_child_overlap :
    pbfInfant 12 = true ∧ pbfYoungChild 12 = true ∧
    pbfInfant 13 = false ∧ pbfYoungChild 11 = false ∧ pbfYoungChild 25 = false := by
  decide +kernel

def pbfFormulaAgeText : StatutoryText :=
  { act := "Protection of Breast-feeding and Child Nutrition Ordinance, 2002"
    citation := "Section 2(h), (l)"
    pdfFile := breastPdf
    pdfPage := 4
    verbatim := "to approximate the normal nutritional requirements of an infant up to the age of six months | means an animal or vegetable based milk product marketed for infants older than six months or young child" }

/-- Section 2(h): infant-formula targets infants up to 6 months (inclusive). -/
def pbfInfantFormulaAge (months : Nat) : Bool := decide (months ≤ 6)

/-- Section 2(l) read with s. 2(a)-(b): follow-up formula targets infants older than 6 months
(up to 12 months) or a young child (12 months up to 2 years = 24 months), so it covers
`6 < months ≤ 24` and does not extend beyond 24 months. -/
def pbfFollowUpFormulaAge (months : Nat) : Bool := decide (6 < months) && decide (months ≤ 24)

/-- Unlike the infant / young-child pair (which overlaps at 12 months), infant-formula (`≤ 6`)
and follow-up formula (`7..24`) are always disjoint, partition the Ordinance's covered 0-to-24
month range, and both evaluate to `false` above 24 months. -/
theorem pbf_formula_ages_partition (m : Nat) :
    (pbfInfantFormulaAge m && pbfFollowUpFormulaAge m) = false ∧
    (m ≤ 24 → pbfInfantFormulaAge m = !pbfFollowUpFormulaAge m) ∧
    (24 < m → pbfInfantFormulaAge m = false ∧ pbfFollowUpFormulaAge m = false) := by
  unfold pbfInfantFormulaAge pbfFollowUpFormulaAge
  refine ⟨?_, ?_, ?_⟩
  · by_cases h6 : m ≤ 6
    · rw [decide_eq_true h6, decide_eq_false (Nat.not_lt_of_ge h6)]
      rfl
    · rw [decide_eq_false h6]
      rfl
  · intro h24
    rw [decide_eq_true h24]
    by_cases h6 : m ≤ 6
    · rw [decide_eq_true h6, decide_eq_false (Nat.not_lt_of_ge h6)]
      rfl
    · rw [decide_eq_false h6, decide_eq_true (Nat.lt_of_not_ge h6)]
      rfl
  · intro hgt
    have h6 : ¬ m ≤ 6 := Nat.not_le_of_gt (Nat.lt_trans (by decide : 6 < 24) hgt)
    have h24 : ¬ m ≤ 24 := Nat.not_le_of_gt hgt
    rw [decide_eq_false h6, decide_eq_false h24]
    cases decide (6 < m) <;> exact ⟨rfl, rfl⟩

theorem pbf_formula_age_boundaries :
    pbfInfantFormulaAge 6 = true ∧ pbfFollowUpFormulaAge 6 = false ∧
    pbfInfantFormulaAge 7 = false ∧ pbfFollowUpFormulaAge 7 = true ∧
    pbfFollowUpFormulaAge 24 = true ∧ pbfFollowUpFormulaAge 25 = false ∧
    pbfFollowUpFormulaAge 120 = false := by
  decide +kernel

def pbfBoardText : StatutoryText :=
  { act := "Protection of Breast-feeding and Child Nutrition Ordinance, 2002"
    citation := "Section 3(2) proviso, 3(5), 5"
    pdfFile := breastPdf
    pdfPage := 6
    verbatim := "Provided that not less than half of the total number of members of the Board shall comprise of such persons who are professional qualified with respect to infant and young child nutrition and at least one member of the Board shall be selected from the industry involved in the manufacturing and marketing of designated products. | who shall hold office for a term as may be prescribed by the respective Governments. | shall call meetings of the Board or a Provincial Committee, as the case may be, at the direction of the Chairperson, and maintain minutes of such meetings." }

/-- Board shares; the size ceiling, the term and any quorum are left to rules. -/
def pbfBoardOk (members prescribedMax professionals fromIndustry : Nat) : Bool :=
  decide (members ≤ prescribedMax) && decide (professionals ≤ members) &&
    decide (fromIndustry ≤ members) && decide (members ≤ 2 * professionals) &&
    decide (1 ≤ fromIndustry)

theorem pbf_board_shares :
    pbfBoardOk 10 12 5 1 = true ∧ pbfBoardOk 10 12 4 1 = false ∧
    pbfBoardOk 10 12 5 0 = false ∧ pbfBoardOk 13 12 7 1 = false := by
  decide +kernel

def pbfLabelText : StatutoryText :=
  { act := "Protection of Breast-feeding and Child Nutrition Ordinance, 2002"
    citation := "Section 8(1) proviso"
    pdfFile := breastPdf
    pdfPage := 7
    verbatim := "Provided that for any designated product already being sold in Pakistan, a manufacturer or distributor shall provide for the label of such product within one hundred and eighty days of its approval in the manner as may be prescribed." }

def pbfLabelTimely (daysSinceApproval : Nat) : Bool := withinLimit daysSinceApproval 180

theorem pbf_label_boundary : pbfLabelTimely 180 = true ∧ pbfLabelTimely 181 = false :=
  withinLimit_boundary 180

def pbfPenaltyText : StatutoryText :=
  { act := "Protection of Breast-feeding and Child Nutrition Ordinance, 2002"
    citation := "Section 17(1)-(2)"
    pdfFile := breastPdf
    pdfPage := 10
    verbatim := "Any manufacturer or distributor who contravenes the provisions of subsections (1) to (7) of section?, subsection (1) of section 8, subsections (1), (3) (4) or (5) of section 11. shall be punishable with imprisonment for a term which may extend to two years or with fine which shall not be less than fifty thousand rupees or more than five hundred thousand rupees, or both. | (2) Any person, who contravenes any other provision of this Ordinance, or the rules, shall be punishable with a fine, which may extend to five hundred thousand rupees." }

/-- Section 17(1) (the PDF prints "section?" for section 7). -/
def pbfS17Designated : Punishment :=
  { minTermMonths := 0, maxTermMonths := 24, minFine := 50000, maxFine := some 500000,
    combination := .eitherOrBoth }

def pbfS17Other : Punishment :=
  { minTermMonths := 0, maxTermMonths := 0, minFine := 0, maxFine := some 500000,
    combination := .fineOnly }

theorem pbf_penalty_bands :
    lawfulSentence pbfS17Designated 0 50000 = true ∧
    lawfulSentence pbfS17Designated 0 49999 = false ∧
    lawfulSentence pbfS17Designated 24 500000 = true ∧
    lawfulSentence pbfS17Designated 0 500001 = false ∧
    lawfulSentence pbfS17Designated 6 0 = true ∧
    lawfulSentence pbfS17Other 0 500000 = true ∧
    lawfulSentence pbfS17Other 0 500001 = false := by
  decide +kernel

def pbfAppealText : StatutoryText :=
  { act := "Protection of Breast-feeding and Child Nutrition Ordinance, 2002"
    citation := "Sections 13(3), 14"
    pdfFile := breastPdf
    pdfPage := 10
    verbatim := "(3) An offence punishable under this Ordinance shall be non-cognizable. | (1) Any person sentenced by a Court under this Ordinance may prefer an appeal to the High Court within thirty days of the judgment. | (2) The provisions of sections 5 and 12 of the Limitation Act, 1908 (IX of 1908), shall be applicable to an appeal preferred under subsection (1)." }

/-- Thirty days, extended by time excluded under Limitation Act s. 12 (the day of judgment and
the time to obtain a copy), unless the delay is condoned under s. 5 for sufficient cause. -/
def pbfAppealTimely (daysSinceJudgment excludedDays : Nat) (delayCondoned : Bool) : Bool :=
  delayCondoned || withinLimit daysSinceJudgment (30 + excludedDays)

theorem pbf_appeal_clock :
    pbfAppealTimely 30 0 false = true ∧ pbfAppealTimely 31 0 false = false ∧
    pbfAppealTimely 40 10 false = true ∧ pbfAppealTimely 90 0 true = true := by
  decide +kernel

/-! ## 6. Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026 -/

def hmsScopeText : StatutoryText :=
  { act := "Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026"
    citation := "Section 1(1), (4)"
    pdfFile := shipsPdf
    pdfPage := 2
    verbatim := "This Act may be called the Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2020. | (4) This Act shall apply to all ships except: | (a) any warships, naval auxiliary, or other ships owned or operated by a state and used, for the time being, only on government non-commercial service | (b) ships of less than 500 gross tonnage | (c) ships operating throughout their life only in waters subject to the sovereignty or jurisdiction of the State whose flag the ship is flying." }

/-- The Act (titled 2026 in the heading and Act number, but "2020" in s. 1(1)) applies to ships
of at least 500 gross tonnage outside the s. 1(4)(a) and (c) exclusions. -/
def hmsApplies (grossTonnage : Nat) (stateNonCommercial domesticWatersOnly : Bool) : Bool :=
  decide (500 ≤ grossTonnage) && !stateNonCommercial && !domesticWatersOnly

theorem hms_tonnage_boundary :
    hmsApplies 500 false false = true ∧ hmsApplies 499 false false = false ∧
    hmsApplies 90000 true false = false ∧ hmsApplies 90000 false true = false := by
  decide +kernel

def hmsNewShipText : StatutoryText :=
  { act := "Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026"
    citation := "Section 2(i)"
    pdfFile := shipsPdf
    pdfPage := 3
    verbatim := "(i) the building contract is placed on or after the date of application of this Act | (ii) in the absence of a building contract, the keel is laid or the ship is at a similar stage of construction six months after the date of application of this Act or thereafter | (iii) the delivery takes place thirty months after the date of application of this Act or thereafter" }

inductive BuildingContract where
  | absent | placedBefore | placedOnOrAfter
  deriving DecidableEq, Repr

/-- Event months on or after the date of application (`none` = before that date). -/
def hmsNewShip (contract : BuildingContract) (keelMonth deliveryMonth : Option Nat) : Bool :=
  contract == .placedOnOrAfter ||
    (contract == .absent &&
      (match keelMonth with | some k => decide (6 ≤ k) | none => false)) ||
    (match deliveryMonth with | some d => decide (30 ≤ d) | none => false)

theorem hms_new_ship_dates :
    hmsNewShip .placedOnOrAfter none none = true ∧
    hmsNewShip .absent (some 6) none = true ∧
    hmsNewShip .absent (some 5) (some 29) = false ∧
    hmsNewShip .placedBefore (some 12) (some 29) = false ∧
    hmsNewShip .placedBefore none (some 30) = true := by
  decide +kernel

def hmsCertificateText : StatutoryText :=
  { act := "Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026"
    citation := "Section 8(1)-(5)"
    pdfFile := shipsPdf
    pdfPage := 6
    verbatim := "which validity period shall not exceed five years. | expires at a time when a ship is not in the port in which it is to be surveyed | Provided further that no certificate shall be extended for a period longer than three months | if the condition of the ship does not correspond substantially with the particulars of that inventory of hazardous material certificate | where the renewal survey is not completed within the intervals as may be prescribed under the guidelines | if the ship is subject to international sanctions or detained by other flag administration. | A ready for recycling certificate for any Pakistani Flag ship intended for recycling shall be issued for a period specified by the national authority that shall not exceed three months. | A ready for recycling certificate issued by any other administration concerned in respect of a foreign flag ship shall be accepted upon verification | shall cease to be valid where the condition of the ship does not correspond substantially with the particulars of the ready for recycling certificate." }

/-- Section 8(1)-(2): inventory of hazardous material certificate validity check combining the
statutory duration caps (≤ 5 years = 60 months; extension ≤ 3 months) with the substantive
conditions of s. 8(1) first proviso (any positive extension requires that the ship was not in
the survey port at expiry, for a permitted proviso purpose) and s. 8(2) (substantial
correspondence of the ship's condition with the certificate, timely renewal survey, and absence
of international sanctions or detention by another flag administration). -/
def hmsInventoryCertificateValid (validityMonths extensionMonths : Nat)
    (notAtSurveyPortAtExpiry shipSubstantiallyCorresponds renewalSurveyTimely
     sanctionedOrDetained : Bool) : Bool :=
  decide (validityMonths ≤ 60) && decide (extensionMonths ≤ 3) &&
    (extensionMonths == 0 || notAtSurveyPortAtExpiry) &&
    shipSubstantiallyCorresponds && renewalSurveyTimely && !sanctionedOrDetained

/-- Section 8(3), (5): ready-for-recycling certificate for a **Pakistani-flag** ship — validity
capped at 3 months (s. 8(3)), ceasing to be valid if the ship's condition does not substantially
correspond with its particulars (s. 8(5)). -/
def hmsPakistaniReadyForRecyclingValid (validityMonths : Nat)
    (shipSubstantiallyCorresponds : Bool) : Bool :=
  decide (validityMonths ≤ 3) && shipSubstantiallyCorresponds

/-- Section 8(4), (5): ready-for-recycling certificate issued by a **foreign administration** for
a foreign-flag ship — accepted upon verification and satisfaction of the Act and Convention
(s. 8(4)), and ceasing to be valid if the ship's condition does not substantially correspond
with its particulars (s. 8(5)). -/
def hmsForeignReadyForRecyclingValid (verifiedAndSatisfiesAct shipSubstantiallyCorresponds : Bool) :
    Bool :=
  verifiedAndSatisfiesAct && shipSubstantiallyCorresponds

theorem hms_certificate_limits :
    hmsInventoryCertificateValid 60 3 true true true false = true ∧
    hmsInventoryCertificateValid 60 0 false true true false = true ∧
    hmsInventoryCertificateValid 60 1 false true true false = false ∧
    hmsInventoryCertificateValid 61 0 true true true false = false ∧
    hmsInventoryCertificateValid 60 4 true true true false = false ∧
    hmsInventoryCertificateValid 60 0 true false true false = false ∧
    hmsInventoryCertificateValid 60 0 true true false false = false ∧
    hmsInventoryCertificateValid 60 0 true true true true = false ∧
    hmsPakistaniReadyForRecyclingValid 3 true = true ∧
    hmsPakistaniReadyForRecyclingValid 4 true = false ∧
    hmsPakistaniReadyForRecyclingValid 3 false = false ∧
    hmsForeignReadyForRecyclingValid true true = true ∧
    hmsForeignReadyForRecyclingValid false true = false ∧
    hmsForeignReadyForRecyclingValid true false = false := by
  decide +kernel

def hmsTrialReportingText : StatutoryText :=
  { act := "Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026"
    citation := "Sections 9(2), 10(1)"
    pdfFile := shipsPdf
    pdfPage := 7
    verbatim := "any such officer trying an offence shall, for the purpose of the trail, be deemed to be a Magistrate of the first class | The respective competent authority shall give reports to the national authority at regular intervals, once at least every quarter" }

/-- At least one competent-authority report in each quarter. -/
def hmsQuarterReported (reportsInQuarter : Nat) : Bool := decide (1 ≤ reportsInQuarter)

def hmsScheduleText : StatutoryText :=
  { act := "Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026"
    citation := "Schedule-I"
    pdfFile := shipsPdf
    pdfPage := 8
    verbatim := "line which may extend to five thousand USD or equivalent in PKR. | fine which may extend to five thousand USD or equivalent in PKR. | fine which may extend to twenty thousand USD or equivalent in PKR. | fine with a penalty of PKR 500,000 in case the penalty is not paid within the time & manner as prescribed than with a further penalty of PKR 100,000 per day of violation. | (i) with a fine which may extend to five hundred thousand PKR in case of non-response within twelve hours of issuance of first notice | (ii) with a fine which may extend one million PKR in case of non-response within twenty-four hours of issue of second notice | (iii) with a fine which may extend to one million PKR, in case of non-response and/or non-payment beyond twenty-four hours of issue of third notice. | punishable with a fine which may extend to two hundred thousand PKR along with the such cost as may be determined by the national authority and in case of continuing contravention, with an additional fine which may extend to five hundred USD or equivalent in PKR for every day during which such contravention continues after the conviction for the first such contravention" }

/-- A ceiling stated partly in US dollars and partly in rupees (costs are extra). -/
structure MixedCeiling where
  usd : Nat
  pkr : Nat
  deriving DecidableEq, Repr

inductive HmsOffence where
  | prohibitedMaterial
  | recyclingWithoutCertificate
  | sailingBeforeRelease
  | unsoundManagement
  | oilSpillNonResponse (notice : Nat)
  | residual
  deriving DecidableEq, Repr

/-- Schedule-I oil-spill notice tiers (`1..3` only; tier `0` and tiers above `3` are rejected):
* tier 1: fine up to PKR 500,000 for non-response within 12 hours of first notice;
* tier 2: fine up to PKR 1,000,000 for non-response within 24 hours of second notice;
* tier 3: fine up to PKR 1,000,000 for non-response **and/or** non-payment beyond 24 hours of
  third notice. -/
def hmsOilSpillFineCeiling (tier : Nat) : Option Nat :=
  match tier with
  | 1 => some 500000
  | 2 => some 1000000
  | 3 => some 1000000
  | _ => none

/-- Schedule-I oil-spill trigger check for notice tiers `1..3` (rejecting tier `0` and `> 3`):
* tier 1 triggers on non-response past 12 hours (`12 < hoursElapsed`);
* tier 2 triggers on non-response past 24 hours (`24 < hoursElapsed`);
* tier 3 triggers on non-response **and/or** non-payment past 24 hours (`24 < hoursElapsed`). -/
def hmsOilSpillTriggered (tier hoursElapsed : Nat) (nonResponse nonPayment : Bool) : Bool :=
  match tier with
  | 1 => nonResponse && decide (12 < hoursElapsed)
  | 2 => nonResponse && decide (24 < hoursElapsed)
  | 3 => (nonResponse || nonPayment) && decide (24 < hoursElapsed)
  | _ => false

/-- Schedule-I amounts (`none` for an invalid oil-spill notice tier outside `1..3`). `days`
counts continuing days (unpaid days for unsound management, post-conviction days for the
residual row). The unsound-management row states fixed sums ("a penalty of PKR 500,000"), not a
ceiling; the first row reads "line" [sic] for "fine". -/
def hmsScheduleAmount : HmsOffence → Nat → Option MixedCeiling
  | .prohibitedMaterial, _ => some ⟨5000, 0⟩
  | .recyclingWithoutCertificate, _ => some ⟨5000, 0⟩
  | .sailingBeforeRelease, _ => some ⟨20000, 0⟩
  | .unsoundManagement, days => some ⟨0, 500000 + 100000 * days⟩
  | .oilSpillNonResponse tier, _ =>
      match hmsOilSpillFineCeiling tier with
      | some pkr => some ⟨0, pkr⟩
      | none => none
  | .residual, days => some ⟨500 * days, 200000⟩

theorem hms_schedule_amounts :
    hmsScheduleAmount .sailingBeforeRelease 0 = some ⟨20000, 0⟩ ∧
    hmsScheduleAmount .prohibitedMaterial 0 = some ⟨5000, 0⟩ ∧
    hmsScheduleAmount .unsoundManagement 3 = some ⟨0, 800000⟩ ∧
    hmsScheduleAmount (.oilSpillNonResponse 0) 0 = none ∧
    hmsScheduleAmount (.oilSpillNonResponse 1) 0 = some ⟨0, 500000⟩ ∧
    hmsScheduleAmount (.oilSpillNonResponse 2) 0 = some ⟨0, 1000000⟩ ∧
    hmsScheduleAmount (.oilSpillNonResponse 3) 0 = some ⟨0, 1000000⟩ ∧
    hmsScheduleAmount (.oilSpillNonResponse 4) 0 = none ∧
    hmsScheduleAmount .residual 10 = some ⟨5000, 200000⟩ := by
  decide +kernel

theorem hms_oil_spill_tiers :
    hmsOilSpillTriggered 0 48 true true = false ∧
    hmsOilSpillTriggered 1 12 true false = false ∧
    hmsOilSpillTriggered 1 13 true false = true ∧
    hmsOilSpillTriggered 2 24 true false = false ∧
    hmsOilSpillTriggered 2 25 true false = true ∧
    hmsOilSpillTriggered 2 25 false true = false ∧
    hmsOilSpillTriggered 3 24 false true = false ∧
    hmsOilSpillTriggered 3 25 false true = true ∧
    hmsOilSpillTriggered 3 25 true false = true ∧
    hmsOilSpillTriggered 4 48 true true = false := by
  decide +kernel

/-! ## 7. Registered Layout-Designs of Integrated Circuits Ordinance, 2000 -/

def lditcOwnershipText : StatutoryText :=
  { act := "Registered Layout-Designs of Integrated Circuits Ordinance, 2000"
    citation := "Section 4(1)-(3)"
    pdfFile := layoutPdf
    pdfPage := 4
    verbatim := "the layout-design is original within the meaning of section 3 and has been subject of application for registration. | (2) The right to layout-design protection shall belong to the creator of the layout-design. Where several persons have jointly created a layout-design, then such right shall belong to them jointly. | (3) Where the layout-design has been created in execution of commission or an employment contract, the right to layout design protection shall belong, in the absence of contractual provisions to the contrary, to the person who commissioned the work or to the employee." }

inductive CreationContext where
  | independent | commissioned | employment
  deriving DecidableEq, Repr

inductive LayoutRightHolder where
  | creator | commissioner | employee
  deriving DecidableEq, Repr

/-- Default right-holder under s. 4(2)-(3) for a layout-design already eligible under s. 4(1)
(original under s. 3 and subject of an application for registration), absent contrary
contractual provisions (under s. 4(2), joint creators hold the right jointly). Notice that
s. 4(3) vests an employment creation in `"the employee"`, not the employer. -/
def lditcDefaultHolder : CreationContext → LayoutRightHolder
  | .independent => .creator
  | .commissioned => .commissioner
  | .employment => .employee

theorem lditc_employment_vests_in_employee : lditcDefaultHolder .employment = .employee := rfl

def lditcDurationText : StatutoryText :=
  { act := "Registered Layout-Designs of Integrated Circuits Ordinance, 2000"
    citation := "Section 6"
    pdfFile := layoutPdf
    pdfPage := 5
    verbatim := "The protection of a layout-design registered under this Ordinance shall commence on the date of the first commercial exploitation anywhere in the world and shall terminate at the end of the tenth calendar year from the date of such first commercial exploitation." }

/-- Calendar-year projection of s. 6 protection in calendar year `year`: within
`firstExploitationYear` itself, protection commences on the **exact date** of first commercial
exploitation anywhere in the world (not on 1 January of that year), and terminates at the end
of the tenth calendar year from that date. There is no protection before first commercial
exploitation (even after filing), and no separate long-stop. The tenth calendar year is counted
from the exploitation year (year 0); counting that year as the first would end protection a
year earlier. -/
def lditcProtected (registered : Bool) (firstExploitationYear : Option Nat) (year : Nat) : Bool :=
  registered &&
    (match firstExploitationYear with
     | some f => decide (f ≤ year) && decide (year ≤ f + 10)
     | none => false)

theorem lditc_term_boundaries :
    lditcProtected true (some 2020) 2030 = true ∧
    lditcProtected true (some 2020) 2031 = false ∧
    lditcProtected true (some 2020) 2019 = false ∧
    lditcProtected true none 2025 = false ∧
    lditcProtected false (some 2020) 2025 = false := by
  decide +kernel

def lditcFilingText : StatutoryText :=
  { act := "Registered Layout-Designs of Integrated Circuits Ordinance, 2000"
    citation := "Section 7(2)"
    pdfFile := layoutPdf
    pdfPage := 6
    verbatim := "(2) An application for the registration of a layout-design may either be filed only if a layout-design has not been commercially exploited or has been commercially exploited for not more than two years." }

/-- `none` = not yet commercially exploited. -/
def lditcFilingWindowOk (monthsSinceFirstExploitation : Option Nat) : Bool :=
  match monthsSinceFirstExploitation with
  | none => true
  | some m => withinLimit m 24

def lditcCancellationText : StatutoryText :=
  { act := "Registered Layout-Designs of Integrated Circuits Ordinance, 2000"
    citation := "Section 13(1)(iii), (3)-(4)"
    pdfFile := layoutPdf
    pdfPage := 8
    verbatim := "(iii) the layout-design has not been commercially exploited anywhere in the world before the filing of the application for registration. | shall be filed with the District Court in writing. | (4) Any cancelled layout-design registration, or part thereof, shall be regarded as null and void from the date of the commencement of protection." }

def lditcCancellationGroundIII (exploitedBeforeFiling : Bool) : Bool := !exploitedBeforeFiling

/-- Anomaly: s. 7(2) allows filing before any commercial exploitation, but s. 13(1)(iii) makes
that very fact a cancellation ground. Exploitation for exactly 24 months is the last timely
point. -/
theorem lditc_filing_window_vs_cancellation :
    lditcFilingWindowOk none = true ∧ lditcCancellationGroundIII false = true ∧
    lditcFilingWindowOk (some 24) = true ∧ lditcFilingWindowOk (some 25) = false ∧
    lditcCancellationGroundIII true = false := by
  decide +kernel

def lditcTransferText : StatutoryText :=
  { act := "Registered Layout-Designs of Integrated Circuits Ordinance, 2000"
    citation := "Section 10(2)"
    pdfFile := layoutPdf
    pdfPage := 7
    verbatim := "Where the application has already resulted in a registration, that person may, within three years from the publication of the registration, in writing, request the Controller to transfer the registration to him" }

def lditcTimeExtensionText : StatutoryText :=
  { act := "Registered Layout-Designs of Integrated Circuits Ordinance, 2000"
    citation := "Section 18(2)"
    pdfFile := layoutPdf
    pdfPage := 10
    verbatim := "(2) The Controller may, if he is satisfied that the circumstances justify it, upon receiving a written request therefor, extend the time for doing any act or taking any proceeding under this Ordinance, upon notice to the parties concerned and upon such terms as he may direct." }

/-- Section 10(2) ordinary 3-year (36-month) window from publication of registration to request
transfer of the registration to the rightful owner, subject to the Controller's general
discretionary time-extension power under s. 18(2) (modeled by `extendedMonths`). -/
def lditcTransferTimely (monthsSincePublication : Nat) (extendedMonths : Nat := 0) : Bool :=
  withinLimit monthsSincePublication (36 + extendedMonths)

def lditcOffenceText : StatutoryText :=
  { act := "Registered Layout-Designs of Integrated Circuits Ordinance, 2000"
    citation := "Sections 15(3), 16(1)"
    pdfFile := layoutPdf
    pdfPage := 8
    verbatim := "(3) An action under sub-section (2) may be initiated only after a layout-design has been registered under section 8. | shall be guilty of an offence punishable with imprisonment for a term which may extend to two years, or with fine which shall not be less than two hundred thousand rupees, or with both." }

/-- Section 16(1): a fine floor of Rs. 200,000 and no fine ceiling. -/
def lditcS16 : Punishment :=
  { minTermMonths := 0, maxTermMonths := 24, minFine := 200000, maxFine := none,
    combination := .eitherOrBoth }

theorem lditc_offence_band :
    lditcTransferTimely 36 = true ∧ lditcTransferTimely 37 = false ∧
    lditcTransferTimely 40 6 = true ∧ lditcTransferTimely 43 6 = false ∧
    lawfulSentence lditcS16 0 200000 = true ∧ lawfulSentence lditcS16 0 199999 = false ∧
    lawfulSentence lditcS16 0 50000000 = true ∧ lawfulSentence lditcS16 25 0 = false := by
  decide +kernel

/-- Any fine at or above the floor is within the s. 16 band: there is no ceiling. -/
theorem lditc_no_fine_ceiling (fine : Nat) (h : 200000 ≤ fine) :
    lawfulSentence lditcS16 0 fine = true := by
  cases fine with
  | zero => exact absurd h (by decide)
  | succ n =>
    unfold lawfulSentence fineInBand termInBand
    dsimp only [lditcS16]
    rw [decide_eq_true (Nat.succ_pos n), decide_eq_true h]
    rfl

def lditcAppealText : StatutoryText :=
  { act := "Registered Layout-Designs of Integrated Circuits Ordinance, 2000"
    citation := "Section 19(3)"
    pdfFile := layoutPdf
    pdfPage := 10
    verbatim := "An appeal shall lie to the High Court against any decision taken by the Controller under this Ordinance in particular the registration of a layout-design, by any interested party and such appeal shall be referred within two months of the date of such decision." }

def lditcAppealTimely (monthsSinceDecision : Nat) : Bool := withinLimit monthsSinceDecision 2

theorem lditc_appeal_boundary : lditcAppealTimely 2 = true ∧ lditcAppealTimely 3 = false :=
  withinLimit_boundary 2

/-! ## 8. Publication of Laws of Pakistan Act, 2016 -/

def polpaScopeText : StatutoryText :=
  { act := "Publication of Laws of Pakistan Act, 2016"
    citation := "Section 1(4)"
    pdfFile := publicationPdf
    pdfPage := 3
    verbatim := "(4) This Act shall not apply to publication of laws of Pakistan by the Federal Government, a Provincial Government, any House of Majlis-e-Shoora (Parliament) or a Provincial Assembly, but the Governments and Legislatures shall maintain internal checks in order to ensure accuracy of the laws published by them." }

def polpaRegistrationText : StatutoryText :=
  { act := "Publication of Laws of Pakistan Act, 2016"
    citation := "Section 3(1)"
    pdfFile := publicationPdf
    pdfPage := 4
    verbatim := "A publisher shall not publish any law of Pakistan unless | (a) he is registered with the Cell | (b) his proposed publication is reviewed by the Cell | (c) the Cell has certified that his proposed publication is accurate and updated till the date of issuance of certificate" }

def polpaExemptionText : StatutoryText :=
  { act := "Publication of Laws of Pakistan Act, 2016"
    citation := "Section 4"
    pdfFile := publicationPdf
    pdfPage := 5
    verbatim := "A public sector organization and legislature shall be exempt from registration under this Act" }

def polpaLithoText : StatutoryText :=
  { act := "Publication of Laws of Pakistan Act, 2016"
    citation := "Section 15(1)"
    pdfFile := publicationPdf
    pdfPage := 7
    verbatim := "(1) A publisher may print a law of Pakistan in off-set, photostat, photo-block or any other modern system of printing including uploading on website etc., but he shall not print it in litho process." }

inductive Publisher where
  | governmentOrLegislature
  | publicSectorOrganization
  | privatePublisher
  deriving DecidableEq, Repr

/-- Registration, Cell-review, and certificate-of-accuracy gate scoped specifically to ss. 1(4),
3(1), and 4:
* s. 1(4) takes Governments and Legislatures outside the Act (though they must still maintain
  internal accuracy checks);
* s. 4 exempts a public sector organization from registration only (leaving Cell review,
  certification, and the head's accuracy duty);
* covered publishers must additionally satisfy s. 15 duties, including the s. 15(1) prohibition
  on printing in litho process (`polpaPrintMethodPermitted`), specimen comparison (s. 15(2)),
  and title-page certificate printing (s. 15(3)). -/
def polpaMayPublish (p : Publisher) (registered reviewed certified : Bool) : Bool :=
  match p with
  | .governmentOrLegislature => true
  | .publicSectorOrganization => reviewed && certified
  | .privatePublisher => registered && reviewed && certified

/-- Section 15(1): modern printing systems and websites are allowed, but litho process is
prohibited. -/
def polpaPrintMethodPermitted (lithoProcess : Bool) : Bool := !lithoProcess

theorem polpa_publication_gate :
    polpaMayPublish .privatePublisher true true false = false ∧
    polpaMayPublish .privatePublisher false true true = false ∧
    polpaMayPublish .publicSectorOrganization false true true = true ∧
    polpaMayPublish .governmentOrLegislature false false false = true ∧
    polpaPrintMethodPermitted false = true ∧
    polpaPrintMethodPermitted true = false := by
  decide +kernel

def polpaReviewText : StatutoryText :=
  { act := "Publication of Laws of Pakistan Act, 2016"
    citation := "Section 8(1)"
    pdfFile := publicationPdf
    pdfPage := 5
    verbatim := "within the maximum period of three months from the date of submission of publication or payment of full fee, whichever is later, complete the review, correct errors and issue certificate of accuracy" }

def polpaReviewExtensionText : StatutoryText :=
  { act := "Publication of Laws of Pakistan Act, 2016"
    citation := "Section 8(1) proviso"
    pdfFile := publicationPdf
    pdfPage := 6
    verbatim := "for reasons to be recorded in writing, extend in its respective domain the said period for further three months." }

/-- Review deadline (a month index) from the later of submission and full payment. -/
def polpaReviewDeadline (submissionMonth fullFeeMonth : Nat) (extended : Bool) : Nat :=
  max submissionMonth fullFeeMonth + (if extended then 6 else 3)

theorem polpa_review_deadline_values :
    polpaReviewDeadline 10 12 false = 15 ∧ polpaReviewDeadline 12 10 false = 15 ∧
    polpaReviewDeadline 10 12 true = 18 := by
  decide +kernel

/-- The clock never runs from before submission or before full payment. -/
theorem polpa_review_deadline_lower_bounds (s f : Nat) (e : Bool) :
    s + 3 ≤ polpaReviewDeadline s f e ∧ f + 3 ≤ polpaReviewDeadline s f e := by
  unfold polpaReviewDeadline
  cases e
  · exact ⟨Nat.add_le_add_right (z_le_max_left s f) 3, Nat.add_le_add_right (z_le_max_right s f) 3⟩
  · exact ⟨Nat.add_le_add (z_le_max_left s f) (by decide),
      Nat.add_le_add (z_le_max_right s f) (by decide)⟩

def polpaCommitteeText : StatutoryText :=
  { act := "Publication of Laws of Pakistan Act, 2016"
    citation := "Section 11(1), (3)"
    pdfFile := publicationPdf
    pdfPage := 6
    verbatim := "1. Secretary of the administrative division or his nominee not below the rank of joint secretary or equivalent Chairperson | 6. An officer of drafting and legislation wing of the administrative division not below the rank of deputy secretary or equivalent Member -cum-Secretary | (3) The administrative division may increase or decrease the number of members of the appellate committee under sub-section (1) as it may deem fit." }

/-- Six seats as enacted; s. 11(3) lets the administrative division change the number. -/
def polpaCommitteeSeatsAsEnacted : Nat := 6

def polpaQuorumText : StatutoryText :=
  { act := "Publication of Laws of Pakistan Act, 2016"
    citation := "Section 11(5)-(6)"
    pdfFile := publicationPdf
    pdfPage := 7
    verbatim := "present and voting shall be construed as decision of the concerned appellate committee. | (6) One-half of its total members shall constitute quorum for a meeting of the concerned appellate committee and a fraction thereof shall be counted as one." }

/-- One-half of total members, a fraction counted as one. -/
def polpaQuorum (totalMembers : Nat) : Nat := (totalMembers + 1) / 2

def polpaQuorate (present totalMembers : Nat) : Bool := decide (polpaQuorum totalMembers ≤ present)

/-- Majority of members present and voting. -/
def polpaDecisionCarries (votesFor votesAgainst : Nat) : Bool := decide (votesAgainst < votesFor)

theorem polpa_quorum_values :
    polpaQuorum polpaCommitteeSeatsAsEnacted = 3 ∧ polpaQuorum 5 = 3 ∧ polpaQuorum 7 = 4 ∧
    polpaQuorate 3 6 = true ∧ polpaQuorate 2 6 = false ∧
    polpaDecisionCarries 2 1 = true ∧ polpaDecisionCarries 2 2 = false := by
  decide +kernel

def polpaUpdateText : StatutoryText :=
  { act := "Publication of Laws of Pakistan Act, 2016"
    citation := "Section 15(3A)"
    pdfFile := publicationPdf
    pdfPage := 8
    verbatim := "(3A) The publisher shall be bound to publish within two months the updated version of law of Pakistan containing all the amendments in respect of which a certificate of accuracy has been issued by the Cell and where a subsequent amendment is made after issuance of the certificate of accuracy in the law of Pakistan, the publisher shall be bound to seek within two months of the amendment fresh certificate of accuracy for publishing the updated law of Pakistan within two months after issuance of the fresh certificate of accuracy." }

/-- Section 15(3A), first limb: publish within 2 months the updated version containing all
amendments covered by a certificate of accuracy issued by the Cell. -/
def polpaInitialUpdateTimely (monthsToPublishCertifiedUpdate : Nat) : Bool :=
  withinLimit monthsToPublishCertifiedUpdate 2

/-- Section 15(3A), second limb: after a subsequent amendment following issuance of the
certificate of accuracy, seek a fresh certificate within 2 months of the amendment and publish
within 2 months after issuance of that fresh certificate. -/
def polpaSubsequentAmendmentCompliant
    (monthsAmendmentToRequest monthsFreshCertToPublication : Nat) : Bool :=
  withinLimit monthsAmendmentToRequest 2 && withinLimit monthsFreshCertToPublication 2

/-- Combined s. 15(3A) compliance across all three 2-month duties: initial publication of the
certified updated version within 2 months, and (where a subsequent amendment occurs,
`some (reqMonths, pubMonths)`) seeking a fresh certificate within 2 months and publishing within
2 months after its issuance. -/
def polpaUpdateCompliant (monthsToPublishInitial : Nat)
    (subsequentAmendment : Option (Nat × Nat)) : Bool :=
  polpaInitialUpdateTimely monthsToPublishInitial &&
    match subsequentAmendment with
    | none => true
    | some (reqMonths, pubMonths) => polpaSubsequentAmendmentCompliant reqMonths pubMonths

theorem polpa_update_clocks :
    polpaUpdateCompliant 2 none = true ∧
    polpaUpdateCompliant 3 none = false ∧
    polpaUpdateCompliant 2 (some (2, 2)) = true ∧
    polpaUpdateCompliant 3 (some (2, 2)) = false ∧
    polpaUpdateCompliant 2 (some (3, 0)) = false ∧
    polpaUpdateCompliant 2 (some (0, 3)) = false := by
  decide +kernel

def polpaPenaltyOffenceText : StatutoryText :=
  { act := "Publication of Laws of Pakistan Act, 2016"
    citation := "Sections 19, 20(1)-(2), 23"
    pdfFile := publicationPdf
    pdfPage := 9
    verbatim := "direct the person to pay a penalty of an amount which may extend to fifty thousand rupees. | (2) In case of recurring breach as specified in sub-section (1), the person shall be subject to a penalty which may extend to one hundred thousand rupees. | Any person who publishes a law of Pakistan without registration under this Act shall be punished with | fine which may extend to three hundred thousand rupees | Any person who publishes a law of Pakistan without obtaining review and certificate of accuracy under this Act shall be punished with | fine which may extend to one hundred thousand rupees. | within fifteen days of the date of receipt of the order, prefer an appeal to the concerned appellate committee and the decision of the concerned appellate committee thereon shall be final." }

/-- Section 19 administrative penalty ceiling. -/
def polpaS19Ceiling (recurring : Bool) : Nat := if recurring then 100000 else 50000

/-- Section 20 offences are fine-only since Act XXIII of 2022 omitted imprisonment. -/
def polpaS20Unregistered : Punishment :=
  { minTermMonths := 0, maxTermMonths := 0, minFine := 0, maxFine := some 300000,
    combination := .fineOnly }

def polpaS20Uncertified : Punishment :=
  { polpaS20Unregistered with maxFine := some 100000 }

def polpaAppealTimely (daysSinceReceipt : Nat) : Bool := withinLimit daysSinceReceipt 15

theorem polpa_penalties_and_appeal :
    polpaS19Ceiling false = 50000 ∧ polpaS19Ceiling true = 100000 ∧
    lawfulSentence polpaS20Unregistered 0 300000 = true ∧
    lawfulSentence polpaS20Unregistered 0 300001 = false ∧
    lawfulSentence polpaS20Uncertified 0 100001 = false ∧
    polpaAppealTimely 15 = true ∧ polpaAppealTimely 16 = false := by
  decide +kernel

theorem polpa_no_imprisonment (months fine : Nat) (h : 0 < months) :
    lawfulSentence polpaS20Unregistered months fine = false :=
  lawfulSentence_fineOnly_no_term polpaS20Unregistered rfl months fine h

/-! ## 9. Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011 -/

def reaScopeText : StatutoryText :=
  { act := "Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011"
    citation := "Sections 1(3)-(4), 2(d)-(e), 3(1)"
    pdfFile := arbitrationPdf
    pdfPage := 2
    verbatim := "(3) It shall apply to arbitration agreements made before, on or after the date of commencement of this Act. | (4) It shall not apply to foreign arbitral awards made before the 14th day of July, 2005. | means a High Court and such other superior court in Pakistan as may be notified by the Federal Government in the official Gazette | means a foreign arbitral award made in a Contracting State and such other State as may be notified by the Federal Government, in the official Gazette. | the Court shall exercise exclusive jurisdiction to adjudicate and settle matters related to or arising from this Act." }

/-- Section 1(4) temporal gate (award dates as `yyyymmdd`) for an award that already qualifies
as a `"foreign arbitral award"` under s. 2(e) (made in a Contracting State or another State
notified by the Federal Government in the official Gazette). -/
def reaAppliesToAward (awardDate : Nat) : Bool := decide (20050714 ≤ awardDate)

/-- Combined s. 2(e) origin gate and s. 1(4) temporal gate for Act coverage of a foreign award. -/
def reaAwardCovered (madeInContractingOrNotifiedState : Bool) (awardDate : Nat) : Bool :=
  madeInContractingOrNotifiedState && reaAppliesToAward awardDate

theorem rea_award_date_boundary :
    reaAppliesToAward 20050714 = true ∧ reaAppliesToAward 20050713 = false ∧
    reaAwardCovered true 20050714 = true ∧ reaAwardCovered false 20050714 = false := by
  decide +kernel

def reaStayEnforcementText : StatutoryText :=
  { act := "Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011"
    citation := "Sections 4(1)-(2), 5(1), 6(1), 7, 8"
    pdfFile := arbitrationPdf
    pdfPage := 3
    verbatim := "(1) A party to an arbitration agreement against whom legal proceedings have been brought in respect of a matter which is covered by the arbitration agreement may, upon notice to the other party to the proceedings, apply to the court in which the proceedings have been brought to stay the proceedings in so far as they concern that matter. | (2) On an application under sub-section (1), the court shall refer the parties to arbitration, unless it finds that the arbitration agreement is null and void, in operative or incapable of being performed. | The party applying for recognition and enforcement of foreign arbitral award under this Act shall, at the time of the application, furnish documents to the Court in accordance with Article IV of the Convention. | the Court shall recognise and enforce the award in the same manner as a judgment or order of a court in Pakistan. | The recognition and enforcement of a foreign arbitral award shall not be refused except in accordance with Article V of the Convention. | In the event of any inconsistency between this Act and the Convention, the Convention shall prevail to the extent of the inconsistency." }

/-- Section 4(1)-(2): distinguishes the **stay application** under s. 4(1) (made by the party
against whom legal proceedings were brought, upon notice to the other party, in respect of a
covered matter) from the court's mandatory **referral** to arbitration under s. 4(2) (which is
required on such an application unless the court finds the arbitration agreement null and void,
inoperative, or incapable of being performed). -/
def reaMustRefer (matterCovered appliedByDefendantWithNotice nullAndVoid inoperative
    incapable : Bool) : Bool :=
  matterCovered && appliedByDefendantWithNotice && !nullAndVoid && !inoperative && !incapable

theorem rea_referral_mandatory :
    reaMustRefer true true false false false = true ∧
    reaMustRefer true false false false false = false ∧
    reaMustRefer true true false true false = false := by
  decide +kernel

def reaArticleIVText : StatutoryText :=
  { act := "Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011"
    citation := "Schedule, Article IV(1)-(2)"
    pdfFile := arbitrationPdf
    pdfPage := 5
    verbatim := "1. To obtain the recognition and enforcement mentioned in the preceding article, the party applying for recognition and enforcement shall, at the time of the application, supply: | (a) The duly authenticated original award or a duly certified copy thereof | (b) The original agreement referred to in article II or a duly certified copy thereof. | 2. If the said award or agreement is not made in an official language of the country in which the award is relied upon, the party applying for recognition and enforcement of the award shall produce a translation of these documents into such language." }

def reaArticleV1Text : StatutoryText :=
  { act := "Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011"
    citation := "Schedule, Article V(1)(a)-(e), V(2)"
    pdfFile := arbitrationPdf
    pdfPage := 5
    verbatim := "1. Recognition and enforcement of the award may be refused, at the request of the party against whom it is invoked, only if that party furnishes to the competent authority where the recognition and enforcement is sought, proof that | (a) The parties to the agreement referred to in article II were, under the law applicable to them, under some incapacity, or the said agreement is not valid under the law to which the parties have subjected it or, failing any indication thereon, under the law of the country where the award was made | (b) The party against whom the award is invoked was not given proper notice of the appointment of the arbitrator or of the arbitration proceedings or was otherwise unable to present his case | (c) The award deals with a difference not contemplated by or not falling within the terms of the submission to arbitration, or it contains decisions on matters beyond the scope of the submission to arbitration, provided that, if the decisions on matters submitted to arbitration, can be separated from those not so submitted, that part of the award which contains decisions on matters submitted to arbitration may be recognized and enforced | (d) The composition of the arbitral authority or the arbitral procedure was not in accordance with the agreement of the parties, or, failing such agreement, was not in accordance with the law of the country where the arbitration took place | (e) The award has not yet become binding on the parties, or has been set aside or suspended by a competent authority if the country in which, or under the law of which, that award was made. | 2. Recognition and enforcement of an arbitral award may also be refused if the competent authority in the country where recognition and enforcement is sought finds that" }

def reaArticleV2Text : StatutoryText :=
  { act := "Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011"
    citation := "Schedule, Article V(2)(a)-(b)"
    pdfFile := arbitrationPdf
    pdfPage := 6
    verbatim := "(a) The subject matter of the difference is not capable of settlement by arbitration under the law of that country | (b) The recognition or enforcement of the award would be contrary to the public policy of that country." }

def reaArticleVIText : StatutoryText :=
  { act := "Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011"
    citation := "Schedule, Article VI"
    pdfFile := arbitrationPdf
    pdfPage := 6
    verbatim := "If an application for the setting, aside or suspension of the award has been made to a competent authority referred to in article V (1) (e), the authority before which the award is sought to be relied upon may, if it considers it proper, adjourn the decision on the enforcement of the award and may also, on the application of the party claiming enforcement of the award, order the other party to give suitable security." }

/-- Article V(1) grounds: requested and proved by the party resisting enforcement. -/
inductive V1Ground where
  | incapacityOrInvalidAgreement
  | noProperNoticeOrUnableToPresent
  | beyondSubmission
  | irregularTribunalOrProcedure
  | notBindingSetAsideOrSuspended
  deriving DecidableEq, Repr

/-- Article V(2) grounds: found by the enforcing court itself. -/
inductive V2Ground where
  | notArbitrable
  | publicPolicy
  deriving DecidableEq, Repr

def reaV1Grounds : List V1Ground :=
  [.incapacityOrInvalidAgreement, .noProperNoticeOrUnableToPresent, .beyondSubmission,
   .irregularTribunalOrProcedure, .notBindingSetAsideOrSuspended]

def reaV2Grounds : List V2Ground := [.notArbitrable, .publicPolicy]

theorem rea_refusal_grounds_count : reaV1Grounds.length = 5 ∧ reaV2Grounds.length = 2 := by
  decide +kernel

structure EnforcementCase where
  /-- V(1) grounds the resisting party asked for and proved. -/
  provedByResistingParty : List V1Ground
  /-- V(1) matters the court notices of its own motion (not a refusal basis). -/
  noticedByCourtOnly : List V1Ground
  /-- V(2) grounds the court finds. -/
  foundByCourt : List V2Ground
  /-- Whether the applicant furnished the Art. IV documents (duly authenticated award,
  arbitration agreement, and any required certified translation) under s. 5(1). -/
  authenticatedDocsFurnished : Bool
  /-- Whether the enforcing court has adjourned the decision under Art. VI pending a set-aside
  or suspension application before a competent Art. V(1)(e) authority (the Convention prevails
  under s. 8). -/
  pendingSetAsideAdjournedUnderArtVI : Bool
  deriving DecidableEq, Repr

/-- Refusal is discretionary ("may") and only on proved Art. V(1) or court-found Art. V(2)
grounds (s. 7). -/
def reaMayRefuse (c : EnforcementCase) : Bool :=
  !c.provedByResistingParty.isEmpty || !c.foundByCourt.isEmpty

/-- Section 7 / Article V: no Article V refusal ground is established (this checks non-refusal
under Art. V only; complete immediate enforcement also requires Art. IV documents under s. 5(1)
and no Art. VI adjournment). -/
def reaNoArtVRefusalGround (c : EnforcementCase) : Bool := !reaMayRefuse c

/-- Sections 5(1), 6(1), 7, 8 and Articles IV-VI: immediate mandatory recognition and
enforcement requires furnished Art. IV documents, absence of any Art. V refusal ground, and
absence of an Art. VI adjournment pending set-aside or suspension proceedings. -/
def reaMustEnforceNow (c : EnforcementCase) : Bool :=
  c.authenticatedDocsFurnished && reaNoArtVRefusalGround c &&
    !c.pendingSetAsideAdjournedUnderArtVI

/-- Article V(1)(c) proviso: partial severance applies only when the resisting party has
actually proved `beyondSubmission` (not vacuously when no V(1) ground is proved), no other
Art. V(1) or V(2) ground applies, the submitted matters are separable, Art. IV documents are
furnished, and the decision is not adjourned under Art. VI. -/
def reaPartEnforceable (c : EnforcementCase) (separable : Bool) : Bool :=
  !c.provedByResistingParty.isEmpty &&
    c.provedByResistingParty.all (· == .beyondSubmission) &&
    separable && c.foundByCourt.isEmpty &&
    c.authenticatedDocsFurnished && !c.pendingSetAsideAdjournedUnderArtVI

theorem rea_refusal_logic :
    reaNoArtVRefusalGround ⟨[], [.noProperNoticeOrUnableToPresent], [], false, true⟩ = true ∧
    reaMustEnforceNow ⟨[], [.noProperNoticeOrUnableToPresent], [], true, false⟩ = true ∧
    reaMustEnforceNow ⟨[], [], [], false, false⟩ = false ∧
    reaMustEnforceNow ⟨[], [], [], true, true⟩ = false ∧
    reaMayRefuse ⟨[.notBindingSetAsideOrSuspended], [], [], true, false⟩ = true ∧
    reaMayRefuse ⟨[], [], [.publicPolicy], true, false⟩ = true ∧
    reaPartEnforceable ⟨[], [], [], true, false⟩ true = false ∧
    reaPartEnforceable ⟨[.beyondSubmission], [], [], true, false⟩ true = true ∧
    reaPartEnforceable ⟨[.beyondSubmission], [], [], true, false⟩ false = false ∧
    reaPartEnforceable ⟨[.beyondSubmission], [], [], false, false⟩ true = false ∧
    reaPartEnforceable ⟨[.beyondSubmission], [], [], true, true⟩ true = false ∧
    reaPartEnforceable ⟨[.beyondSubmission, .incapacityOrInvalidAgreement], [], [], true, false⟩
      true = false := by
  decide +kernel

/-- A V(1) ground the resisting party did not prove, with no V(2) ground, never authorizes
refusal; with Art. IV documents furnished and no Art. VI adjournment, immediate enforcement is
mandatory, whereas missing Art. IV documents or an Art. VI adjournment prevents immediate
enforcement. -/
theorem rea_no_ground_must_enforce (court : List V1Ground) (docs adj : Bool) :
    reaNoArtVRefusalGround ⟨[], court, [], docs, adj⟩ = true ∧
    reaMustEnforceNow ⟨[], court, [], true, false⟩ = true ∧
    reaMustEnforceNow ⟨[], court, [], false, adj⟩ = false ∧
    reaMustEnforceNow ⟨[], court, [], docs, true⟩ = false ∧
    reaPartEnforceable ⟨[], court, [], docs, adj⟩ true = false := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  unfold reaMustEnforceNow reaNoArtVRefusalGround reaMayRefuse
  cases docs <;> rfl

/-! ## 10. State Immunity Ordinance, 1981 -/

def sioGeneralText : StatutoryText :=
  { act := "State Immunity Ordinance, 1981"
    citation := "Sections 3, 4(1)-(2)"
    pdfFile := immunityPdf
    pdfPage := 3
    verbatim := "(1) A State is immune from the jurisdiction of the Courts of Pakistan except as hereinafter provided. | (2) A Court shall give effect to the immunity conferred by sub-section (1) even if the State does not appear in the proceedings in question. | (1) A State is not immune as respects proceedings in respect of which it has submitted to jurisdiction. | but a provision in any agreement that it is to be governed by the law of Pakistan shall not be deemed to be a submission." }

/-- The exceptions of ss. 4-12. The Ordinance has no personal-injury or tangible-property
exception. -/
inductive SioException where
  | submission | commercialOrPakistanContract | employment | property | intellectualProperty
  | bodyCorporate | arbitration | commercialShip | taxesAndRates
  deriving DecidableEq, Repr

def SioException.section : SioException → Nat
  | .submission => 4 | .commercialOrPakistanContract => 5 | .employment => 6
  | .property => 7 | .intellectualProperty => 8 | .bodyCorporate => 9 | .arbitration => 10
  | .commercialShip => 11 | .taxesAndRates => 12

def sioExceptions : List SioException :=
  [.submission, .commercialOrPakistanContract, .employment, .property, .intellectualProperty,
   .bodyCorporate, .arbitration, .commercialShip, .taxesAndRates]

theorem sio_exception_sections :
    sioExceptions.map SioException.section = [4, 5, 6, 7, 8, 9, 10, 11, 12] := rfl

/-- Section 3: immune unless some exception applies (appearance is irrelevant, s. 3(2)). -/
def sioImmune (applicableExceptions : List SioException) : Bool := applicableExceptions.isEmpty

theorem sio_default_immune : sioImmune [] = true ∧ sioImmune [.arbitration] = false := by
  decide +kernel

def sioSubmissionText : StatutoryText :=
  { act := "State Immunity Ordinance, 1981"
    citation := "Section 4(3)-(5)"
    pdfFile := immunityPdf
    pdfPage := 4
    verbatim := "(a) if it has instituted the proceedings | (b) subject to sub-section (4) it has intervened or taken any step in the proceedings. | (i) claiming immunity | (ii) asserting an interest in property in circumstances such that the State would have been entitled to immunity if the proceedings had been brought against it | (b) to any step taken by the State in ignorance of the facts entitling it to immunity if those facts could not reasonably have been ascertained and immunity is claimed as soon as reasonably practicable. | (5) A submission in respect of any proceedings extends to any appears but not to any counter claim unless it arises out of the same legal relationship or facts as the claim." }

inductive SioAgreementTerm where
  | none | submitsToJurisdiction | choiceOfPakistaniLaw
  deriving DecidableEq, Repr

structure SioSubmission where
  agreement : SioAgreementTerm
  instituted : Bool
  tookStep : Bool
  /-- The intervention/step was taken ONLY to claim immunity (s. 4(4)(a)(i)). -/
  stepOnlyToClaimImmunity : Bool
  /-- The intervention/step was taken ONLY to assert an interest in property (s. 4(4)(a)(ii)). -/
  stepOnlyToAssertPropertyInterest : Bool
  /-- Whether the State would have been entitled to immunity had the proceedings been brought
  directly against it (required for property-interest intervention under s. 4(4)(a)(ii)). -/
  wouldHaveHadImmunityInDirectSuit : Bool
  /-- Step in excusable ignorance, immunity claimed promptly (s. 4(4)(b)). -/
  excusableIgnorance : Bool
  deriving DecidableEq, Repr

/-- Section 4(1)-(4): agreed or deemed submission to jurisdiction (mere choice of Pakistani law
is not submission under s. 4(2)). Under s. 4(4)(a), intervention/steps do not constitute
submission when taken ONLY to claim immunity (clause (i)), OR ONLY to assert a property
interest in circumstances where the State would have had immunity in a direct suit (clause
(ii)); or in excusable ignorance with prompt immunity claim under s. 4(4)(b). Note s. 4(5): a
submission extends to appeals ("appears" [sic]) but not to any counter-claim unless it arises
out of the same legal relationship or facts as the claim. -/
def sioSubmitted (s : SioSubmission) : Bool :=
  s.agreement == .submitsToJurisdiction || s.instituted ||
    (s.tookStep &&
      !s.stepOnlyToClaimImmunity &&
      !(s.stepOnlyToAssertPropertyInterest && s.wouldHaveHadImmunityInDirectSuit) &&
      !s.excusableIgnorance)

/-- Section 4(5): a submission extends to a counter-claim only if it arises out of the same
legal relationship or facts as the claim. -/
def sioSubmissionCoversCounterclaim (submitted sameRelationshipOrFacts : Bool) : Bool :=
  submitted && sameRelationshipOrFacts

theorem sio_submission_cases :
    sioSubmitted ⟨.choiceOfPakistaniLaw, false, false, false, false, false, false⟩ = false ∧
    sioSubmitted ⟨.submitsToJurisdiction, false, false, false, false, false, false⟩ = true ∧
    sioSubmitted ⟨.none, false, true, true, false, false, false⟩ = false ∧
    sioSubmitted ⟨.none, false, true, false, true, true, false⟩ = false ∧
    sioSubmitted ⟨.none, false, true, false, true, false, false⟩ = true ∧
    sioSubmitted ⟨.none, false, true, false, false, false, true⟩ = false ∧
    sioSubmitted ⟨.none, false, true, false, false, false, false⟩ = true ∧
    sioSubmitted ⟨.none, true, false, false, false, false, false⟩ = true ∧
    sioSubmissionCoversCounterclaim true true = true ∧
    sioSubmissionCoversCounterclaim true false = false := by
  decide +kernel

def sioCommercialText : StatutoryText :=
  { act := "State Immunity Ordinance, 1981"
    citation := "Section 5(1)-(2)"
    pdfFile := immunityPdf
    pdfPage := 4
    verbatim := "(a) a commercial transaction entered into by the State | (b) an obligation of the State which by virtue of a contract, which may or may not be a commercial transaction, falls to be performed wholly or partly in Pakistan. | (2) Sub-section (1) does not apply to a contract of employment between a State and an individual or if the parties to the dispute are States or have otherwise agreed in writing | and clause (b) of that subsection does not apply if the contract, not being a commercial transaction, was made in the territory of the State concerned and the obligation in question is governed by its administrative law." }

structure SioContract where
  commercialTransaction : Bool
  performedInPakistan : Bool
  employmentContract : Bool
  betweenStates : Bool
  agreedOtherwiseInWriting : Bool
  madeInStateUnderAdministrativeLaw : Bool
  deriving DecidableEq, Repr

def sioS5Applies (c : SioContract) : Bool :=
  !c.employmentContract && !c.betweenStates && !c.agreedOtherwiseInWriting &&
    (c.commercialTransaction ||
      (c.performedInPakistan &&
        !(!c.commercialTransaction && c.madeInStateUnderAdministrativeLaw)))

theorem sio_s5_cases :
    sioS5Applies ⟨true, false, false, false, false, false⟩ = true ∧
    sioS5Applies ⟨false, true, false, false, false, false⟩ = true ∧
    sioS5Applies ⟨false, true, false, false, false, true⟩ = false ∧
    sioS5Applies ⟨true, true, true, false, false, false⟩ = false ∧
    sioS5Applies ⟨true, true, false, true, false, false⟩ = false := by
  decide +kernel

def sioEmploymentText : StatutoryText :=
  { act := "State Immunity Ordinance, 1981"
    citation := "Section 6(1)-(4)"
    pdfFile := immunityPdf
    pdfPage := 5
    verbatim := "(1) A State is not immune as respects proceedings relating to a contract of employment between a State and an individual where the contract was made, or the work is to be wholly or partly performed in Pakistan | (a) at the time when the proceedings are brought the individual is a national of the State concerned | (b) at the time when the contract was made the individual was neither a citizen of Pakistan nor habitually resident in Pakistan | (c) the parties to the contract have otherwise agreed in writing. | (3) Where the work is for an office, agency or establishment maintained by the State in Pakistan for commercial purposes, clauses (a) and (b) of sub-section (2) do not exclude the application of sub-section (1) unless the individual was, at the time when the contract was made, habitually resident in that State. | (4) Clause (c) of sub-section (2) does not exclude the application of sub-section (1) where the law of Pakistan requires the proceedings to be brought before a Court in Pakistan." }

structure SioEmployment where
  madeInPakistan : Bool
  workInPakistan : Bool
  nationalOfStateAtProceedings : Bool
  pakistaniCitizenOrResidentAtContract : Bool
  agreedOtherwiseInWriting : Bool
  commercialOffice : Bool
  habituallyResidentInStateAtContract : Bool
  pakistaniLawRequiresPakistaniCourt : Bool
  /-- Mission or consular-post member (s. 17(1)(a)). -/
  missionOrConsularMember : Bool
  deriving DecidableEq, Repr

def sioS6Applies (e : SioEmployment) : Bool :=
  !e.missionOrConsularMember && (e.madeInPakistan || e.workInPakistan) &&
    !((e.nationalOfStateAtProceedings || !e.pakistaniCitizenOrResidentAtContract) &&
      !(e.commercialOffice && !e.habituallyResidentInStateAtContract)) &&
    !(e.agreedOtherwiseInWriting && !e.pakistaniLawRequiresPakistaniCourt)

def sioLocalHire : SioEmployment :=
  { madeInPakistan := true, workInPakistan := true, nationalOfStateAtProceedings := false,
    pakistaniCitizenOrResidentAtContract := true, agreedOtherwiseInWriting := false,
    commercialOffice := false, habituallyResidentInStateAtContract := false,
    pakistaniLawRequiresPakistaniCourt := false, missionOrConsularMember := false }

/-- A State national hired for a commercial office, not habitually resident in the State when
the contract was made. -/
def sioNationalAtCommercialOffice : SioEmployment :=
  { sioLocalHire with nationalOfStateAtProceedings := true, commercialOffice := true }

theorem sio_s6_cases :
    sioS6Applies sioLocalHire = true ∧
    sioS6Applies { sioLocalHire with nationalOfStateAtProceedings := true } = false ∧
    sioS6Applies sioNationalAtCommercialOffice = true ∧
    sioS6Applies { sioNationalAtCommercialOffice with
                   habituallyResidentInStateAtContract := true } = false ∧
    sioS6Applies { sioLocalHire with agreedOtherwiseInWriting := true } = false ∧
    sioS6Applies { sioLocalHire with agreedOtherwiseInWriting := true,
                                     pakistaniLawRequiresPakistaniCourt := true } = true ∧
    sioS6Applies { sioLocalHire with missionOrConsularMember := true } = false := by
  decide +kernel

def sioMissionStaffText : StatutoryText :=
  { act := "State Immunity Ordinance, 1981"
    citation := "Section 17(1)(a), (2)"
    pdfFile := immunityPdf
    pdfPage := 10
    verbatim := "(a) section 6 does not apply to proceedings concerning the employment of the members of a mission | (2) This Ordinance does not apply to | (a) proceedings relating to anything done by or in relation to the armed forces of a State while present in Pakistan | (b) criminal proceedings | (c) proceedings relating to taxation other than those mentioned in section 12." }

def sioArbitrationIPText : StatutoryText :=
  { act := "State Immunity Ordinance, 1981"
    citation := "Sections 8(c), 10"
    pdfFile := immunityPdf
    pdfPage := 6
    verbatim := "(c) the right to use a trade or business name in Pakistan. | (1) Where a State has agreed in writing to submit a dispute which has arisen, or may arise, to arbitration, the State is not immune as respects proceedings in the courts of Pakistan which relate to the arbitration. | (2) Sub-section (1) has effect subject to the provisions of the arbitration agreement and does not apply to an arbitration agreement between States." }

/-- Section 10(1)-(2): arbitration exception applies where a State agreed in writing to submit
the dispute to arbitration, the arbitration agreement is not between States, and the provisions
of the arbitration agreement do not exclude or limit the exception ("has effect subject to the
provisions of the arbitration agreement"). -/
def sioS10Applies (agreedInWriting betweenStates agreementExcludesException : Bool) : Bool :=
  agreedInWriting && !betweenStates && !agreementExcludesException

def sioShipsText : StatutoryText :=
  { act := "State Immunity Ordinance, 1981"
    citation := "Section 11(2)-(3)"
    pdfFile := immunityPdf
    pdfPage := 7
    verbatim := "if, at the time when the cause of action arose, the ship was in use or intended for use for commercial purposes. | clause (a) of sub-section (2) does not apply as respects the first-mentioned ship unless, at the time when the cause of action relating to the other ship arose, both ships were in use or intended for use for commercial purposes." }

/-- An action in rem against a State ship; `otherShip = some b` when the claim concerns another
State ship, whose commercial use at the cause of action is `b`. -/
def sioInRemExceptionApplies (arrestedShipCommercial : Bool) (otherShip : Option Bool) : Bool :=
  match otherShip with
  | none => arrestedShipCommercial
  | some b => arrestedShipCommercial && b

theorem sio_ships_and_arbitration :
    sioInRemExceptionApplies true none = true ∧ sioInRemExceptionApplies false none = false ∧
    sioInRemExceptionApplies true (some false) = false ∧
    sioInRemExceptionApplies true (some true) = true ∧
    sioS10Applies true false false = true ∧
    sioS10Applies true true false = false ∧
    sioS10Applies true false true = false ∧
    sioS10Applies false false false = false := by
  decide +kernel

def sioServiceText : StatutoryText :=
  { act := "State Immunity Ordinance, 1981"
    citation := "Section 13(2)-(7)"
    pdfFile := immunityPdf
    pdfPage := 8
    verbatim := "(2) Any proceedings in Court shall not commence earlier than two months after the date on which the notice or document is received as aforesaid. | (3) A State which appears in proceedings cannot thereafter object that sub-section (1) has not been complied with as respects those proceedings. | (4) No judgment in default of appearance shall be given against a State except on proof that sub-section (1) has been complied with and that the time for the commencement of proceedings specified in sub-section (2) has elapsed. | the time for applying to have the judgment set aside shall begin to run two months after the date on which the copy of the judgment is received at the latter Ministry. | (6) Sub-section (1) does not prevent the service of a notice or other document in any manner to which the State agreed and sub-sections (2) and (4) do dot apply where service is effected in any such manner. | (7) The preceding provisions of this section shall not be construed as applying to proceedings against the State by way of a counter-claim or to an action in rem." }

inductive SioService where
  | viaForeignMinistry | agreedManner
  deriving DecidableEq, Repr

/-- Section 13(2), (6), (7): whole months since the foreign ministry received the document. -/
def sioProceedingsMayCommence (service : SioService) (counterclaimOrInRem : Bool)
    (monthsSinceReceipt : Nat) : Bool :=
  counterclaimOrInRem || service == .agreedManner || decide (2 ≤ monthsSinceReceipt)

/-- Section 13(4): default judgment needs proof of service and the elapsed 2 months. -/
def sioDefaultJudgmentAllowed (service : Option SioService) (counterclaimOrInRem : Bool)
    (monthsSinceReceipt : Nat) : Bool :=
  counterclaimOrInRem ||
    (match service with
     | some .agreedManner => true
     | some .viaForeignMinistry => decide (2 ≤ monthsSinceReceipt)
     | none => false)

/-- Section 13(5): the set-aside period starts 2 months after receipt of the judgment copy. -/
def sioSetAsideTimely (monthsSinceJudgmentReceipt setAsidePeriodMonths : Nat) : Bool :=
  withinLimit monthsSinceJudgmentReceipt (2 + setAsidePeriodMonths)

theorem sio_two_month_clocks :
    sioProceedingsMayCommence .viaForeignMinistry false 2 = true ∧
    sioProceedingsMayCommence .viaForeignMinistry false 1 = false ∧
    sioProceedingsMayCommence .agreedManner false 0 = true ∧
    sioProceedingsMayCommence .viaForeignMinistry true 0 = true ∧
    sioDefaultJudgmentAllowed (some .viaForeignMinistry) false 1 = false ∧
    sioDefaultJudgmentAllowed none false 12 = false ∧
    sioSetAsideTimely 3 1 = true ∧ sioSetAsideTimely 4 1 = false := by
  decide +kernel

/-- Ministry service: proceedings never start within the first two months. -/
theorem sio_no_commencement_before_two_months (m : Nat) (h : m < 2) :
    sioProceedingsMayCommence .viaForeignMinistry false m = false := by
  unfold sioProceedingsMayCommence
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

def sioExecutionText : StatutoryText :=
  { act := "State Immunity Ordinance, 1981"
    citation := "Section 14(2)-(3)"
    pdfFile := immunityPdf
    pdfPage := 8
    verbatim := "(a) relief shall not be given against a State by way of injunction or order for specific performance or for the recovery of land or other property | (b) the property of a State, not being property which is for the time being in use or intended for use for commercial purposes, shall not be subject to any process for the enforcement of a judgment or arbitration award or, in an action in rem, for its arrest, detention or sale. | (3) Sub-section (2) does not prevent the giving of any relief or the issue of any process with the written consent of the State concerned | and any such consent, which may be contained in a prior agreement, may be expressed so as to apply to a limited extent or generally: | Provided that a provision merely submitting to the jurisdiction of the courts shall not be deemed to be a consent for the purposes of this sub-section." }

def sioCentralBankText : StatutoryText :=
  { act := "State Immunity Ordinance, 1981"
    citation := "Section 15(2), (4)"
    pdfFile := immunityPdf
    pdfPage := 9
    verbatim := "A separate entity is immune from the jurisdiction of the courts of Pakistan if, and only if | (a) the proceedings relate to anything done by it in the exercise of sovereign authority | (b) the circumstances are such that a State would have been so immune. | central bank or other monetary authority shall not be regarded for the purposes of sub-section (3) of section 14 as in use or intended for use for commercial purposes" }

/-- Enforcement process against State property under ss. 14(2)(b), 14(3) and 15(4):
* `inUseOrIntendedForCommercialUse`: property is currently in use **or intended for use** for
  commercial purposes (s. 14(2)(b));
* `centralBankOrMonetaryAuthorityProperty`: property of a State's central bank **or other
  monetary authority**, which s. 15(4) deems never in use or intended for use for commercial
  purposes (s. 15(4) cites s. 14(3), though the commercial-use test sits in s. 14(2)(b));
* `writtenConsentForThisProcessAndProperty`: written consent by the State specifically covering
  **this relief/process against this property** (s. 14(3) expressly permits consent to be
  expressed to apply to a limited extent or generally);
* `consentIsMereSubmission`: a provision merely submitting to the jurisdiction of the courts is
  never deemed consent under the s. 14(3) proviso. -/
def sioExecutionAllowed (inUseOrIntendedForCommercialUse centralBankOrMonetaryAuthorityProperty
    writtenConsentForThisProcessAndProperty consentIsMereSubmission : Bool) : Bool :=
  (inUseOrIntendedForCommercialUse && !centralBankOrMonetaryAuthorityProperty) ||
    (writtenConsentForThisProcessAndProperty && !consentIsMereSubmission)

theorem sio_execution_cases :
    sioExecutionAllowed true false false false = true ∧
    sioExecutionAllowed false false false false = false ∧
    sioExecutionAllowed true true false false = false ∧
    sioExecutionAllowed false false true true = false ∧
    sioExecutionAllowed false true true false = true := by
  decide +kernel

/-- A submission clause alone never opens State property to execution. -/
theorem sio_submission_is_not_execution_waiver
    (inUseOrIntendedForCommercialUse centralBankOrMonetaryAuthorityProperty : Bool)
    (h : (inUseOrIntendedForCommercialUse && !centralBankOrMonetaryAuthorityProperty) = false) :
    sioExecutionAllowed inUseOrIntendedForCommercialUse centralBankOrMonetaryAuthorityProperty
      true true = false := by
  unfold sioExecutionAllowed
  rw [h]
  rfl

def sioSeparateEntityImmune (sovereignAuthority stateWouldBeImmune : Bool) : Bool :=
  sovereignAuthority && stateWouldBeImmune

theorem sio_separate_entity :
    sioSeparateEntityImmune true true = true ∧ sioSeparateEntityImmune false true = false ∧
    sioSeparateEntityImmune true false = false := by
  decide +kernel

end Statutes.SpecialRightsHealthAndClimate
