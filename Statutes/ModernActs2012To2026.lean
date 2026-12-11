import Statutes.Source

/-! # Fourteen federal enactments, 2012–2026: rules, clocks, compositions and penalty bands

Formalization of the exact numerical and structural rules of fourteen federal enactments, read
directly from the official primary-source PDFs in `src-data/pdfs/`. Every formalized rule sits
directly below a `StatutoryText` giving the Act, the provision, the PDF file, the PDF page and a
verbatim quotation (several excerpts of one page are joined with ` | `, in page order).

1. **Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection
   and Recovery of Penalty) Ordinance, 2026 (Ord. VI of 2026)** — ICT only. Fixed civil penalty
   of Rs. 2,000,000 for each damaged camera or item (s. 3(1)), joint and several (s. 3(2));
   organiser's liability for the complete cost, with two heads it must include (s. 4);
   Assessment Officer not below BPS 17, show-cause notice of not less than 14 days, ex-parte
   proviso (14 days / served twice); payment within 30 days, then recovery as land revenue;
   30-day appeal to the District and Sessions Judge. Two sections are numbered 5.
2. **Islamabad Capital Territory (Prohibition of Plastic Book Covers) Act, 2026 (XXXV of
   2026)** — ICT only. "Book" needs more than two pages; six exemptions; fine not exceeding
   Rs. 50,000 (first offence) and Rs. 100,000 (any subsequent offence); no imprisonment.
3. **Gun and Country Club Act, 2023 (LI of 2023)** — no extent clause. Appointed Administrator:
   2 years, extendable once by 2 (4 at most); Management Committee of 8 listed members (3
   nominated for 2 years, extendable by 1; 5 office-holders), no quorum fixed; financial year
   to 30 June; audited report within 6 months; rules / regulations / protocols by three bodies.
4. **Trained Paramedical Staff Facility Act, 2023 (XXX of 2023)** — ICT only. Institutions of
   at least 30 enrolled students; warning, then fine up to Rs. 100,000, then imprisonment for
   six months.
5. **Day Care Centres Act, 2023** (Act number printed blank) — ICT only. Establishments of at
   least 70 employees; the same three-rung ladder.
6. **Access to the Media (Deaf) Persons Act, 2022 (XL of 2022)** — whole of Pakistan.
   Interpreters for news after 6 months and for all other programmes after 1 year; rules in 2
   months, Board in 3, interpreters in 6; Board of 11 fixed seats plus two open clauses, hearing
   representatives capped at 10% of the deaf representatives; meetings at least every 6 months,
   quorum of fifty percent (stated twice), decisions by the majority of the members present,
   casting vote on a tie, requisition by one-fourth with a 7-day clock; fine of Rs. 3,000 to Rs.
   20,000 per day; after more than six months of continuous violation, up to 5 years or a fine of
   at least Rs. 100,000 per month with no expressed ceiling; 3-year sunset on
   removal-of-difficulties orders.
7. **Dyslexia Special Measures Act, 2022 (XXIV of 2022)** — ICT only. "Child" below 18;
   screening at admission; therapist training at least once a calendar year; rules within 120
   days; no offence or penalty.
8. **National Assembly Secretariat Employees Act, 2018 (VII of 2018)**, as amended — applies to
   employees wherever they are. Strength capped at 400% of the Assembly's membership, with 18
   months for the existing strength to come down and no post created above the cap; BPS-15 and
   below through the Departmental Selection Committee, BPS-16 and above through the Federal
   Public Service Commission with a 6-month fallback; deputation 3 + 2 years, 5-year retention
   cap, no absorption; 19 of 31 sections omitted.
9. **Senate Secretariat Services Act, 2017 (XXII of 2017)**, as amended — applies to employees
   wherever they are. BPS-17 through the Commission, BPS-16 and below by rules, no direct
   recruitment in BPS-18 and above; contracts on three grounds (in BPS-18 and above up to 3 years
   and never extended, otherwise never extended beyond 3 years); probation of at most 2 years
   plus an extension of at most 1; confirmation from the later of two dates; retirement on the
   date directed in public interest after 25 years' service, or at 60; 30-day appeal, review and
   representation clocks with different starting events.
10. **Costs of Litigation Act, 2017 (XVII of 2017)** — ICT only, in notified courts from notified
    dates. Civil adjournment costs of not less than Rs. 5,000 per adjournment (two provisos, the
    Government not liable); criminal adjournment costs of not less than Rs. 10,000; "twenty five
    thousand" replaced by "one hundred thousand" in s. 250(2) of the Code of Criminal Procedure;
    markup on actual costs within the prescribed limit; mandatory special costs.
11. **Islamabad Subordinate Judiciary Service Tribunal Act, 2016 (V of 2016)** — no extent
    clause. Tribunal of 3 High Court judges, Bench of 2 that must be unanimous, majority in the
    full Tribunal; appeal within 30 days of communication or 6 months of establishment,
    whichever is later, with ss. 5 and 12 of the Limitation Act, 1908 applied by s. 8; 90-day
    wait after a departmental remedy; review within 30 days, decided within 30 days.
12. **Global Climate-Change Impact Studies Centre Act, 2013 (XVII of 2013)**, as amended — whole
    of Pakistan. Board of 19 seats fixed in number plus two open entries; 3-year term and one
    more; quarterly meetings on two weeks' notice; quorum of fifty per cent; casting vote;
    circulation by a majority of all members; annual report within 90 days; accounts meeting
    within 6 months.
13. **Islamabad Capital Territory Private Educational Institutions (Registration and
    Regulation) Act, 2013 (XI of 2013)** — ICT only. Authority of a Chairman and two Members
    (which may be increased); 90-day continuation of existing institutions; 30-day inspection
    report; 30-day appeal to the Secretary; report after the financial year ends and before
    30 September; up to one year or
    Rs. 5,000 for each day the offence continues, or both.
14. **Pakistan Trade Control of Wild Fauna and Flora Act, 2012 (XIV of 2012)** — whole of
    Pakistan, from a notified date. One to two years or a fine of Rs. 500,000 to Rs. 1,000,000
    (no "or with both"); conditions of export permits, import permits, re-export certificates
    and sea-introduction certificates; transit, personal-effects and exhibition exemptions;
    association of every Province and Gilgit-Baltistan; 48-hour hand-over; six record heads.

**Faithfulness conventions.**
* The printed text is followed literally, including where it is anomalous; each anomaly is
  recorded in the section header of its Act and, where it has content, in a theorem. Nothing is
  filled in from rules, notifications, other statutes or practice. A number the enactment does
  not state (the membership of the National Assembly, the number of Provinces, a count of
  representatives) is a parameter. There is one exception, stated where it is made: s. 15 of
  the Wild Fauna and Flora Act ("all the Provincial Government") is tested against the four
  Provinces named in Article 1(2)(a) of the Constitution, because a caller-supplied list could
  leave a Province out.
* **Clocks.** `timelyAfter` carries a chronological lower bound (an act cannot precede its
  trigger). Where a provision names no starting event, the caller supplies the starting day and
  the section header says so. Days, hours, months and years stay in their statutory units; no
  calendar is implemented, except for s. 18(3) of the Private Educational Institutions Act, which
  names a calendar date ("the 30th September") and is tested on Gregorian dates. An argument
  counting elapsed months or years for a "within" or "not exceeding" test counts a part of a
  month or year as a whole one; an argument for a rule that begins "after" a period counts
  complete months. Each definition says which.
* **General law of limitation.** Every clock is the period on the face of the enactment read
  alone. Only the Subordinate Judiciary Service Tribunal Act itself applies ss. 5 and 12 of the
  Limitation Act, 1908 (to appeals), and only there are excluded time and condonation inputs.
  The Safe City Ordinance's appeal lies to a court. Where s. 29(2) of the Limitation Act, 1908
  governs a period fixed by a special law, its clause (a) applies s. 4, ss. 9 to 18 (which
  include s. 12) and s. 22 so far as the special law does not expressly exclude them, and its
  clause (b) says that the remaining provisions of that Act "shall not apply"; s. 5 (extension
  for sufficient cause) is among those remaining provisions and the Ordinance does not apply
  it. That overlay is not modelled: no condonation is assumed, and no theorem asserts that a
  filing late on the face of the Ordinance is late in law (s. 4 or s. 12 may still save it).
  The other appeals and representations here lie to executive or departmental authorities.
* **Fines without an expressed ceiling.** Section 15(2) of the Access to the Media (Deaf)
  Persons Act fixes a floor and no ceiling. Such a fine is governed by s. 63 of the Pakistan
  Penal Code, 1860 (unlimited, but not excessive), applied to fines under any Act by s. 25 of
  the General Clauses Act, 1897; that standard is not a number and is recorded as
  `maxFineRupees := none`.
* **Fractions.** Percentages and fractions are cross-multiplied with a positive-denominator
  guard; no rounding rule is invented.

Every theorem below is checked by the kernel and depends on no axioms. -/

namespace Statutes.ModernActs2012To2026

private def safeCityPdf : String :=
  "pdfs/administrator5e6eb182e1f508526e9ab38548030f3b-7799b60d4b2e.pdf"
private def plasticPdf : String :=
  "pdfs/administratorfa2fe71988776c3ac9d29a906277c4e7-6a914ff8f6a6.pdf"
private def gunClubPdf : String :=
  "pdfs/administrator3133c8c774386026170de3e9be97888c-67069a1d0ca4.pdf"
private def paramedicPdf : String :=
  "pdfs/administrator4ce0d1f04e054af05c86c1569462a37d-d5ad717cd8ae.pdf"
private def dayCarePdf : String :=
  "pdfs/administratorf5a5a14de0fb9c585fedecae70c40edc-0f30816e1f19.pdf"
private def deafPdf : String :=
  "pdfs/administratorab60438084b9bd5206a6cb3a3acba423-9e66d442997b.pdf"
private def dyslexiaPdf : String :=
  "pdfs/administrator98f975b99a420ddf1c9c58fc4b50efea-4708c92b009d.pdf"
private def nasPdf : String :=
  "pdfs/administrator9029a73af0c041da44400c107135a3da-cc8810c8aa9c.pdf"
private def senatePdf : String :=
  "pdfs/administrator313e18882c62aab054230e7a3f60f745-5dec73f7f54e.pdf"
private def costsPdf : String :=
  "pdfs/administrator3a862450cdd72c28333bf4c2c147d034-f4ff2616257a.pdf"
private def sjtPdf : String :=
  "pdfs/administratorc2e8f678146c3c095181f921a674cf54-c739c97b4210.pdf"
private def gciscPdf : String :=
  "pdfs/administrator83394de8f3fdcb873dcb3ac35f19c59d-9ced3606264a.pdf"
private def peiraPdf : String :=
  "pdfs/administrator7b521557aa16d86b0a700b908bf7adeb-4efe0c5af6b5.pdf"
private def citesPdf : String :=
  "pdfs/administrator079c12644109e51c268c84a5de3fbe50-b464b1e12b6b.pdf"

/-! ## 0. Shared Boolean, clock, fraction, voting and penalty-band machinery

These are modelling devices, not statutory text; every statutory rule below instantiates them
directly under its own verbatim `StatutoryText`. -/

private theorem b_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem b_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem b_and_intro {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

private theorem b_and_false_left {a : Bool} (b : Bool) (h : a = false) : (a && b) = false := by
  rw [h]; rfl

private theorem b_and_false_right (a : Bool) {b : Bool} (h : b = false) : (a && b) = false := by
  rw [h]; cases a <;> rfl

/-- Fifty per cent is one half: `50·t ≤ 100·p` exactly when `t ≤ 2·p`. -/
private theorem fifty_percent_iff_half (t p : Nat) : 50 * t ≤ 100 * p ↔ t ≤ 2 * p := by
  constructor
  · intro h
    have h' : 50 * t ≤ 50 * (2 * p) := by
      rw [← z_mul_assoc]; exact h
    exact Nat.le_of_mul_le_mul_left h' (by decide)
  · intro h
    have h' : 50 * t ≤ 50 * (2 * p) := Nat.mul_le_mul_left 50 h
    rw [← z_mul_assoc] at h'
    exact h'

/-- An act done on day `actDay` is timely against a trigger on `triggerDay` and a clock of
`limit` units (days, or hours where the statute counts hours): it must not precede its trigger
(**chronological lower bound** `triggerDay ≤ actDay`) and must fall within `limit` units of it.
This is the bare arithmetic of a period stated on the face of one enactment; exclusions and
extensions supplied by the general law (Limitation Act, 1908: ss. 4 and 12 where s. 29(2)(a)
brings them in, s. 5 only where the enactment itself applies it) are not
applied by it. -/
def timelyAfter (triggerDay actDay limit : Nat) : Bool :=
  decide (triggerDay ≤ actDay) && decide (actDay ≤ triggerDay + limit)

/-- **Soundness:** a timely act is on or after its trigger and within the clock. -/
theorem timelyAfter_sound {t a l : Nat} (h : timelyAfter t a l = true) : t ≤ a ∧ a ≤ t + l :=
  ⟨of_decide_eq_true (b_and_left h), of_decide_eq_true (b_and_right h)⟩

/-- **Boundary:** the trigger day and the `limit`-th day after it are timely; the next is late. -/
theorem timelyAfter_boundary (t l : Nat) :
    timelyAfter t t l = true ∧ timelyAfter t (t + l) l = true ∧
      timelyAfter t (t + l + 1) l = false :=
  ⟨b_and_intro (decide_eq_true (Nat.le_refl t)) (decide_eq_true (Nat.le_add_right t l)),
   b_and_intro (decide_eq_true (Nat.le_add_right t l)) (decide_eq_true (Nat.le_refl (t + l))),
   b_and_false_right _ (decide_eq_false (Nat.not_succ_le_self (t + l)))⟩

/-- **No act before its trigger:** an appeal, payment or report dated before the event that
starts its clock is never timely, whatever the length of the clock. -/
theorem timelyAfter_premature {t a : Nat} (l : Nat) (h : a < t) : timelyAfter t a l = false :=
  b_and_false_left _ (decide_eq_false (Nat.not_le_of_gt h))

/-- `count` is at least `num/den` of `total`, cross-multiplied so that no rounding rule is
invented (`num * total ≤ den * count`), with a `den > 0` guard. -/
def atLeastFraction (num den count total : Nat) : Bool :=
  decide (0 < den) && decide (num * total ≤ den * count)

theorem atLeastFraction_sound {num den count total : Nat}
    (h : atLeastFraction num den count total = true) : 0 < den ∧ num * total ≤ den * count :=
  ⟨of_decide_eq_true (b_and_left h), of_decide_eq_true (b_and_right h)⟩

/-- **Denominator guard:** a zero denominator never satisfies a fraction threshold. -/
theorem atLeastFraction_zero_den (num count total : Nat) :
    atLeastFraction num 0 count total = false :=
  b_and_false_left _ (decide_eq_false (Nat.lt_irrefl 0))

/-- A quorum of fifty per cent of a body of `total` members: the body must exist (`0 < total`),
no more than the whole body can attend, and `50·total ≤ 100·present` (no rounding rule is
invented: for an odd membership the cross-multiplied test itself demands the next whole member). -/
def halfQuorumMet (present total : Nat) : Bool :=
  decide (0 < total) && decide (present ≤ total) && atLeastFraction 50 100 present total

/-- **Exact content of a fifty-per-cent quorum.** -/
theorem halfQuorumMet_iff (present total : Nat) :
    halfQuorumMet present total = true ↔ 0 < total ∧ present ≤ total ∧ total ≤ 2 * present := by
  constructor
  · intro h
    have h1 := b_and_left h
    exact ⟨of_decide_eq_true (b_and_left h1), of_decide_eq_true (b_and_right h1),
      (fifty_percent_iff_half total present).mp (atLeastFraction_sound (b_and_right h)).2⟩
  · intro h
    exact b_and_intro (b_and_intro (decide_eq_true h.1) (decide_eq_true h.2.1))
      (b_and_intro (decide_eq_true (by decide))
        (decide_eq_true ((fifty_percent_iff_half total present).mpr h.2.2)))

/-- A motion is carried by more ayes than noes, or on an equality of votes by the casting vote
of the person presiding. -/
def carriedWithCastingVote (ayes noes : Nat) (presidingCastsAye : Bool) : Bool :=
  decide (noes < ayes) || (decide (ayes = noes) && presidingCastsAye)

/-- **On a tie the casting vote alone decides.** -/
theorem carried_tie_follows_casting_vote (n : Nat) (cast : Bool) :
    carriedWithCastingVote n n cast = cast := by
  unfold carriedWithCastingVote
  rw [decide_eq_false (Nat.lt_irrefl n), decide_eq_true (rfl : n = n)]
  rfl

/-- **A clear majority carries whatever the casting vote.** -/
theorem carried_clear_majority {ayes noes : Nat} (h : noes < ayes) (cast : Bool) :
    carriedWithCastingVote ayes noes cast = true := by
  unfold carriedWithCastingVote
  rw [decide_eq_true h]
  rfl

/-- Statutory criminal penalty band, as worded by the enactment.
* `maxImprisonMonths = none`: imprisonment is not authorised for the offence.
* `fineAllowed = false`: fine is not authorised.
* `maxFineRupees = none` (with `fineAllowed = true`): the enactment expresses no sum to which
  the fine may extend. Under s. 63 of the Pakistan Penal Code, 1860 such a fine is unlimited but
  "shall not be excessive"; that standard is not a number and is not modelled.
* `minImprisonMonths` / `minFineRupees`: express statutory floors (`0` when none is worded).
* `bothAllowed`: the enactment words "or with both" (`false` for a bare "or"). -/
structure PenaltyBand where
  minImprisonMonths : Nat
  maxImprisonMonths : Option Nat
  minFineRupees     : Nat
  maxFineRupees     : Option Nat
  fineAllowed       : Bool
  bothAllowed       : Bool
  deriving Repr

/-- A positive term of `months` lies within the band's imprisonment limits. -/
def imprisonmentWithinBand (b : PenaltyBand) (months : Nat) : Bool :=
  match b.maxImprisonMonths with
  | none => false
  | some hi => decide (0 < months) && decide (b.minImprisonMonths ≤ months) && decide (months ≤ hi)

/-- A positive fine of `rupees` lies within the band's fine limits. -/
def fineWithinBand (b : PenaltyBand) (rupees : Nat) : Bool :=
  b.fineAllowed && decide (0 < rupees) && decide (b.minFineRupees ≤ rupees) &&
    match b.maxFineRupees with
    | none => true
    | some hi => decide (rupees ≤ hi)

/-- A sentence of `months` imprisonment and `rupees` fine (`0` = that component not imposed) is
within the band: something must be imposed, each imposed component must be within its limits,
and the two may be combined only where the enactment says "or with both". -/
def lawfulSentence (b : PenaltyBand) (months rupees : Nat) : Bool :=
  match months, rupees with
  | 0, 0 => false
  | 0, f + 1 => fineWithinBand b (f + 1)
  | m + 1, 0 => imprisonmentWithinBand b (m + 1)
  | m + 1, f + 1 =>
    b.bothAllowed && imprisonmentWithinBand b (m + 1) && fineWithinBand b (f + 1)

/-- **An empty sentence is never a lawful sentence.** -/
theorem lawfulSentence_nothing (b : PenaltyBand) : lawfulSentence b 0 0 = false := rfl

/-- **A bare "or" does not authorise both:** where the band lacks "or with both", imprisonment
together with fine is outside it. -/
theorem lawfulSentence_both_barred {b : PenaltyBand} (h : b.bothAllowed = false) (m f : Nat) :
    lawfulSentence b (m + 1) (f + 1) = false := by
  show (b.bothAllowed && imprisonmentWithinBand b (m + 1) && fineWithinBand b (f + 1)) = false
  rw [h]
  rfl

/-- **Fine ceiling:** a fine within the band never exceeds an expressed ceiling. -/
theorem fineWithinBand_le_cap {b : PenaltyBand} {hi f : Nat} (hcap : b.maxFineRupees = some hi)
    (h : fineWithinBand b f = true) : f ≤ hi := by
  unfold fineWithinBand at h
  rw [hcap] at h
  exact of_decide_eq_true (b_and_right h)

/-- **Fine floor:** a fine within the band is never below the expressed floor. -/
theorem fineWithinBand_ge_floor {b : PenaltyBand} {f : Nat} (h : fineWithinBand b f = true) :
    b.minFineRupees ≤ f := by
  unfold fineWithinBand at h
  exact of_decide_eq_true (b_and_right (b_and_left h))

/-- Territorial reach of an enactment as stated on its own face. -/
inductive Extent where
  | islamabadCapitalTerritory
  | wholeOfPakistan
  /-- The enactment applies to a class of persons "wherever they may be" (an application
  clause, not a territorial one). -/
  | classOfPersons
  /-- The enactment has no extent clause (its reach follows from its subject-matter). -/
  | noExtentClause
  deriving DecidableEq, Repr

/-- A rung of a "warning, then fine, then imprisonment" ladder. -/
inductive NonComplianceStage where
  | first
  | further
  | furtherAgain
  deriving DecidableEq, Repr

/-- What a rung of such a ladder carries, as worded: a warning in writing, a fine that "may
extend to" a ceiling, or imprisonment "for" a stated term (a fixed term, not a ceiling). -/
inductive StagedConsequence where
  | writtenWarning
  | fineUpTo (rupees : Nat)
  | imprisonmentFor (months : Nat)
  deriving DecidableEq, Repr

/-- An outcome of `months` imprisonment and `rupees` fine matches the rung's consequence. -/
def stagedOutcomeLawful (c : StagedConsequence) (months rupees : Nat) : Bool :=
  match c with
  | .writtenWarning => decide (months = 0) && decide (rupees = 0)
  | .fineUpTo cap => decide (months = 0) && decide (0 < rupees) && decide (rupees ≤ cap)
  | .imprisonmentFor fixed => decide (months = fixed) && decide (rupees = 0)

/-! ## 1. Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure
(Protection and Recovery of Penalty) Ordinance, 2026 (Ordinance VI of 2026)

A civil-penalty Ordinance made under Article 89(1) of the Constitution (the life of an Ordinance
under Article 89 is not stated in this PDF and is not modelled). Anomalies of the gazetted text,
followed literally: two consecutive sections are numbered 5 ("Determination and recovery" and
"Appeal"); the payment clock of the first s. 5(2) speaks of "the amount of damages so determined"
although s. 5(1) determines both the s. 3 penalty and the s. 4 cost; the ex-parte proviso uses a
fixed "fourteen days" although a notice may give more; the appeal clock ("within thirty days")
names no starting event; s. 6 has a sub-section (1) and no other. -/

def safeCityExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026"
    citation := "Section 1(2)-(3)"
    pdfFile := safeCityPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of the Islamabad Capital Territory. | (3) It shall come into force at once." }

def safeCityExtent : Extent := .islamabadCapitalTerritory

def safeCityProhibitionText : StatutoryText :=
  { act := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026"
    citation := "Section 2"
    pdfFile := safeCityPdf
    pdfPage := 2
    verbatim := "No person, group or political party shall, in any manner, damage, abet, incite or instigate causing such damage to, any Safe city camera and surveillance infrastructure." }

/-- s. 2: damaging, or abetting, inciting or instigating the causing of such damage. -/
def safeCityContravenes (damages abets incites instigates : Bool) : Bool :=
  damages || abets || incites || instigates

/-- **Each limb of s. 2 suffices on its own; with none of them there is no contravention.** -/
theorem safeCity_prohibition_limbs :
    safeCityContravenes true false false false = true ∧
    safeCityContravenes false true false false = true ∧
    safeCityContravenes false false true false = true ∧
    safeCityContravenes false false false true = true ∧
    safeCityContravenes false false false false = false := by
  decide +kernel

def safeCityPenaltyText : StatutoryText :=
  { act := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026"
    citation := "Section 3(1)-(3)"
    pdfFile := safeCityPdf
    pdfPage := 2
    verbatim := "(1) Any person who violate the provisions of section 2 shall be liable to pay penalty of rupees two million for each damaged Safe city camera or surveillance infrastructure. | (2) Where two or more persons jointly damage a Safe city camera or surveillance infrastructure, they shall be jointly and severally liable for the penalty under sub-section (1). | (3) The penalty under this section shall be in addition to, and not in derogation of, any punishment under any other law for the time being in force." }

/-- s. 3(1): the penalty is a fixed sum for each damaged item, not a ceiling. -/
def safeCityPenaltyPerItemRupees : Nat := 2000000

/-- s. 3(1): penalty for `damagedItems` damaged cameras or items of surveillance infrastructure. -/
def safeCityPenaltyRupees (damagedItems : Nat) : Nat :=
  safeCityPenaltyPerItemRupees * damagedItems

/-- s. 3(2), on the ordinary meaning of joint and several liability (a reading, flagged): the one
penalty may be demanded in full from any of the persons who jointly caused the damage, and what
is demanded together with what has already been recovered may not exceed that one penalty. The
number of joint actors neither divides nor multiplies it. -/
def safeCityJointDemandLawful (damagedItems alreadyRecovered demand : Nat) : Bool :=
  decide (alreadyRecovered + demand ≤ safeCityPenaltyRupees damagedItems)

theorem safeCity_penalty_values :
    safeCityPenaltyRupees 0 = 0 ∧ safeCityPenaltyRupees 1 = 2000000 ∧
    safeCityPenaltyRupees 3 = 6000000 := by
  decide +kernel

/-- **The penalty is strictly per item:** damage to `a + b` items costs the sum. -/
theorem safeCity_penalty_additive (a b : Nat) :
    safeCityPenaltyRupees (a + b) = safeCityPenaltyRupees a + safeCityPenaltyRupees b :=
  Nat.mul_add safeCityPenaltyPerItemRupees a b

theorem safeCity_penalty_mono {a b : Nat} (h : a ≤ b) :
    safeCityPenaltyRupees a ≤ safeCityPenaltyRupees b :=
  Nat.mul_le_mul_left safeCityPenaltyPerItemRupees h

/-- **Joint and several:** the whole penalty for one camera may be demanded from one of several
joint actors; once it is recovered nothing further may be demanded from another. -/
theorem safeCity_joint_and_several :
    safeCityJointDemandLawful 1 0 2000000 = true ∧
    safeCityJointDemandLawful 1 2000000 1 = false ∧
    safeCityJointDemandLawful 1 1500000 500000 = true ∧
    safeCityJointDemandLawful 1 1500000 500001 = false := by
  decide +kernel

def safeCityOrganiserText : StatutoryText :=
  { act := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026"
    citation := "Section 4(1)"
    pdfFile := safeCityPdf
    pdfPage := 2
    verbatim := "(1) Where any Safe city camera or surveillance infrastructure is damaged during, or in connection with, a procession, rally, sit-in, protest, strike or assembly, the organiser, including any group or political party, shall be liable to pay the complete cost of all damaged Safe city camera or surveillance infrastructure during such procession, rally, sit-in, protest, strike or assembly." }

def safeCityCompleteCostText : StatutoryText :=
  { act := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026"
    citation := "Section 4(2)-(3)"
    pdfFile := safeCityPdf
    pdfPage := 3
    verbatim := "(2) The complete cost of the damage shall include,— | (a) the cost of replacing or repairing each damaged camera and surveillance infrastructure; | (b) the cost of installation, cabling, configuration and re-commissioning of Safe city camera or surveillance infrastructure. | (3) The liability of an organiser under this section shall be joint and several with the persons liable under section 3." }

/-- s. 4(1): the organiser's liability needs damage during or in connection with one of the six
named kinds of gathering; it does not need the organiser to have done a s. 2 act. -/
def safeCityOrganiserLiable (isOrganiser damagedDuringOrInConnectionWithGathering : Bool) : Bool :=
  isOrganiser && damagedDuringOrInConnectionWithGathering

/-- s. 4(2): the complete cost "shall include" both heads, so an assessed cost is complete only if
it is at least their sum (the heads are a floor, not an exhaustive list). -/
def safeCityCompleteCostCovers (assessedRupees replaceOrRepairRupees
    installAndRecommissionRupees : Nat) : Bool :=
  decide (replaceOrRepairRupees + installAndRecommissionRupees ≤ assessedRupees)

/-- **Both heads are inside the complete cost.** -/
theorem safeCity_complete_cost_includes_each_head {assessed replace install : Nat}
    (h : safeCityCompleteCostCovers assessed replace install = true) :
    replace ≤ assessed ∧ install ≤ assessed :=
  ⟨Nat.le_trans (Nat.le_add_right replace install) (of_decide_eq_true h),
   Nat.le_trans (Nat.le_add_left install replace) (of_decide_eq_true h)⟩

/-- **The organiser's liability is cost-based, not the fixed s. 3 sum:** an organiser who damaged
nothing personally is liable under s. 4, and an assessment of Rs. 2,000,000 does not cover a
camera whose replacement and re-commissioning cost more. -/
theorem safeCity_organiser_cost_not_fixed_penalty :
    safeCityOrganiserLiable true true = true ∧
    safeCityContravenes false false false false = false ∧
    safeCityCompleteCostCovers (safeCityPenaltyRupees 1) 1800000 300000 = false ∧
    safeCityCompleteCostCovers 2100000 1800000 300000 = true := by
  decide +kernel

def safeCityAssessmentText : StatutoryText :=
  { act := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026"
    citation := "Section 5(1) (first section numbered 5)"
    pdfFile := safeCityPdf
    pdfPage := 3
    verbatim := "(1) The penalty under section 3 and the cost of damage under section 4 shall be determined by an Assessment Officer not below the officer of BPS 17 as notified by the Ministry of Interior. Such Assessment Officer shall issue a show-cause notice giving not less than fourteen days for a written reply and give and opportunity of personal hearing. Thereafter he shall pass a well reasoned written order: | Provided that if no response is given to the show cause notice in fourteen days or no one appears in personal hearing after being duly served twice the Assessment Officer may proceed ex parte." }

/-- s. 5(1): an Assessment Officer "not below the officer of BPS 17", notified by the Ministry. -/
def safeCityAssessmentOfficerCompetent (bps : Nat) (notifiedByInterior : Bool) : Bool :=
  decide (17 ≤ bps) && notifiedByInterior

/-- s. 5(1): the notice must give "not less than fourteen days" for a written reply and an
opportunity of personal hearing. -/
def safeCityShowCauseNoticeValid (replyDaysGiven : Nat) (hearingOffered : Bool) : Bool :=
  decide (14 ≤ replyDaysGiven) && hearingOffered

/-- s. 5(1) proviso: ex-parte proceedings are open when fourteen complete days have run from the
show-cause notice without a response, or when nobody appears at the personal hearing after being
duly served twice. The proviso says "fourteen days" whatever longer time the notice gave. -/
def safeCityExParteAllowed (responseGiven : Bool) (completeDaysSinceNotice : Nat)
    (appearedAtHearing : Bool) (timesDulyServed : Nat) : Bool :=
  (!responseGiven && decide (14 ≤ completeDaysSinceNotice)) ||
    (!appearedAtHearing && decide (2 ≤ timesDulyServed))

theorem safeCity_assessment_boundaries :
    safeCityAssessmentOfficerCompetent 17 true = true ∧
    safeCityAssessmentOfficerCompetent 16 true = false ∧
    safeCityAssessmentOfficerCompetent 20 false = false ∧
    safeCityShowCauseNoticeValid 14 true = true ∧
    safeCityShowCauseNoticeValid 13 true = false ∧
    safeCityShowCauseNoticeValid 30 false = false := by
  decide +kernel

theorem safeCity_ex_parte_boundaries :
    safeCityExParteAllowed false 13 true 0 = false ∧
    safeCityExParteAllowed false 14 true 0 = true ∧
    safeCityExParteAllowed true 60 false 1 = false ∧
    safeCityExParteAllowed true 60 false 2 = true ∧
    safeCityExParteAllowed true 60 true 5 = false := by
  decide +kernel

/-- **Anomaly, literal text:** a notice giving twenty-one days is a valid notice, yet the proviso
opens ex-parte proceedings once fourteen days have passed without a response. -/
theorem safeCity_ex_parte_fixed_fourteen_days :
    safeCityShowCauseNoticeValid 21 true = true ∧
    safeCityExParteAllowed false 14 true 0 = true := by
  decide +kernel

def safeCityPaymentText : StatutoryText :=
  { act := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026"
    citation := "Section 5(2)-(3) (first section numbered 5)"
    pdfFile := safeCityPdf
    pdfPage := 3
    verbatim := "(2) The amount of damages so determined shall be paid within thirty days of the order and, if not paid, shall be recoverable as arrears of land revenue. | (3) All amounts recovered under this Ordinance shall be credited to the given account of the Safe City Authority, Islamabad for the replacement and repair of cameras." }

/-- s. 5(2): payment within thirty days of the order (and not before it). -/
def safeCityPaymentTimely (orderDay paymentDay : Nat) : Bool :=
  timelyAfter orderDay paymentDay 30

/-- s. 5(2): unpaid once the thirty days have run, the amount is recoverable as arrears of land
revenue. -/
def safeCityRecoverableAsLandRevenue (orderDay today : Nat) (paid : Bool) : Bool :=
  !paid && decide (orderDay + 30 < today)

theorem safeCity_payment_clock (orderDay : Nat) :
    safeCityPaymentTimely orderDay orderDay = true ∧
    safeCityPaymentTimely orderDay (orderDay + 30) = true ∧
    safeCityPaymentTimely orderDay (orderDay + 30 + 1) = false :=
  timelyAfter_boundary orderDay 30

theorem safeCity_land_revenue_recovery_boundary :
    safeCityRecoverableAsLandRevenue 100 130 false = false ∧
    safeCityRecoverableAsLandRevenue 100 131 false = true ∧
    safeCityRecoverableAsLandRevenue 100 400 true = false := by
  decide +kernel

def safeCityAppealText : StatutoryText :=
  { act := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026"
    citation := "Section 5 (second section numbered 5)"
    pdfFile := safeCityPdf
    pdfPage := 3
    verbatim := "5. Appeal.—Any person aggrieved by an order under section 3, 4 and 5 may, within thirty days, file an appeal before the District and Sessions Judge, Islamabad." }

/-- Second s. 5: an appeal to the District and Sessions Judge "within thirty days". The Ordinance
does not say from what event the thirty days run, so the caller supplies the day the clock
starts. This is the period on the face of the Ordinance read alone. The forum is a court, and the
Limitation Act, 1908 overlay is not modelled: s. 29(2)(a) of that Act applies s. 4, ss. 9 to 18
(including s. 12) and s. 22 unless the special law expressly excludes them, while s. 29(2)(b)
excludes its remaining provisions, s. 5 (extension for sufficient cause) among them. -/
def safeCityAppealTimely (clockStartDay appealDay : Nat) : Bool :=
  timelyAfter clockStartDay appealDay 30

theorem safeCity_appeal_clock (clockStartDay : Nat) :
    safeCityAppealTimely clockStartDay (clockStartDay + 30) = true ∧
    safeCityAppealTimely clockStartDay (clockStartDay + 30 + 1) = false :=
  ⟨(timelyAfter_boundary clockStartDay 30).2.1, (timelyAfter_boundary clockStartDay 30).2.2⟩

/-- **Payment and appeal run on the same thirty-day clock:** if the appeal period is counted
from the order, the last day to pay is also the last day to appeal (the Ordinance provides no
stay of the payment pending appeal). -/
theorem safeCity_payment_and_appeal_same_clock (orderDay day : Nat) :
    safeCityPaymentTimely orderDay day = safeCityAppealTimely orderDay day := rfl

def safeCitySectionHeadingsPage2Text : StatutoryText :=
  { act := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026"
    citation := "Headings of sections 1-4"
    pdfFile := safeCityPdf
    pdfPage := 2
    verbatim := "1. Short title, extent and commencement. | 2. Prohibition of damage to camera and surveillance infrastructure. | 3. Penalty for damaging cameras. | 4. Liability of organisers, groups and political parties." }

def safeCitySectionHeadingsPage3Text : StatutoryText :=
  { act := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026"
    citation := "Headings of the two sections numbered 5 and of section 6"
    pdfFile := safeCityPdf
    pdfPage := 3
    verbatim := "5. Determination and recovery. | 5. Appeal. | 6. Power to make rules." }

/-- The section numbers of the Ordinance exactly as gazetted, in order. -/
def safeCitySectionNumbersAsPrinted : List Nat := [1, 2, 3, 4, 5, 5, 6]

/-- **Numbering anomaly:** seven sections are printed, two of them numbered 5, so the highest
number is 6 and the appeal provision has no number of its own. -/
theorem safeCity_two_sections_numbered_five :
    safeCitySectionNumbersAsPrinted.length = 7 ∧
    (safeCitySectionNumbersAsPrinted.filter (· == 5)).length = 2 ∧
    safeCitySectionNumbersAsPrinted.contains 7 = false := by
  decide +kernel

/-! ## 2. Islamabad Capital Territory (Prohibition of Plastic Book Covers) Act, 2026
(Act XXXV of 2026)

Literal-text notes: s. 3(1) reaches only a plastic cover "which is meant only for carrying
purposes"; the six clauses of s. 3(2) are printed without a subject ("shall not apply to- (a)
packaged in materials ..."); a "Book" needs "more than two pages" and must be "offered for sale",
while "Sale" itself includes delivery "whether in lieu of consideration or otherwise". The only
punishment is fine; imprisonment is not authorised. -/

def plasticExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory (Prohibition of Plastic Book Covers) Act, 2026"
    citation := "Section 1(2)-(3)"
    pdfFile := plasticPdf
    pdfPage := 2
    verbatim := "(2) It shall extend to the Islamabad Capital Territory. | (3) It shall come into force at once." }

def plasticExtent : Extent := .islamabadCapitalTerritory

def plasticDefinitionsText : StatutoryText :=
  { act := "Islamabad Capital Territory (Prohibition of Plastic Book Covers) Act, 2026"
    citation := "Section 2(a)-(b)"
    pdfFile := plasticPdf
    pdfPage := 2
    verbatim := "“Book” means any printed literary work, consisting of more than two pages binded either permanently or temporarily, howsoever big or small, meant for any educational, professional, recreational or otherwise purpose and offered for sale; | “Plastic cover” means any single-use plastic sheet, film or wrapping, whether transparent or opaque, used for covering books, made wholly or partially of plastic materials and which is affixed to or sold with a book;" }

/-- s. 2(a): a printed literary work of more than two bound pages, offered for sale. -/
def plasticIsBook (printedLiteraryWork : Bool) (pages : Nat) (offeredForSale : Bool) : Bool :=
  printedLiteraryWork && decide (2 < pages) && offeredForSale

/-- s. 2(b): a single-use plastic sheet, film or wrapping, used for covering books, made wholly
or partially of plastic, and affixed to or sold with a book. -/
def plasticIsPlasticCover (singleUseSheetFilmOrWrapping usedForCoveringBooks
    whollyOrPartlyPlastic affixedToOrSoldWithBook : Bool) : Bool :=
  singleUseSheetFilmOrWrapping && usedForCoveringBooks && whollyOrPartlyPlastic &&
    affixedToOrSoldWithBook

/-- **"More than two pages":** a two-page work is not a Book; a three-page work is. -/
theorem plastic_book_page_boundary :
    plasticIsBook true 2 true = false ∧ plasticIsBook true 3 true = true ∧
    plasticIsBook true 300 false = false ∧ plasticIsBook false 300 true = false := by
  decide +kernel

/-- **A reusable (not single-use) plastic jacket is outside the definition of "Plastic cover".** -/
theorem plastic_cover_needs_single_use (a b c : Bool) :
    plasticIsPlasticCover false a b c = false := rfl

def plasticProhibitionText : StatutoryText :=
  { act := "Islamabad Capital Territory (Prohibition of Plastic Book Covers) Act, 2026"
    citation := "Section 3(1)-(2)"
    pdfFile := plasticPdf
    pdfPage := 3
    verbatim := "(1) No seller shall sell, offer for sale or otherwise distribute any book within the Territory that is encased, wrapped, or covered in a plastic cover which is meant only for carrying purposes. | (2) The prohibition of sub-section (1) shall not apply to- | (a) packaged in materials certified as biodegradable or compostable in accordance with prescribed environmental standards; | (b) covered with reusable, non-plastic materials intended for long-term personal or institutional use; | (c) enclosed in archival, preservation or protective packaging for rare, antique or precious items for collectible purposes, as may be prescribed; | (d) designed with plastic components that form an integral and necessary part of their construction, such as laminated hardback covers; | (e) part of a special collection, library, or archive requiring plastic covering for preservation, in accordance with guidelines issued by the competent authority; or | (f) Books themselves are made of such material or such material is part of the books in any manner whatsoever." }

/-- The six exemption clauses of s. 3(2). -/
inductive PlasticExemption where
  | certifiedBiodegradableOrCompostable
  | reusableNonPlastic
  | archivalPackagingForRareItems
  | integralPlasticComponent
  | specialCollectionPreservation
  | bookItselfOfSuchMaterial
  deriving DecidableEq, Repr

/-- s. 3: the prohibition needs a seller's sale, offer or distribution of a Book, within the
Territory, in a Plastic cover "meant only for carrying purposes", and no s. 3(2) exemption. -/
def plasticProhibited (sellerSellsOffersOrDistributes isBook withinTerritory inPlasticCover
    coverMeantOnlyForCarrying : Bool) (exemption : Option PlasticExemption) : Bool :=
  sellerSellsOffersOrDistributes && isBook && withinTerritory && inPlasticCover &&
    coverMeantOnlyForCarrying && exemption.isNone

theorem plastic_core_prohibition : plasticProhibited true true true true true none = true := rfl

/-- **Any one of the six exemptions lifts the prohibition.** -/
theorem plastic_any_exemption_lifts (e : PlasticExemption) (a b c d f : Bool) :
    plasticProhibited a b c d f (some e) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> rfl

/-- **Literal reach of s. 3(1):** a plastic cover that is not "meant only for carrying purposes"
is not caught, and nothing done outside the Territory is caught. -/
theorem plastic_prohibition_limits (a b c : Bool) (e : Option PlasticExemption) :
    plasticProhibited a b c true false e = false ∧
    plasticProhibited a b false c true e = false := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl⟩

def plasticPenaltyText : StatutoryText :=
  { act := "Islamabad Capital Territory (Prohibition of Plastic Book Covers) Act, 2026"
    citation := "Section 4(1)-(2)"
    pdfFile := plasticPdf
    pdfPage := 3
    verbatim := "(1) Any seller who contravenes the provisions of section 3 shall be guilty of an offence under this Act. | (2) A person convicted of an offence under this Act shall be liable to— | (a) a fine not exceeding Rupees fifty thousand for a first offence; and | (b) a fine not exceeding Rupees one hundred thousand for any subsequent offence." }

/-- s. 4(2): fine ceiling for a first offence (`priorOffences = 0`) and for any subsequent one. -/
def plasticFineCapRupees : Nat → Nat
  | 0 => 50000
  | _ + 1 => 100000

/-- s. 4(2): fine only; no imprisonment and no floor. -/
def plasticBand (priorOffences : Nat) : PenaltyBand :=
  { minImprisonMonths := 0, maxImprisonMonths := none, minFineRupees := 0,
    maxFineRupees := some (plasticFineCapRupees priorOffences), fineAllowed := true,
    bothAllowed := false }

theorem plastic_fine_boundaries :
    lawfulSentence (plasticBand 0) 0 50000 = true ∧
    lawfulSentence (plasticBand 0) 0 50001 = false ∧
    lawfulSentence (plasticBand 1) 0 100000 = true ∧
    lawfulSentence (plasticBand 1) 0 100001 = false ∧
    lawfulSentence (plasticBand 7) 0 100000 = true := by
  decide +kernel

/-- **The subsequent-offence ceiling is exactly double the first-offence ceiling, and stays
there however many offences follow.** -/
theorem plastic_fine_cap_doubles (n : Nat) :
    plasticFineCapRupees (n + 1) = 100000 ∧ 100000 = 2 * plasticFineCapRupees 0 :=
  ⟨rfl, by decide +kernel⟩

/-- **No imprisonment under this Act,** alone or with fine, for any offence. -/
theorem plastic_no_imprisonment (priorOffences m f : Nat) :
    lawfulSentence (plasticBand priorOffences) (m + 1) f = false := by
  cases priorOffences <;> cases f <;> rfl

/-! ## 3. Gun and Country Club Act, 2023 (Act LI of 2023)

The Act has no extent clause (the Club is the "already functioning shooting facility in
Islamabad"). It fixes no quorum and no meeting frequency for the Management Committee (meetings
are "as may be prescribed"). Literal-text notes: s. 2(d) defines "Management Committee" as "the
Managing Committee setup under section 7"; the Administrator presides over the Committee
(s. 7(6)) but is not in the s. 7(1) list; regulations are for the Management Committee to make
(s. 15(2)) although "framing and revision of regulations" is also listed among the
Administrator's functions (s. 6(2)(b)). -/

def gunClubShortTitleText : StatutoryText :=
  { act := "Gun and Country Club Act, 2023"
    citation := "Section 1"
    pdfFile := gunClubPdf
    pdfPage := 2
    verbatim := "(1) This Act shall be called the Gun and Country Club Act, 2023. | (2) It shall come into force at once. | 2. Definitions." }

/-- s. 1 has two sub-sections, a short title and a commencement; neither states an extent. -/
def gunClubExtent : Extent := .noExtentClause

def gunAdministratorTermText : StatutoryText :=
  { act := "Gun and Country Club Act, 2023"
    citation := "Section 5(1)-(3)"
    pdfFile := gunClubPdf
    pdfPage := 3
    verbatim := "(1) The Secretary of the division concerned shall be the Administrator of the Club. However, in extraordinary circumstances, the Patron-in-Chief may appoint an administrator as he deems fit. | (2) The Patron-in-Chief, however, may appoint any other person as Administrator of Club in his discretion for a period of two (2) years extendable for another term of two (2) years only once. | (3) The Patron-in-Chief may remove Administrator of Club from his office, at any time by assigning reasons thereof." }

/-- s. 5(2): the term of a person (other than the ex-officio Secretary) appointed Administrator. -/
def gunAdministratorTermYears : Nat := 2

/-- s. 5(2): "extendable for another term of two (2) years only once". -/
def gunAdministratorExtensionYears : Nat := 2

def gunAdministratorMaxExtensions : Nat := 1

/-- s. 5(2): an appointed Administrator who has had `extensions` extensions and served
`yearsServed` years (a part of a year counting as a year) is within the statutory tenure. The
ex-officio Secretary (s. 5(1)) has no term, and s. 5(3) allows removal at any time with reasons. -/
def gunAdministratorTenureLawful (extensions yearsServed : Nat) : Bool :=
  decide (extensions ≤ gunAdministratorMaxExtensions) &&
    decide (yearsServed ≤ gunAdministratorTermYears + gunAdministratorExtensionYears * extensions)

theorem gun_administrator_tenure_boundaries :
    gunAdministratorTenureLawful 0 2 = true ∧ gunAdministratorTenureLawful 0 3 = false ∧
    gunAdministratorTenureLawful 1 4 = true ∧ gunAdministratorTenureLawful 1 5 = false ∧
    gunAdministratorTenureLawful 2 4 = false := by
  decide +kernel

/-- **Four years is the outer limit for an appointed Administrator,** however the term and its
single extension are combined. -/
theorem gun_administrator_max_four_years {extensions yearsServed : Nat}
    (h : gunAdministratorTenureLawful extensions yearsServed = true) : yearsServed ≤ 4 :=
  Nat.le_trans (of_decide_eq_true (b_and_right h))
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (of_decide_eq_true (b_and_left h))) 2)

def gunCommitteeText : StatutoryText :=
  { act := "Gun and Country Club Act, 2023"
    citation := "Section 7(1)-(2)"
    pdfFile := gunClubPdf
    pdfPage := 4
    verbatim := "a Management Committee shall be constituted comprising— | (a) Three regular active members of the Club of any class, to be nominated by the Patron-in-Chief; | (b) Chairman Capital Development Authority; | (c) Director General Pakistan Sports Board; | (d) President Federal Rifle Association; and | (e) Joint Secretary of the concerned division; and | (f) Secretary of the Gun and Country Club. | (2) The tenure of members referred to in clause (a) of sub-section (1) shall be for two (2) years, extendable by one year based on performance." }

/-- The six clauses of s. 7(1). -/
inductive GunCommitteeClause where
  | nominatedClubMembers
  | chairmanCda
  | directorGeneralSportsBoard
  | presidentRifleAssociation
  | jointSecretaryOfDivision
  | secretaryOfClub
  deriving DecidableEq, Repr

/-- Seats under each clause of s. 7(1). -/
def gunCommitteeSeats : GunCommitteeClause → Nat
  | .nominatedClubMembers => 3
  | .chairmanCda => 1
  | .directorGeneralSportsBoard => 1
  | .presidentRifleAssociation => 1
  | .jointSecretaryOfDivision => 1
  | .secretaryOfClub => 1

def gunCommitteeClauses : List GunCommitteeClause :=
  [.nominatedClubMembers, .chairmanCda, .directorGeneralSportsBoard,
   .presidentRifleAssociation, .jointSecretaryOfDivision, .secretaryOfClub]

/-- Members of the Management Committee listed in s. 7(1). -/
def gunCommitteeSize : Nat :=
  (gunCommitteeClauses.map gunCommitteeSeats).foldl (· + ·) 0

/-- s. 7(2): tenure of a clause (a) member: two years, "extendable by one year". -/
def gunNominatedMemberMaxYears (extended : Bool) : Nat :=
  if extended then 2 + 1 else 2

/-- **Eight listed members: three nominated club members and five office-holders,** so the
nominated members are a minority of the Committee. -/
theorem gun_committee_composition :
    gunCommitteeSize = 8 ∧
    gunCommitteeSeats .nominatedClubMembers = 3 ∧
    gunCommitteeSize - gunCommitteeSeats .nominatedClubMembers = 5 ∧
    2 * gunCommitteeSeats .nominatedClubMembers < gunCommitteeSize := by
  decide +kernel

/-- **A nominated member serves at most three years; an appointed Administrator at most four.** -/
theorem gun_nominated_member_tenure :
    gunNominatedMemberMaxYears false = 2 ∧ gunNominatedMemberMaxYears true = 3 ∧
    gunNominatedMemberMaxYears true <
      gunAdministratorTermYears +
        gunAdministratorExtensionYears * gunAdministratorMaxExtensions := by
  decide +kernel

def gunAccountsText : StatutoryText :=
  { act := "Gun and Country Club Act, 2023"
    citation := "Sections 9(2), 10(1)-(2)"
    pdfFile := gunClubPdf
    pdfPage := 5
    verbatim := "(2) The financial year of the Club shall be the period of twelve months ending thirtieth (30) June, each year. | shall be audited annually by the Auditor General of Pakistan. | (2) Within six months of the close of the financial year, the Club shall submit to the Federal Government an audited report, statement of account of the Club including a balance sheet and an account of income and expenditure in respect of the preceding financial year." }

def gunFinancialYearMonths : Nat := 12

/-- s. 9(2): the financial year ends on the thirtieth of June (day, month). -/
def gunFinancialYearEnd : Nat × Nat := (30, 6)

/-- s. 10(2): the audited report goes to the Federal Government within six months of the close
of the financial year. Months are the statutory unit (a part of a month counts as a month); no
calendar is implemented. -/
def gunAuditedReportTimely (monthsAfterClose : Nat) : Bool :=
  decide (monthsAfterClose ≤ 6)

theorem gun_audited_report_clock :
    gunAuditedReportTimely 6 = true ∧ gunAuditedReportTimely 7 = false := by
  decide +kernel

def gunInstrumentsText : StatutoryText :=
  { act := "Gun and Country Club Act, 2023"
    citation := "Section 15(1)-(3)"
    pdfFile := gunClubPdf
    pdfPage := 6
    verbatim := "(1) The Federal Government shall, by notification in the official Gazette, make rules to carry out external matters of the Club. | (2) The Management Committee shall, by notification in the official Gazette, make regulations to carry out the internal matters of the Club. | (3) The Administrator shall, by notification in the official Gazette, make and issue the protocols, not inconsistent with the rules and regulations, for the efficient management of the Club." }

inductive GunInstrument where
  | rules
  | regulations
  | protocols
  deriving DecidableEq, Repr

inductive GunBody where
  | federalGovernment
  | managementCommittee
  | administrator
  deriving DecidableEq, Repr

/-- s. 15: who makes each of the three kinds of subordinate instrument. -/
def gunInstrumentMaker : GunInstrument → GunBody
  | .rules => .federalGovernment
  | .regulations => .managementCommittee
  | .protocols => .administrator

/-- s. 15(3): protocols must be "not inconsistent with the rules and regulations"; rank `0` is
the highest. -/
def gunInstrumentRank : GunInstrument → Nat
  | .rules => 0
  | .regulations => 0
  | .protocols => 1

def gunAdministratorRegulationsText : StatutoryText :=
  { act := "Gun and Country Club Act, 2023"
    citation := "Section 6(2)(b)"
    pdfFile := gunClubPdf
    pdfPage := 3
    verbatim := "(b) framing and revision of regulations with respect to the administration of the Club including, but not limited to, membership issues, employment matters, financial matters, disciplinary matters and procurement issues;" }

/-- s. 6(2)(b) lists "framing and revision of regulations" among the Administrator's functions. -/
def gunAdministratorFramesRegulations : Bool := true

/-- **Anomaly, literal text:** s. 15(2) makes the Management Committee the maker of regulations,
while s. 6(2)(b) gives their framing and revision to the Administrator; the Administrator's own
instrument under s. 15 is the subordinate protocol. -/
theorem gun_regulations_in_two_hands :
    gunInstrumentMaker .regulations = .managementCommittee ∧
    gunAdministratorFramesRegulations = true ∧
    gunInstrumentMaker .protocols = .administrator ∧
    gunInstrumentRank .regulations < gunInstrumentRank .protocols := by
  decide +kernel

/-! ## 4. Trained Paramedical Staff Facility Act, 2023 (Act XXX of 2023)

Literal-text notes: "paramedical staff" is defined by reference to "any school" while the duty is
owed at an "educational institution" of at least thirty enrolled students; the third rung of s. 4
is "imprisonment for six months" (a stated term, not "which may extend to"), and is modelled as
worded. The Act does not say by whom the written warning is given. -/

def paramedicExtentText : StatutoryText :=
  { act := "Trained Paramedical Staff Facility Act, 2023"
    citation := "Section 1(2)-(3)"
    pdfFile := paramedicPdf
    pdfPage := 2
    verbatim := "(2) It extends to the Islamabad Capital Territory. | (3) It shall come into force at once." }

def paramedicExtent : Extent := .islamabadCapitalTerritory

def paramedicInstitutionText : StatutoryText :=
  { act := "Trained Paramedical Staff Facility Act, 2023"
    citation := "Sections 2(c), 3(1)-(2)"
    pdfFile := paramedicPdf
    pdfPage := 2
    verbatim := "“educational institution” means and includes any public, private institution having the minimum strength of thirty students enrolled there. | (1) The Federal Government shall ensure the provision of trained paramedical staff at all educational institutions to provide immediate medical assistance and first aid in every educational institution whenever the need arises. | (2) All private educational institutions shall also ensure the provision of paramedical staff at their premises so that the students in need of medical aid may be assisted immediately." }

/-- s. 2(c): an institution with a "minimum strength of thirty students enrolled". -/
def paramedicCoveredInstitution (enrolledStudents : Nat) : Bool :=
  decide (30 ≤ enrolledStudents)

/-- s. 3(1): the Federal Government's duty reaches every covered institution, public or private. -/
def paramedicFederalDuty (enrolledStudents : Nat) : Bool :=
  paramedicCoveredInstitution enrolledStudents

/-- s. 3(2): a private covered institution "shall also ensure" the provision at its premises. -/
def paramedicInstitutionOwnDuty (isPrivate : Bool) (enrolledStudents : Nat) : Bool :=
  isPrivate && paramedicCoveredInstitution enrolledStudents

/-- **Thirty students is the threshold:** twenty-nine is below it. -/
theorem paramedic_threshold :
    paramedicCoveredInstitution 30 = true ∧ paramedicCoveredInstitution 29 = false ∧
    paramedicInstitutionOwnDuty true 30 = true ∧ paramedicInstitutionOwnDuty false 500 = false ∧
    paramedicFederalDuty 500 = true := by
  decide +kernel

/-- **A private institution's own duty never exists without the Federal Government's duty.** -/
theorem paramedic_own_duty_implies_federal_duty {isPrivate : Bool} {n : Nat}
    (h : paramedicInstitutionOwnDuty isPrivate n = true) : paramedicFederalDuty n = true :=
  b_and_right h

def paramedicPunishmentText : StatutoryText :=
  { act := "Trained Paramedical Staff Facility Act, 2023"
    citation := "Sections 4, 5"
    pdfFile := paramedicPdf
    pdfPage := 2
    verbatim := "Whosoever does not comply to the provisions of this Act, shall be given one warning in writing and in case of further non-compliance shall be punished with fine which may extend to one hundred thousand rupees and in case of further noncompliance shall be punished with imprisonment for six months. | an offence punishable under this Act shall be trial under the Code by the magistrate of first class." }

/-- s. 4: one written warning, then a fine up to Rs. 100,000, then imprisonment for six months. -/
def paramedicConsequence : NonComplianceStage → StagedConsequence
  | .first => .writtenWarning
  | .further => .fineUpTo 100000
  | .furtherAgain => .imprisonmentFor 6

theorem paramedic_ladder_boundaries :
    stagedOutcomeLawful (paramedicConsequence .first) 0 0 = true ∧
    stagedOutcomeLawful (paramedicConsequence .first) 0 1 = false ∧
    stagedOutcomeLawful (paramedicConsequence .further) 0 100000 = true ∧
    stagedOutcomeLawful (paramedicConsequence .further) 0 100001 = false ∧
    stagedOutcomeLawful (paramedicConsequence .further) 1 100000 = false ∧
    stagedOutcomeLawful (paramedicConsequence .furtherAgain) 6 0 = true ∧
    stagedOutcomeLawful (paramedicConsequence .furtherAgain) 5 0 = false ∧
    stagedOutcomeLawful (paramedicConsequence .furtherAgain) 6 100000 = false := by
  decide +kernel

/-- **Literal text: the third rung is imprisonment for exactly six months,** with no fine. -/
theorem paramedic_third_rung_fixed {months rupees : Nat}
    (h : stagedOutcomeLawful (paramedicConsequence .furtherAgain) months rupees = true) :
    months = 6 ∧ rupees = 0 :=
  ⟨of_decide_eq_true (b_and_left h), of_decide_eq_true (b_and_right h)⟩

def paramedicActNumberText : StatutoryText :=
  { act := "Trained Paramedical Staff Facility Act, 2023"
    citation := "Act number line"
    pdfFile := paramedicPdf
    pdfPage := 2
    verbatim := "THE TRAINED PARAMEDICAL STAFF FACILITY ACT, 2023 ACT NO. XXX OF" }

/-- The Act number as printed in the PDF (XXX = 30). -/
def paramedicActNumberAsPrinted : Option Nat := some 30

/-! ## 5. Day Care Centres Act, 2023

The PDF prints the Act number line with the number left blank ("ACT NO. OF 2023"; the quote
below stops at "OF" because the verifier's footnote normalisation drops a year that is directly
followed by the bracketed date). The
punishment ladder is the same as in the Trained Paramedical Staff Facility Act, 2023, in two
sentences instead of one; "imprisonment for six months" is again a stated term. -/

def dayCareExtentText : StatutoryText :=
  { act := "Day Care Centres Act, 2023"
    citation := "Section 1(2)-(3)"
    pdfFile := dayCarePdf
    pdfPage := 2
    verbatim := "(2) It extends to the Islamabad Capital Territory. | (3) It shall come into force at once." }

def dayCareExtent : Extent := .islamabadCapitalTerritory

def dayCareActNumberText : StatutoryText :=
  { act := "Day Care Centres Act, 2023"
    citation := "Act number line"
    pdfFile := dayCarePdf
    pdfPage := 2
    verbatim := "THE DAY CARE CENTRES ACT, 2023 ACT NO. OF" }

/-- The Act number as printed in the PDF: none. -/
def dayCareActNumberAsPrinted : Option Nat := none

/-- **Anomaly:** the Day Care Centres Act is printed without an Act number; its companion Act of
the same month carries one. -/
theorem dayCare_act_number_blank :
    dayCareActNumberAsPrinted = none ∧ paramedicActNumberAsPrinted = some 30 :=
  ⟨rfl, rfl⟩

def dayCareThresholdText : StatutoryText :=
  { act := "Day Care Centres Act, 2023"
    citation := "Section 3(1)-(2)"
    pdfFile := dayCarePdf
    pdfPage := 2
    verbatim := "(1) The Federal Government shall ensure the establishment of day care centre at all those establishments having at least seventy employees. | (2) All private establishments having at least seventy employees shall ensure the establishment of day care centre at their premises to provide benefit to their employees." }

/-- s. 3: "at least seventy employees". -/
def dayCareCoveredEstablishment (employees : Nat) : Bool :=
  decide (70 ≤ employees)

/-- s. 3(1): the Federal Government's duty at every covered establishment. -/
def dayCareFederalDuty (employees : Nat) : Bool :=
  dayCareCoveredEstablishment employees

/-- s. 3(2): a private covered establishment's own duty, at its premises. -/
def dayCareEstablishmentOwnDuty (isPrivate : Bool) (employees : Nat) : Bool :=
  isPrivate && dayCareCoveredEstablishment employees

/-- **Seventy employees is the threshold:** sixty-nine is below it. -/
theorem dayCare_threshold :
    dayCareCoveredEstablishment 70 = true ∧ dayCareCoveredEstablishment 69 = false ∧
    dayCareEstablishmentOwnDuty true 70 = true ∧ dayCareEstablishmentOwnDuty false 70 = false ∧
    dayCareFederalDuty 70 = true := by
  decide +kernel

/-- **The threshold is monotone:** an establishment that grows stays covered. -/
theorem dayCare_threshold_mono {a b : Nat} (hab : a ≤ b)
    (h : dayCareCoveredEstablishment a = true) : dayCareCoveredEstablishment b = true :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true h) hab)

def dayCarePunishmentText : StatutoryText :=
  { act := "Day Care Centres Act, 2023"
    citation := "Sections 4, 5"
    pdfFile := dayCarePdf
    pdfPage := 2
    verbatim := "Whosoever does not comply to the provisions of this Act shall be given one warning in writing and in case of further non-compliance shall be punished with fine which may extend to one hundred thousand rupees. In case of further non-compliance, the person concerned shall be punished with imprisonment for six months. | an offence punishable under this Act shall be trial under the Code by the magistrate of first class." }

/-- s. 4: one written warning, then a fine up to Rs. 100,000, then imprisonment for six months. -/
def dayCareConsequence : NonComplianceStage → StagedConsequence
  | .first => .writtenWarning
  | .further => .fineUpTo 100000
  | .furtherAgain => .imprisonmentFor 6

theorem dayCare_ladder_boundaries :
    stagedOutcomeLawful (dayCareConsequence .first) 0 0 = true ∧
    stagedOutcomeLawful (dayCareConsequence .first) 1 0 = false ∧
    stagedOutcomeLawful (dayCareConsequence .further) 0 100000 = true ∧
    stagedOutcomeLawful (dayCareConsequence .further) 0 100001 = false ∧
    stagedOutcomeLawful (dayCareConsequence .further) 0 0 = false ∧
    stagedOutcomeLawful (dayCareConsequence .furtherAgain) 6 0 = true ∧
    stagedOutcomeLawful (dayCareConsequence .furtherAgain) 7 0 = false := by
  decide +kernel

/-- **The two 2023 Acts carry the same three-rung ladder.** -/
theorem dayCare_and_paramedic_same_ladder (s : NonComplianceStage) :
    dayCareConsequence s = paramedicConsequence s := by
  cases s <;> rfl

/-- **No punishment on the first non-compliance under either Act:** only a written warning. -/
theorem staged_first_rung_is_warning_only {months rupees : Nat}
    (h : stagedOutcomeLawful (dayCareConsequence .first) months rupees = true) :
    months = 0 ∧ rupees = 0 :=
  ⟨of_decide_eq_true (b_and_left h), of_decide_eq_true (b_and_right h)⟩

/-! ## 6. Access to the Media (Deaf) Persons Act, 2022 (Act XL of 2022)

Literal-text notes. (i) The Board's size is not fixed: clause (j) is worded in the singular
("representative from the Deaf community") without a number, yet clause (k) caps hearing
representatives at 10% of "the number of deaf representatives allocated in clause (j)"; clause
(k) states no number either; and s. 5(4) says the Board "shall co-opt any person as member". (ii)
Clauses (f) and (i) each seat one representative of the Division concerned not below Joint
Secretary. (iii) The quorum is stated twice (s. 6(4): fifty percent of the membership "at the
time of such meeting"; s. 9(3): one half of the total membership) and so is the voting rule (s.
6(2) with its proviso: "by majority"; s. 9(4): "by the majority of its members present", which
fixes the base as the members present and not the votes cast). (iv) s. 4 says "within six months"
without naming the starting event. (v) s. 15(2) fixes a fine floor "per month" and expresses no
ceiling: the fine is then governed by s. 63 of the Pakistan Penal Code, 1860 (unlimited but not
excessive), which is not a number and is not modelled. (vi) The Act does not say whether s. 15(2)
displaces or adds to the daily fine of s. 15(1), nor how a part of a month counts. -/

def deafExtentText : StatutoryText :=
  { act := "Access to the Media (Deaf) Persons Act, 2022"
    citation := "Section 1(2)-(3)"
    pdfFile := deafPdf
    pdfPage := 3
    verbatim := "(2) It extend to the whole of Pakistan. | (3) It shall come into force at once." }

def deafExtent : Extent := .wholeOfPakistan

def deafBroadcastText : StatutoryText :=
  { act := "Access to the Media (Deaf) Persons Act, 2022"
    citation := "Section 3(1)-(2)"
    pdfFile := deafPdf
    pdfPage := 4
    verbatim := "After six months of the commencement of this Act, the Government shall not allow to broadcast any news bulletin on the national broadcaster, state or private run electronic media, private television channels, Cable TV or any other broadcast media without Pakistan sign language interpreters. | (2) After one year of the commencement of this Act, the Government shall not allow to broadcast any program, entertainment, advertisement, talk show, drama, film or any other pictorial segment on the national broadcaster, media, private television channels, Cable TV or any other broadcast media without Pakistan sign language interpreters." }

/-- The two classes of broadcast content in s. 3. -/
inductive DeafContent where
  | newsBulletin
  | otherProgramme
  deriving DecidableEq, Repr

/-- s. 3: months after commencement at which an interpreter becomes compulsory. -/
def deafInterpreterFromMonth : DeafContent → Nat
  | .newsBulletin => 6
  | .otherProgramme => 12

/-- s. 3: the content may no longer be broadcast without a Pakistan sign language interpreter
once the stated period from commencement has fully run (`completeMonthsSinceCommencement`
counts complete months; one year is taken as twelve months). -/
def deafInterpreterMandatory (c : DeafContent) (completeMonthsSinceCommencement : Nat) : Bool :=
  decide (deafInterpreterFromMonth c ≤ completeMonthsSinceCommencement)

theorem deaf_interpreter_phasing :
    deafInterpreterMandatory .newsBulletin 5 = false ∧
    deafInterpreterMandatory .newsBulletin 6 = true ∧
    deafInterpreterMandatory .otherProgramme 11 = false ∧
    deafInterpreterMandatory .otherProgramme 12 = true := by
  decide +kernel

/-- **News comes first:** whenever every other programme needs an interpreter, so does news. -/
theorem deaf_news_before_other_programmes {m : Nat}
    (h : deafInterpreterMandatory .otherProgramme m = true) :
    deafInterpreterMandatory .newsBulletin m = true :=
  decide_eq_true (Nat.le_trans (by decide : 6 ≤ 12) (of_decide_eq_true h))

def deafSetupClocksText : StatutoryText :=
  { act := "Access to the Media (Deaf) Persons Act, 2022"
    citation := "Sections 4, 5(1)"
    pdfFile := deafPdf
    pdfPage := 4
    verbatim := "The Government and private owned media houses, within six months, shall appoint and Pakistan sign language interpreters for carrying out the purposes of this Act. | The Government, after the commencement of this Act, within three months, shall constitute a Board to be known as the National Policy Board" }

def deafRulesClockText : StatutoryText :=
  { act := "Access to the Media (Deaf) Persons Act, 2022"
    citation := "Section 16"
    pdfFile := deafPdf
    pdfPage := 7
    verbatim := "Within two months of the commencement of this Act, the Government shall, in consultation with the Authority and by notification in the official Gazette, make rules to carryout purposes of this Act." }

def deafDifficultiesSunsetText : StatutoryText :=
  { act := "Access to the Media (Deaf) Persons Act, 2022"
    citation := "Section 18, proviso"
    pdfFile := deafPdf
    pdfPage := 8
    verbatim := "Provided that no order shall be made under this section after expiry of a period of three years from commencement of this Act." }

/-- Things the Act requires to be done within a period. -/
inductive DeafSetupStep where
  | makeRules
  | constituteBoard
  | appointInterpreters
  deriving DecidableEq, Repr

/-- ss. 16, 5(1), 4: the period, in months. For the Board and the rules it runs from
commencement; s. 4 names no starting event (commencement is the reading taken, flagged). -/
def deafSetupWindowMonths : DeafSetupStep → Nat
  | .makeRules => 2
  | .constituteBoard => 3
  | .appointInterpreters => 6

/-- The step is done in time if done within the window. `monthsElapsedWhenDone` counts a part
of a month as a month, so a step taken two months and a day after the start is in month 3. -/
def deafSetupTimely (s : DeafSetupStep) (monthsElapsedWhenDone : Nat) : Bool :=
  decide (monthsElapsedWhenDone ≤ deafSetupWindowMonths s)

/-- s. 18 proviso: a removal-of-difficulties order may not be made after the expiry of three
years from commencement (`yearsSinceCommencement` counts a part of a year as a year). -/
def deafDifficultyOrderAllowed (yearsSinceCommencement : Nat) : Bool :=
  decide (yearsSinceCommencement ≤ 3)

/-- **Statutory sequence:** rules (2 months), Board (3), interpreters (6); the window for
appointing interpreters closes exactly when the news-bulletin obligation begins. -/
theorem deaf_setup_sequence :
    deafSetupWindowMonths .makeRules < deafSetupWindowMonths .constituteBoard ∧
    deafSetupWindowMonths .constituteBoard < deafSetupWindowMonths .appointInterpreters ∧
    deafSetupWindowMonths .appointInterpreters = deafInterpreterFromMonth .newsBulletin ∧
    deafSetupTimely .makeRules 2 = true ∧ deafSetupTimely .makeRules 3 = false ∧
    deafSetupTimely .constituteBoard 3 = true ∧ deafSetupTimely .constituteBoard 4 = false ∧
    deafDifficultyOrderAllowed 3 = true ∧ deafDifficultyOrderAllowed 4 = false := by
  decide +kernel

def deafBoardChairText : StatutoryText :=
  { act := "Access to the Media (Deaf) Persons Act, 2022"
    citation := "Section 5(2)(a)"
    pdfFile := deafPdf
    pdfPage := 4
    verbatim := "(2) The Board shall consist of | (a) Minister-in-Charge; | Chairperson" }

def deafBoardMembersText : StatutoryText :=
  { act := "Access to the Media (Deaf) Persons Act, 2022"
    citation := "Section 5(2)(b)-(k), (3)-(4)"
    pdfFile := deafPdf
    pdfPage := 5
    verbatim := "(b) Secretary of the Division concerned; | two members from the Senate, one each from government and opposition; | two members from the National Assembly, one each from government and opposition; | Chief Executive or head of National Institute of Rehabilitation Medicine (NIRM); | one representative from Division concerned not below the rank of Joint Secretary; | Chairman of the Pakistan Electronic Media Regulatory Authority; | one representative from Ministry of Federal Education and Professional Training not below the rank of Joint Secretary; | one representative of the Division concerned not below the rank of Joint Secretary (BPS- 20); | representative from the Deaf community in Pakistan, as nominated by the deaf; | representatives from organizations serving the Deaf community. Number of hearing representatives from these organization should not exceed 10% of the number of deaf representatives allocated in clause (j). | (3) The member at clause (i) shall act as secretary of the Board as well. | (4) The Board shall co-opt any person as member." }

/-- The eleven clauses of s. 5(2). -/
inductive DeafBoardClause where
  | ministerInCharge
  | secretaryOfDivision
  | senators
  | nationalAssemblyMembers
  | nirmHead
  | divisionRepresentativeF
  | pemraChairman
  | educationRepresentative
  | divisionRepresentativeI
  | deafCommunity
  | servingOrganizations
  deriving DecidableEq, Repr

/-- Seats the Act itself fixes under each clause; `none` where it states no number
(clauses (j) and (k)). -/
def deafBoardSeats : DeafBoardClause → Option Nat
  | .ministerInCharge => some 1
  | .secretaryOfDivision => some 1
  | .senators => some 2
  | .nationalAssemblyMembers => some 2
  | .nirmHead => some 1
  | .divisionRepresentativeF => some 1
  | .pemraChairman => some 1
  | .educationRepresentative => some 1
  | .divisionRepresentativeI => some 1
  | .deafCommunity => none
  | .servingOrganizations => none

def deafBoardClauses : List DeafBoardClause :=
  [.ministerInCharge, .secretaryOfDivision, .senators, .nationalAssemblyMembers, .nirmHead,
   .divisionRepresentativeF, .pemraChairman, .educationRepresentative, .divisionRepresentativeI,
   .deafCommunity, .servingOrganizations]

/-- Seats fixed in number by clauses (a) to (i). -/
def deafBoardFixedSeats : Nat :=
  (deafBoardClauses.map (fun c => (deafBoardSeats c).getD 0)).foldl (· + ·) 0

/-- Total membership given the numbers the Act leaves open: clause (j) representatives, clause
(k) representatives and persons co-opted as members under s. 5(4). -/
def deafBoardSize (clauseJ clauseK coopted : Nat) : Nat :=
  deafBoardFixedSeats + clauseJ + clauseK + coopted

/-- s. 5(2)(k): hearing representatives of the serving organizations "should not exceed" 10% of
the number of deaf representatives under clause (j) (cross-multiplied, no rounding:
`100·hearing ≤ 10·deaf`). -/
def deafHearingRepsWithinCap (hearingReps clauseJDeafReps : Nat) : Bool :=
  decide (100 * hearingReps ≤ 10 * clauseJDeafReps)

/-- **Eleven seats are fixed in number and two clauses are open,** so the Board's size is
eleven plus whatever clauses (j), (k) and co-option add. -/
theorem deaf_board_fixed_seats :
    deafBoardFixedSeats = 11 ∧
    (deafBoardClauses.filter (fun c => (deafBoardSeats c).isNone)).length = 2 ∧
    deafBoardSize 1 1 0 = 13 ∧ deafBoardSize 10 3 2 = 26 := by
  decide +kernel

theorem deaf_hearing_cap_boundaries :
    deafHearingRepsWithinCap 1 10 = true ∧ deafHearingRepsWithinCap 2 10 = false ∧
    deafHearingRepsWithinCap 1 9 = false ∧ deafHearingRepsWithinCap 2 20 = true ∧
    deafHearingRepsWithinCap 0 0 = true := by
  decide +kernel

/-- **The 10% cap excludes every hearing representative while clause (j) has fewer than ten
deaf representatives** (in particular if the singular "representative" in clause (j) means one). -/
theorem deaf_no_hearing_rep_below_ten_deaf {hearing deaf : Nat} (hd : deaf < 10)
    (h : deafHearingRepsWithinCap hearing deaf = true) : hearing = 0 := by
  cases hearing with
  | zero => rfl
  | succ k =>
    have h1 : 100 * (k + 1) ≤ 10 * deaf := of_decide_eq_true h
    have h2 : 100 ≤ 100 * (k + 1) := Nat.le_mul_of_pos_right 100 (Nat.succ_pos k)
    have h3 : 10 * deaf ≤ 10 * 9 := Nat.mul_le_mul_left 10 (Nat.le_of_lt_succ hd)
    exact absurd (Nat.le_trans h2 (Nat.le_trans h1 h3)) (by decide)

def deafMeetingsText : StatutoryText :=
  { act := "Access to the Media (Deaf) Persons Act, 2022"
    citation := "Section 6(1)-(2)"
    pdfFile := deafPdf
    pdfPage := 5
    verbatim := "(1) The Board shall meet regularly at such time as the Chairperson thinks fit, but at least once in every six months. | (2) All decisions at a meeting shall be taken by majority: | Provided that in the case of equality of votes, the Chairperson or in his absence the person presiding shall have and can exercise a second or casting vote." }

def deafQuorumText : StatutoryText :=
  { act := "Access to the Media (Deaf) Persons Act, 2022"
    citation := "Sections 6(4)-(5), 9(3)-(4)"
    pdfFile := deafPdf
    pdfPage := 6
    verbatim := "(4) Quorum of the meeting shall not be less than fifty percent of its total membership at the time of such meeting. | (5) In the event of a requisition signed and presented by one-fourth of the members, the Chairperson shall call a meeting of the Board within seven days of such requisition, presented to the Chairperson. | (3) The quorum for a meeting of the Board shall not be less than one half of the total membership of the Board. | (4) The decision of the Board shall be taken by the majority of its members present and, in case of a tie, the member presiding the meeting shall have a casting vote." }

/-- s. 6(1): no more than six months may pass between meetings (a part of a month counts as
a month). -/
def deafMeetingGapLawful (monthsSinceLastMeeting : Nat) : Bool :=
  decide (monthsSinceLastMeeting ≤ 6)

/-- s. 6(4): quorum of at least fifty percent of the membership at the time of the meeting. -/
def deafQuorumMetS6 (present membershipAtMeeting : Nat) : Bool :=
  halfQuorumMet present membershipAtMeeting

/-- s. 9(3): quorum of at least one half of the total membership (`total ≤ 2·present`). -/
def deafQuorumMetS9 (present totalMembership : Nat) : Bool :=
  decide (0 < totalMembership) && decide (present ≤ totalMembership) &&
    atLeastFraction 1 2 present totalMembership

/-- s. 6(2) and proviso, read alone: decisions "by majority", with a second or casting vote for
the person presiding on an equality of votes. The sub-section does not say of what the majority
is; this is the bare test on the votes cast. Section 9(4) fixes the base (`deafDecisionCarried`). -/
def deafMajorityOfVotesCast (ayes noes : Nat) (presidingCastsAye : Bool) : Bool :=
  carriedWithCastingVote ayes noes presidingCastsAye

/-- s. 9(4): the decision is taken "by the majority of its members present", not of the votes
cast, so a member present who does not vote counts against the motion. `ayes` and `noes` are
the votes of the members present (`ayes + noes ≤ membersPresent`); the casting vote is not
included in them.

A motion is carried when the ayes are more than half of the members present. "In case of a
tie" (an equality of votes, as the s. 6(2) proviso words it) the member presiding has a casting
vote. The sub-section does not say that the casting vote displaces the majority it has just
required, so the casting vote is counted here as one further vote in favour and the total must
still exceed half of the members present: a tie is resolved by the casting vote when at most
one member present has abstained, and not otherwise. -/
def deafDecisionCarried (ayes noes membersPresent : Nat) (presidingCastsAye : Bool) : Bool :=
  decide (ayes + noes ≤ membersPresent) &&
    (decide (membersPresent < 2 * ayes) ||
      (decide (ayes = noes) && presidingCastsAye && decide (membersPresent < 2 * (ayes + 1))))

/-- s. 6(5): a requisition by at least one-fourth of the members (`members ≤ 4·signatories`). -/
def deafRequisitionValid (signatories members : Nat) : Bool :=
  decide (0 < members) && decide (signatories ≤ members) &&
    atLeastFraction 1 4 signatories members

/-- s. 6(5): the Chairperson calls the requisitioned meeting within seven days. -/
def deafRequisitionedMeetingCalledInTime (requisitionDay calledDay : Nat) : Bool :=
  timelyAfter requisitionDay calledDay 7

/-- **The two quorum provisions agree:** fifty percent (s. 6(4)) and one half (s. 9(3)) are the
same test on the same membership. -/
theorem deaf_two_quorum_rules_agree (present total : Nat) :
    deafQuorumMetS6 present total = true ↔ deafQuorumMetS9 present total = true := by
  constructor
  · intro h
    have h' := (halfQuorumMet_iff present total).mp h
    exact b_and_intro (b_and_intro (decide_eq_true h'.1) (decide_eq_true h'.2.1))
      (b_and_intro (decide_eq_true (by decide))
        (decide_eq_true (by rw [Nat.one_mul]; exact h'.2.2)))
  · intro h
    have h1 := b_and_left h
    have h2 : 1 * total ≤ 2 * present := (atLeastFraction_sound (b_and_right h)).2
    rw [Nat.one_mul] at h2
    exact (halfQuorumMet_iff present total).mpr
      ⟨of_decide_eq_true (b_and_left h1), of_decide_eq_true (b_and_right h1), h2⟩

theorem deaf_quorum_and_requisition_boundaries :
    deafQuorumMetS6 6 12 = true ∧ deafQuorumMetS6 5 12 = false ∧
    deafQuorumMetS6 7 13 = true ∧ deafQuorumMetS6 6 13 = false ∧
    deafQuorumMetS9 7 13 = true ∧ deafQuorumMetS9 6 13 = false ∧
    deafQuorumMetS6 0 0 = false ∧
    deafRequisitionValid 3 12 = true ∧ deafRequisitionValid 2 12 = false ∧
    deafRequisitionValid 4 13 = true ∧ deafRequisitionValid 3 13 = false ∧
    deafMeetingGapLawful 6 = true ∧ deafMeetingGapLawful 7 = false := by
  decide +kernel

theorem deaf_requisitioned_meeting_clock (requisitionDay : Nat) :
    deafRequisitionedMeetingCalledInTime requisitionDay (requisitionDay + 7) = true ∧
    deafRequisitionedMeetingCalledInTime requisitionDay (requisitionDay + 7 + 1) = false :=
  ⟨(timelyAfter_boundary requisitionDay 7).2.1, (timelyAfter_boundary requisitionDay 7).2.2⟩

/-- **A bare quorum of an even Board can tie, and then the casting vote decides:** six members
present, all voting, three against three. -/
theorem deaf_tie_at_bare_quorum (cast : Bool) :
    deafQuorumMetS6 6 12 = true ∧ deafDecisionCarried 3 3 6 cast = cast := by
  cases cast <;> decide +kernel

/-- **Majority of the members present, not of the votes cast.** With six members present, one
aye and five abstentions carry nothing, with or without a casting vote; four ayes carry; three
ayes against one no do not (three is not more than half of six, and there is no tie); a tie of
three against three follows the casting vote; a tie of two against two with two abstentions is
not carried even with the casting vote; with seven present a tie of three against three and one
abstention is carried by the casting vote, and with eight present it is not; more votes than
members present is not a count of a meeting at all. -/
theorem deaf_decision_boundaries :
    deafDecisionCarried 1 0 6 false = false ∧ deafDecisionCarried 1 0 6 true = false ∧
    deafDecisionCarried 4 2 6 false = true ∧ deafDecisionCarried 4 0 6 false = true ∧
    deafDecisionCarried 3 1 6 true = false ∧
    deafDecisionCarried 3 3 6 true = true ∧ deafDecisionCarried 3 3 6 false = false ∧
    deafDecisionCarried 2 2 6 true = false ∧
    deafDecisionCarried 3 3 7 true = true ∧ deafDecisionCarried 3 3 8 true = false ∧
    deafDecisionCarried 4 3 6 false = false := by
  decide +kernel

/-- **Without the casting vote the ayes alone are more than half of the members present.** -/
theorem deaf_decision_without_casting_vote {ayes noes present : Nat}
    (h : deafDecisionCarried ayes noes present false = true) :
    ayes + noes ≤ present ∧ present < 2 * ayes := by
  refine ⟨of_decide_eq_true (b_and_left h), ?_⟩
  by_cases hlt : present < 2 * ayes
  · exact hlt
  · have h2 := b_and_right h
    rw [decide_eq_false hlt] at h2
    have h3 : (decide (ayes = noes) && false && decide (present < 2 * (ayes + 1))) = true := h2
    exact Bool.noConfusion (b_and_right (b_and_left h3))

/-- **The two decision rules are consistent:** a decision carried under s. 9(4) (majority of the
members present) is also carried on the bare s. 6(2) test of the votes cast. The converse fails
(`deaf_votes_cast_majority_is_not_enough`). -/
theorem deaf_present_majority_implies_votes_cast_majority {ayes noes present : Nat} {cast : Bool}
    (h : deafDecisionCarried ayes noes present cast = true) :
    deafMajorityOfVotesCast ayes noes cast = true := by
  have hsum : ayes + noes ≤ present := of_decide_eq_true (b_and_left h)
  by_cases hlt : present < 2 * ayes
  · have h1 : ayes + noes < ayes + ayes := by
      rw [← Nat.two_mul]; exact Nat.lt_of_le_of_lt hsum hlt
    exact carried_clear_majority (Nat.lt_of_add_lt_add_left h1) cast
  · have h2 := b_and_right h
    rw [decide_eq_false hlt] at h2
    have h3 : (decide (ayes = noes) && cast && decide (present < 2 * (ayes + 1))) = true := h2
    have htie : ayes = noes := of_decide_eq_true (b_and_left (b_and_left h3))
    have hcast : cast = true := b_and_right (b_and_left h3)
    rw [← htie, hcast]
    exact carried_tie_follows_casting_vote ayes true

/-- **A majority of the votes cast is not enough under s. 9(4):** one aye, no noes and five
abstentions pass the bare s. 6(2) test and fail the s. 9(4) test. -/
theorem deaf_votes_cast_majority_is_not_enough :
    deafMajorityOfVotesCast 1 0 false = true ∧ deafDecisionCarried 1 0 6 false = false := by
  decide +kernel

def deafOffenceText : StatutoryText :=
  { act := "Access to the Media (Deaf) Persons Act, 2022"
    citation := "Section 15(1)-(2)"
    pdfFile := deafPdf
    pdfPage := 7
    verbatim := "shall be guilty of an offence under this Act and shall be punished with fine which may extend to twenty thousand rupees per day but shall not be below three thousand rupees per day. | (2) In case of continuous violation of more than six months, shall be punished with imprisonment of either description for a term which may extend to five years, or with fine which shall not be below one hundred thousand rupees per month or both." }

def deafDailyFineFloorRupees : Nat := 3000
def deafDailyFineCapRupees : Nat := 20000

/-- s. 15(1): a fine for `days` days of violation lies between Rs. 3,000 and Rs. 20,000 per day. -/
def deafDailyFineLawful (days fineRupees : Nat) : Bool :=
  decide (0 < days) && decide (deafDailyFineFloorRupees * days ≤ fineRupees) &&
    decide (fineRupees ≤ deafDailyFineCapRupees * days)

/-- s. 15(2) trigger: a continuous violation of "more than six months" (six complete months and
at least one further day, or seven or more complete months). -/
def deafAggravatedTrigger (completeMonths furtherDays : Nat) : Bool :=
  decide (6 < completeMonths) || (decide (completeMonths = 6) && decide (0 < furtherDays))

/-- s. 15(2): imprisonment up to five years, or a fine of at least Rs. 100,000 for each of the
`monthsCounted` months (how a part of a month counts is not stated; the caller supplies the
number of months counted), or both. No fine ceiling is expressed (PPC s. 63 governs it). -/
def deafAggravatedBand (monthsCounted : Nat) : PenaltyBand :=
  { minImprisonMonths := 0, maxImprisonMonths := some 60,
    minFineRupees := 100000 * monthsCounted, maxFineRupees := none, fineAllowed := true,
    bothAllowed := true }

theorem deaf_daily_fine_boundaries :
    deafDailyFineLawful 1 3000 = true ∧ deafDailyFineLawful 1 2999 = false ∧
    deafDailyFineLawful 1 20000 = true ∧ deafDailyFineLawful 1 20001 = false ∧
    deafDailyFineLawful 30 90000 = true ∧ deafDailyFineLawful 30 600000 = true ∧
    deafDailyFineLawful 30 600001 = false ∧ deafDailyFineLawful 0 0 = false := by
  decide +kernel

/-- **The daily band is never empty:** the floor for any number of days is within the ceiling. -/
theorem deaf_daily_floor_le_cap (days : Nat) :
    deafDailyFineFloorRupees * days ≤ deafDailyFineCapRupees * days :=
  Nat.mul_le_mul_right days (by decide)

theorem deaf_aggravated_trigger_boundaries :
    deafAggravatedTrigger 6 0 = false ∧ deafAggravatedTrigger 6 1 = true ∧
    deafAggravatedTrigger 7 0 = true ∧ deafAggravatedTrigger 5 29 = false := by
  decide +kernel

theorem deaf_aggravated_band_boundaries :
    lawfulSentence (deafAggravatedBand 7) 60 0 = true ∧
    lawfulSentence (deafAggravatedBand 7) 61 0 = false ∧
    lawfulSentence (deafAggravatedBand 7) 0 700000 = true ∧
    lawfulSentence (deafAggravatedBand 7) 0 699999 = false ∧
    lawfulSentence (deafAggravatedBand 7) 60 700000 = true ∧
    lawfulSentence (deafAggravatedBand 7) 0 900000000 = true := by
  decide +kernel

/-- **No expressed fine ceiling in s. 15(2):** the band records a floor and no cap, so the only
limit on the amount is the unmodelled non-excessiveness standard of PPC s. 63. -/
theorem deaf_aggravated_fine_floor_no_cap (monthsCounted : Nat) :
    (deafAggravatedBand monthsCounted).maxFineRupees = none ∧
    (deafAggravatedBand monthsCounted).minFineRupees = 100000 * monthsCounted :=
  ⟨rfl, rfl⟩

/-! ## 7. Dyslexia Special Measures Act, 2022 (Act XXIV of 2022)

The Act has eleven sections and creates no offence and no penalty. Literal-text notes: s. 11
says rules may be made "within one hundred and twenty days" without naming the starting event;
"child" is defined as a child "having dyslexia or, associated disorder" below eighteen, so the
duties worded for a "child" (ss. 6, 8) attach only to that class, while s. 3(2) also speaks of
"all persons with dyslexia" and s. 4(2) of screening "all the children" at admission. -/

def dyslexiaExtentText : StatutoryText :=
  { act := "Dyslexia Special Measures Act, 2022"
    citation := "Section 1(2)-(3)"
    pdfFile := dyslexiaPdf
    pdfPage := 2
    verbatim := "(2) It shall extend to the Islamabad Capital Territory. | (3) It shall come into force at once." }

def dyslexiaExtent : Extent := .islamabadCapitalTerritory

def dyslexiaDefinitionsText : StatutoryText :=
  { act := "Dyslexia Special Measures Act, 2022"
    citation := "Section 2(a)-(b)"
    pdfFile := dyslexiaPdf
    pdfPage := 2
    verbatim := "“associated disorders” include but is not limited to dysgraphia, dyscalculia and dyspraxia | (b) “child” means a child having dyslexia or, associated disorder who is below the age of eighteen years;" }

/-- The three associated disorders s. 2(a) names; the definition is inclusive, so `other` stands
for any associated disorder it does not name. -/
inductive AssociatedDisorder where
  | dysgraphia
  | dyscalculia
  | dyspraxia
  | other
  deriving DecidableEq, Repr

/-- s. 2(b): below the age of eighteen years, with dyslexia or an associated disorder. -/
def dyslexiaIsChild (completedYearsOfAge : Nat) (hasDyslexia : Bool)
    (associated : Option AssociatedDisorder) : Bool :=
  decide (completedYearsOfAge < 18) && (hasDyslexia || associated.isSome)

/-- **"Below the age of eighteen":** seventeen is within, eighteen is not; and a child with
neither dyslexia nor an associated disorder is not a "child" for this Act. -/
theorem dyslexia_child_boundaries :
    dyslexiaIsChild 17 true none = true ∧ dyslexiaIsChild 18 true none = false ∧
    dyslexiaIsChild 10 false (some .dyscalculia) = true ∧
    dyslexiaIsChild 10 false (some .other) = true ∧
    dyslexiaIsChild 10 false none = false := by
  decide +kernel

def dyslexiaDutiesText : StatutoryText :=
  { act := "Dyslexia Special Measures Act, 2022"
    citation := "Sections 4(2), 7(2), 11"
    pdfFile := dyslexiaPdf
    pdfPage := 3
    verbatim := "(2) It shall also ensure the dyslexia and associated disorder screening test of all the children at the time of their admission in schools. | (2) It shall also ensure that training programs for such therapists are conducted on regular basis and at least once in a calendar year. | The Government may, by notification in the official Gazette, make rules for carrying out the purposes of this Act within one hundred and twenty days." }

/-- s. 4(2): every child admitted to a school is to be screened at admission. -/
def dyslexiaScreeningComplete (childrenAdmitted childrenScreenedAtAdmission : Nat) : Bool :=
  decide (childrenAdmitted ≤ childrenScreenedAtAdmission)

/-- s. 7(2): therapist training programmes "at least once in a calendar year". -/
def dyslexiaTherapistTrainingCompliant (programmesInCalendarYear : Nat) : Bool :=
  decide (1 ≤ programmesInCalendarYear)

/-- s. 11: rules "within one hundred and twenty days". The section names no starting event, so
the caller supplies the day from which the period is counted. -/
def dyslexiaRulesTimely (clockStartDay rulesDay : Nat) : Bool :=
  timelyAfter clockStartDay rulesDay 120

theorem dyslexia_duty_boundaries :
    dyslexiaTherapistTrainingCompliant 0 = false ∧ dyslexiaTherapistTrainingCompliant 1 = true ∧
    dyslexiaScreeningComplete 40 40 = true ∧ dyslexiaScreeningComplete 40 39 = false := by
  decide +kernel

theorem dyslexia_rules_clock (clockStartDay : Nat) :
    dyslexiaRulesTimely clockStartDay (clockStartDay + 120) = true ∧
    dyslexiaRulesTimely clockStartDay (clockStartDay + 120 + 1) = false :=
  ⟨(timelyAfter_boundary clockStartDay 120).2.1, (timelyAfter_boundary clockStartDay 120).2.2⟩

def dyslexiaContentsText : StatutoryText :=
  { act := "Dyslexia Special Measures Act, 2022"
    citation := "Contents (section headings 1-11)"
    pdfFile := dyslexiaPdf
    pdfPage := 1
    verbatim := "1. Short title, extent and commencement | 2. Definitions | 3. Right of dyslexic, etc. to education | 4. Identification and screening test | 5. Special educators | 6. Instructional services | 7. Appointment of dyslexia therapists | 8. Bar on disciplinary measures | 9. Handbook | 10. Awareness programs | 11. Power to make rules" }

/-- The Act's eleven sections, tagged by whether the section creates an offence or penalty. -/
def dyslexiaSectionsCreatingOffence : List (Nat × Bool) :=
  [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false),
   (8, false), (9, false), (10, false), (11, false)]

/-- **No offence and no penalty:** none of the eleven sections creates one (s. 8 is a bar on
punishing the child, not a penal provision). -/
theorem dyslexia_no_penal_section :
    dyslexiaSectionsCreatingOffence.length = 11 ∧
    dyslexiaSectionsCreatingOffence.any (fun s => s.2) = false := by
  decide +kernel

/-! ## 8. National Assembly Secretariat Employees Act, 2018 (Act VII of 2018)

As printed after the substitutions and omissions footnoted to "Act No. V of 2026"; the
substituted text itself twice dates its clocks from "the National Assembly Secretariat Employees
(Amendment) Act, 2025". Nineteen of the thirty-one sections are printed as omitted. The number
of members "prescribed in Article 51 of the Constitution" is not stated in this Act and is taken
as a parameter. Section 1(2) is an application clause (to employees "wherever they may be"), not
a territorial extent clause. -/

def nasApplicationText : StatutoryText :=
  { act := "National Assembly Secretariat Employees Act, 2018"
    citation := "Section 1(2)-(3)"
    pdfFile := nasPdf
    pdfPage := 3
    verbatim := "(2) It applies to all employees in the National Assembly Secretariat wherever they may be. | (3) It shall come into force at once." }

def nasExtent : Extent := .classOfPersons

def nasStrengthText : StatutoryText :=
  { act := "National Assembly Secretariat Employees Act, 2018"
    citation := "Section 4(1) and proviso"
    pdfFile := nasPdf
    pdfPage := 5
    verbatim := "The total strength of the Secretariat, consisting all types of posts, including but not limited to permanent and temporary posts, shall not exceed four hundred percent of the total membership of the National Assembly prescribed in Article 51 of the Constitution of the Islamic Republic of Pakistan: | Provided that the existing strength of the Secretariat shall be reduced to the strength prescribed in sub-section (1) within a period of eighteen months from the date of commencement of the National Assembly Secretariat Employees (Amendment) Act, 2025." }

/-- s. 4(1): total posts of every type may not exceed 400% of the Assembly's membership
(`100·strength ≤ 400·membership`); `membership` is the Article 51 figure, supplied by the caller. -/
def nasStrengthWithinCap (strength naMembership : Nat) : Bool :=
  decide (100 * strength ≤ 400 * naMembership)

def nasPostCreationText : StatutoryText :=
  { act := "National Assembly Secretariat Employees Act, 2018"
    citation := "Section 4(2)"
    pdfFile := nasPdf
    pdfPage := 5
    verbatim := "(2) Subject to sub-section (1), creation, up-gradation, re-designation or abolition of any post shall be approved by the Finance Committee and shall be notified in the official Gazette." }

/-- s. 4(1) proviso: the eighteen months from the amending Act's commencement are given to "the
existing strength", to be "reduced" to the cap. An excess over the cap is therefore tolerated
only while the eighteen months are running and only so far as the strength has not risen above
what it was at that commencement (`existingStrengthAtCommencement`); the proviso gives no room
for posts added afterwards (see `nasPostCreationLawful`). -/
def nasStrengthCompliant (strength naMembership existingStrengthAtCommencement
    completeMonthsSinceAmendment : Nat) : Bool :=
  nasStrengthWithinCap strength naMembership ||
    (decide (completeMonthsSinceAmendment < 18) &&
      decide (strength ≤ existingStrengthAtCommencement))

/-- s. 4(2): the creation of a post is "subject to sub-section (1)", so the total strength with
the new post counted must be within the cap (the proviso to s. 4(1) concerns the reduction of
the existing strength and does not cover a new post); the creation must be approved by the
Finance Committee and notified in the official Gazette. -/
def nasPostCreationLawful (strengthAfterCreation naMembership : Nat)
    (approvedByFinanceCommittee notifiedInGazette : Bool) : Bool :=
  nasStrengthWithinCap strengthAfterCreation naMembership && approvedByFinanceCommittee &&
    notifiedInGazette

/-- **Four hundred percent is four posts per member.** -/
theorem nas_strength_cap_iff (strength naMembership : Nat) :
    nasStrengthWithinCap strength naMembership = true ↔ strength ≤ 4 * naMembership := by
  constructor
  · intro h
    have h1 : 100 * strength ≤ 400 * naMembership := of_decide_eq_true h
    have h2 : 100 * strength ≤ 100 * (4 * naMembership) := by
      rw [← z_mul_assoc]; exact h1
    exact Nat.le_of_mul_le_mul_left h2 (by decide)
  · intro h
    have h2 : 100 * strength ≤ 100 * (4 * naMembership) := Nat.mul_le_mul_left 100 h
    rw [← z_mul_assoc] at h2
    exact decide_eq_true h2

/-- Illustration only (the membership figure is not in this Act): with 336 members the cap is
1,344 posts. An existing strength of 1,500 that has come down to 1,400 is tolerated in the
seventeenth month and not in the eighteenth; a strength of 1,345 reached from 1,344 by adding a
post is not tolerated even in the seventeenth month, and the creation of that post is unlawful
whatever approvals it has; a strength grown from 1,500 to 1,501 is not tolerated either. -/
theorem nas_strength_illustration :
    nasStrengthWithinCap 1344 336 = true ∧ nasStrengthWithinCap 1345 336 = false ∧
    nasStrengthCompliant 1400 336 1500 17 = true ∧
    nasStrengthCompliant 1400 336 1500 18 = false ∧
    nasStrengthCompliant 1345 336 1344 17 = false ∧
    nasStrengthCompliant 1501 336 1500 17 = false ∧
    nasStrengthCompliant 1344 336 1500 60 = true ∧
    nasPostCreationLawful 1345 336 true true = false ∧
    nasPostCreationLawful 1344 336 true true = true ∧
    nasPostCreationLawful 1344 336 false true = false ∧
    nasPostCreationLawful 1344 336 true false = false := by
  decide +kernel

/-- **No post is created above the cap,** in the transitional eighteen months or after them. -/
theorem nas_no_post_created_above_cap {strengthAfterCreation naMembership : Nat} {a g : Bool}
    (h : nasPostCreationLawful strengthAfterCreation naMembership a g = true) :
    strengthAfterCreation ≤ 4 * naMembership :=
  (nas_strength_cap_iff strengthAfterCreation naMembership).mp (b_and_left (b_and_left h))

/-- **What compliance means:** the strength is within the cap, or the eighteen months are still
running and the strength is no more than the strength existing at commencement. -/
theorem nas_strength_compliant_sound {strength naMembership existing months : Nat}
    (h : nasStrengthCompliant strength naMembership existing months = true) :
    strength ≤ 4 * naMembership ∨ (months < 18 ∧ strength ≤ existing) := by
  by_cases hcap : nasStrengthWithinCap strength naMembership = true
  · exact Or.inl ((nas_strength_cap_iff strength naMembership).mp hcap)
  · have hf : nasStrengthWithinCap strength naMembership = false := by
      cases hb : nasStrengthWithinCap strength naMembership
      · rfl
      · exact absurd hb hcap
    unfold nasStrengthCompliant at h
    rw [hf] at h
    have h2 : (decide (months < 18) && decide (strength ≤ existing)) = true := h
    exact Or.inr ⟨of_decide_eq_true (b_and_left h2), of_decide_eq_true (b_and_right h2)⟩

def nasAppointmentText : StatutoryText :=
  { act := "National Assembly Secretariat Employees Act, 2018"
    citation := "Section 6(1)(b) and proviso"
    pdfFile := nasPdf
    pdfPage := 6
    verbatim := "(i) in BPS-15 and below on the basis of recommendations by the Departmental Selection Committee through an open advertisement and selection process in accordance with section 5 of this Act; and | (ii) in BPS-16 and above on the basis of recommendations by the Federal Public Service Commission: | Provided that in case a post is not advertised by the Commission within a period of six months of receipt of a requisition from the Secretariat, the appointing authority may withdraw such requisition and make appointments against posts in BPS-16 and above on the basis of recommendations by the Departmental Selection Committee" }

/-- Bodies or routes through which a post is filled from outside. -/
inductive RecruitmentRoute where
  | federalPublicServiceCommission
  | departmentalSelectionCommittee
  | procedurePrescribedByRules
  | noDirectRecruitment
  deriving DecidableEq, Repr

/-- s. 6(1)(b) proviso: the fallback to the Departmental Selection Committee opens when six
months from receipt of the requisition have run without the Commission advertising the post. -/
def nasFallbackOpen (completeMonthsSinceReceipt : Nat) (advertisedWithinSixMonths : Bool) : Bool :=
  decide (6 ≤ completeMonthsSinceReceipt) && !advertisedWithinSixMonths

/-- s. 6(1)(b): initial appointment in BPS-15 and below on the Departmental Selection
Committee's recommendation; in BPS-16 and above on the Commission's, unless the appointing
authority uses an open fallback. -/
def nasInitialAppointmentRoute (bps : Nat) (fallbackUsed : Bool) : RecruitmentRoute :=
  if bps ≤ 15 then .departmentalSelectionCommittee
  else if fallbackUsed then .departmentalSelectionCommittee
  else .federalPublicServiceCommission

theorem nas_appointment_boundaries :
    nasInitialAppointmentRoute 15 false = .departmentalSelectionCommittee ∧
    nasInitialAppointmentRoute 16 false = .federalPublicServiceCommission ∧
    nasInitialAppointmentRoute 16 true = .departmentalSelectionCommittee ∧
    nasFallbackOpen 5 false = false ∧ nasFallbackOpen 6 false = true ∧
    nasFallbackOpen 9 true = false := by
  decide +kernel

def nasDeputationText : StatutoryText :=
  { act := "National Assembly Secretariat Employees Act, 2018"
    citation := "Section 7(1), (3)-(5)"
    pdfFile := nasPdf
    pdfPage := 6
    verbatim := "if no employee eligible for appointment is available in the Secretariat. | (3) Appointment on deputation may be made for a period of three years extendable for two years only. | (4) A deputationist shall neither be retained after a period of five years nor appointed by transfer or absorbed in the Secretariat. | (5) A person appointed on deputation in BPS-20 and below shall only be entitled to draw deputation allowance in addition to pay and allowances he was drawing as per the Last Pay Certificate issued by his parent department only:" }

def nasDeputationInitialYears : Nat := 3
def nasDeputationExtensionYears : Nat := 2
def nasDeputationRetentionCapYears : Nat := 5

/-- s. 7(1): deputation is open only when no eligible employee is available in the Secretariat. -/
def nasDeputationOpen (eligibleEmployeeAvailable : Bool) : Bool := !eligibleEmployeeAvailable

/-- s. 7(3)-(4): three years, extendable for two years only; never retained beyond five years
and never absorbed or appointed by transfer (`yearsServed` counts a part of a year as a year). -/
def nasDeputationLawful (extended : Bool) (yearsServed : Nat) (absorbedOrTransferred : Bool) :
    Bool :=
  decide (yearsServed ≤ nasDeputationInitialYears +
      (if extended then nasDeputationExtensionYears else 0)) &&
    decide (yearsServed ≤ nasDeputationRetentionCapYears) && !absorbedOrTransferred

/-- s. 7(5): in BPS-20 and below only the deputation allowance is added to the parent
department's pay and allowances. -/
def nasOnlyDeputationAllowance (bps : Nat) : Bool := decide (bps ≤ 20)

/-- **The term and its single extension add up exactly to the five-year retention cap.** -/
theorem nas_deputation_term_matches_cap :
    nasDeputationInitialYears + nasDeputationExtensionYears = nasDeputationRetentionCapYears := rfl

theorem nas_deputation_boundaries :
    nasDeputationLawful false 3 false = true ∧ nasDeputationLawful false 4 false = false ∧
    nasDeputationLawful true 5 false = true ∧ nasDeputationLawful true 6 false = false ∧
    nasDeputationLawful true 1 true = false ∧
    nasDeputationOpen true = false ∧ nasDeputationOpen false = true ∧
    nasOnlyDeputationAllowance 20 = true ∧ nasOnlyDeputationAllowance 21 = false := by
  decide +kernel

/-- **A deputationist can never be absorbed,** whatever the length of service. -/
theorem nas_no_absorption (extended : Bool) (years : Nat) :
    nasDeputationLawful extended years true = false :=
  b_and_false_right _ rfl

def nasPromotionText : StatutoryText :=
  { act := "National Assembly Secretariat Employees Act, 2018"
    citation := "Section 11(2)"
    pdfFile := nasPdf
    pdfPage := 7
    verbatim := "(a) in the case of selection post, on the basis of selection on merit; and | (b) in the case of a non-selection post, on the basis of seniority-cum-fitness." }

inductive PromotionBasis where
  | selectionOnMerit
  | seniorityCumFitness
  deriving DecidableEq, Repr

/-- s. 11(2): the basis of promotion by kind of post. -/
def nasPromotionBasis (selectionPost : Bool) : PromotionBasis :=
  if selectionPost then .selectionOnMerit else .seniorityCumFitness

theorem nas_promotion_basis :
    nasPromotionBasis true = .selectionOnMerit ∧
    nasPromotionBasis false = .seniorityCumFitness :=
  ⟨rfl, rfl⟩

def nasContentsPage1Text : StatutoryText :=
  { act := "National Assembly Secretariat Employees Act, 2018"
    citation := "Contents, sections 1-12"
    pdfFile := nasPdf
    pdfPage := 1
    verbatim := "7. Appointments on deputation | 8. Omitted | 9. Omitted | 10. Omitted | 11. Promotion | 12. Omitted" }

def nasContentsPage2Text : StatutoryText :=
  { act := "National Assembly Secretariat Employees Act, 2018"
    citation := "Contents, sections 13-31"
    pdfFile := nasPdf
    pdfPage := 2
    verbatim := "13. Omitted | 14. Omitted | 15. Omitted | 16. Omitted | 17. Omitted | 18. Omitted | 19. Omitted | 20. Omitted | 21. Omitted | 22. Omitted | 23. Omitted | 24. Omitted | 25. Interpretation | 26. Omitted | 27. Rules | 28. Omitted | 29. Omitted | 30. Repeal | 31. Act to override other laws" }

/-- Sections printed as omitted. -/
def nasOmittedSections : List Nat :=
  [8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29]

def nasTotalSections : Nat := 31

/-- **Nineteen of thirty-one sections are omitted; twelve remain** (1-7, 11, 25, 27, 30, 31). -/
theorem nas_omitted_sections :
    nasOmittedSections.length = 19 ∧
    nasTotalSections - nasOmittedSections.length = 12 ∧
    ((List.range 32).filter (fun n => decide (1 ≤ n) && !nasOmittedSections.contains n)) =
      [1, 2, 3, 4, 5, 6, 7, 11, 25, 27, 30, 31] := by
  decide +kernel

/-! ## 9. Senate Secretariat Services Act, 2017 (Act XXII of 2017)

As printed ("Updated till 23.9.2021", with the changes footnoted to Act IV of 2021). Section
1(2) is an application clause, not an extent clause. Literal-text notes: s. 12(1)(b) refers to a
direction "under paragraph (i)" although the clauses are lettered (a) and (b); the s. 16(1)
clock runs from "the date of such order" while the s. 16(2) clock runs from "the communication
to him of such order"; no provision of the Act permits contract appointment in BPS-05 to BPS-17
other than the proviso for staff allowed by the Senate Finance Committee on 17 February 2012.
These are service remedies before departmental authorities, not appeals to a court. -/

def senateApplicationText : StatutoryText :=
  { act := "Senate Secretariat Services Act, 2017"
    citation := "Section 1(2)-(3)"
    pdfFile := senatePdf
    pdfPage := 3
    verbatim := "(2) It applies to all employees in the Senate Secretariat wherever they may be | (3) It shall come into force at once." }

def senateExtent : Extent := .classOfPersons

def senateDirectRecruitmentText : StatutoryText :=
  { act := "Senate Secretariat Services Act, 2017"
    citation := "Section 4(1A)-(1B)"
    pdfFile := senatePdf
    pdfPage := 5
    verbatim := "(1A) The direct recruitment to a post in BPS-17 shall be made through the Federal Public Service Commission and to a post in BPS-16 and below through the procedure as prescribed by the rules. | (1B) There shall be no direct recruitment to a post in BPS-18 and above: | Provided that in such cases where no officer of the Secretariat qualifies to hold the post for the time being and the circumstances render it necessary, appointment to a post in BPS-18 and above may be made on contract with the approval of the Senate Finance Committee, through advertisement and recruitment process by the Secretariat, up-till a period of three years, which shall not be extended or regularized." }

/-- s. 4(1A)-(1B): BPS-17 through the Commission; BPS-16 and below as the rules prescribe; no
direct recruitment in BPS-18 and above. -/
def senateDirectRecruitmentRoute (bps : Nat) : RecruitmentRoute :=
  if 18 ≤ bps then .noDirectRecruitment
  else if bps = 17 then .federalPublicServiceCommission
  else .procedurePrescribedByRules

theorem senate_direct_recruitment_boundaries :
    senateDirectRecruitmentRoute 16 = .procedurePrescribedByRules ∧
    senateDirectRecruitmentRoute 17 = .federalPublicServiceCommission ∧
    senateDirectRecruitmentRoute 18 = .noDirectRecruitment ∧
    senateDirectRecruitmentRoute 22 = .noDirectRecruitment := by
  decide +kernel

/-- **The two Houses draw the Commission line differently:** at BPS-16 the National Assembly
Secretariat recruits through the Commission and the Senate Secretariat does not; at BPS-18 and
above the National Assembly Secretariat still recruits through the Commission while the Senate
Secretariat has no direct recruitment at all. -/
theorem senate_and_nas_commission_lines_differ :
    nasInitialAppointmentRoute 16 false = .federalPublicServiceCommission ∧
    senateDirectRecruitmentRoute 16 = .procedurePrescribedByRules ∧
    nasInitialAppointmentRoute 17 false = senateDirectRecruitmentRoute 17 ∧
    nasInitialAppointmentRoute 18 false = .federalPublicServiceCommission ∧
    senateDirectRecruitmentRoute 18 = .noDirectRecruitment := by
  decide +kernel

def senateContractText : StatutoryText :=
  { act := "Senate Secretariat Services Act, 2017"
    citation := "Section 4(1C)-(1F) and proviso to 4(2)"
    pdfFile := senatePdf
    pdfPage := 6
    verbatim := "(1C) Notwithstanding the provisions of sub-section (1A), appointment on contract may be made in the interest of the Secretariat in BPS-04 and below, as prescribed by the rules: | Provided that staff allowed by the Senate Finance Committee in its meeting held on the 17th February, 2012 vide Item No. 4 (iii) may also be appointed on contract, irrespective of the grade: | Provided further that services of an employee appointed on contract in any grade shall not be regularized, extended beyond three years or transferred to any other post in the Secretariat. | (1D) There shall be no appointment on ad hoc basis. | (1E) The length of service for appointment by promotion shall not be condoned. | (1F) There shall be no placements based on seniority or length of service. | Provided that highest post for specialized parliamentary groups shall be Senior Director General (BPS-21)." }

/-- The three routes by which the Act allows an appointment on contract, each with the facts
its own words require. -/
inductive SenateContractRoute where
  /-- s. 4(1B) proviso (BPS-18 and above): no officer of the Secretariat qualifies to hold the
  post for the time being, the circumstances render the appointment necessary, the Senate
  Finance Committee has approved, and the appointment is made through advertisement and a
  recruitment process by the Secretariat. -/
  | higherGrade (noOfficerQualifies circumstancesRenderNecessary financeCommitteeApproval
      advertisementAndRecruitmentBySecretariat : Bool)
  /-- s. 4(1C) (BPS-04 and below): in the interest of the Secretariat, as prescribed by the
  rules. -/
  | lowerGrade (inInterestOfSecretariat asPrescribedByRules : Bool)
  /-- First proviso to s. 4(1C): staff allowed by the Senate Finance Committee in its meeting of
  17 February 2012 (Item No. 4 (iii)), irrespective of the grade. -/
  | financeCommittee2012Staff (allowedAtMeetingOf17February2012 : Bool)
  deriving DecidableEq, Repr

/-- s. 4(1B) proviso, (1C) and its first proviso: whether the route relied on supports a
contract appointment to a post in `bps`. Each route needs every one of its own conditions; the
two graded routes are confined to their grades. -/
def senateContractGround (bps : Nat) : SenateContractRoute → Bool
  | .higherGrade noOfficerQualifies circumstancesRenderNecessary financeCommitteeApproval
      advertisementAndRecruitmentBySecretariat =>
    decide (18 ≤ bps) && noOfficerQualifies && circumstancesRenderNecessary &&
      financeCommitteeApproval && advertisementAndRecruitmentBySecretariat
  | .lowerGrade inInterestOfSecretariat asPrescribedByRules =>
    decide (bps ≤ 4) && inInterestOfSecretariat && asPrescribedByRules
  | .financeCommittee2012Staff allowed => allowed

/-- The term of a contract, by route (years, a part of a year counting as a year;
`extensionYears = 0` means the contract was not extended).
* s. 4(1B) proviso: "up-till a period of three years, which shall not be extended or
  regularized" — at most three years and **no extension at all**, however short the contract.
* Second proviso to s. 4(1C), for a contract "in any grade": not regularized, not "extended
  beyond three years" (the contract and its extensions together are at most three years) and
  not transferred to any other post in the Secretariat. The words "in any grade" reach the
  s. 4(1B) contract too, so regularization and transfer are barred on every route. -/
def senateContractTermsLawful (route : SenateContractRoute) (initialYears extensionYears : Nat)
    (regularized transferredToOtherPost : Bool) : Bool :=
  !regularized && !transferredToOtherPost &&
    match route with
    | .higherGrade _ _ _ _ => decide (initialYears ≤ 3) && decide (extensionYears = 0)
    | _ => decide (initialYears + extensionYears ≤ 3)

/-- Proviso to s. 4(2): BPS-21 is the highest post for specialized parliamentary groups. -/
def senateSpecializedPostAllowed (bps : Nat) : Bool := decide (bps ≤ 21)

/-- Grounds. The higher-grade route needs BPS-18 or above and all four of its conditions (the
advertisement and recruitment process included); the lower-grade route needs BPS-04 or below,
the interest of the Secretariat and compliance with the rules; the 2012 list works in any grade. -/
theorem senate_contract_ground_boundaries :
    senateContractGround 18 (.higherGrade true true true true) = true ∧
    senateContractGround 18 (.higherGrade false true true true) = false ∧
    senateContractGround 18 (.higherGrade true false true true) = false ∧
    senateContractGround 18 (.higherGrade true true false true) = false ∧
    senateContractGround 18 (.higherGrade true true true false) = false ∧
    senateContractGround 17 (.higherGrade true true true true) = false ∧
    senateContractGround 4 (.lowerGrade true true) = true ∧
    senateContractGround 4 (.lowerGrade false true) = false ∧
    senateContractGround 4 (.lowerGrade true false) = false ∧
    senateContractGround 5 (.lowerGrade true true) = false ∧
    senateContractGround 11 (.financeCommittee2012Staff true) = true ∧
    senateContractGround 11 (.financeCommittee2012Staff false) = false ∧
    senateSpecializedPostAllowed 21 = true ∧ senateSpecializedPostAllowed 22 = false := by
  decide +kernel

/-- Terms. A BPS-18 contract of three years stands; one of two years extended by one year does
not (s. 4(1B): "shall not be extended"), although a lower-grade contract of two years extended
by one does (three years in all) and one extended to four does not; regularization and transfer
defeat every route. -/
theorem senate_contract_terms_boundaries :
    senateContractTermsLawful (.higherGrade true true true true) 3 0 false false = true ∧
    senateContractTermsLawful (.higherGrade true true true true) 4 0 false false = false ∧
    senateContractTermsLawful (.higherGrade true true true true) 2 1 false false = false ∧
    senateContractTermsLawful (.lowerGrade true true) 2 1 false false = true ∧
    senateContractTermsLawful (.lowerGrade true true) 3 0 false false = true ∧
    senateContractTermsLawful (.lowerGrade true true) 3 1 false false = false ∧
    senateContractTermsLawful (.lowerGrade true true) 4 0 false false = false ∧
    senateContractTermsLawful (.financeCommittee2012Staff true) 1 2 false false = true ∧
    senateContractTermsLawful (.financeCommittee2012Staff true) 2 2 false false = false ∧
    senateContractTermsLawful (.higherGrade true true true true) 1 0 true false = false ∧
    senateContractTermsLawful (.lowerGrade true true) 1 0 true false = false ∧
    senateContractTermsLawful (.lowerGrade true true) 1 0 false true = false ∧
    senateContractTermsLawful (.higherGrade true true true true) 1 0 false true = false := by
  decide +kernel

/-- **A higher-grade contract is never extended:** any extension, of any length, takes it
outside s. 4(1B). -/
theorem senate_higher_grade_contract_never_extended (a b c d : Bool) (initialYears k : Nat)
    (r t : Bool) :
    senateContractTermsLawful (.higherGrade a b c d) initialYears (k + 1) r t = false :=
  b_and_false_right _ (b_and_false_right _ (decide_eq_false (Nat.add_one_ne_zero k)))

/-- **No contract runs beyond three years on any route.** -/
theorem senate_contract_at_most_three_years {route : SenateContractRoute}
    {initialYears extensionYears : Nat} {r t : Bool}
    (h : senateContractTermsLawful route initialYears extensionYears r t = true) :
    initialYears + extensionYears ≤ 3 := by
  have h2 := b_and_right h
  cases route with
  | higherGrade a b c d =>
    have h3 : (decide (initialYears ≤ 3) && decide (extensionYears = 0)) = true := h2
    rw [of_decide_eq_true (b_and_right h3)]
    exact of_decide_eq_true (b_and_left h3)
  | lowerGrade a b => exact of_decide_eq_true h2
  | financeCommittee2012Staff a => exact of_decide_eq_true h2

/-- **The contract gap:** for BPS-05 to BPS-17 neither graded route gives a contract ground,
whatever else is shown; only the 2012 Finance Committee list does. -/
theorem senate_no_contract_ground_bps5_to_17 {bps : Nat} (hlo : 5 ≤ bps) (hhi : bps ≤ 17)
    (a b c d : Bool) :
    senateContractGround bps (.higherGrade a b c d) = false ∧
    senateContractGround bps (.lowerGrade a b) = false := by
  constructor
  · show (decide (18 ≤ bps) && a && b && c && d) = false
    rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_of_le hhi))]
    rfl
  · show (decide (bps ≤ 4) && a && b) = false
    rw [decide_eq_false (Nat.not_le_of_gt hlo)]
    rfl

def senateProbationText : StatutoryText :=
  { act := "Senate Secretariat Services Act, 2017"
    citation := "Section 6(1), 6(4)"
    pdfFile := senatePdf
    pdfPage := 6
    verbatim := "shall be on probation for a period of two years, or for such lesser period, as may be prescribed. | (4) If in the opinion of the appointing authority, the work or conduct of an employee on probation is unsatisfactory or shows that he is unlikely to become efficient and if no order is issued under sub-section (3) on the expiry of the prescribed period, the appointing authority may order that" }

def senateProbationExtensionText : StatutoryText :=
  { act := "Senate Secretariat Services Act, 2017"
    citation := "Sections 6(4)(a)-(b), 7(4)"
    pdfFile := senatePdf
    pdfPage := 7
    verbatim := "(a) his probation be extended for such period not exceeding one year, as he may think fit; or | (b) if he was appointed to such post by direct or initial recruitment, be discharged; | (4) Confirmation of an employee against a post shall take effect from the date of occurrence of vacancy of that post or from the date of continuous officiation on such post, whichever is later." }

/-- s. 6(1): two years (twenty-four months), or a lesser prescribed period. -/
def senateProbationInitialMaxMonths : Nat := 2 * 12

/-- s. 6(4)(a): an extension "not exceeding one year" (twelve months). -/
def senateProbationExtensionMaxMonths : Nat := 1 * 12

/-- s. 6(1): the period of probation is two years, or the lesser period prescribed (a
"prescribed" period that is not less than two years is not a "lesser period" and leaves the
two years standing). In months. -/
def senateProbationPeriodMonths (prescribedLesserMonths : Option Nat) : Nat :=
  match prescribedLesserMonths with
  | none => senateProbationInitialMaxMonths
  | some p => min senateProbationInitialMaxMonths p

/-- s. 6(1), s. 6(4)(a): the two numerical ceilings only — an initial period of at most two
years and an extension of at most one (in months, one year being twelve months). This is a cap
check, not a test of the lawfulness of a probation or of an extension order: for the latter see
`senateProbationPeriodMonths` and `senateProbationExtensionOrderLawful`. -/
def senateProbationWithinStatutoryCaps (initialMonths extensionMonths : Nat) : Bool :=
  decide (initialMonths ≤ senateProbationInitialMaxMonths) &&
    decide (extensionMonths ≤ senateProbationExtensionMaxMonths)

/-- s. 6(4)(a): an order extending probation needs (i) the appointing authority's opinion that
the probationer's work or conduct is unsatisfactory or shows that he is unlikely to become
efficient, (ii) that no order terminating the probation and confirming him was issued under
s. 6(3) on the expiry of the prescribed period, and (iii) an extension of a positive length not
exceeding one year. -/
def senateProbationExtensionOrderLawful (opinionWorkOrConductUnsatisfactoryOrUnlikelyEfficient
    noSection6_3OrderOnExpiry : Bool) (extensionMonths : Nat) : Bool :=
  opinionWorkOrConductUnsatisfactoryOrUnlikelyEfficient && noSection6_3OrderOnExpiry &&
    decide (0 < extensionMonths) && decide (extensionMonths ≤ senateProbationExtensionMaxMonths)

theorem senate_probation_boundaries :
    senateProbationWithinStatutoryCaps 24 12 = true ∧
    senateProbationWithinStatutoryCaps 25 0 = false ∧
    senateProbationWithinStatutoryCaps 24 13 = false ∧
    senateProbationWithinStatutoryCaps 12 0 = true ∧
    senateProbationPeriodMonths none = 24 ∧ senateProbationPeriodMonths (some 12) = 12 ∧
    senateProbationPeriodMonths (some 36) = 24 ∧
    senateProbationExtensionOrderLawful true true 12 = true ∧
    senateProbationExtensionOrderLawful true true 13 = false ∧
    senateProbationExtensionOrderLawful true true 0 = false ∧
    senateProbationExtensionOrderLawful false true 6 = false ∧
    senateProbationExtensionOrderLawful true false 6 = false := by
  decide +kernel

/-- **The period of probation never exceeds two years,** whatever is prescribed. -/
theorem senate_probation_period_at_most_two_years (prescribed : Option Nat) :
    senateProbationPeriodMonths prescribed ≤ 24 := by
  cases prescribed with
  | none => exact Nat.le_refl 24
  | some p => exact z_min_le_left 24 p

/-- **Probation can never last more than three years in all.** -/
theorem senate_probation_total_cap {initialMonths extensionMonths : Nat}
    (h : senateProbationWithinStatutoryCaps initialMonths extensionMonths = true) :
    initialMonths + extensionMonths ≤ 36 :=
  Nat.add_le_add (of_decide_eq_true (b_and_left h)) (of_decide_eq_true (b_and_right h))

/-- **A lawful extension order keeps the whole probation within three years:** the s. 6(1)
period followed by an extension ordered under s. 6(4)(a). -/
theorem senate_probation_with_lawful_extension_cap {a b : Bool} {extensionMonths : Nat}
    (prescribed : Option Nat)
    (h : senateProbationExtensionOrderLawful a b extensionMonths = true) :
    senateProbationPeriodMonths prescribed + extensionMonths ≤ 36 :=
  Nat.add_le_add (senate_probation_period_at_most_two_years prescribed)
    (of_decide_eq_true (b_and_right h))

/-- s. 7(4): confirmation takes effect from the later of the vacancy and the start of
continuous officiation. -/
def senateConfirmationEffectiveDay (vacancyDay continuousOfficiationDay : Nat) : Nat :=
  max vacancyDay continuousOfficiationDay

/-- **Whichever is later:** the effective day is not before either date; it is the officiation
date when the vacancy arose first (or on the same day), and the vacancy date when officiation
began first (or on the same day). -/
theorem senate_confirmation_whichever_later (vacancyDay officiationDay : Nat) :
    vacancyDay ≤ senateConfirmationEffectiveDay vacancyDay officiationDay ∧
    officiationDay ≤ senateConfirmationEffectiveDay vacancyDay officiationDay ∧
    (vacancyDay ≤ officiationDay →
      senateConfirmationEffectiveDay vacancyDay officiationDay = officiationDay) ∧
    (officiationDay ≤ vacancyDay →
      senateConfirmationEffectiveDay vacancyDay officiationDay = vacancyDay) := by
  refine ⟨z_le_max_left vacancyDay officiationDay, z_le_max_right vacancyDay officiationDay,
    ?_, ?_⟩
  · intro h
    show max vacancyDay officiationDay = officiationDay
    rw [Nat.max_def, if_pos h]
  · intro h
    show max vacancyDay officiationDay = vacancyDay
    rw [Nat.max_def]
    by_cases hvo : vacancyDay ≤ officiationDay
    · rw [if_pos hvo]; exact Nat.le_antisymm h hvo
    · rw [if_neg hvo]

theorem senate_confirmation_examples :
    senateConfirmationEffectiveDay 100 250 = 250 ∧
    senateConfirmationEffectiveDay 300 250 = 300 := by
  decide +kernel

def senateRetirementText : StatutoryText :=
  { act := "Senate Secretariat Services Act, 2017"
    citation := "Section 12(1)"
    pdfFile := senatePdf
    pdfPage := 8
    verbatim := "(a) on such date after he has completed twenty-five years of service qualifying for pension or other retirement benefits as the competent authority may, in public interest, direct; or | (b) where no direction is given under paragraph (i), on the completion of the sixtieth year of his age." }

def senateRetirementShowCauseText : StatutoryText :=
  { act := "Senate Secretariat Services Act, 2017"
    citation := "Section 12(2)"
    pdfFile := senatePdf
    pdfPage := 9
    verbatim := "No direction under clause (a) of sub-section (I) shall be made until the employee has been informed in writing of the grounds on which it is proposed to make the direction and has been given a reasonable opportunity of showing cause against the said direction." }

/-- s. 12(1)(a), (2): a retirement direction is one given by the competent authority, in public
interest, naming a date by which the employee has completed twenty-five years of service
qualifying for pension or other retirement benefits, and made only after he has been informed in
writing of the grounds and given a reasonable opportunity of showing cause. -/
def senateRetirementDirectionLawful (completedQualifyingYearsOnDirectedDate : Nat)
    (byCompetentAuthority inPublicInterest informedInWritingOfGrounds
    opportunityToShowCause : Bool) : Bool :=
  decide (25 ≤ completedQualifyingYearsOnDirectedDate) && byCompetentAuthority &&
    inPublicInterest && informedInWritingOfGrounds && opportunityToShowCause

/-- s. 12(1): an employee retires (a) "on such date" as a lawful direction names — on
`directedRetirementDay`, not on the day the direction is issued — or (b) on completing the
sixtieth year of his age. `today` and `directedRetirementDay` are day numbers on one scale;
`directedRetirementDay` is ignored when no lawful direction has been given. Clause (b) is worded
for the case "where no direction is given"; a direction naming a date after the sixtieth
birthday is not provided for, and the age limb is applied here whenever the sixtieth year is
complete. -/
def senateRetires (completedYearsOfAge : Nat) (lawfulDirectionGiven : Bool)
    (directedRetirementDay today : Nat) : Bool :=
  (lawfulDirectionGiven && decide (directedRetirementDay ≤ today)) ||
    decide (60 ≤ completedYearsOfAge)

/-- A direction needs every one of its five conditions. An employee aged 48 under a lawful
direction naming day 500 is still in service on day 499 and retires on day 500; without a
direction retirement comes at sixty and not before. -/
theorem senate_retirement_boundaries :
    senateRetirementDirectionLawful 25 true true true true = true ∧
    senateRetirementDirectionLawful 24 true true true true = false ∧
    senateRetirementDirectionLawful 30 false true true true = false ∧
    senateRetirementDirectionLawful 30 true false true true = false ∧
    senateRetirementDirectionLawful 30 true true false true = false ∧
    senateRetirementDirectionLawful 30 true true true false = false ∧
    senateRetires 59 false 0 9999 = false ∧ senateRetires 60 false 0 9999 = true ∧
    senateRetires 48 true 500 499 = false ∧ senateRetires 48 true 500 500 = true ∧
    senateRetires 48 true 500 501 = true := by
  decide +kernel

/-- **A direction does not retire the employee before the date it names:** below sixty, he is
in service on every day before the directed date. -/
theorem senate_direction_not_effective_before_its_date {age directedDay today : Nat}
    (hage : age < 60) (hday : today < directedDay) (lawful : Bool) :
    senateRetires age lawful directedDay today = false := by
  unfold senateRetires
  rw [decide_eq_false (Nat.not_le_of_gt hday), decide_eq_false (Nat.not_le_of_gt hage)]
  cases lawful <;> rfl

def senateRemediesText : StatutoryText :=
  { act := "Senate Secretariat Services Act, 2017"
    citation := "Section 16(1)-(2)"
    pdfFile := senatePdf
    pdfPage := 9
    verbatim := "such appeal or application for review shall, except as may be otherwise prescribed, be made within thirty days of the date of such order. | an employee aggrieved by any such order may, within thirty days of the communication to him of such order, make a representation against it, to the authority next above the authority which passed an order: | Provided that no representation shall Iie on matters relating to the determination of fitness of a person to hold a particular post or to be promoted to a higher post or grade." }

/-- s. 16(1): where rules give an appeal or review, it is made within thirty days of the date of
the order, "except as may be otherwise prescribed" (`prescribedDays`). -/
def senateAppealOrReviewTimely (orderDay filedDay : Nat) (prescribedDays : Option Nat) : Bool :=
  timelyAfter orderDay filedDay (prescribedDays.getD 30)

/-- s. 16(2): where the rules give neither, a representation within thirty days of the
communication of the order; none lies on a determination of fitness for a post or promotion. -/
def senateRepresentationLies (appealOrReviewProvidedByRules fitnessOrPromotionMatter : Bool)
    (communicatedDay filedDay : Nat) : Bool :=
  !appealOrReviewProvidedByRules && !fitnessOrPromotionMatter &&
    timelyAfter communicatedDay filedDay 30

theorem senate_remedy_clocks :
    senateAppealOrReviewTimely 100 130 none = true ∧
    senateAppealOrReviewTimely 100 131 none = false ∧
    senateAppealOrReviewTimely 100 145 (some 45) = true ∧
    senateRepresentationLies false false 100 130 = true ∧
    senateRepresentationLies false false 100 131 = false ∧
    senateRepresentationLies false true 100 110 = false ∧
    senateRepresentationLies true false 100 110 = false := by
  decide +kernel

/-- **Different starting events:** an order dated day 100 and communicated on day 120 is out of
time for a s. 16(1) appeal on day 140, while a s. 16(2) representation on that day is in time. -/
theorem senate_order_date_versus_communication :
    senateAppealOrReviewTimely 100 140 none = false ∧
    senateRepresentationLies false false 120 140 = true := by
  decide +kernel

def senateTribunalCitationText : StatutoryText :=
  { act := "Senate Secretariat Services Act, 2017"
    citation := "Section 19"
    pdfFile := senatePdf
    pdfPage := 10
    verbatim := "Save as provided under this Act and the Service Tribunals Act, 1973 (LXX of 1973) or the rules" }

/-- The Act number this Act prints for the Service Tribunals Act, 1973. -/
def senateCitedServiceTribunalsActNumber : Nat := 70

/-! ## 10. Costs of Litigation Act, 2017 (Act XVII of 2017)

An amending Act: it substitutes ss. 35 and 35A and inserts ss. 35B and 35C in the Code of Civil
Procedure, 1908, and amends ss. 200, 250 and 344 of the Code of Criminal Procedure, 1898, **for
the Islamabad Capital Territory only, in the courts and from the dates the Federal Government
notifies** (s. 1(2)-(3)). The figures below are the amendments as printed in this Act, not the
two Codes as they stand elsewhere.

Literal-text notes. The civil provision says the Court "shall" grant the adjournment on
condition of costs, the criminal one says "may" and has neither of the two civil provisos. The
second civil proviso ("may not grant adjournment without imposing the adjournment costs as the
Court may deem fit") is read here as barring a cost-free adjournment once a tendency of repeated
adjournments is found, with the s. 35A floor still applying to "the adjournment costs"; it can
also be read as a discretion. Section 35C exempts "the Government" from costs under ss. 35, 35A
and 35B of the civil Code only; the criminal exemption is for a complainant that is a Court or a
public servant. -/

def costsApplicationText : StatutoryText :=
  { act := "Costs of Litigation Act, 2017"
    citation := "Section 1(2)-(3)"
    pdfFile := costsPdf
    pdfPage := 2
    verbatim := "(2) It shall apply to the Islamabad Capital Territory. | (3) It shall come into force on such date as the Federal Government may, by notification in the official Gazette, specify and shall apply to such courts in the Islamabad Capital Territory as the Federal Government may, by notification in the official Gazette, determine in this behalf and different dates may be specified in respect of different courts." }

def costsExtent : Extent := .islamabadCapitalTerritory

/-- s. 1(2)-(3): the amendments operate in a court only if it is in the Islamabad Capital
Territory, has been notified, and the date notified for it has arrived. -/
def costsActOperates (courtInIslamabad courtNotified : Bool) (notifiedCommencementDay : Option Nat)
    (today : Nat) : Bool :=
  courtInIslamabad && courtNotified &&
    match notifiedCommencementDay with
    | none => false
    | some d => decide (d ≤ today)

/-- **Nothing operates without notification:** no date notified, or a court not notified, or a
court outside the Territory, means the amendments are not in force there. -/
theorem costs_act_needs_notification :
    costsActOperates true true none 9999 = false ∧
    costsActOperates true false (some 10) 20 = false ∧
    costsActOperates false true (some 10) 20 = false ∧
    costsActOperates true true (some 10) 9 = false ∧
    costsActOperates true true (some 10) 10 = true := by
  decide +kernel

def costsMarkupText : StatutoryText :=
  { act := "Costs of Litigation Act, 2017"
    citation := "Section 2(I): Code of Civil Procedure, s. 35(1)(ii)"
    pdfFile := costsPdf
    pdfPage := 2
    verbatim := "(ii) the Court shall award the actual costs of litigation under clause (i) to the successful party with markup not exceeding the prescribed limit per annum, as notified by the State Bank of Pakistan, at the time of passing the order, judgment or decree;" }

/-- CPC s. 35(1)(ii): the annual markup on actual costs may not exceed the prescribed limit.
Each rate is an exact fraction per annum (`num/den`: 4.125% is `4125/100000`, or `33/800`), and
the two are compared by cross-multiplication with positive-denominator guards
(`markupNum · limitDen ≤ limitNum · markupDen`). No rate is rounded to basis points or to any
other fixed granularity. -/
def costsMarkupWithinLimit (markupNum markupDen limitNum limitDen : Nat) : Bool :=
  decide (0 < markupDen) && decide (0 < limitDen) &&
    decide (markupNum * limitDen ≤ limitNum * markupDen)

/-- **Boundary:** a markup equal to the limit is within it; the next rate on the same
denominator is not. -/
theorem costs_markup_boundary (num den : Nat) (hden : 0 < den) :
    costsMarkupWithinLimit num den num den = true ∧
    costsMarkupWithinLimit (num + 1) den num den = false := by
  constructor
  · exact b_and_intro (b_and_intro (decide_eq_true hden) (decide_eq_true hden))
      (decide_eq_true (Nat.le_refl (num * den)))
  · have h : num * den < (num + 1) * den := by
      rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right hden
    exact b_and_false_right _ (decide_eq_false (Nat.not_le_of_gt h))

/-- **Fractional rates are compared exactly:** against a limit of 4.125% per annum a markup of
4.125% is within it (also when written as 33/800) and one of 4.126% is not; a rate with a zero
denominator is no rate. -/
theorem costs_markup_fractional_rates :
    costsMarkupWithinLimit 4125 100000 4125 100000 = true ∧
    costsMarkupWithinLimit 33 800 4125 100000 = true ∧
    costsMarkupWithinLimit 4126 100000 4125 100000 = false ∧
    costsMarkupWithinLimit 41251 1000000 4125 100000 = false ∧
    costsMarkupWithinLimit 4 0 5 100 = false ∧ costsMarkupWithinLimit 4 100 5 0 = false := by
  decide +kernel

def costsCivilAdjournmentText : StatutoryText :=
  { act := "Costs of Litigation Act, 2017"
    citation := "Section 2(II): Code of Civil Procedure, s. 35A"
    pdfFile := costsPdf
    pdfPage := 3
    verbatim := "the Court shall, for sufficient cause and reasons to be recorded, grant such adjournment on the condition that such party or person shall pay to the other party, costs of adjournment which shall not be less than five thousand Rupees per adjournment or such higher amount as may be prescribed from time to time: | Provided that if the Court is satisfied that the adjournment being sought is on account of unavoidable reasons beyond the control of the party concerned, which reasons shall be recorded by the Court, the Court may grant adjournment without imposing adjournment costs: | Provided further that if the Court finds that there is a tendency of seeking repeated adjournments by any party on such grounds, the Court may not grant adjournment without imposing the adjournment costs as the Court may deem fit." }

def costsSpecialAndGovernmentText : StatutoryText :=
  { act := "Costs of Litigation Act, 2017"
    citation := "Section 2(III): Code of Civil Procedure, ss. 35B(1), 35C"
    pdfFile := costsPdf
    pdfPage := 3
    verbatim := "(1) If in any proceedings, the Court finds that any averment made by any party is false or vexatious to the knowledge of such party, the Court shall award special costs to the opposite party against whom such averment has been made. | The Government shall not be liable to costs under sections 35, 35A and 35B." }

/-- CPC s. 35A: the floor per adjournment is Rs. 5,000, or the higher amount prescribed (a
"prescribed" amount below Rs. 5,000 is not a "higher amount" and does not lower the floor). -/
def civilAdjournmentCostFloor (prescribedHigher : Option Nat) : Nat :=
  match prescribedHigher with
  | none => 5000
  | some p => max 5000 p

/-- CPC ss. 35A, 35C: an adjournment order with `costsRupees` of adjournment costs is lawful.
The adjournment itself is granted only "for sufficient cause and reasons to be recorded": both
are needed whoever the party is, because s. 35C relieves the Government of liability to costs
and not of the conditions of the grant. Subject to that, the Government is not liable to costs;
a cost-free adjournment for any other party needs recorded unavoidable reasons and no finding
of a tendency of repeated adjournments; any costs imposed meet the floor. -/
def civilAdjournmentOrderLawful (sufficientCauseShown reasonsRecorded payerIsGovernment
    unavoidableReasonsRecorded repeatedTendencyFound : Bool) (prescribedHigher : Option Nat)
    (costsRupees : Nat) : Bool :=
  sufficientCauseShown && reasonsRecorded &&
    match payerIsGovernment, costsRupees with
    | true, c => decide (c = 0)
    | false, 0 => unavoidableReasonsRecorded && !repeatedTendencyFound
    | false, c + 1 => decide (civilAdjournmentCostFloor prescribedHigher ≤ c + 1)

/-- CPC s. 35B(1), s. 35C: special costs are mandatory against a party (other than the
Government) whose averment the Court finds false or vexatious to that party's knowledge. -/
def civilSpecialCostsMandatory (avermentFalseOrVexatious toKnowledgeOfParty
    partyIsGovernment : Bool) : Bool :=
  avermentFalseOrVexatious && toKnowledgeOfParty && !partyIsGovernment

theorem costs_civil_adjournment_boundaries :
    civilAdjournmentOrderLawful true true false false false none 5000 = true ∧
    civilAdjournmentOrderLawful true true false false false none 4999 = false ∧
    civilAdjournmentOrderLawful true true false false false none 0 = false ∧
    civilAdjournmentOrderLawful true true false true false none 0 = true ∧
    civilAdjournmentOrderLawful true true false true true none 0 = false ∧
    civilAdjournmentOrderLawful true true false true true none 5000 = true ∧
    civilAdjournmentOrderLawful true true false false false (some 8000) 7999 = false ∧
    civilAdjournmentOrderLawful true true false false false (some 8000) 8000 = true ∧
    civilAdjournmentOrderLawful true true false false false (some 2000) 4999 = false ∧
    civilAdjournmentOrderLawful true true true false false none 0 = true ∧
    civilAdjournmentOrderLawful true true true false false none 5000 = false ∧
    civilAdjournmentOrderLawful false true false false false none 5000 = false ∧
    civilAdjournmentOrderLawful true false false false false none 5000 = false ∧
    civilAdjournmentOrderLawful false true true false false none 0 = false ∧
    civilAdjournmentOrderLawful true false true false false none 0 = false := by
  decide +kernel

/-- **No adjournment without sufficient cause and recorded reasons,** for a private party or for
the Government, with costs or without: s. 35C removes the Government's liability to costs, not
the conditions on which an adjournment is granted. -/
theorem costs_civil_adjournment_needs_cause_and_reasons (g u t : Bool) (prescribed : Option Nat)
    (c : Nat) (reasons cause : Bool) :
    civilAdjournmentOrderLawful false reasons g u t prescribed c = false ∧
    civilAdjournmentOrderLawful cause false g u t prescribed c = false :=
  ⟨b_and_false_left _ (b_and_false_left _ rfl), b_and_false_left _ (b_and_false_right _ rfl)⟩

/-- **The civil floor never falls below Rs. 5,000,** whatever is prescribed. -/
theorem costs_civil_floor_at_least_5000 (prescribedHigher : Option Nat) :
    5000 ≤ civilAdjournmentCostFloor prescribedHigher := by
  cases prescribedHigher with
  | none => exact Nat.le_refl 5000
  | some p => exact z_le_max_left 5000 p

/-- **Costs imposed on a private party are never below Rs. 5,000.** -/
theorem costs_civil_imposed_at_least_5000 {s r u t : Bool} {prescribed : Option Nat} {c : Nat}
    (h : civilAdjournmentOrderLawful s r false u t prescribed (c + 1) = true) : 5000 ≤ c + 1 :=
  Nat.le_trans (costs_civil_floor_at_least_5000 prescribed) (of_decide_eq_true (b_and_right h))

theorem costs_special_costs_cases :
    civilSpecialCostsMandatory true true false = true ∧
    civilSpecialCostsMandatory true false false = false ∧
    civilSpecialCostsMandatory true true true = false := by
  decide +kernel

def costsCriminalText : StatutoryText :=
  { act := "Costs of Litigation Act, 2017"
    citation := "Section 3(I)-(II): Code of Criminal Procedure, ss. 200 proviso (b), 200(2), 250(2)"
    pdfFile := costsPdf
    pdfPage := 4
    verbatim := "Where a complainant is a Court or a public servant, the Court or a public servant, as the case may be, shall not be liable to adjournment costs under sub-section (2); | grant such adjournment on the condition that such party or person shall pay to the other party, adjournment costs which shall not be less than ten thousand rupees per adjournment or such higher amount as may be prescribed from time to time. | in section 250, in sub-section (2), for the words “twenty five thousand” the words “one hundred thousand” shall be substituted." }

/-- CrPC s. 200(2): the floor per adjournment is Rs. 10,000, or the higher amount prescribed. -/
def criminalAdjournmentCostFloor (prescribedHigher : Option Nat) : Nat :=
  match prescribedHigher with
  | none => 10000
  | some p => max 10000 p

/-- CrPC s. 200(2) and proviso (b): a sum of adjournment costs ordered under sub-section (2) is
within it. A complainant that is a Court or a public servant is not liable to such costs. -/
def criminalAdjournmentCostsLawful (payerIsComplainantCourtOrPublicServant : Bool)
    (prescribedHigher : Option Nat) (costsRupees : Nat) : Bool :=
  !payerIsComplainantCourtOrPublicServant &&
    decide (criminalAdjournmentCostFloor prescribedHigher ≤ costsRupees)

/-- The words of CrPC s. 250(2) before and after the substitution made by s. 3(II), in rupees. -/
def crpc250OldWordsRupees : Nat := 25000
def crpc250NewWordsRupees : Nat := 100000

theorem costs_criminal_adjournment_boundaries :
    criminalAdjournmentCostsLawful false none 10000 = true ∧
    criminalAdjournmentCostsLawful false none 9999 = false ∧
    criminalAdjournmentCostsLawful true none 10000 = false ∧
    criminalAdjournmentCostsLawful false (some 15000) 14999 = false ∧
    criminalAdjournmentCostsLawful false (some 15000) 15000 = true := by
  decide +kernel

/-- **The criminal floor is twice the civil floor, and the s. 250(2) figure is quadrupled.** -/
theorem costs_civil_criminal_ratios :
    criminalAdjournmentCostFloor none = 2 * civilAdjournmentCostFloor none ∧
    crpc250NewWordsRupees = 4 * crpc250OldWordsRupees := by
  decide +kernel

/-! ## 11. Islamabad Subordinate Judiciary Service Tribunal Act, 2016 (Act V of 2016)

The Act has no extent clause. Section 8 itself applies ss. 5 and 12 of the Limitation Act, 1908
to "appeals under this Act", so the appeal clock below takes the time excluded under s. 12 and
condonation under s. 5 as inputs (it does not compute them); s. 8 does not name review
petitions. Literal-text notes: the appeal period mixes days and months (thirty days from
communication, or six months from the Tribunal's establishment, whichever is later), so the day
on which the six months end is supplied by the caller; s. 7(2) says a review petition is decided
"within thirty days" without naming the starting event; ss. 5 and 9 print the same Act number,
"LXXI of 1973", for both the Civil Servants Act, 1973 and the Service Tribunals Act, 1973. -/

def sjtShortTitleText : StatutoryText :=
  { act := "Islamabad Subordinate Judiciary Service Tribunal Act, 2016"
    citation := "Section 1"
    pdfFile := sjtPdf
    pdfPage := 2
    verbatim := "(1) This Act may be called the Islamabad Subordinate Judiciary Service Tribunal Act, 2016. | (2) It shall come into force at once. | 2. Definitions." }

def sjtExtent : Extent := .noExtentClause

def sjtCompositionText : StatutoryText :=
  { act := "Islamabad Subordinate Judiciary Service Tribunal Act, 2016"
    citation := "Sections 3(3), 4(1)"
    pdfFile := sjtPdf
    pdfPage := 2
    verbatim := "(3) The Tribunal shall consist of three judges of the Islamabad High Court nominated by the Chief Justice, the most senior of whom shall be the Chairman: | Provided that a Judge against whose orders an appeal is preferred shall not be member of the Tribunal. | the Chairman may constitute a Bench consisting of two members with or without the Chairman and when so constituted, the Bench shall be deemed to be a Tribunal." }

def sjtBenchDisagreementText : StatutoryText :=
  { act := "Islamabad Subordinate Judiciary Service Tribunal Act, 2016"
    citation := "Section 4(2)"
    pdfFile := sjtPdf
    pdfPage := 3
    verbatim := "(2) If a Bench is unable to arrive at a unanimous decision, in an appeal, the matter shall be placed before the full Tribunal and the decision of the Tribunal shall be expressed in terms of the opinion of the majority." }

def sjtTribunalSize : Nat := 3
def sjtBenchSize : Nat := 2

/-- s. 3(3) and proviso: a member is a nominated Islamabad High Court judge whose own order is
not the one under appeal. -/
def sjtMemberEligible (islamabadHighCourtJudge nominatedByChiefJustice
    appealIsAgainstHisOrder : Bool) : Bool :=
  islamabadHighCourtJudge && nominatedByChiefJustice && !appealIsAgainstHisOrder

/-- What a two-member Bench does with an appeal. -/
inductive SjtBenchOutcome where
  | decidedUnanimously
  | placedBeforeFullTribunal
  deriving DecidableEq, Repr

/-- s. 4(2): a Bench decides only unanimously; a split goes to the full Tribunal. `votesFor`
is the number (0, 1 or 2) of the two members favouring a given disposal. -/
def sjtBenchOutcome (votesFor : Nat) : SjtBenchOutcome :=
  if votesFor = 1 then .placedBeforeFullTribunal else .decidedUnanimously

/-- s. 4(2): in the full Tribunal the majority opinion prevails: at least two of three. -/
def sjtFullTribunalMajority (votesFor : Nat) : Bool :=
  decide (votesFor ≤ sjtTribunalSize) && decide (sjtTribunalSize < 2 * votesFor)

theorem sjt_composition :
    sjtTribunalSize = 3 ∧ sjtBenchSize = 2 ∧ sjtBenchSize < sjtTribunalSize ∧
    sjtMemberEligible true true false = true ∧ sjtMemberEligible true true true = false ∧
    sjtMemberEligible false true false = false := by
  decide +kernel

theorem sjt_bench_and_full_tribunal :
    sjtBenchOutcome 2 = .decidedUnanimously ∧ sjtBenchOutcome 0 = .decidedUnanimously ∧
    sjtBenchOutcome 1 = .placedBeforeFullTribunal ∧
    sjtFullTribunalMajority 2 = true ∧ sjtFullTribunalMajority 3 = true ∧
    sjtFullTribunalMajority 1 = false := by
  decide +kernel

/-- **Three members cannot tie on a two-way question:** when all three vote for or against a
disposal, exactly one side has the majority, so the Act needs (and gives) no casting vote. -/
theorem sjt_full_tribunal_never_ties :
    ∀ votesFor, votesFor ≤ 3 →
      (sjtFullTribunalMajority votesFor = true ∧
        sjtFullTribunalMajority (3 - votesFor) = false) ∨
      (sjtFullTribunalMajority votesFor = false ∧
        sjtFullTribunalMajority (3 - votesFor) = true) := by
  decide +kernel

def sjtAppealText : StatutoryText :=
  { act := "Islamabad Subordinate Judiciary Service Tribunal Act, 2016"
    citation := "Section 5 and proviso"
    pdfFile := sjtPdf
    pdfPage := 3
    verbatim := "may, within thirty days of the communication of such order to him or within six months of the establishment of the Tribunal, whichever is later, prefer an appeal to the Tribunal: | where an appeal, review or representation to a departmental authority is provided under the Civil Servants Act, 1973 (LXXI of 1973), or any rules against any such orders, no appeal shall lie to the Tribunal unless the aggrieved person has preferred an appeal or application for review or representation to such departmental authority and a period of ninety days has elapsed from the date on which such appeal, application, or representation was so preferred | (b) no appeal shall lie to the Tribunal against an order or decision of a departmental authority determining the fitness or otherwise of a person to be appointed to, or hold a particular post or to be promoted to a higher post." }

def sjtLimitationText : StatutoryText :=
  { act := "Islamabad Subordinate Judiciary Service Tribunal Act, 2016"
    citation := "Sections 7(2), 8, 9"
    pdfFile := sjtPdf
    pdfPage := 4
    verbatim := "(2) The Tribunal shall decide the review petition within thirty days. | The provisions of sections 5 and 12 of the Limitation Act, 1908 (IX of 1908), shall apply to appeals under this Act. | All appeals pending before the Tribunal established under the Service Tribunals Act, 1973 (LXXI of 1973), relating to members of subordinate judiciary shall stand transferred to the Tribunal established under this Act." }

/-- s. 5: the last day for an appeal is the later of thirty days from communication of the order
and the end of six months from the Tribunal's establishment (`sixMonthWindowEndDay`, supplied by
the caller because the Act mixes days and months). -/
def sjtAppealLastDay (communicationDay sixMonthWindowEndDay : Nat) : Nat :=
  max (communicationDay + 30) sixMonthWindowEndDay

/-- ss. 5, 8: an appeal is in time if it does not precede communication of the order and either
the delay is condoned for sufficient cause (Limitation Act s. 5) or it is filed by the last day
extended by the time excluded under Limitation Act s. 12 (`excludedDays`). -/
def sjtAppealTimely (communicationDay sixMonthWindowEndDay appealDay excludedDays : Nat)
    (delayCondoned : Bool) : Bool :=
  decide (communicationDay ≤ appealDay) &&
    (delayCondoned ||
      decide (appealDay ≤ sjtAppealLastDay communicationDay sixMonthWindowEndDay + excludedDays))

/-- s. 5 proviso: no appeal lies against a fitness or promotion determination; and where a
departmental appeal, review or representation is provided, none lies until it has been preferred
and ninety days have elapsed from the day it was preferred (`preferredDay + 90 ≤ appealDay`). -/
def sjtAppealLies (fitnessOrPromotionDetermination departmentalRemedyProvided : Bool)
    (departmentalRemedyPreferredDay : Option Nat) (appealDay : Nat) : Bool :=
  !fitnessOrPromotionDetermination &&
    (!departmentalRemedyProvided ||
      match departmentalRemedyPreferredDay with
      | none => false
      | some d => decide (d + 90 ≤ appealDay))

/-- **Whichever is later:** the last day is never before either limb. -/
theorem sjt_appeal_last_day_whichever_later (communicationDay sixMonthWindowEndDay : Nat) :
    communicationDay + 30 ≤ sjtAppealLastDay communicationDay sixMonthWindowEndDay ∧
    sixMonthWindowEndDay ≤ sjtAppealLastDay communicationDay sixMonthWindowEndDay :=
  ⟨z_le_max_left _ _, z_le_max_right _ _⟩

theorem sjt_appeal_clock_boundaries :
    sjtAppealTimely 400 180 430 0 false = true ∧
    sjtAppealTimely 400 180 431 0 false = false ∧
    sjtAppealTimely 400 180 438 8 false = true ∧
    sjtAppealTimely 400 180 439 8 false = false ∧
    sjtAppealTimely 400 180 600 0 true = true ∧
    sjtAppealTimely 400 180 399 0 true = false ∧
    sjtAppealTimely 20 180 180 0 false = true ∧
    sjtAppealTimely 20 180 181 0 false = false := by
  decide +kernel

theorem sjt_appeal_lies_boundaries :
    sjtAppealLies true false none 10 = false ∧
    sjtAppealLies false false none 10 = true ∧
    sjtAppealLies false true none 500 = false ∧
    sjtAppealLies false true (some 100) 189 = false ∧
    sjtAppealLies false true (some 100) 190 = true := by
  decide +kernel

/-- **The ninety-day wait outlasts the thirty-day clock of the original order.** If the
departmental remedy is preferred on or after the day the original order is communicated, the
day on which an appeal first lies is already past the thirty days counted from that
communication. Arithmetic only: whether time then runs from the departmental authority's own
(appellate) order, or delay is condoned under s. 8, is not decided here. -/
theorem sjt_ninety_day_wait_outlasts_thirty_day_clock
    {communicationDay preferredDay appealDay : Nat}
    (hpref : communicationDay ≤ preferredDay) (hwait : preferredDay + 90 ≤ appealDay) :
    ¬ appealDay ≤ communicationDay + 30 := by
  intro hlate
  have h1 : communicationDay + 90 ≤ communicationDay + 30 :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_right hpref 90) hwait) hlate
  rw [Nat.add_comm communicationDay 90, Nat.add_comm communicationDay 30] at h1
  exact absurd (z_le_of_add_le_add_right h1) (by decide)

def sjtReviewText : StatutoryText :=
  { act := "Islamabad Subordinate Judiciary Service Tribunal Act, 2016"
    citation := "Sections 6(3), 7(1)"
    pdfFile := sjtPdf
    pdfPage := 3
    verbatim := "(3) No court fee shall be payable for preferring an appeal to or filling, exhibiting or recording any document in, or obtaining any document from a Tribunal. | (1) The Tribunal shall have the power to review its final order on a review petition filed by an aggrieved party within thirty days of the order on the following grounds, namely:" }

/-- s. 6(3): no court fee for an appeal or for any document. -/
def sjtCourtFeeRupees : Nat := 0

/-- s. 7(1): a review petition within thirty days of the final order. -/
def sjtReviewPetitionTimely (orderDay petitionDay : Nat) : Bool :=
  timelyAfter orderDay petitionDay 30

/-- s. 7(2): the petition is decided "within thirty days"; the starting event is not named and
is supplied by the caller. -/
def sjtReviewDecisionTimely (clockStartDay decisionDay : Nat) : Bool :=
  timelyAfter clockStartDay decisionDay 30

/-- Proceedings before the Tribunal. -/
inductive SjtProceeding where
  | appeal
  | reviewPetition
  deriving DecidableEq, Repr

/-- s. 8: ss. 5 and 12 of the Limitation Act are applied to "appeals under this Act"; review
petitions are not named. -/
def sjtLimitationSectionsApplied : SjtProceeding → Bool
  | .appeal => true
  | .reviewPetition => false

theorem sjt_review_clock (orderDay : Nat) :
    sjtReviewPetitionTimely orderDay (orderDay + 30) = true ∧
    sjtReviewPetitionTimely orderDay (orderDay + 30 + 1) = false :=
  ⟨(timelyAfter_boundary orderDay 30).2.1, (timelyAfter_boundary orderDay 30).2.2⟩

/-- **On the face of s. 8 only appeals get the Limitation Act overlay:** an appeal filed forty
days after communication is saved by ten excluded days or by condonation, while the review
clock of s. 7(1) has no such input. -/
theorem sjt_limitation_overlay_appeals_only :
    sjtLimitationSectionsApplied .appeal = true ∧
    sjtLimitationSectionsApplied .reviewPetition = false ∧
    sjtAppealTimely 400 0 440 10 false = true ∧ sjtAppealTimely 400 0 440 0 true = true ∧
    sjtAppealTimely 400 0 440 0 false = false ∧ sjtReviewPetitionTimely 400 440 = false := by
  decide +kernel

/-- The Act numbers of 1973 that this Act prints for the two service statutes it cites. -/
def sjtCitedCivilServantsActNumber : Nat := 71
def sjtCitedServiceTribunalsActNumber : Nat := 71

/-- **Citation anomaly:** this Act prints "LXXI of 1973" for both the Civil Servants Act (s. 5)
and the Service Tribunals Act (s. 9); the Senate Secretariat Services Act, 2017 (s. 19) prints
"LXX of 1973" for the Service Tribunals Act. Two different Acts of one year cannot share a
number, so the two official texts disagree about the Service Tribunals Act's number (LXX of
1973 is the number under which that Act is ordinarily cited; the figures here are as printed). -/
theorem sjt_service_tribunals_act_number_inconsistent :
    sjtCitedCivilServantsActNumber = sjtCitedServiceTribunalsActNumber ∧
    sjtCitedServiceTribunalsActNumber ≠ senateCitedServiceTribunalsActNumber := by
  decide +kernel

/-! ## 12. Global Climate-Change Impact Studies Centre Act, 2013 (Act XVII of 2013)

As amended by Act VI of 2023 (title, Prime Minister as appointing authority, new seats). The
Board's size is not a fixed number on the face of the Act: clause (d) seats the "Secretaries of
the Division to which business of water resources and energy stands allocated" without a count;
clause (i) seats a Secretary and one technical expert or scientist for each "respective"
Provincial Government and for Azad Jammu and Kashmir and Gilgit-Baltistan, and the number of
Provinces is not stated in the Act; and the Prime Minister "may vary constitution of the Board"
(s. 5(6)). Both open numbers are parameters. Section 5(3) says the listed members are "to be
appointed by the Prime Minister" although most are office-holders, and s. 7(1) gives a term only
to members "other than ex-officio members". The Act fixes no fine and creates no offence. -/

def gciscExtentText : StatutoryText :=
  { act := "Global Climate-Change Impact Studies Centre Act, 2013"
    citation := "Section 1(2)-(3)"
    pdfFile := gciscPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of Pakistan. | (3) It shall come into force at once." }

def gciscExtent : Extent := .wholeOfPakistan

def gciscBoardText : StatutoryText :=
  { act := "Global Climate-Change Impact Studies Centre Act, 2013"
    citation := "Section 5(3)(a)-(k)"
    pdfFile := gciscPdf
    pdfPage := 5
    verbatim := "(3) The Board shall consist of the Chairman who shall be the Federal Minister-in-charge of the concerned Ministry dealing with the subject of climate change, ex-officio members and the following members to be appointed by the Prime Minister | (a) Secretary, Ministry dealing with the subject of climate change | (b) Secretary, Ministry of Finance | Secretary of the Division to which business of science and technology stands allocated | Secretaries of the Division to which business of water resources and energy stands allocated | (e) Secretary, Ministry dealing with the subject of national food security and research | Secretary of the Division to which business of industries and production stands allocated | Director General, Pakistan Meteorological Department | Chairman, Space and Upper Atmosphere Research Commission. | Chairman, National Disaster Management Authority | Chairman, Higher Education Commission | Secretary, Foreign Affairs Division | (i) Secretary, Environment or of the relevant Department and one Technical Expert or scientist nominated by respective Provincial Governments, Azad Government of the Jammu and Kashmir and Gilgit-Baltistan | three eminent scientists | (k) two eminent representatives from private Sector and two form civil society" }

def gciscBoardTailText : StatutoryText :=
  { act := "Global Climate-Change Impact Studies Centre Act, 2013"
    citation := "Section 5(3)(l), (4)-(6)"
    pdfFile := gciscPdf
    pdfPage := 6
    verbatim := "(l) Executive Director of the Centre | (4) In absence of the Chairman, the Vice-Chairman shall exercise powers of the Chairman. | (5) The Executive Director shall act as the Secretary of the Board. | (6) The Prime Minister may vary constitution of the Board as and when he may deem appropriate." }

/-- The Chairman and the clauses of s. 5(3). -/
inductive GciscSeat where
  | chairmanMinister
  | secretaryClimateChange
  | secretaryFinance
  | secretaryScienceTechnology
  | secretariesWaterResourcesAndEnergy
  | secretaryFoodSecurity
  | secretaryIndustries
  | directorGeneralMet
  | chairmanSuparco
  | chairmanNdma
  | chairmanHec
  | secretaryForeignAffairs
  | provincialAndAreaNominees
  | eminentScientists
  | privateSectorAndCivilSociety
  | executiveDirector
  deriving DecidableEq, Repr

/-- Seats the Act itself fixes for each entry; `none` for clause (d) (no count stated) and
clause (i) (two for each nominating Government, whose number the Act does not state). -/
def gciscSeats : GciscSeat → Option Nat
  | .chairmanMinister => some 1
  | .secretaryClimateChange => some 1
  | .secretaryFinance => some 1
  | .secretaryScienceTechnology => some 1
  | .secretariesWaterResourcesAndEnergy => none
  | .secretaryFoodSecurity => some 1
  | .secretaryIndustries => some 1
  | .directorGeneralMet => some 1
  | .chairmanSuparco => some 1
  | .chairmanNdma => some 1
  | .chairmanHec => some 1
  | .secretaryForeignAffairs => some 1
  | .provincialAndAreaNominees => none
  | .eminentScientists => some 3
  | .privateSectorAndCivilSociety => some (2 + 2)
  | .executiveDirector => some 1

def gciscSeatList : List GciscSeat :=
  [.chairmanMinister, .secretaryClimateChange, .secretaryFinance, .secretaryScienceTechnology,
   .secretariesWaterResourcesAndEnergy, .secretaryFoodSecurity, .secretaryIndustries,
   .directorGeneralMet, .chairmanSuparco, .chairmanNdma, .chairmanHec, .secretaryForeignAffairs,
   .provincialAndAreaNominees, .eminentScientists, .privateSectorAndCivilSociety,
   .executiveDirector]

/-- Seats fixed in number on the face of s. 5(3). -/
def gciscFixedSeats : Nat :=
  (gciscSeatList.map (fun s => (gciscSeats s).getD 0)).foldl (· + ·) 0

/-- Clause (i), read as two seats for each nominating Government (its Environment Secretary and
one technical expert or scientist): each Provincial Government, Azad Jammu and Kashmir and
Gilgit-Baltistan. The clause states no total; this count is a reading. -/
def gciscClauseISeats (provinces : Nat) : Nat := 2 * (provinces + 2)

/-- Board size as listed (before any variation under s. 5(6)), given the number of clause (d)
Secretaries and the number of Provinces. -/
def gciscBoardSize (clauseDSecretaries provinces : Nat) : Nat :=
  gciscFixedSeats + clauseDSecretaries + gciscClauseISeats provinces

/-- **Nineteen seats are fixed in number; two entries are open.** With four Provinces clause (i)
adds twelve seats, so the listed Board has thirty-one members plus the clause (d) Secretaries. -/
theorem gcisc_board_seats :
    gciscFixedSeats = 19 ∧
    (gciscSeatList.filter (fun s => (gciscSeats s).isNone)).length = 2 ∧
    gciscClauseISeats 4 = 12 ∧
    gciscBoardSize 1 4 = 32 ∧ gciscBoardSize 2 4 = 33 := by
  decide +kernel

theorem gcisc_board_size_formula (d provinces : Nat) :
    gciscBoardSize d provinces = 19 + d + 2 * (provinces + 2) := by
  show gciscFixedSeats + d + gciscClauseISeats provinces = 19 + d + 2 * (provinces + 2)
  rw [(by decide +kernel : gciscFixedSeats = 19)]
  rfl

def gciscTenureText : StatutoryText :=
  { act := "Global Climate-Change Impact Studies Centre Act, 2013"
    citation := "Section 7(1)"
    pdfFile := gciscPdf
    pdfPage := 7
    verbatim := "shall be appointed for a period of three years by the Prime Minister and shall be eligible for re-appointment for one more term of three years." }

def gciscTermYears : Nat := 3
def gciscMaxTerms : Nat := 2

/-- s. 7(1): a member other than an ex-officio member holds a three-year term and may be
re-appointed "for one more term of three years" (`yearsIntoTerm` counts a part of a year as a
year). -/
def gciscTenureLawful (termNumber yearsIntoTerm : Nat) : Bool :=
  decide (1 ≤ termNumber) && decide (termNumber ≤ gciscMaxTerms) &&
    decide (yearsIntoTerm ≤ gciscTermYears)

theorem gcisc_tenure_boundaries :
    gciscTenureLawful 1 3 = true ∧ gciscTenureLawful 1 4 = false ∧
    gciscTenureLawful 2 3 = true ∧ gciscTenureLawful 3 1 = false ∧
    gciscTermYears * gciscMaxTerms = 6 := by
  decide +kernel

def gciscMeetingsText : StatutoryText :=
  { act := "Global Climate-Change Impact Studies Centre Act, 2013"
    citation := "Section 8(2)(a)-(b), (3)-(6)"
    pdfFile := gciscPdf
    pdfPage := 7
    verbatim := "(a) meeting shall be held on quarterly basis; and | (b) at least two weeks prior notice shall be given to the members specifying date, time and place of the meeting. | (3) The annual report and the accounts of the Centre for each financial year shall be submitted at a meeting of the Board to be held within six months of the close of that year for approval, adoption and record. | (4) The quorum of the meeting of the Board shall be fifty per cent of the total membership. | (5) All decisions at a meeting of the Board shall be by a majority vote of the members present and voting, and in case of a tie, Chairman shall exercise a casting vote. | (6) Any emergent business may be transacted by the Board by circulation among its members and any proposal so circulated and approved by a majority of the members shall be deemed to have been approved by the Board in its regular meeting." }

/-- s. 8(2)(a): meetings "on quarterly basis": one in each quarter, four in a year. -/
def gciscMeetingsPerYear : Nat := 4

/-- s. 8(2)(b): at least two weeks' prior notice (fourteen days between notice and meeting). -/
def gciscNoticeValid (noticeDay meetingDay : Nat) : Bool :=
  decide (noticeDay + 14 ≤ meetingDay)

/-- s. 8(3): the meeting on the annual report and accounts is held within six months of the
close of the financial year (a part of a month counts as a month). -/
def gciscAccountsMeetingTimely (monthsAfterClose : Nat) : Bool :=
  decide (monthsAfterClose ≤ 6)

/-- s. 8(4): quorum of fifty per cent of the total membership. -/
def gciscQuorumMet (present totalMembership : Nat) : Bool :=
  halfQuorumMet present totalMembership

/-- s. 8(5): majority of the members present and voting; the Chairman's casting vote on a tie.
The words "and voting" make the votes cast the base, so abstentions do not count against a
motion (contrast s. 9(4) of the Access to the Media (Deaf) Persons Act, `deafDecisionCarried`,
where the base is the members present). -/
def gciscDecisionCarried (ayes noes : Nat) (chairmanCastsAye : Bool) : Bool :=
  carriedWithCastingVote ayes noes chairmanCastsAye

/-- **"Present and voting" against "present":** one aye, no noes and five abstentions among six
members present carry a decision of the Climate Centre's Board (s. 8(5)) and do not carry one of
the Deaf Persons Board (s. 9(4)); four ayes of six present carry under both. -/
theorem gcisc_and_deaf_majority_bases_differ :
    gciscDecisionCarried 1 0 false = true ∧ deafDecisionCarried 1 0 6 false = false ∧
    gciscDecisionCarried 4 2 false = true ∧ deafDecisionCarried 4 2 6 false = true := by
  decide +kernel

/-- s. 8(6): a circulated proposal needs approval "by a majority of the members": more than
half of the whole membership, not of those responding. -/
def gciscCirculationApproved (approvals totalMembership : Nat) : Bool :=
  decide (0 < totalMembership) && decide (approvals ≤ totalMembership) &&
    decide (totalMembership < 2 * approvals)

theorem gcisc_meeting_boundaries :
    gciscNoticeValid 100 114 = true ∧ gciscNoticeValid 100 113 = false ∧
    gciscAccountsMeetingTimely 6 = true ∧ gciscAccountsMeetingTimely 7 = false ∧
    gciscQuorumMet 16 32 = true ∧ gciscQuorumMet 15 32 = false ∧
    gciscQuorumMet 17 33 = true ∧ gciscQuorumMet 16 33 = false ∧
    gciscQuorumMet 0 0 = false ∧
    gciscCirculationApproved 17 32 = true ∧ gciscCirculationApproved 16 32 = false ∧
    gciscCirculationApproved 17 33 = true ∧ gciscCirculationApproved 16 33 = false := by
  decide +kernel

/-- **A meeting can decide with far fewer votes than circulation needs:** on a Board of 32 a
quorate meeting of 16 can carry a proposal 9 to 7 (or 8 to 8 with the Chairman's casting vote),
while the same proposal by circulation needs 17 approvals. -/
theorem gcisc_meeting_versus_circulation :
    gciscQuorumMet 16 32 = true ∧ gciscDecisionCarried 9 7 false = true ∧
    gciscDecisionCarried 8 8 true = true ∧ gciscDecisionCarried 8 8 false = false ∧
    gciscCirculationApproved 9 32 = false ∧ gciscCirculationApproved 17 32 = true := by
  decide +kernel

/-- **A circulation majority always amounts to a quorum's worth of members.** -/
theorem gcisc_circulation_majority_is_quorate {approvals total : Nat}
    (h : gciscCirculationApproved approvals total = true) :
    gciscQuorumMet approvals total = true :=
  (halfQuorumMet_iff approvals total).mpr
    ⟨of_decide_eq_true (b_and_left (b_and_left h)),
     of_decide_eq_true (b_and_right (b_and_left h)),
     Nat.le_of_lt (of_decide_eq_true (b_and_right h))⟩

def gciscAnnualReportText : StatutoryText :=
  { act := "Global Climate-Change Impact Studies Centre Act, 2013"
    citation := "Sections 14, 15"
    pdfFile := gciscPdf
    pdfPage := 9
    verbatim := "The accounts of the Centre shall be audited each year by the Auditor-General of Pakistan | Within ninety days from the end of each financial year, the Centre shall cause a report to be prepared on its activities including research studies conducted by the Centre during that financial year." }

/-- s. 15: the annual report is prepared within ninety days from the end of the financial year. -/
def gciscAnnualReportTimely (financialYearEndDay reportDay : Nat) : Bool :=
  timelyAfter financialYearEndDay reportDay 90

theorem gcisc_annual_report_clock (financialYearEndDay : Nat) :
    gciscAnnualReportTimely financialYearEndDay (financialYearEndDay + 90) = true ∧
    gciscAnnualReportTimely financialYearEndDay (financialYearEndDay + 90 + 1) = false :=
  ⟨(timelyAfter_boundary financialYearEndDay 90).2.1,
   (timelyAfter_boundary financialYearEndDay 90).2.2⟩

/-! ## 13. Islamabad Capital Territory Private Educational Institutions (Registration and
Regulation) Act, 2013 (Act XI of 2013)

The Authority (ICT-PEIRA) has a Chairman and two Members, a number the Government may increase;
the Act fixes no quorum, no term and no meeting frequency. The appeal under s. 17 lies to the
Secretary of a Ministry, an executive authority and not a court, within thirty days "from the
date of the order". Literal-text notes: s. 19 words the fine as "five thousands rupees for each
day during the period the offence continues"; s. 23 gives the regulation-making power to "A
board", while "Board" is defined (s. 2(b)) as the Federal Board of Intermediate and Secondary
Education and s. 5(1)(l) lists making "rules, regulations and policy" among the Authority's
functions; s. 18(3) fixes a date ("before the 30th September") without defining the financial
year; s. 13(2) does not say by when an existing institution must apply. -/

def peiraExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory Private Educational Institutions (Registration and Regulation) Act, 2013"
    citation := "Section 1(2)-(3)"
    pdfFile := peiraPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of the Islamabad Capital Territory. | (3) It shall come into force at once." }

def peiraExtent : Extent := .islamabadCapitalTerritory

def peiraCompositionText : StatutoryText :=
  { act := "Islamabad Capital Territory Private Educational Institutions (Registration and Regulation) Act, 2013"
    citation := "Section 6 and proviso"
    pdfFile := peiraPdf
    pdfPage := 5
    verbatim := "The Authority shall consist of a Chairman, two Members possessing qualifications and experience as may be prescribed: | Provided that the Government may at any time increase the number of members and by notification in the official Gazette, prescribed the qualifications and mode of their appointment." }

/-- s. 6: a Chairman and two Members, plus any members added by the Government. -/
def peiraAuthoritySize (membersAddedByGovernment : Nat) : Nat :=
  1 + 2 + membersAddedByGovernment

/-- **Three is the least size of the Authority; the proviso can only increase it.** -/
theorem peira_authority_min_three (added : Nat) :
    peiraAuthoritySize 0 = 3 ∧ 3 ≤ peiraAuthoritySize added :=
  ⟨rfl, Nat.le_add_right 3 added⟩

def peiraExistingInstitutionText : StatutoryText :=
  { act := "Islamabad Capital Territory Private Educational Institutions (Registration and Regulation) Act, 2013"
    citation := "Section 13(2)-(3)"
    pdfFile := peiraPdf
    pdfPage := 6
    verbatim := "(2) An existing institution may continue to function for a period not exceeding ninety days from the commencement of this Act and where an application is made under subsection (1) until the application is rejected or if any appeal is preferred until the decision of the appeal. | (3) Every institution or its branches running under the same management or name at different premises shall be registered separately." }

/-- s. 13(2): an existing, not yet registered institution may keep functioning for ninety days
from commencement and, where it has applied, until the application is rejected or, if an appeal
is preferred, until the appeal is decided. -/
def peiraExistingMayContinue (daysSinceCommencement : Nat) (applicationMade applicationRejected
    appealPreferred appealDecided : Bool) : Bool :=
  decide (daysSinceCommencement ≤ 90) ||
    (applicationMade && (!applicationRejected || (appealPreferred && !appealDecided)))

/-- s. 13(3): each branch at different premises needs its own registration. -/
def peiraRegistrationsRequired (premises : Nat) : Nat := premises

theorem peira_existing_institution_boundaries :
    peiraExistingMayContinue 90 false false false false = true ∧
    peiraExistingMayContinue 91 false false false false = false ∧
    peiraExistingMayContinue 400 true false false false = true ∧
    peiraExistingMayContinue 400 true true false false = false ∧
    peiraExistingMayContinue 400 true true true false = true ∧
    peiraExistingMayContinue 400 true true true true = false ∧
    peiraRegistrationsRequired 5 = 5 := by
  decide +kernel

def peiraProcedureText : StatutoryText :=
  { act := "Islamabad Capital Territory Private Educational Institutions (Registration and Regulation) Act, 2013"
    citation := "Sections 14(2), 14(4) and proviso, 16(1) and proviso, 17"
    pdfFile := peiraPdf
    pdfPage := 7
    verbatim := "(2) The Inspection Committee shall submit its recommendations to the Authority within thirty days of the receipt of the application by it under sub-section (1). | (4) The Authority shall record reasons for granting or rejecting the application: | Provided that no order of refusal shall be made without giving the person concerned an opportunity of being heard. | Where the Authority, on receipt of a complaint or otherwise, after making such inquiry or inspection as deemed fit, is satisfied that there is a contravention of any of the provisions of this Act, the rules or terms or condition of the certificate of registration or any order passed or instruction issued by the Authority, it may after giving an opportunity to the person concerned of being heard, suspend or cancel the certificate of registration: | Provided that where the default can be remedied no order shall be made unless an opportunity is provided to the person concerned to rectify such default within the specified period. | the aggrieved person may, within thirty days from the date of the order of the Authority, prefer an appeal to the Secretary, Ministry of Capital Administration and Development and the order passed by him shall be final and given effect to by the Authority." }

/-- s. 14(2): the Inspection Committee reports within thirty days of receiving the application. -/
def peiraInspectionReportTimely (receiptDay reportDay : Nat) : Bool :=
  timelyAfter receiptDay reportDay 30

/-- s. 14(4) and proviso: an order refusing registration needs both recorded reasons ("shall
record reasons for granting or rejecting the application") and a prior opportunity of being
heard. (Section 14(3) has the Authority decide after considering the Inspection Committee's
report; since s. 14(1) leaves the constitution of that Committee to the Authority's discretion,
that step is not made a condition here.) -/
def peiraRefusalValid (reasonsRecorded opportunityOfHearing : Bool) : Bool :=
  reasonsRecorded && opportunityOfHearing

/-- s. 16(1) and proviso: suspension or cancellation needs (i) the Authority's satisfaction,
after such inquiry or inspection as it deems fit, that there is a contravention of the Act, the
rules, the terms or conditions of the certificate, or an order or instruction of the Authority;
(ii) a prior opportunity of being heard; and (iii) where the default can be remedied, an
opportunity to rectify it within the specified period. -/
def peiraSuspensionOrCancellationValid (authoritySatisfiedOfContraventionAfterInquiry
    opportunityOfHearing defaultRemediable opportunityToRectify : Bool) : Bool :=
  authoritySatisfiedOfContraventionAfterInquiry && opportunityOfHearing &&
    (!defaultRemediable || opportunityToRectify)

/-- s. 17: appeal to the Secretary within thirty days from the date of the Authority's order.
The appellate authority is not a court; this is the period on the face of the Act. -/
def peiraAppealTimely (orderDay appealDay : Nat) : Bool :=
  timelyAfter orderDay appealDay 30

/-- A refusal needs both reasons and a hearing; a suspension or cancellation needs the
Authority's satisfaction of a contravention after inquiry, a hearing, and (for a remediable
default) the opportunity to rectify. -/
theorem peira_procedure_boundaries :
    peiraRefusalValid true true = true ∧
    peiraRefusalValid true false = false ∧
    peiraRefusalValid false true = false ∧
    peiraSuspensionOrCancellationValid true true false false = true ∧
    peiraSuspensionOrCancellationValid true true true false = false ∧
    peiraSuspensionOrCancellationValid true true true true = true ∧
    peiraSuspensionOrCancellationValid true false false true = false ∧
    peiraSuspensionOrCancellationValid false true false false = false ∧
    peiraSuspensionOrCancellationValid false true true true = false := by
  decide +kernel

theorem peira_thirty_day_clocks (day : Nat) :
    peiraInspectionReportTimely day (day + 30) = true ∧
    peiraInspectionReportTimely day (day + 30 + 1) = false ∧
    peiraAppealTimely day (day + 30) = true ∧
    peiraAppealTimely day (day + 30 + 1) = false :=
  ⟨(timelyAfter_boundary day 30).2.1, (timelyAfter_boundary day 30).2.2,
   (timelyAfter_boundary day 30).2.1, (timelyAfter_boundary day 30).2.2⟩

def peiraReportAndPenaltyText : StatutoryText :=
  { act := "Islamabad Capital Territory Private Educational Institutions (Registration and Regulation) Act, 2013"
    citation := "Sections 18(3), 19, 20"
    pdfFile := peiraPdf
    pdfPage := 8
    verbatim := "(3) The Authority shall submit to the Government, as soon as possible after the end of every financial year but before the 30th September, a report on the conduct of its affairs for the year. | whoever runs an institution in contravention of the provisions of this Act or the rules made there under shall be punished with imprisonment which may extend to one year or with fine which may extend to five thousands rupees for each day during the period the offence continues, or with both. | No court shall take cognizance of an offence under this Act except upon a complaint in writing made by the Authority or any other authorized by it in this behalf and no court inferior to that of a Magistrate of the First Class shall try any such offence." }

/-- Gregorian leap-year rule. -/
def isLeapYear (year : Nat) : Bool :=
  decide (year % 4 = 0) && (!decide (year % 100 = 0) || decide (year % 400 = 0))

/-- Days in a month of the Gregorian calendar (`0` for a month number outside 1 to 12). -/
def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 1 => 31
  | 2 => if isLeapYear year then 29 else 28
  | 3 => 31
  | 4 => 30
  | 5 => 31
  | 6 => 30
  | 7 => 31
  | 8 => 31
  | 9 => 30
  | 10 => 31
  | 11 => 30
  | 12 => 31
  | _ => 0

/-- A date of the Gregorian calendar. -/
structure CalendarDate where
  year  : Nat
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr

/-- The date exists: a month from 1 to 12 and a day from 1 to the length of that month
(so 31 February, 29 February of a common year and 31 September are not dates). -/
def CalendarDate.valid (d : CalendarDate) : Bool :=
  decide (1 ≤ d.month) && decide (d.month ≤ 12) && decide (1 ≤ d.day) &&
    decide (d.day ≤ daysInMonth d.year d.month)

/-- `a` is strictly earlier than `b`. -/
def CalendarDate.before (a b : CalendarDate) : Bool :=
  decide (a.year < b.year) ||
    (decide (a.year = b.year) &&
      (decide (a.month < b.month) || (decide (a.month = b.month) && decide (a.day < b.day))))

/-- "The 30th September" of s. 18(3), read as the first 30th September falling after the last
day of the financial year (the Act does not define the financial year, so its last day is an
argument): the one in the same calendar year when the financial year ends before it, and
otherwise the one in the next calendar year. -/
def peiraReportDeadline (financialYearEnd : CalendarDate) : CalendarDate :=
  if financialYearEnd.before { year := financialYearEnd.year, month := 9, day := 30 } then
    { year := financialYearEnd.year, month := 9, day := 30 }
  else
    { year := financialYearEnd.year + 1, month := 9, day := 30 }

/-- s. 18(3): the Authority's report for a financial year is submitted "as soon as possible
after the end of every financial year but before the 30th September". All three limbs are
required: the report is submitted **after** the last day of the financial year (a report dated
on or before that day is not a report "after the end" of the year), **before** the 30th
September that follows it (29 September is the last day), and **as soon as possible**. The last
is a standard and not a number, so the caller says whether it was met; both dates must exist in
the calendar. -/
def peiraAnnualReportTimely (financialYearEnd submitted : CalendarDate)
    (asSoonAsPossible : Bool) : Bool :=
  financialYearEnd.valid && submitted.valid && financialYearEnd.before submitted &&
    submitted.before (peiraReportDeadline financialYearEnd) && asSoonAsPossible

/-- s. 19: imprisonment up to one year, or a fine up to Rs. 5,000 for each day the offence
continues, or both. -/
def peiraBand (daysOffenceContinued : Nat) : PenaltyBand :=
  { minImprisonMonths := 0, maxImprisonMonths := some 12, minFineRupees := 0,
    maxFineRupees := some (5000 * daysOffenceContinued), fineAllowed := true,
    bothAllowed := true }

/-- s. 20: cognizance only on a written complaint by the Authority or a person it authorises,
and trial by a court not inferior to a Magistrate of the First Class. -/
def peiraCognizanceValid (writtenComplaintByAuthorityOrAuthorised
    courtNotInferiorToMagistrateFirstClass : Bool) : Bool :=
  writtenComplaintByAuthorityOrAuthorised && courtNotInferiorToMagistrateFirstClass

/-- Illustration with a financial year ending on 30 June 2025 (the Act does not fix that day):
the report is in time from 1 July to 29 September 2025; not on 30 June (not after the end of
the year), not on 30 September or 1 October, not in the following year, and not when it was
not submitted as soon as possible. A report dated 15 July for a financial year ending on
31 July is before the end of that year and is rejected. For a financial year ending on
31 December 2025 the 30th September concerned is that of 2026. -/
theorem peira_annual_report_boundary :
    peiraAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 7, 1⟩ true = true ∧
    peiraAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 9, 29⟩ true = true ∧
    peiraAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 9, 30⟩ true = false ∧
    peiraAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 10, 1⟩ true = false ∧
    peiraAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 6, 30⟩ true = false ∧
    peiraAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 6, 15⟩ true = false ∧
    peiraAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2026, 7, 15⟩ true = false ∧
    peiraAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 7, 15⟩ false = false ∧
    peiraAnnualReportTimely ⟨2025, 7, 31⟩ ⟨2025, 7, 15⟩ true = false ∧
    peiraAnnualReportTimely ⟨2025, 7, 31⟩ ⟨2025, 8, 15⟩ true = true ∧
    peiraAnnualReportTimely ⟨2025, 12, 31⟩ ⟨2026, 3, 1⟩ true = true ∧
    peiraAnnualReportTimely ⟨2025, 12, 31⟩ ⟨2026, 9, 30⟩ true = false := by
  decide +kernel

/-- **Impossible dates are not dates:** 31 February, 29 February of a common year, 31 September,
a thirteenth month and a day numbered zero are rejected (29 February 2024 exists), and a report
carrying such a date is never in time. -/
theorem peira_impossible_dates_rejected :
    CalendarDate.valid ⟨2025, 2, 31⟩ = false ∧ CalendarDate.valid ⟨2025, 2, 29⟩ = false ∧
    CalendarDate.valid ⟨2024, 2, 29⟩ = true ∧ CalendarDate.valid ⟨1900, 2, 29⟩ = false ∧
    CalendarDate.valid ⟨2000, 2, 29⟩ = true ∧
    CalendarDate.valid ⟨2025, 9, 31⟩ = false ∧ CalendarDate.valid ⟨2025, 13, 1⟩ = false ∧
    CalendarDate.valid ⟨2025, 0, 10⟩ = false ∧ CalendarDate.valid ⟨2025, 7, 0⟩ = false ∧
    peiraAnnualReportTimely ⟨2025, 1, 31⟩ ⟨2025, 2, 31⟩ true = false ∧
    peiraAnnualReportTimely ⟨2025, 6, 31⟩ ⟨2025, 7, 15⟩ true = false := by
  decide +kernel

/-- **What a timely report is:** both dates exist, the report is dated after the financial year
has ended and before the 30th September that follows, and it was submitted as soon as possible. -/
theorem peira_annual_report_sound {fyEnd submitted : CalendarDate} {asap : Bool}
    (h : peiraAnnualReportTimely fyEnd submitted asap = true) :
    fyEnd.valid = true ∧ submitted.valid = true ∧ fyEnd.before submitted = true ∧
    submitted.before (peiraReportDeadline fyEnd) = true ∧ asap = true :=
  ⟨b_and_left (b_and_left (b_and_left (b_and_left h))),
   b_and_right (b_and_left (b_and_left (b_and_left h))),
   b_and_right (b_and_left (b_and_left h)), b_and_right (b_and_left h), b_and_right h⟩

/-- **The deadline is always a 30th September.** -/
theorem peira_report_deadline_is_30_september (fyEnd : CalendarDate) :
    (peiraReportDeadline fyEnd).month = 9 ∧ (peiraReportDeadline fyEnd).day = 30 := by
  unfold peiraReportDeadline
  cases fyEnd.before { year := fyEnd.year, month := 9, day := 30 } <;> exact ⟨rfl, rfl⟩

theorem peira_penalty_boundaries :
    lawfulSentence (peiraBand 1) 0 5000 = true ∧
    lawfulSentence (peiraBand 1) 0 5001 = false ∧
    lawfulSentence (peiraBand 30) 0 150000 = true ∧
    lawfulSentence (peiraBand 30) 0 150001 = false ∧
    lawfulSentence (peiraBand 30) 12 0 = true ∧
    lawfulSentence (peiraBand 30) 13 0 = false ∧
    lawfulSentence (peiraBand 30) 12 150000 = true ∧
    peiraCognizanceValid false true = false := by
  decide +kernel

/-- **The fine ceiling grows by exactly Rs. 5,000 with each further day of the offence.** -/
theorem peira_fine_cap_per_day (days : Nat) :
    (peiraBand (days + 1)).maxFineRupees = some (5000 * days + 5000) :=
  rfl

def peiraInstrumentsPage8Text : StatutoryText :=
  { act := "Islamabad Capital Territory Private Educational Institutions (Registration and Regulation) Act, 2013"
    citation := "Sections 22, 23"
    pdfFile := peiraPdf
    pdfPage := 8
    verbatim := "The Government may, by notification in the official Gazette, make rules to carry out the purposes of this Act. | A board may, with the prior approval in writing of the Government, make such regulations as appear to it to be necessary for carrying out the purposes of this Act." }

def peiraBoardDefinitionText : StatutoryText :=
  { act := "Islamabad Capital Territory Private Educational Institutions (Registration and Regulation) Act, 2013"
    citation := "Section 2(a)-(b)"
    pdfFile := peiraPdf
    pdfPage := 3
    verbatim := "(a) “Authority” means the Islamabad Capital Territory Private Educational Institutions Regulatory Authority (ICT-PEIRA) established under section 3; | (b) “Board” means the Federal Board of Intermediate and Secondary Education, Islamabad;" }

def peiraAuthorityInstrumentsText : StatutoryText :=
  { act := "Islamabad Capital Territory Private Educational Institutions (Registration and Regulation) Act, 2013"
    citation := "Section 5(1)(l)"
    pdfFile := peiraPdf
    pdfPage := 5
    verbatim := "(l) to make rules, regulations and policy and to execute the same; and" }

/-- Bodies named in the Act's instrument-making provisions. -/
inductive PeiraBody where
  | government
  | authority
  | board
  deriving DecidableEq, Repr

/-- s. 22: rules are made by the Government. -/
def peiraRuleMakerS22 : PeiraBody := .government

/-- s. 23, as printed: regulations are made by "A board" with the Government's prior approval. -/
def peiraRegulationMakerS23 : PeiraBody := .board

/-- s. 5(1)(l): making rules, regulations and policy is listed as a function of the Authority. -/
def peiraRulesAndRegulationsFunctionS5 : PeiraBody := .authority

/-- **Anomaly, literal text:** three provisions name three different bodies for subordinate
legislation, and the body named in s. 23 is, by the s. 2(b) definition, the examination Board
and not the regulator. -/
theorem peira_instrument_makers_disagree :
    peiraRuleMakerS22 ≠ peiraRulesAndRegulationsFunctionS5 ∧
    peiraRegulationMakerS23 ≠ peiraRulesAndRegulationsFunctionS5 ∧
    peiraRuleMakerS22 ≠ peiraRegulationMakerS23 := by
  decide +kernel

/-! ## 14. Pakistan Trade Control of Wild Fauna and Flora Act, 2012 (Act XIV of 2012)

The Act comes into force on a notified date. Literal-text notes. (i) s. 3(5) punishes with
imprisonment of one to two years "or" a fine of Rs. 0.5 to 1 million, with no "or with both".
(ii) The permit conditions of ss. 5 to 8 apply to a specimen "included in any Appendix": the Act
draws no distinction between Appendices there, so the import-permit condition that the specimen
"is not to be used primarily for commercial purposes" is worded for every Appendix. (iii) s. 10
prints "Sections 3 of 9" where ss. 11, 13 and 14 print "Sections 3 to 9". (iv) In s. 11 the
saving for specimens acquired before the Convention and the Act is printed inside clause
(b)(iii), so on the printed text it qualifies clause (b) (Appendix II) and not clause (a)
(Appendix I). (v) s. 6(1)(a) prints "the export permit on a re-export certificate". (vi) The
rule-making section is numbered 28 in the body without a heading and is missing from the table
of contents, which runs from 27 to 29. (vii) s. 15 requires at least one representative of every
Provincial Government and of Gilgit-Baltistan; the Act does not name or number the Provinces,
and the test uses the four named in Article 1(2)(a) of the Constitution. (viii) s. 9 lets
comparable documentation of a State not a Party be accepted "in place of the required
documents" without saying which of them; s. 12 uses "in lieu" only of the similar certificate
of clause (b). (ix) s. 3(1) excepts what is "provided under Section 5, 6, 7 and 9"; ss. 10, 11
and 13 say that "Sections 3 to 9 shall not apply", s. 12 substitutes a certificate and s. 14
allows a waiver, so all of them are routes by which trade is not prohibited. -/

def citesExtentText : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Section 1(2)-(3)"
    pdfFile := citesPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of Pakistan. | (3) It shall come into force on such date as the Federal Government may by notification in the official Gazette, appoint." }

def citesExtent : Extent := .wholeOfPakistan

def citesProhibitionText : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Section 3(1)-(3), (5)"
    pdfFile := citesPdf
    pdfPage := 4
    verbatim := "No person shall export or re-export out of or import into Pakistan any specimen included in any Appendix of the Convention, except as provided under Section 5, 6, 7 and 9. Such export, re-export or import shall be through a customs port of exit or entry, and subject to any other law relating to control on export, re-export and import for the time being in force. | (2) Any person who attempts or abets to do anything which is prohibited under this Act rules made hereunder shall be liable to the same punishment as that of the offence under this Act. | (3) A person who presents, possesses or uses a false license or certificate shall be guilty of the offence specified in sub-section (2) and be liable for the same punishment as provided in sub-section (5). | Shall be punished with imprisonment for a term which shall not be less than one year or more than two years or with fine which shall not be less than 0.500 million rupees or more than 1.000 million rupees." }

/-- s. 3(5): imprisonment of not less than one year or more than two years, or a fine of not
less than Rs. 500,000 or more than Rs. 1,000,000. The sub-section has no "or with both". -/
def citesBand : PenaltyBand :=
  { minImprisonMonths := 12, maxImprisonMonths := some 24, minFineRupees := 500000,
    maxFineRupees := some 1000000, fineAllowed := true, bothAllowed := false }

/-- Ways of committing an offence punished under s. 3(5). -/
inductive CitesOffenceMode where
  | contravention
  | attempt
  | abetment
  | falseLicenceOrCertificate
  | possessionWithoutPermit
  deriving DecidableEq, Repr

/-- ss. 3(2), 3(3), 3(5), 19: every mode carries the same band. -/
def citesBandFor : CitesOffenceMode → PenaltyBand
  | _ => citesBand

theorem cites_penalty_boundaries :
    lawfulSentence citesBand 12 0 = true ∧ lawfulSentence citesBand 11 0 = false ∧
    lawfulSentence citesBand 24 0 = true ∧ lawfulSentence citesBand 25 0 = false ∧
    lawfulSentence citesBand 0 500000 = true ∧ lawfulSentence citesBand 0 499999 = false ∧
    lawfulSentence citesBand 0 1000000 = true ∧ lawfulSentence citesBand 0 1000001 = false ∧
    lawfulSentence citesBand 0 0 = false := by
  decide +kernel

/-- **Literal text: imprisonment or fine, never both.** -/
theorem cites_no_combined_sentence (m f : Nat) : lawfulSentence citesBand (m + 1) (f + 1) = false :=
  lawfulSentence_both_barred rfl m f

/-- **The fine ceiling is exactly twice the floor, and so is the imprisonment ceiling.** -/
theorem cites_band_ratios :
    citesBand.maxFineRupees = some (2 * citesBand.minFineRupees) ∧
    citesBand.maxImprisonMonths = some (2 * citesBand.minImprisonMonths) := by
  decide +kernel

/-- **Attempt, abetment, a false licence and unlawful possession are punished like the
offence itself.** -/
theorem cites_same_band_for_every_mode (mode : CitesOffenceMode) (months rupees : Nat) :
    lawfulSentence (citesBandFor mode) months rupees = lawfulSentence citesBand months rupees :=
  rfl

def citesExportConditionsPage4Text : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Section 5(a)-(b)"
    pdfFile := citesPdf
    pdfPage := 4
    verbatim := "The export from Pakistan of any specimen included in any Appendix shall require valid export permit issued by the Management Authority. An export permit shall be granted on fulfill of the following conditions namely: | (a) the Scientific Authority has advised that such export shall not be detrimental to the survival of that species and to other species of fauna and flora; | (b) the Management Authority is satisfied that the specimen was not obtained in contravention of the laws of Pakistan for the protection of fauna and flora;" }

def citesPermitConditionsPage5Text : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Sections 5(c)-(d), 6, 7"
    pdfFile := citesPdf
    pdfPage := 5
    verbatim := "(c) the Management Authority is satisfied that any living specimen will be so prepared and shipped as to minimize the risk of injury, damage to health or cruel treatment; and | (d) the Management Authority is satisfied that an import permit or no objection certificate has been granted for the specimen by the designated authority. | (a) the export permit on a re-export certificate issued by a designated authority; and | (b) an import permit or no objection certificated issued by the Management Authority. | (2) An import permit shall be granted on fulfillment of the following conditions, namely: | (a) the Scientific Authority has advised that the import shall be for purposes which are not detrimental to the survival of the species involved and to other indigenous species of fauna and flora; | (b) the Scientific Authority is satisfied that the proposed recipient of a living specimen is suitably equipped to house and care for it; and | (c) the Management Authority is satisfied that the specimen is not to be used primarily for commercial purposes. | (a) the Management Authority is satisfied that the specimen was imported in accordance with the provisions of this Act; | (b) the Management Authority is satisfied that any living specimen will be so prepared and shipped as to minimize the risk of injury, damage to health or cruel treatment; | (c) the Scientific Authority is satisfied that the proposed recipient of a living specimen is suitably equipped to house and care for it; and | (d) the Management Authority is satisfied that an import permit has been granted for such specimen by the designated authority." }

def citesSeaIntroductionText : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Section 8(a)-(d)"
    pdfFile := citesPdf
    pdfPage := 6
    verbatim := "(a) the Scientific Authority has advised that the introduction will be for purposes which are not detrimental to the survival of the species involved and to other indigenous species of fauna and flora; | (b) the Scientific Authority is satisfied that the proposed recipient of a living specimen is suitably equipped to house and care for it; | (c) the Management Authority is satisfied that any living specimen will be so handled as to minimize the risk of injury, damage to health or cruel treatment; and | (d) the Management Authority is satisfied that the specimen is not to be used primarily for commercial purposes." }

/-- The Appendices of the Convention to which the Act refers by number. -/
inductive CitesAppendix where
  | appendixI
  | appendixII
  | appendixIII
  deriving DecidableEq, Repr

/-- s. 5: the four conditions of an export permit. The condition on preparation and shipment is
worded for "any living specimen" and is vacuous for a specimen that is not living. -/
def citesExportPermitGrantable (nonDetrimentAdvised lawfullyObtained living
    preparedToMinimizeRisk foreignImportPermitOrNoc : Bool) : Bool :=
  nonDetrimentAdvised && lawfullyObtained && (!living || preparedToMinimizeRisk) &&
    foreignImportPermitOrNoc

/-- s. 6(1): the two documents an import needs. -/
def citesImportDocumentsComplete (foreignExportPermitOrReExportCertificate
    importPermitOrNocFromManagementAuthority : Bool) : Bool :=
  foreignExportPermitOrReExportCertificate && importPermitOrNocFromManagementAuthority

/-- s. 6(2): the three conditions of an import permit. The Appendix is an argument only to make
explicit that the conditions do not depend on it. -/
def citesImportPermitGrantable (_appendix : CitesAppendix) (nonDetrimentalPurposeAdvised living
    recipientEquipped notPrimarilyCommercial : Bool) : Bool :=
  nonDetrimentalPurposeAdvised && (!living || recipientEquipped) && notPrimarilyCommercial

/-- s. 7: the four conditions of a re-export certificate. -/
def citesReExportCertificateGrantable (importedUnderThisAct living preparedToMinimizeRisk
    recipientEquipped foreignImportPermit : Bool) : Bool :=
  importedUnderThisAct && (!living || preparedToMinimizeRisk) && (!living || recipientEquipped) &&
    foreignImportPermit

/-- s. 8: the four conditions of a certificate of introduction from the sea. -/
def citesSeaIntroductionGrantable (nonDetrimentalPurposeAdvised living recipientEquipped
    handledToMinimizeRisk notPrimarilyCommercial : Bool) : Bool :=
  nonDetrimentalPurposeAdvised && (!living || recipientEquipped) &&
    (!living || handledToMinimizeRisk) && notPrimarilyCommercial

/-- **Literal text: no import permit for a primarily commercial import, whichever Appendix lists
the specimen.** -/
theorem cites_commercial_import_never_permitted (appendix : CitesAppendix) (a b c : Bool) :
    citesImportPermitGrantable appendix a b c false = false :=
  b_and_false_right _ rfl

/-- **The import-permit conditions are the same for every Appendix.** -/
theorem cites_import_conditions_appendix_blind (x y : CitesAppendix) (a b c d : Bool) :
    citesImportPermitGrantable x a b c d = citesImportPermitGrantable y a b c d := rfl

/-- **Living-specimen conditions bind only living specimens:** for a specimen that is not living
the welfare and housing conditions cannot block a permit or certificate, while for a living one
each of them can. -/
theorem cites_living_specimen_conditions :
    citesExportPermitGrantable true true false false true = true ∧
    citesExportPermitGrantable true true true false true = false ∧
    citesImportPermitGrantable .appendixII true false false true = true ∧
    citesImportPermitGrantable .appendixII true true false true = false ∧
    citesReExportCertificateGrantable true false false false true = true ∧
    citesReExportCertificateGrantable true true true false true = false ∧
    citesSeaIntroductionGrantable true false false false true = true ∧
    citesSeaIntroductionGrantable true true true false true = false := by
  decide +kernel

/-- **Each permit and certificate needs every one of its conditions.** For a living specimen,
with every condition met each of the five tests passes, and dropping any single condition
defeats it: the four of an export permit (s. 5), the two documents of an import (s. 6(1)), the
three of an import permit (s. 6(2)), the four of a re-export certificate (s. 7) and the four of
a sea-introduction certificate (s. 8), its housing, welfare and non-commercial conditions
included. -/
theorem cites_each_condition_necessary :
    citesExportPermitGrantable true true true true true = true ∧
    citesExportPermitGrantable false true true true true = false ∧
    citesExportPermitGrantable true false true true true = false ∧
    citesExportPermitGrantable true true true false true = false ∧
    citesExportPermitGrantable true true true true false = false ∧
    citesImportDocumentsComplete true true = true ∧
    citesImportDocumentsComplete true false = false ∧
    citesImportDocumentsComplete false true = false ∧
    citesImportPermitGrantable .appendixI true true true true = true ∧
    citesImportPermitGrantable .appendixI false true true true = false ∧
    citesImportPermitGrantable .appendixI true true false true = false ∧
    citesImportPermitGrantable .appendixI true true true false = false ∧
    citesReExportCertificateGrantable true true true true true = true ∧
    citesReExportCertificateGrantable false true true true true = false ∧
    citesReExportCertificateGrantable true true false true true = false ∧
    citesReExportCertificateGrantable true true true false true = false ∧
    citesReExportCertificateGrantable true true true true false = false ∧
    citesSeaIntroductionGrantable true true true true true = true ∧
    citesSeaIntroductionGrantable false true true true true = false ∧
    citesSeaIntroductionGrantable true true false true true = false ∧
    citesSeaIntroductionGrantable true true true false true = false ∧
    citesSeaIntroductionGrantable true true true true false = false := by
  decide +kernel

def citesExemptionsPage6Text : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Sections 10, 11"
    pdfFile := citesPdf
    pdfPage := 6
    verbatim := "The provisions of Sections 3 of 9 shall not apply to the transit or trans-shipment of specimens through or in Pakistan while the specimens remain in Customs control. | The provisions of Sections 3 to 9 shall not apply to specimens that are personal or household effects but this exemption shall not apply where, | (a) in the case of specimens included in Appendix-I, they were acquired by the owner outside Pakistan, and are being imported into Pakistan; or | (b) in the case specimens included in Appendix-II, if | (i) they were acquired by the owner outside Pakistan and in a State where removal from the wild occurred; | (ii) they are being imported into Pakistan; and | (iii) the State where removal from the wild occurred requires the prior grant of export permits before any export of such specimens unless the Management Authority is satisfied that the specimens were acquired before the coming into force of the Convention and this Act." }

/-- s. 10: transit or trans-shipment is outside ss. 3 to 9 only while the specimens remain in
Customs control. -/
def citesTransitExempt (inTransitOrTransShipment remainsInCustomsControl : Bool) : Bool :=
  inTransitOrTransShipment && remainsInCustomsControl

/-- s. 11: personal or household effects are outside ss. 3 to 9 unless clause (a) (Appendix I)
or clause (b) (Appendix II) applies. The pre-Convention saving is applied to clause (b) only, as
printed, and it turns on the Management Authority's satisfaction ("unless the Management
Authority is satisfied that the specimens were acquired before the coming into force of the
Convention and this Act"), not on the bare fact of early acquisition. -/
def citesPersonalEffectsExempt (appendix : CitesAppendix) (personalOrHouseholdEffects
    acquiredOutsidePakistan beingImported acquiredInStateOfRemovalFromWild
    thatStateRequiresExportPermit
    managementAuthoritySatisfiedPreConventionAndActAcquisition : Bool) : Bool :=
  personalOrHouseholdEffects &&
    !(match appendix with
      | .appendixI => acquiredOutsidePakistan && beingImported
      | .appendixII =>
        acquiredOutsidePakistan && acquiredInStateOfRemovalFromWild && beingImported &&
          thatStateRequiresExportPermit &&
          !managementAuthoritySatisfiedPreConventionAndActAcquisition
      | .appendixIII => false)

/-- **Appendix III personal effects are always exempt.** -/
theorem cites_appendix_iii_effects_exempt (a b c d e : Bool) :
    citesPersonalEffectsExempt .appendixIII true a b c d e = true := rfl

/-- **Appendix I effects bought abroad and brought in are never exempt, even where the
Management Authority is satisfied that they were acquired before the Convention and the Act**
(the printed saving sits in clause (b) only), while that satisfaction rescues Appendix II
effects and its absence does not. -/
theorem cites_pre_convention_saving_reaches_appendix_ii_only (c d : Bool) :
    citesPersonalEffectsExempt .appendixI true true true c d true = false ∧
    citesPersonalEffectsExempt .appendixII true true true true true true = true ∧
    citesPersonalEffectsExempt .appendixII true true true true true false = false := by
  cases c <;> cases d <;> exact ⟨rfl, rfl, rfl⟩

theorem cites_exemption_boundaries :
    citesTransitExempt true true = true ∧ citesTransitExempt true false = false ∧
    citesPersonalEffectsExempt .appendixI true false false false false false = true ∧
    citesPersonalEffectsExempt .appendixI true true false false false false = true ∧
    citesPersonalEffectsExempt .appendixII true true true false true false = true ∧
    citesPersonalEffectsExempt .appendixII true true true true false false = true ∧
    citesPersonalEffectsExempt .appendixI false false false false false false = false := by
  decide +kernel

def citesWaiverAndAuthorityText : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Sections 14(a)-(c), 15, 16, 19"
    pdfFile := citesPdf
    pdfPage := 7
    verbatim := "(a) the exporter or importer registers full details of such specimens with the Management Authority; | (b) the specimens are in either of the categories specified in Sections 11, 12 and 13 of this Act; and | (c) the Management Authority is satisfied that any living specimen will be so transported and cared for as to minimize the risk of injury, damage to health or cruel treatment. | designate one or more Management Authorities, with which at least one representative each from all the Provincial Government and Government of Gilgit Baltistan, shall be associated. | The final decision on all matters related to the Convention shall rest with the Management Authority. | Any specimen included in the Appendices found in possession of a person without legal permit or certificate shall be confiscated and the person shall be punished as provided under Section 3." }

/-- s. 14: the travelling-exhibition waiver needs registration of full details, a specimen in a
category of ss. 11, 12 or 13, and (for a living specimen) satisfactory transport and care. -/
def citesExhibitionWaiverAvailable (travellingExhibition detailsRegistered
    inSection11Or12Or13Category living transportedAndCaredFor : Bool) : Bool :=
  travellingExhibition && detailsRegistered && inSection11Or12Or13Category &&
    (!living || transportedAndCaredFor)

/-- s. 15: at least one representative from each Provincial Government and from the Government
of Gilgit-Baltistan is associated with the Authority. The Act says "all the Provincial
Government" without naming or numbering the Provinces; the four counted here are those of
Article 1(2)(a) of the Constitution (Balochistan, Khyber Pakhtunkhwa, the Punjab and Sindh).
This is the one figure in this module taken from outside the enactment: with a caller-supplied
list, an association that left a Province out would pass. -/
def citesAssociationValid (balochistanRepresentatives khyberPakhtunkhwaRepresentatives
    punjabRepresentatives sindhRepresentatives gilgitBaltistanRepresentatives : Nat) : Bool :=
  decide (1 ≤ balochistanRepresentatives) && decide (1 ≤ khyberPakhtunkhwaRepresentatives) &&
    decide (1 ≤ punjabRepresentatives) && decide (1 ≤ sindhRepresentatives) &&
    decide (1 ≤ gilgitBaltistanRepresentatives)

/-- **Every Government is represented:** a valid association has at least one representative of
each of the four Provinces and of Gilgit-Baltistan. -/
theorem cites_association_every_government {b k p s g : Nat}
    (h : citesAssociationValid b k p s g = true) : 1 ≤ b ∧ 1 ≤ k ∧ 1 ≤ p ∧ 1 ≤ s ∧ 1 ≤ g :=
  ⟨of_decide_eq_true (b_and_left (b_and_left (b_and_left (b_and_left h)))),
   of_decide_eq_true (b_and_right (b_and_left (b_and_left (b_and_left h)))),
   of_decide_eq_true (b_and_right (b_and_left (b_and_left h))),
   of_decide_eq_true (b_and_right (b_and_left h)), of_decide_eq_true (b_and_right h)⟩

/-- **Least association:** a valid association has at least five representatives. -/
theorem cites_association_minimum {b k p s g : Nat}
    (h : citesAssociationValid b k p s g = true) : 5 ≤ b + k + p + s + g := by
  have h' := cites_association_every_government h
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h'.1 h'.2.1) h'.2.2.1)
    h'.2.2.2.1) h'.2.2.2.2

theorem cites_waiver_and_association_boundaries :
    citesExhibitionWaiverAvailable true true true true true = true ∧
    citesExhibitionWaiverAvailable true false true true true = false ∧
    citesExhibitionWaiverAvailable true true false true true = false ∧
    citesExhibitionWaiverAvailable true true true true false = false ∧
    citesExhibitionWaiverAvailable true true true false false = true ∧
    citesAssociationValid 1 1 1 1 1 = true ∧
    citesAssociationValid 0 1 1 1 1 = false ∧
    citesAssociationValid 1 0 1 1 1 = false ∧
    citesAssociationValid 1 1 0 1 1 = false ∧
    citesAssociationValid 1 1 1 0 1 = false ∧
    citesAssociationValid 2 1 1 1 0 = false ∧
    citesAssociationValid 3 0 3 3 3 = false := by
  decide +kernel

def citesNonPartyAndCaptiveBredText : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Sections 9, 12"
    pdfFile := citesPdf
    pdfPage := 6
    verbatim := "Where export or re-export from Pakistan to or import into Pakistan is from a State not a Party to the Convention, comparable documentation issued by the competent authorities in that State, which substantially conforms with the requirements of the Convention for permits and certificates, may be accepted by the Management Authority in place of the required documents. | Where the Management Authority or the designated authority or competent authority is satisfied for the purposes of export from or import into Pakistan that a specimen of an animal or plant species was bred in captivity or was artificially propagated, or is a part of such an animal or plant or was derived therefrom the Management Authority shall," }

def citesInLieuLoanAndWaiverText : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Sections 12(a)-(b), 13, 14"
    pdfFile := citesPdf
    pdfPage := 7
    verbatim := "(a) issue a certificate to this effect; and | (b) accept similar certificate issued by a designated authority or a competent authority in lieu of any of the permits and certificates required under Sections 3 to 9 of this Act. | The provisions of Sections 3 to 9 shall not apply to the non-commercial loan, donation or exchange, between scientists or scientific institutions registered by the Management Authority or a designated authority or a competent authority, of specimens which carry a label issued or approved by the Management Authority or the designated authority. | The Management Authority may waive the requirements of Sections 3 to 9 and allow the movement, subject to conditions as it may deem appropriate without permits or certificates, of such specimens which form part of a traveling zoo, circus, menagerie, plant exhibition or other traveling exhibition provided that," }

/-- s. 9: comparable documentation of a State not a Party to the Convention stands "in place of
the required documents" when the trade is with such a State, the documentation is issued by the
competent authorities in that State, it substantially conforms with the Convention's
requirements for permits and certificates, and the Management Authority has accepted it ("may
be accepted": acceptance is the Authority's act). -/
def citesNonPartyDocumentationAccepted (otherStateNotPartyToConvention
    issuedByCompetentAuthoritiesOfThatState substantiallyConformsWithConvention
    acceptedByManagementAuthority : Bool) : Bool :=
  otherStateNotPartyToConvention && issuedByCompetentAuthoritiesOfThatState &&
    substantiallyConformsWithConvention && acceptedByManagementAuthority

/-- The s. 9 route as a basis for trade. Section 9 does not say which of "the required
documents" the accepted documentation replaces, so the caller says whether every required
document that it does not replace is held. -/
def citesNonPartyRouteMadeOut (nonPartyDocumentationAccepted
    requiredDocumentsNotReplacedAreHeld : Bool) : Bool :=
  nonPartyDocumentationAccepted && requiredDocumentsNotReplacedAreHeld

/-- s. 12: where the Management Authority (or the designated or competent authority) is
satisfied that the specimen was bred in captivity or artificially propagated (or is a part or
derivative of such a specimen), a similar certificate issued by a designated or competent
authority is accepted "in lieu of any of the permits and certificates required under Sections 3
to 9". On the printed text only clause (b) carries the words "in lieu". -/
def citesCaptiveBredCertificateInLieu (authoritySatisfiedBredInCaptivityOrArtificiallyPropagated
    similarCertificateOfDesignatedOrCompetentAuthorityAccepted : Bool) : Bool :=
  authoritySatisfiedBredInCaptivityOrArtificiallyPropagated &&
    similarCertificateOfDesignatedOrCompetentAuthorityAccepted

/-- s. 13: ss. 3 to 9 do not apply to a non-commercial loan, donation or exchange between
scientists or scientific institutions registered by the Management Authority (or a designated
or competent authority) of specimens carrying a label issued or approved by the Management
Authority or the designated authority. -/
def citesScientificExchangeExempt (nonCommercialLoanDonationOrExchange
    betweenRegisteredScientistsOrInstitutions labelIssuedOrApproved : Bool) : Bool :=
  nonCommercialLoanDonationOrExchange && betweenRegisteredScientistsOrInstitutions &&
    labelIssuedOrApproved

/-- s. 14: movement without permits or certificates under the waiver needs the waiver to be
available (`citesExhibitionWaiverAvailable`), the Management Authority to have granted it ("may
waive": the waiver is the Authority's act) and the conditions it imposed to be observed. -/
def citesExhibitionMovementAllowed (waiverAvailable waivedByManagementAuthority
    conditionsOfWaiverObserved : Bool) : Bool :=
  waiverAvailable && waivedByManagementAuthority && conditionsOfWaiverObserved

/-- The bases on which the Act lets a specimen listed in an Appendix be exported, re-exported or
imported. -/
inductive CitesTradeBasis where
  /-- ss. 5, 6(1), 7: the permit, certificate or documents the section requires are held. -/
  | requiredDocuments
  /-- s. 9: comparable documentation of a State not a Party, accepted by the Management
  Authority in place of the required documents (`citesNonPartyRouteMadeOut`). -/
  | nonPartyComparableDocumentation
  /-- s. 12(b): a captive-breeding or artificial-propagation certificate accepted in lieu of the
  permits and certificates (`citesCaptiveBredCertificateInLieu`). -/
  | captiveBredCertificateInLieu
  /-- s. 10: transit or trans-shipment in Customs control (`citesTransitExempt`). -/
  | transitInCustomsControl
  /-- s. 11: personal or household effects (`citesPersonalEffectsExempt`). -/
  | personalOrHouseholdEffects
  /-- s. 13: non-commercial scientific loan, donation or exchange
  (`citesScientificExchangeExempt`). -/
  | scientificLoanDonationOrExchange
  /-- s. 14: travelling-exhibition waiver (`citesExhibitionMovementAllowed`). -/
  | travellingExhibitionWaiver
  deriving DecidableEq, Repr

/-- Whether s. 3(1), and with it the requirement of a customs port of exit or entry, still
governs trade on the given basis. Sections 9 and 12 replace documents only, so s. 3(1) remains.
Under ss. 10, 11 and 13 "the provisions of Sections 3 to 9 shall not apply", and under s. 14 the
Management Authority waives "the requirements of Sections 3 to 9" on its own conditions. -/
def CitesTradeBasis.section3StillApplies : CitesTradeBasis → Bool
  | .requiredDocuments => true
  | .nonPartyComparableDocumentation => true
  | .captiveBredCertificateInLieu => true
  | .transitInCustomsControl => false
  | .personalOrHouseholdEffects => false
  | .scientificLoanDonationOrExchange => false
  | .travellingExhibitionWaiver => false

/-- s. 3(1) read with ss. 5 to 7 and 9 to 14: the export, re-export or import of a listed
specimen is not prohibited by this Act when the basis relied on is made out and, where s. 3(1)
still governs, the trade passes through a customs port of exit or entry. The statutory
substitutes (ss. 9, 12) and exemptions (ss. 10, 11, 13, 14) are bases in their own right, not
failures to hold a permit. Section 3(1) also makes trade "subject to any other law relating to
control on export, re-export and import"; that other law is outside this test. -/
def citesTradeLawful (basis : CitesTradeBasis) (basisMadeOut throughCustomsPort : Bool) : Bool :=
  basisMadeOut && (!basis.section3StillApplies || throughCustomsPort)

/-- **No trade without a basis made out,** through a customs port or not. -/
theorem cites_no_trade_without_basis (basis : CitesTradeBasis) (throughCustomsPort : Bool) :
    citesTradeLawful basis false throughCustomsPort = false := rfl

/-- **Documents do not dispense with the customs port:** on the ordinary route and on the two
documentary substitutes (ss. 9, 12) trade outside a customs port of exit or entry is unlawful. -/
theorem cites_documentary_bases_need_customs_port {basis : CitesTradeBasis}
    (h : basis.section3StillApplies = true) (basisMadeOut : Bool) :
    citesTradeLawful basis basisMadeOut false = false := by
  unfold citesTradeLawful
  rw [h]
  cases basisMadeOut <;> rfl

/-- **An exemption or waiver made out is never rejected for want of a permit:** where ss. 3 to 9
do not apply (ss. 10, 11, 13) or are waived (s. 14), the trade is lawful under this Act. -/
theorem cites_exempt_trade_not_rejected {basis : CitesTradeBasis}
    (h : basis.section3StillApplies = false) (throughCustomsPort : Bool) :
    citesTradeLawful basis true throughCustomsPort = true := by
  unfold citesTradeLawful
  rw [h]
  rfl

/-- The routes composed with their own tests. Ordinary documents with a customs port; accepted
non-party documentation (rejected when the Management Authority has not accepted it, when a
document it does not replace is missing, or outside a customs port); a captive-breeding
certificate in lieu; transit while in Customs control and not after; exempt personal effects
(Appendix III) and non-exempt ones (Appendix I bought abroad and imported); a scientific
exchange with and without the approved label; an exhibition waiver granted and not granted. -/
theorem cites_trade_routes :
    citesTradeLawful .requiredDocuments true true = true ∧
    citesTradeLawful .requiredDocuments true false = false ∧
    citesTradeLawful .nonPartyComparableDocumentation
      (citesNonPartyRouteMadeOut (citesNonPartyDocumentationAccepted true true true true) true)
      true = true ∧
    citesTradeLawful .nonPartyComparableDocumentation
      (citesNonPartyRouteMadeOut (citesNonPartyDocumentationAccepted true true true false) true)
      true = false ∧
    citesTradeLawful .nonPartyComparableDocumentation
      (citesNonPartyRouteMadeOut (citesNonPartyDocumentationAccepted false true true true) true)
      true = false ∧
    citesTradeLawful .nonPartyComparableDocumentation
      (citesNonPartyRouteMadeOut (citesNonPartyDocumentationAccepted true true true true) false)
      true = false ∧
    citesTradeLawful .nonPartyComparableDocumentation
      (citesNonPartyRouteMadeOut (citesNonPartyDocumentationAccepted true true true true) true)
      false = false ∧
    citesTradeLawful .captiveBredCertificateInLieu
      (citesCaptiveBredCertificateInLieu true true) true = true ∧
    citesTradeLawful .captiveBredCertificateInLieu
      (citesCaptiveBredCertificateInLieu false true) true = false ∧
    citesTradeLawful .transitInCustomsControl (citesTransitExempt true true) false = true ∧
    citesTradeLawful .transitInCustomsControl (citesTransitExempt true false) true = false ∧
    citesTradeLawful .personalOrHouseholdEffects
      (citesPersonalEffectsExempt .appendixIII true true true false false false) false = true ∧
    citesTradeLawful .personalOrHouseholdEffects
      (citesPersonalEffectsExempt .appendixI true true true false false false) true = false ∧
    citesTradeLawful .scientificLoanDonationOrExchange
      (citesScientificExchangeExempt true true true) false = true ∧
    citesTradeLawful .scientificLoanDonationOrExchange
      (citesScientificExchangeExempt true true false) true = false ∧
    citesTradeLawful .travellingExhibitionWaiver
      (citesExhibitionMovementAllowed (citesExhibitionWaiverAvailable true true true true true)
        true true) false = true ∧
    citesTradeLawful .travellingExhibitionWaiver
      (citesExhibitionMovementAllowed (citesExhibitionWaiverAvailable true true true true true)
        false true) true = false := by
  decide +kernel

/-- s. 19: possession of a listed specimen without a legal permit or certificate leads to
confiscation and punishment under s. 3. -/
def citesPossessionOffence (specimenListedInAppendices legalPermitOrCertificate : Bool) : Bool :=
  specimenListedInAppendices && !legalPermitOrCertificate

theorem cites_possession_cases :
    citesPossessionOffence true false = true ∧ citesPossessionOffence true true = false ∧
    citesPossessionOffence false false = false := by
  decide +kernel

def citesHandoverAndRecordsText : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Sections 20(2), 22"
    pdfFile := citesPdf
    pdfPage := 8
    verbatim := "(2) Any person who obtains, by any means, the possession of the Government property as mention in sub-section (1) shall, within forty-eight hours from obtaining such possession, handover such property to such officer as designated by the Federal Government. | (a) the names and addresses of traders including the exporters and importers; | (b) the number and type of permits and certificates granted; | (c) the State with which such trade occurred; | (d) the numbers or quantities and types of specimens; | (e) names of species as included in Appendices; and | (f) where applicable, the size and sex of the specimen in question." }

/-- s. 20(2): confiscated specimens that come into a person's possession are handed over within
forty-eight hours of obtaining possession (hours as the unit). -/
def citesHandoverTimely (possessionHour handoverHour : Nat) : Bool :=
  timelyAfter possessionHour handoverHour 48

/-- s. 22: the six heads of record the Management Authority keeps. -/
inductive CitesRecordHead where
  | tradersNamesAndAddresses
  | permitsAndCertificatesGranted
  | stateOfTrade
  | quantitiesAndTypesOfSpecimens
  | speciesNames
  | sizeAndSexWhereApplicable
  deriving DecidableEq, Repr

def citesRecordHeads : List CitesRecordHead :=
  [.tradersNamesAndAddresses, .permitsAndCertificatesGranted, .stateOfTrade,
   .quantitiesAndTypesOfSpecimens, .speciesNames, .sizeAndSexWhereApplicable]

theorem cites_handover_clock (possessionHour : Nat) :
    citesHandoverTimely possessionHour (possessionHour + 48) = true ∧
    citesHandoverTimely possessionHour (possessionHour + 48 + 1) = false :=
  ⟨(timelyAfter_boundary possessionHour 48).2.1, (timelyAfter_boundary possessionHour 48).2.2⟩

theorem cites_six_record_heads : citesRecordHeads.length = 6 := rfl

def citesContentsText : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Contents, sections 20-29"
    pdfFile := citesPdf
    pdfPage := 2
    verbatim := "20. Animals and plants etc., to be Government property | 21. Arrangements for feeding and safe keeping | 22. Maintenance of records | 23. Officers to be public servants | 24. Power to delegate | 25. Bar of jurisdiction | 26. Indemnity | 27. Act to override other law | 29. Removal of difficulties" }

def citesSection28Text : StatutoryText :=
  { act := "Pakistan Trade Control of Wild Fauna and Flora Act, 2012"
    citation := "Sections 27-29"
    pdfFile := citesPdf
    pdfPage := 9
    verbatim := "27. Act to override other laws. | 28. The Federal Government may, by notification in the official Gazette, make rules for carrying out the purposes of this Act. | 29. Removal of difficulties." }

/-- Section numbers listed on the second contents page, and the numbers printed in the body from
s. 20 onward. -/
def citesContentsNumbersFrom20 : List Nat := [20, 21, 22, 23, 24, 25, 26, 27, 29]
def citesBodyNumbersFrom20 : List Nat := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]

/-- **Contents anomaly:** the body has a section 28 (rule-making, without a heading) that the
table of contents omits. -/
theorem cites_section_28_missing_from_contents :
    citesBodyNumbersFrom20.contains 28 = true ∧ citesContentsNumbersFrom20.contains 28 = false ∧
    citesBodyNumbersFrom20.length = citesContentsNumbersFrom20.length + 1 := by
  decide +kernel

/-! ## 15. Census of the fourteen enactments

Extent or application as stated on the face of each enactment (each value is the `…Extent`
constant defined under the quoted clause above). -/

/-- The fourteen enactments of this module with their extent as stated on their face. -/
def enactmentExtents : List (String × Extent) :=
  [("Safe City Camera and Surveillance Infrastructure Ordinance, 2026", safeCityExtent),
   ("Prohibition of Plastic Book Covers Act, 2026", plasticExtent),
   ("Gun and Country Club Act, 2023", gunClubExtent),
   ("Trained Paramedical Staff Facility Act, 2023", paramedicExtent),
   ("Day Care Centres Act, 2023", dayCareExtent),
   ("Access to the Media (Deaf) Persons Act, 2022", deafExtent),
   ("Dyslexia Special Measures Act, 2022", dyslexiaExtent),
   ("National Assembly Secretariat Employees Act, 2018", nasExtent),
   ("Senate Secretariat Services Act, 2017", senateExtent),
   ("Costs of Litigation Act, 2017", costsExtent),
   ("Islamabad Subordinate Judiciary Service Tribunal Act, 2016", sjtExtent),
   ("Global Climate-Change Impact Studies Centre Act, 2013", gciscExtent),
   ("ICT Private Educational Institutions (Registration and Regulation) Act, 2013", peiraExtent),
   ("Pakistan Trade Control of Wild Fauna and Flora Act, 2012", citesExtent)]

/-- **Census:** fourteen enactments; seven extend or apply to the Islamabad Capital Territory
only, three to the whole of Pakistan, two apply to a class of employees wherever they may be,
and two have no extent clause. -/
theorem enactment_extent_census :
    enactmentExtents.length = 14 ∧
    (enactmentExtents.filter (fun e => e.2 == .islamabadCapitalTerritory)).length = 7 ∧
    (enactmentExtents.filter (fun e => e.2 == .wholeOfPakistan)).length = 3 ∧
    (enactmentExtents.filter (fun e => e.2 == .classOfPersons)).length = 2 ∧
    (enactmentExtents.filter (fun e => e.2 == .noExtentClause)).length = 2 := by
  decide +kernel

end Statutes.ModernActs2012To2026
