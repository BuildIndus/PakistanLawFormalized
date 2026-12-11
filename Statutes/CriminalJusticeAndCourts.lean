import Statutes.Source

/-! # Criminal justice, policing, prisons, bar councils and courts statutes

Formalization of exact statutory compositions, quorums, tenures, rank floors, procedural
clocks, punishment bands, appeal / limitation windows and jurisdictional thresholds in
twelve federal statutes, each verified directly against the official primary-source PDF
in `src-data/pdfs/`:

1. **Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)** — five-year Bar
   Council term; elected seats 75 / 33 / 28 / 8 / 5 plus the Advocate-General ex officio,
   reconciled against the district Schedule (which sums to 74, not 75, for Punjab);
   Pakistan Bar Council 1 + 4 + 11 + 6 + 1 = 23 plus the Attorney-General; candidate
   floors (10 / 15 years, 30 decided cases, 5 years' Bar membership; 5 / 20 years for the
   Pakistan Bar Council) and the two differently worded moral-turpitude bars; committee
   and Tribunal sizes with the Chairman's second vote; 30-day (ss. 13(2), 41(5)) and
   60-day (ss. 47, 48) appeal clocks, with ss. 5 and 12 of the Limitation Act applied to
   all but the s. 41(5) appeal; one-third / balance fee split; four classes of advocate
   and their rights of audience; admission at 21 with the foreign-national proviso; two
   years' standing for the High Court; three-month interim suspension; penalties for
   illegal practice and touting; Bar Association removal; insurance age limits.
2. **Police Order, 2002 (C.E.O. 22 of 2002)** — deferred commencement in the Capital;
   First Schedule ranks and rank floors for heads of police; 25% direct-recruitment cap;
   three-year tenure and the premature-transfer gates; investigation safeguards; the
   five Public Safety Commissions (sizes, sources of members, women's and territorial
   quotas, two-thirds quorum, notice, single term); seven-member Police Complaints
   Authorities; Criminal Justice Coordination Committee; unclaimed-property clocks; every
   Chapter XVI and XVII penalty band; National Police Management Board quorum; promotion
   board heads; six-month limitation and two-month notice for suits against officers,
   on the Order's own words and with the notice period excluded under s. 15(2) of the
   Limitation Act.
3. **Prisons Act, 1894 (IX of 1894)** — territorial carve-out; separation of prisoners
   (the twenty-one-year line); nine-hour labour day; the twelve s. 46 punishments with
   their caps (7 days, 3 months, 96 hours, 14 days, 30 stripes) and protected classes, as
   printed in the 1894 text, with the whipping provisions (s. 46(12), s. 53) overlaid by
   s. 3 of the Abolition of the Punishment of Whipping Act, 1996; the s. 47 combination
   rules; the Inspector General's confirmation and the medical
   certificate; the Magistrate's one-year additional term; fetters and the fifteen-year
   remission floor for life sentences; ss. 42 and 54 court penalties.
4. **Prisoners Act, 1900 (III of 1900)** — asylum time counted as sentence; routes for
   producing a prisoner in court and the three distance lines (5, 10 and 100 miles);
   countersignature; when the officer in charge must abstain; commissions; costs.
5. **Probation of Offenders Ordinance, 1960 (XLV of 1960)** — empowered courts;
   conditional discharge (two-year offences, one-year bond); probation eligibility, which
   differs for male and female offenders; the one-to-three-year probation window; caps on
   compensation and on the Rs. 1,000 breach fine; the age-eighteen proviso of s. 11.
6. **Contempt of Court Ordinance, 2003 (V of 2003)** — exclusive six-month / Rs. 100,000
   ceiling; apology; the one-year bar confined to judicial contempt; the s. 18 threshold;
   appeal routing by bench size and the thirty-day appeal clock.
7. **Prevention of Corruption Act, 1947 (II of 1947)** — deemed-cognizable Penal Code
   offences; seven-to-ten-year band for criminal misconduct; Inspector floor for
   investigation and arrest; five-to-ten-year band for the assets offences, the fine being
   a liability under s. 5B(2) and compulsory under s. 5C.
8. **Federal Investigation Agency Act, 1974 (VIII of 1975)** — Sub-Inspector floor and
   the Director-General's authorization for arrest without warrant; property restraint
   orders and the one-year penalty; indemnity; the Schedule's coverage of corruption.
9. **Prevention of Gambling Act, 1977 (XXVIII of 1977)** — penalty bands of ss. 3–7 with
   the s. 3 floors; search powers and the exemption of women; the territorial footnotes.
10. **Notaries Ordinance, 1961 (XIX of 1961)** — three-year certificate and renewal, the
    six-year / three-year re-appointment rule, removal grounds, three-month penalty.
11. **Suits Valuation Act, 1887 (VII of 1887)** — equality of court-fee and
    jurisdictional value under s. 8, the land-value cap of s. 4, the High Court's s. 9
    power, and the s. 11 gate on valuation objections in appeal and revision.
12. **Fatal Accidents Act, 1855 (XIII of 1855)** — the action for wrongful death, the
    four beneficiary classes as extended by s. 4, the single-action bar, the estate
    claim, and division of the damages after costs.

Two further federal statutes are quoted, from their own official PDFs, only where they
overlay those twelve: the **Abolition of the Punishment of Whipping Act, 1996 (VII of
1996)**, s. 3, on prison whipping; and the **Limitation Act, 1908 (IX of 1908)**,
ss. 12(2), 15(2) and 29(2), on the Police Order suit clock and the contempt appeal
clock.

Conventions. Every timeliness predicate enforces chronological order (`trigger ≤
action`) and is inclusive of its last unit, the trigger unit being excluded. Clocks keep
the statute's own unit (hours, days, months or years as abstract indices; no calendar
conversion is attempted). Imprisonment is in whole months and fines in rupees. Fractional
thresholds are met only by the next whole member and guard against an empty body. Where
a provision is silent, ambiguous or internally inconsistent the docstring says so and
names any reading the model adopts; facts that require judgment (good faith, opinion,
satisfaction, materiality) are inputs. Each formalized rule sits below the verbatim
`StatutoryText` it rests on; where the PDF prints U+037E for a semicolon the quotation
keeps that character. Every theorem is kernel-checked and depends on no axioms. -/

namespace Statutes.CriminalJusticeAndCourts

private def lpPdf : String :=
  "pdfs/administrator5d15510c6d8f928c6bbc3c27f313e44c-5abca456c4d9.pdf"

private def poPdf : String :=
  "pdfs/administrator91032d4ee5bd880388b96d54d5540865-95d54d48fd6a.pdf"

private def paPdf : String :=
  "pdfs/administrator21f5d7789eda7210fd6bbbb77b49375e-0bfe370f7aca.pdf"

private def prPdf : String :=
  "pdfs/administrator169829d77aa24cbd19baeb40776f2a89-4a13d223d10d.pdf"

private def pbPdf : String :=
  "pdfs/administratorc59339c610e14042c34043be418621f7-61e0c8d3f663.pdf"

private def ccPdf : String :=
  "pdfs/administratorc5fa23fb5d3bbbcfb48f8fe1f13cd312-974802323181.pdf"

private def pcPdf : String :=
  "pdfs/administrator6b1051bf89aaeb5e9afc3cf2b141fc0b-3f1ca07c6efe.pdf"

private def fiaPdf : String :=
  "pdfs/administratordfe187919a2c974a87c531b9e0acd032-6ca244f0fc0d.pdf"

private def gmPdf : String :=
  "pdfs/administrator48b15bbf10a56b9cafa2aecc7da033da-c16bde32bb6f.pdf"

private def ntPdf : String :=
  "pdfs/administrator1c90220dff082736b76ee7037c41bd8c-9c3d9a2c6688.pdf"

private def svPdf : String :=
  "pdfs/administrator165ac315d2401298f0e4c29fc62b16b5-3cc53dafd7f8.pdf"

private def faPdf : String :=
  "pdfs/administratorce4c3de80f90b28e7c9548a78fb717c2-33eb7226dec7.pdf"

/-- Abolition of the Punishment of Whipping Act, 1996 (overlay on the Prisons Act). -/
private def wpPdf : String :=
  "pdfs/administratorb0f20899a54bf55feeef52b006436462-ac8e0f064b9e.pdf"

/-- Limitation Act, 1908 (overlay on the Police Order and Contempt clocks). -/
private def laPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

/-! ## 0. Shared kernel-checked Boolean, clock, quorum and sentence-band primitives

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

private theorem z_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

private theorem z_or_true_right (a : Bool) : (a || true) = true := by
  cases a <;> rfl

private theorem z_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans ih (Nat.le_succ (a + b))

/-- An action at `action` after a statutory trigger at `trigger` is timely under an
inclusive clock of `limit` units iff `trigger ≤ action ≤ trigger + limit`. The trigger
unit itself is excluded from the count (General Clauses Act reading of `"within … of"` /
`"from"`), and the chronological lower bound stops a pre-trigger act from testing as
timely. The unit (hours, days, months, years) is fixed by each caller. -/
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

/-- A step taken at `action` satisfies a lead-time requirement of at least `minBefore`
units before `event` iff `action + minBefore ≤ event`. -/
def beforeDeadline (action event minBefore : Nat) : Bool :=
  decide (action + minBefore ≤ event)

/-- **Lead-time boundary:** acting exactly `minBefore` units ahead suffices; one unit
later does not. -/
theorem beforeDeadline_boundary (a minBefore : Nat) :
    beforeDeadline a (a + minBefore) minBefore = true ∧
    beforeDeadline (a + 1) (a + minBefore) minBefore = false := by
  have hlt : a + minBefore < a + 1 + minBefore := by
    rw [Nat.add_assoc, Nat.add_comm 1 minBefore, ← Nat.add_assoc]
    exact Nat.lt_succ_self (a + minBefore)
  exact ⟨decide_eq_true (Nat.le_refl (a + minBefore)),
         decide_eq_false (Nat.not_le_of_gt hlt)⟩

/-- Fractional quorum / threshold `num/den` of `total`, met by `present`:
`0 < total`, `present ≤ total`, and `num * total ≤ den * present` (no rounding rule is
imported: a fractional threshold is met only by the next whole member). -/
def fractionMet (num den total present : Nat) : Bool :=
  decide (0 < total) && decide (present ≤ total) && decide (num * total ≤ den * present)

/-- **Zero-membership guard:** no fraction of an empty body is ever met. -/
theorem fractionMet_zero_total (num den present : Nat) :
    fractionMet num den 0 present = false := rfl

/-- How a penal provision combines imprisonment and fine.
* `eitherOrBoth` — `"imprisonment …, or with fine …, or with both"`.
* `imprisonmentAndFine` — `"imprisonment … and with fine"` (read conjunctively).
* `imprisonmentWithLiabilityToFine` — `"imprisonment … and shall also be liable to
  fine"`: the term is compulsory, the fine is a liability the court may or may not
  impose.
* `imprisonmentOnly` — the provision names imprisonment alone.
* `fineOnly` — the provision names a fine alone. -/
inductive PenaltyMode where
  | eitherOrBoth
  | imprisonmentAndFine
  | imprisonmentWithLiabilityToFine
  | imprisonmentOnly
  | fineOnly
  deriving DecidableEq, Repr

/-- A statutory sentence band. Imprisonment is in whole months and fines in rupees, so
sub-month terms are outside the model's granularity. `minMonths` / `minFineRs` are the
statutory floors (0 when none is stated); `maxFineRs = none` means the provision states
no fine ceiling. -/
structure SentenceBand where
  minMonths : Nat
  maxMonths : Nat
  minFineRs : Nat
  maxFineRs : Option Nat
  mode      : PenaltyMode
  deriving DecidableEq, Repr

def termWithin (b : SentenceBand) (months : Nat) : Bool :=
  decide (b.minMonths ≤ months) && decide (months ≤ b.maxMonths)

def fineWithin (b : SentenceBand) (fineRs : Nat) : Bool :=
  decide (b.minFineRs ≤ fineRs) &&
    (match b.maxFineRs with
     | some f => decide (fineRs ≤ f)
     | none => true)

/-- Whether the sentence `(months, fineRs)` is within the band. A limb that is not
imposed is recorded as `0`; a limb that is imposed must respect its floor and ceiling. -/
def sentenceLawful (b : SentenceBand) (months fineRs : Nat) : Bool :=
  match b.mode with
  | .eitherOrBoth =>
      (decide (0 < months) || decide (0 < fineRs)) &&
      (decide (months = 0) || termWithin b months) &&
      (decide (fineRs = 0) || fineWithin b fineRs)
  | .imprisonmentAndFine =>
      decide (0 < months) && decide (0 < fineRs) && termWithin b months && fineWithin b fineRs
  | .imprisonmentWithLiabilityToFine =>
      decide (0 < months) && termWithin b months &&
      (decide (fineRs = 0) || fineWithin b fineRs)
  | .imprisonmentOnly =>
      decide (0 < months) && decide (fineRs = 0) && termWithin b months
  | .fineOnly =>
      decide (months = 0) && decide (0 < fineRs) && fineWithin b fineRs

/-- **`(0, 0)` is never a sentence** under any mode. -/
theorem sentenceLawful_zero_rejected (b : SentenceBand) :
    sentenceLawful b 0 0 = false := by
  cases b with
  | mk minM maxM minF maxF mode => cases mode <;> rfl

/-- **Universal imprisonment ceiling:** no sentence within a band exceeds its
`maxMonths`, whatever the mode. -/
theorem sentenceLawful_term_le {b : SentenceBand} {m f : Nat}
    (h : sentenceLawful b m f = true) : m ≤ b.maxMonths := by
  cases b with
  | mk minM maxM minF maxF mode =>
    cases mode with
    | eitherOrBoth =>
      cases z_or_elim (z_and_right (z_and_left h)) with
      | inl h0 =>
        have hm : m = 0 := of_decide_eq_true h0
        rw [hm]; exact Nat.zero_le _
      | inr ht => exact of_decide_eq_true (z_and_right ht)
    | imprisonmentAndFine =>
      exact of_decide_eq_true (z_and_right (z_and_right (z_and_left h)))
    | imprisonmentWithLiabilityToFine =>
      exact of_decide_eq_true (z_and_right (z_and_right (z_and_left h)))
    | imprisonmentOnly =>
      exact of_decide_eq_true (z_and_right (z_and_right h))
    | fineOnly =>
      have hm : m = 0 := of_decide_eq_true (z_and_left (z_and_left h))
      rw [hm]; exact Nat.zero_le _

/-- **Universal imprisonment floor:** whenever imprisonment is imposed it is at least
the band's `minMonths`. -/
theorem sentenceLawful_term_ge {b : SentenceBand} {m f : Nat}
    (h : sentenceLawful b m f = true) (hpos : 0 < m) : b.minMonths ≤ m := by
  cases b with
  | mk minM maxM minF maxF mode =>
    cases mode with
    | eitherOrBoth =>
      cases z_or_elim (z_and_right (z_and_left h)) with
      | inl h0 =>
        have hm : m = 0 := of_decide_eq_true h0
        rw [hm] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
      | inr ht => exact of_decide_eq_true (z_and_left ht)
    | imprisonmentAndFine =>
      exact of_decide_eq_true (z_and_left (z_and_right (z_and_left h)))
    | imprisonmentWithLiabilityToFine =>
      exact of_decide_eq_true (z_and_left (z_and_right (z_and_left h)))
    | imprisonmentOnly =>
      exact of_decide_eq_true (z_and_left (z_and_right h))
    | fineOnly =>
      have hm : m = 0 := of_decide_eq_true (z_and_left (z_and_left h))
      rw [hm] at hpos; exact absurd hpos (Nat.lt_irrefl 0)

/-- **Universal fine ceiling:** where the band states a fine ceiling `F`, no sentence
within it carries a larger fine. -/
theorem sentenceLawful_fine_le {b : SentenceBand} {m f F : Nat}
    (hF : b.maxFineRs = some F) (h : sentenceLawful b m f = true) : f ≤ F := by
  cases b with
  | mk minM maxM minF maxF mode =>
    have hF' : maxF = some F := hF
    subst hF'
    cases mode with
    | eitherOrBoth =>
      cases z_or_elim (z_and_right h) with
      | inl h0 =>
        have hf : f = 0 := of_decide_eq_true h0
        rw [hf]; exact Nat.zero_le _
      | inr hw => exact of_decide_eq_true (z_and_right hw)
    | imprisonmentAndFine => exact of_decide_eq_true (z_and_right (z_and_right h))
    | imprisonmentWithLiabilityToFine =>
      cases z_or_elim (z_and_right h) with
      | inl h0 =>
        have hf : f = 0 := of_decide_eq_true h0
        rw [hf]; exact Nat.zero_le _
      | inr hw => exact of_decide_eq_true (z_and_right hw)
    | imprisonmentOnly =>
      have hf : f = 0 := of_decide_eq_true (z_and_right (z_and_left h))
      rw [hf]; exact Nat.zero_le _
    | fineOnly => exact of_decide_eq_true (z_and_right (z_and_right h))

/-- **Conjunctive mode:** an `imprisonmentAndFine` sentence always carries both limbs. -/
theorem sentenceLawful_and_mode_both_positive {b : SentenceBand} {m f : Nat}
    (hm : b.mode = .imprisonmentAndFine) (h : sentenceLawful b m f = true) :
    0 < m ∧ 0 < f := by
  cases b with
  | mk minM maxM minF maxF mode =>
    have hm' : mode = .imprisonmentAndFine := hm
    subst hm'
    have h1 := z_and_left (z_and_left h)
    exact ⟨of_decide_eq_true (z_and_left h1), of_decide_eq_true (z_and_right h1)⟩

/-- **Liability-to-fine mode:** an `imprisonmentWithLiabilityToFine` sentence always
carries imprisonment; nothing is implied about the fine limb. -/
theorem sentenceLawful_liability_mode_term_positive {b : SentenceBand} {m f : Nat}
    (hm : b.mode = .imprisonmentWithLiabilityToFine) (h : sentenceLawful b m f = true) :
    0 < m := by
  cases b with
  | mk minM maxM minF maxF mode =>
    have hm' : mode = .imprisonmentWithLiabilityToFine := hm
    subst hm'
    exact of_decide_eq_true (z_and_left (z_and_left h))

/-! ## 1. Legal Practitioners and Bar Councils Act, 1973 (Act No. XXXV of 1973)

Verified against the official consolidated PDF (footer `RGN:02-09-2025`, incorporating
Act XXIV of 2025). The Act fixes no quorum for Bar Councils, committees or Tribunals
(left to rules under ss. 55–56), no standing period for Supreme Court enrolment (s. 28
delegates the conditions to Pakistan Bar Council rules) and no monetary ceiling on the
s. 41(1) disciplinary penalties, so none is modelled. -/

def lpTermText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 4 and its proviso"
    pdfFile := lpPdf
    pdfPage := 8
    verbatim := "4. Term of Bar Council. The term of every Bar Council shall be five years beginning on the first day of January following the general elections to the Provincial Bar Councils ; and at the end of each term the members of the Bar Council shall cease to hold office: | Provided that the next elections of the Provincial Bar Councils and Islamabad Bar Council shall be held between the 1st October, 2020 and the 31st December, 2020 and term of the next Provincial Bar Councils and Islamabad Bar Council shall commence from the 1st January, 2021." }

/-- Every Bar Council sits for five years from 1 January following the general
elections to the Provincial Bar Councils (s. 4). -/
def lpBarCouncilTermYears : Nat := 5

/-- A term beginning on 1 January of `firstYear` covers the calendar years
`firstYear … firstYear + 4`. -/
def lpTermCoversYear (firstYear year : Nat) : Bool :=
  decide (firstYear ≤ year) && decide (year < firstYear + lpBarCouncilTermYears)

/-- **Five-year term anchored by the s. 4 proviso:** the Provincial and Islamabad Bar
Council term that commenced on 1 January 2021 covers 2021–2025 and not 2026, and no
year before its commencement. -/
theorem lpTerm_2021_boundary :
    lpTermCoversYear 2021 2021 = true ∧
    lpTermCoversYear 2021 2025 = true ∧
    lpTermCoversYear 2021 2026 = false ∧
    lpTermCoversYear 2021 2020 = false := by
  decide

def lpProvincialCompositionText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 5(1)–(2)"
    pdfFile := lpPdf
    pdfPage := 9
    verbatim := "Each Provincial Bar Council and Islamabad Bar Council shall consist of (a) the Advocate-General of the Province | ex-officio; and | members as may be elected by the advocates on the Provincial roll | from amongst themselves. | (2) The number of members to be elected to the Provincial Bar Councils shall be as follows:___ (a) Punjab Bar Council … 75 Sindh Bar Council … 33 N.W.F.P. Bar Council … 28 Balochistan Bar Council … 08; | Islamabad Bar Council … 05; and | (b) the district-wise allocation of seats referred to in clause (a) for respective Provincial Bar Councils shall be in accordance with the Schedule annexed hereto." }

def lpChairmanNotMemberText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 2(ee), (h)"
    pdfFile := lpPdf
    pdfPage := 7
    verbatim := "(ee) “member”, in relation to a Bar Council, does not include the Chairman thereof; | (h) “Provincial Bar Council” means a Provincial Bar Council of a Province and includes the Islamabad Bar Council;" }

/-- The five Councils that s. 2(h) brings under `"Provincial Bar Council"`. Section
5(2)(a) still calls the third one the `"N.W.F.P. Bar Council"`; the Schedule heads the
same Council `"Khyber Pakhtunkhwa Bar Council"`. -/
inductive LpCouncil where
  | punjab
  | sindh
  | khyberPakhtunkhwa
  | balochistan
  | islamabad
  deriving DecidableEq, Repr

/-- Elected members of each Council (s. 5(2)(a)). The Advocate-General sits ex officio
(s. 5(1)(a)) as Chairman (s. 6(2)) and is not a `"member"` (s. 2(ee)). -/
def lpElectedSeats : LpCouncil → Nat
  | .punjab => 75
  | .sindh => 33
  | .khyberPakhtunkhwa => 28
  | .balochistan => 8
  | .islamabad => 5

/-- Persons composing a Council under s. 5(1): the elected members plus the
Advocate-General ex officio. -/
def lpCouncilSize (c : LpCouncil) : Nat := lpElectedSeats c + 1

/-- **Section 5(2)(a) totals:** 149 elected seats across the five Councils, and each
Council is one larger than its elected membership. -/
theorem lpElectedSeats_total :
    lpElectedSeats .punjab + lpElectedSeats .sindh + lpElectedSeats .khyberPakhtunkhwa +
      lpElectedSeats .balochistan + lpElectedSeats .islamabad = 149 ∧
    lpCouncilSize .punjab = 76 ∧ lpCouncilSize .islamabad = 6 := by
  decide

def lpSchedulePunjabAText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Schedule, Punjab Bar Council, Group I"
    pdfFile := lpPdf
    pdfPage := 37
    verbatim := "PUNJAB BAR COUNCIL Group of Districts-I Name of District Seats (1) Bahawal Nagar … 01 (2) Bahawalpur … 03 (3) Rahim Yar Khan … 02" }

def lpSchedulePunjabBText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Schedule, Punjab Bar Council, Groups II–VI"
    pdfFile := lpPdf
    pdfPage := 38
    verbatim := "Group of Districts-II Name of District Seats (1) Dera Ghazi Khan … 01 (2) Layah … 01 (3) Muzaffargarh … 02 (4) Rajanpur … 01 | Group of Districts-III Name of District: Seats (1) Khanewal … 02 (2) Lodhran … 01 (3) Multan … 04 (4) Vehari … 02 | Group of Districts-IV Name of District: Seats (1) Chiniot … 01 (2) Faisalabad … 04 (3) Jhang (4) Toba Tek Singh … 01 01 | Group of Districts-V Name of District Seats (1) Attack … 01 (2) Chakwal … 01 | (4) Jhelum … 01 (5) Rawalpindi … 04 Group of Districts-VI Name of District Seats (1) Bhakkar … 01 (2) Khushab … 01 (3) Mianwali … 01 (4) Sargodha … 02" }

def lpSchedulePunjabCText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Schedule, Punjab Bar Council, Groups VII–IX"
    pdfFile := lpPdf
    pdfPage := 39
    verbatim := "Group of Districts-VII Name of District Seats (1) Gujranwala … 03 (2) Gujrat … 02 (3) Hafizabad … 01 (4) Mandi Bahauddin … 01 (5) Narowal … 01 (6) Sialkot … 02 | Group of Districts-VIII Name of District: Seats (1) Kasur … 02 (2) Lahore … 16 (3) Nankana Sahib … 01 (4) Sheikhupura … 01 | Group of Districts-IX Name of District: (1) Okara (2) Pakpattan (3) Sahiwal …. …. …. …. Seats 02 01 02" }

private def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Total of a Schedule table given as one list of district seat counts per group. -/
def lpScheduleTotal : List (List Nat) → Nat
  | [] => 0
  | g :: gs => sumNat g + lpScheduleTotal gs

/-- Punjab seats as printed, group by group (I–IX). Group IV prints Jhang and Toba Tek
Singh with one seat each; Group V item (3) is an omitted entry (`* * *`) carrying no
seats; Group IX prints Okara 02, Pakpattan 01, Sahiwal 02. -/
def lpPunjabSchedule : List (List Nat) :=
  [[1, 3, 2], [1, 1, 2, 1], [2, 1, 4, 2], [1, 4, 1, 1], [1, 1, 1, 4], [1, 1, 1, 2],
   [3, 2, 1, 1, 1, 2], [2, 16, 1, 1], [2, 1, 2]]

/-- **Drafting discrepancy in the consolidated text:** the Punjab Schedule as printed
allocates 74 seats across its nine groups, one short of the 75 members that s. 5(2)(a)
directs to be elected (Group V prints an omitted item (3) with no seat count). The model
records both figures and does not choose between them. -/
theorem lpPunjabSchedule_one_short_of_section_5 :
    lpScheduleTotal lpPunjabSchedule = 74 ∧
    lpScheduleTotal lpPunjabSchedule + 1 = lpElectedSeats .punjab := by
  decide

def lpScheduleSindhAText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Schedule, Sindh Bar Council, Groups I–III"
    pdfFile := lpPdf
    pdfPage := 39
    verbatim := "SINDH BAR COUNCIL Group of Districts-I Name of District Seats (1) Karachi (South) …. 06 (2) Karachi (Central) …. 04 (3) Karachi (East) …. 04 (4) Karachi (West) …. 01 (5) Malir …. 01 Group of Districts-II Name of District Seats (1) Badin + Thatta …. 01 (2) Dadu …. 01 (3) Hyderabad …. 03 Group of Districts-III Name of District Seats (1) Sukkur …. 02 (2) Ghotki …. 01 (3) Khairpur …. 01 (4) Naushero Feroz …. 01 (5) Nawab Shah …. 01" }

def lpScheduleSindhBText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Schedule, Sindh Bar Council, Groups IV–V"
    pdfFile := lpPdf
    pdfPage := 40
    verbatim := "Group of Districts-IV Name of District Seats (1) Jaccobabad …. 01 (2) Larkana …. 02 (3) Shikarpur …. 01 Group of Districts-V Name of District Seats (1) Mirpur Khas …. 01 (2) Sanghar …. 01" }

def lpSindhSchedule : List (List Nat) :=
  [[6, 4, 4, 1, 1], [1, 1, 3], [2, 1, 1, 1, 1], [1, 2, 1], [1, 1]]

def lpScheduleKpAText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Schedule, Khyber Pakhtunkhwa Bar Council, Groups I–V"
    pdfFile := lpPdf
    pdfPage := 40
    verbatim := "Khyber Pakhtunkhwa Bar Council Group of Districts-I Name of District Seats (1) Peshawar + Khyber …. 07 (2) Charsada + Mohmand …. 01 (3) Nowshera …. 01 Group of Districts-II Name of District Seats (1) Mardan …. 02 (2) Swabi …. 01 Group of Districts-III Name of District Seats (1) Kohat + Hangu + Orakzai + Kurram …. 01 (2) Karak …. 01 Group of Districts-IV Name of District Seats (1) D.I. Khan + Tank + South Waziristan …. 02 (2) Bannu + North Waziristan …. 01 (3) Lakki Marwat …. 01 Group of Districts-V Name of District Seats (1) Haripur …. 01 (2) Abbottabad.… 02 (3) Mansehra + Batagram+ Toorghar+ Upper Kohistan+ Lower Kohistan+ Kolai Palas …. 02" }

def lpScheduleKpBText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Schedule, Khyber Pakhtunkhwa Bar Council, Group VI"
    pdfFile := lpPdf
    pdfPage := 41
    verbatim := "Group of Districts-VI Name of District Seats (1) Mingora (Swat) …. 01 (2) Shangla (Alipuri) …. 01 (3) Daggar (Buner) +Malakand at Batkhela …. 01 (4) Timargara (Dir)+ Dir Bala+ Bajour …. 01 (5) Chitral Upper+ Chitral Lower …. 01" }

/-- Group V prints Haripur 01, Abbottabad 02 and the Mansehra cluster 02. -/
def lpKpSchedule : List (List Nat) :=
  [[7, 1, 1], [2, 1], [1, 1], [2, 1, 1], [1, 2, 2], [1, 1, 1, 1, 1]]

def lpScheduleBalochistanIslamabadText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Schedule, Balochistan Bar Council and Islamabad Bar Council"
    pdfFile := lpPdf
    pdfPage := 41
    verbatim := "BALOCHISTAN BAR COUNCIL GROUP OF DISTRICTS-I Name of Districts Seats Quetta + Chaghi + Noshki + Pashin +Killa Abdullah 04 GROUP OF DISTRICTS-II Name of District Seat Zhob+Loralai+Killa Saifullah +Ziarat +Musakhel and Barkhran 01 GROUP OF DISTRICTS-III Name of Districts Seat Kech+Panjgor+Gawadar and Lasbela 01 GROUP OF DISTRICTS-IV Name of Districts Seat Kalat+Khuzdar+Mastung+Kharan and Awaran 01 GROUP OF DISTRICTS-V Name of Districts Seat Sibi+Bolan+Nasirabad+Jafarabad+ Jhal Magsi+Kohlu and Dera Bugti 01 | Islamabad Bar Council Name of the District Seats Islamabad 05" }

def lpBalochistanSchedule : List (List Nat) := [[4], [1], [1], [1], [1]]

def lpIslamabadSchedule : List (List Nat) := [[5]]

/-- **The other four Schedule tables reconcile exactly with s. 5(2)(a):** Sindh 33,
Khyber Pakhtunkhwa 28, Balochistan 8, Islamabad 5. -/
theorem lpSchedule_matches_section_5_outside_punjab :
    lpScheduleTotal lpSindhSchedule = lpElectedSeats .sindh ∧
    lpScheduleTotal lpKpSchedule = lpElectedSeats .khyberPakhtunkhwa ∧
    lpScheduleTotal lpBalochistanSchedule = lpElectedSeats .balochistan ∧
    lpScheduleTotal lpIslamabadSchedule = lpElectedSeats .islamabad := by
  decide

def lpProvincialQualificationHeadText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 5A (opening words)"
    pdfFile := lpPdf
    pdfPage := 9
    verbatim := "5A. Qualifications for membership of a Provincial Bar Council and the Islamabad Bar Council. | A person shall be qualified to be elected as a member of a Provincial Bar Council and the Islamabad Bar Council if he," }

def lpProvincialQualificationText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 5A(a)–(d)"
    pdfFile := lpPdf
    pdfPage := 10
    verbatim := "(a) is on the roll of advocates of High Court maintained by the concerned Provincial Bar Council and Islamabad Bar Council for not less than ten years; (b) has, on the day of filing of the nomination paper, been an advocate for not less than fifteen years, and has individually conducted not less than thirty decided cases; (c) has cleared all the dues payable by him to the Provincial Bar Council and Islamabad Bar Council; and (d) has been a voter member of a Bar Association falling in the district, or districts in the case of Karachi, from where he is a candidate for a period of not less than five years." }

/-- Facts about a candidate for a Provincial or the Islamabad Bar Council (s. 5A), in
completed years on the nomination day. -/
structure LpProvincialCandidate where
  yearsOnHighCourtRoll : Nat
  yearsAsAdvocate : Nat
  decidedCasesIndividuallyConducted : Nat
  duesCleared : Bool
  yearsVoterMemberOfDistrictBar : Nat
  deriving DecidableEq, Repr

/-- Section 5A: all four limbs are cumulative (`"; and"`). -/
def lpProvincialCandidateQualified (c : LpProvincialCandidate) : Bool :=
  decide (10 ≤ c.yearsOnHighCourtRoll) && decide (15 ≤ c.yearsAsAdvocate) &&
  decide (30 ≤ c.decidedCasesIndividuallyConducted) && c.duesCleared &&
  decide (5 ≤ c.yearsVoterMemberOfDistrictBar)

/-- **Section 5A floors are each necessary:** the candidate exactly on every floor
qualifies, and dropping any one limb by a single unit (or leaving dues unpaid)
disqualifies. -/
theorem lpProvincialCandidate_floors :
    lpProvincialCandidateQualified ⟨10, 15, 30, true, 5⟩ = true ∧
    lpProvincialCandidateQualified ⟨9, 15, 30, true, 5⟩ = false ∧
    lpProvincialCandidateQualified ⟨10, 14, 30, true, 5⟩ = false ∧
    lpProvincialCandidateQualified ⟨10, 15, 29, true, 5⟩ = false ∧
    lpProvincialCandidateQualified ⟨10, 15, 30, false, 5⟩ = false ∧
    lpProvincialCandidateQualified ⟨10, 15, 30, true, 4⟩ = false := by
  decide

def lpPbcQualificationText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 11A"
    pdfFile := lpPdf
    pdfPage := 14
    verbatim := "11A. Qualifications for membership of Pakistan Bar Council. - A person shall be qualified to be elected as a member of the Pakistan Bar Council if he- (a) is on the roll of advocates of the Supreme Court maintained by the Pakistan Bar Council for not less than five years ; (b) has, on the day of the filing of the nomination paper, been an advocate for not less than twenty years; and (c) has cleared all the dues payable by him to the Pakistan Bar Council." }

structure LpPbcCandidate where
  yearsOnSupremeCourtRoll : Nat
  yearsAsAdvocate : Nat
  duesCleared : Bool
  deriving DecidableEq, Repr

/-- Section 11A: five years on the Supreme Court roll, twenty years as an advocate, and
no dues outstanding. -/
def lpPbcCandidateQualified (c : LpPbcCandidate) : Bool :=
  decide (5 ≤ c.yearsOnSupremeCourtRoll) && decide (20 ≤ c.yearsAsAdvocate) && c.duesCleared

/-- **Section 11A floors:** 5 years on the Supreme Court roll and 20 years' standing are
each necessary. The 20-year standing floor is five years above the Provincial 15-year
floor of s. 5A(b). -/
theorem lpPbcCandidate_floors :
    lpPbcCandidateQualified ⟨5, 20, true⟩ = true ∧
    lpPbcCandidateQualified ⟨4, 20, true⟩ = false ∧
    lpPbcCandidateQualified ⟨5, 19, true⟩ = false ∧
    lpPbcCandidateQualified ⟨5, 20, false⟩ = false := by
  decide

def lpProvincialDisqualificationText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 5B"
    pdfFile := lpPdf
    pdfPage := 10
    verbatim := "5B. Disqualifications for membership of a Provincial Bar Council and the Islamabad Bar Council. | A person shall be disqualified to be elected as a member of a Provincial Bar Council and the Islamabad Bar Council if he,__ (a) was dismissed or removed from the service of Government or of a public statutory corporation; or (b) has been convicted for an offence involving moral turpitude, sentenced to imprisonment for a term of not less than two years, except the one released five years ago; or (c) has furnished false information for the purposes of enrollment with a Bar Council; or (d) has been found guilty of professional misconduct; or (e) has been declared a tout; or (f) is an undischarged insolvent; or (g) is guilty of violating the Code of Conduct for the Bar Councils elections framed under section 55(a) of this Act." }

def lpPbcDisqualificationText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 11B"
    pdfFile := lpPdf
    pdfPage := 14
    verbatim := "11B. Disqualifications for membership of Pakistan Bar Council. - A person shall be disqualified to be elected as a member of the Pakistan Bar Council if he- (a) was dismissed or removed from the service of Government or of a public statutory corporation; or (b) has been convicted for an offence involving moral turpitude; or (c) has been found guilty of professional misconduct; or (d) has been declared a tout; or (e) is an undischarged insolvent." }

/-- The moral-turpitude limb, the only one that differs between the two lists.
`yearsSinceRelease = none` means the person has not been released. -/
structure LpConviction where
  moralTurpitude : Bool
  sentenceYears : Nat
  yearsSinceRelease : Option Nat
  deriving DecidableEq, Repr

/-- Section 5B(b) (as substituted in 2025), read as: a moral-turpitude conviction
disqualifies when the sentence is at least two years, unless the person was released at
least five years ago. The clause is compressed (`"except the one released five years
ago"`); treating five years as a minimum elapsed period is a modelling reading. -/
def lpProvincialConvictionBar (c : LpConviction) : Bool :=
  c.moralTurpitude && decide (2 ≤ c.sentenceYears) &&
    (match c.yearsSinceRelease with
     | some y => decide (y < 5)
     | none => true)

/-- Section 11B(b): any conviction for an offence involving moral turpitude, with no
sentence floor and no lapse of time. -/
def lpPbcConvictionBar (c : LpConviction) : Bool := c.moralTurpitude

/-- **The Provincial bar is strictly narrower than the Pakistan Bar Council bar:**
whenever s. 5B(b) bars a candidate s. 11B(b) bars him too, but a one-year sentence, or a
two-year sentence followed by five years at liberty, bars only under s. 11B(b). -/
theorem lpConvictionBar_provincial_narrower (c : LpConviction)
    (h : lpProvincialConvictionBar c = true) : lpPbcConvictionBar c = true :=
  z_and_left (z_and_left h)

theorem lpConvictionBar_gap_cases :
    lpProvincialConvictionBar ⟨true, 1, none⟩ = false ∧
    lpPbcConvictionBar ⟨true, 1, none⟩ = true ∧
    lpProvincialConvictionBar ⟨true, 2, some 5⟩ = false ∧
    lpProvincialConvictionBar ⟨true, 2, some 4⟩ = true ∧
    lpProvincialConvictionBar ⟨true, 2, none⟩ = true := by
  decide

def lpViceChairmanText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 6(4), (8)"
    pdfFile := lpPdf
    pdfPage := 11
    verbatim := "(4) Subject to the provisions of sub-section (8), the election of the Vice-Chairman shall be held as soon as may be after the commencement of every year and in any case not later than the thirty-first day of January. | (8) Where the office of a Vice-Chairman becomes vacant, an election to the vacant office shall be held within thirty days of the office becoming vacant." }

/-- The annual Vice-Chairman election must fall on 1–31 January (day of the year
1–31); s. 12(3) sets the same rule for the Pakistan Bar Council. -/
def lpViceChairmanAnnualElectionTimely (dayOfYear : Nat) : Bool :=
  decide (1 ≤ dayOfYear) && decide (dayOfYear ≤ 31)

def lpViceChairmanVacancyDays : Nat := 30

/-- A casual vacancy in the office is filled by election within thirty days of the
vacancy (ss. 6(8), 12(7)). -/
def lpViceChairmanVacancyElectionTimely (vacancyDay electionDay : Nat) : Bool :=
  withinWindow vacancyDay electionDay lpViceChairmanVacancyDays

/-- **Vice-Chairman clocks:** 31 January is the last annual day and 1 February is late;
day 30 after a vacancy is timely, day 31 is late, and an election dated before the
vacancy never counts. -/
theorem lpViceChairman_clocks (d : Nat) :
    lpViceChairmanAnnualElectionTimely 31 = true ∧
    lpViceChairmanAnnualElectionTimely 32 = false ∧
    lpViceChairmanAnnualElectionTimely 0 = false ∧
    lpViceChairmanVacancyElectionTimely d (d + 30) = true ∧
    lpViceChairmanVacancyElectionTimely d (d + 30 + 1) = false ∧
    lpViceChairmanVacancyElectionTimely (d + 1) d = false :=
  ⟨by decide, by decide, by decide, (withinWindow_boundary d 30).1,
   (withinWindow_boundary d 30).2, withinWindow_before_trigger (Nat.lt_succ_self d)⟩

def lpElectionNoticeText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 8"
    pdfFile := lpPdf
    pdfPage := 12
    verbatim := "No election of a member to a Provincial Bar Council and Islamabad Bar Council shall be called in question on the ground merely that due notice thereof has not been given to any person entitled to vote thereat, if notice of the date has, not less than thirty days before that date, been published in the official Gazette." }

def lpPbcElectionNoticeText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 11(3)"
    pdfFile := lpPdf
    pdfPage := 14
    verbatim := "(3) No election of a member to the Pakistan Bar Council shall be called in question on the ground merely that due notice thereof has not been given to any person entitled to vote thereat, if the notice of the date has, not less than thirty days before that date, been published in the official Gazette." }

def lpElectionNoticeMinDays : Nat := 30

/-- Gazette publication of the election date at least thirty days ahead shuts out a
challenge founded merely on want of individual notice (ss. 8, 11(3)). -/
def lpWantOfNoticeChallengeBarred (gazetteDay electionDay : Nat) : Bool :=
  beforeDeadline gazetteDay electionDay lpElectionNoticeMinDays

/-- **Thirty clear days of Gazette notice:** publication exactly 30 days ahead bars the
challenge; 29 days does not. -/
theorem lpElectionNotice_boundary (g : Nat) :
    lpWantOfNoticeChallengeBarred g (g + 30) = true ∧
    lpWantOfNoticeChallengeBarred (g + 1) (g + 30) = false :=
  beforeDeadline_boundary g 30

def lpProvincialCommitteesText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 10(1), (4)"
    pdfFile := lpPdf
    pdfPage := 13
    verbatim := "(a) an executive committee consisting of a Chairman and not more than five other members, to be elected by the Council from amongst its members; | (aa) a disciplinary committee consisting of not more than five members to be elected by the Council from amongst its members; and | (b) one or more enrolment committees, each consisting of a Judge of the High Court for the Province | nominated by the Chief Justice of that High Court, who shall be its Chairman, and two other members elected by the Council from amongst its members. | (4) The Chairman of every committee shall be entitled to vote and, in case of equality of votes among the members of the committee, shall have a second vote." }

def lpPbcCommitteesText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 15(1), (3)"
    pdfFile := lpPdf
    pdfPage := 17
    verbatim := "(a) a disciplinary committee consisting of a Judge of the Supreme Court nominated by the Chief Justice of Pakistan, who shall be its Chairman, and four other members elected by the Council from amongst its members: Provided that the Attorney-General for Pakistan shall not be a member of the disciplinary committee; | (b) an executive committee consisting of seven members elected by the Council from amongst its members; and (c) an enrolment committee consisting of a Judge of the Supreme Court nominated by the Chief Justice of Pakistan, who shall be its Chairman, and two other members elected by the Council from amongst its members. | (3) The Chairman of every committee shall be entitled to vote and, in case of equality of votes among the members of the committee, shall have a second vote." }

def lpTribunalText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 42"
    pdfFile := lpPdf
    pdfPage := 26
    verbatim := "The Pakistan Bar Council may constitute one or more Tribunals each consisting of two of its members elected by it for the purpose and a Judge of the Supreme Court nominated by the Chief Justice of Pakistan, who shall be the Chairman. | may constitute one or more Tribunals each consisting of two of its members elected by it for the purpose and a Judge of the High Court nominated by the Chief Justice of that Court, who shall be the Chairman." }

/-- Statutory standing bodies with a fixed or capped size. -/
inductive LpBody where
  | provincialExecutive
  | provincialDisciplinary
  | provincialEnrolment
  | pakistanDisciplinary
  | pakistanExecutive
  | pakistanEnrolment
  | tribunal
  deriving DecidableEq, Repr

/-- Largest lawful size of each body, counting its Chairman. The Provincial executive
(Chairman + at most five) and disciplinary (at most five) committees are capped; the
other bodies are of fixed size. -/
def lpBodyMaxSize : LpBody → Nat
  | .provincialExecutive => 6
  | .provincialDisciplinary => 5
  | .provincialEnrolment => 3
  | .pakistanDisciplinary => 5
  | .pakistanExecutive => 7
  | .pakistanEnrolment => 3
  | .tribunal => 3

/-- Bodies that must be chaired by a nominated Judge (High Court for Provincial bodies
and Provincial Tribunals, Supreme Court for Pakistan Bar Council bodies and Tribunals). -/
def lpBodyJudgeChaired : LpBody → Bool
  | .provincialEnrolment | .pakistanDisciplinary | .pakistanEnrolment | .tribunal => true
  | .provincialExecutive | .provincialDisciplinary | .pakistanExecutive => false

/-- **Composition arithmetic:** judge + 2 members = 3 for enrolment committees and
Tribunals; judge + 4 members = 5 for the Pakistan disciplinary committee; the Provincial
disciplinary committee, unlike its Pakistan counterpart, has no judicial Chairman. -/
theorem lpBody_sizes :
    1 + 2 = lpBodyMaxSize .provincialEnrolment ∧
    1 + 2 = lpBodyMaxSize .pakistanEnrolment ∧
    1 + 2 = lpBodyMaxSize .tribunal ∧
    1 + 4 = lpBodyMaxSize .pakistanDisciplinary ∧
    1 + 5 = lpBodyMaxSize .provincialExecutive ∧
    lpBodyJudgeChaired .pakistanDisciplinary = true ∧
    lpBodyJudgeChaired .provincialDisciplinary = false := by
  decide

/-- Committee voting (ss. 10(4), 15(3)): the Chairman votes like any member (so his vote
is already inside `votesFor` / `votesAgainst`) and, on an equality of votes, has a second
vote. `chairmanSecondVoteFor` is the side that second vote takes. -/
def lpCommitteeMotionCarried (votesFor votesAgainst : Nat) (chairmanSecondVoteFor : Bool) :
    Bool :=
  decide (votesAgainst < votesFor) || (decide (votesFor = votesAgainst) && chairmanSecondVoteFor)

/-- **Second vote decides only ties:** on equal votes the Chairman's second vote settles
the motion either way; off a tie it changes nothing. -/
theorem lpCommittee_second_vote (n : Nat) (second : Bool) :
    lpCommitteeMotionCarried n n true = true ∧
    lpCommitteeMotionCarried n n false = false ∧
    lpCommitteeMotionCarried (n + 1) n second = true ∧
    lpCommitteeMotionCarried n (n + 1) second = false := by
  have hirr : decide (n < n) = false := decide_eq_false (Nat.lt_irrefl n)
  have hlt : decide (n < n + 1) = true := decide_eq_true (Nat.lt_succ_self n)
  have hnlt : decide (n + 1 < n) = false :=
    decide_eq_false (Nat.not_lt_of_ge (Nat.le_succ n))
  have hne : decide (n = n + 1) = false :=
    decide_eq_false (Nat.ne_of_lt (Nat.lt_succ_self n))
  have heq : decide (n = n) = true := decide_eq_true rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (decide (n < n) || (decide (n = n) && true)) = true
    rw [hirr, heq]; rfl
  · show (decide (n < n) || (decide (n = n) && false)) = false
    rw [hirr, heq]; rfl
  · show (decide (n < n + 1) || (decide (n + 1 = n) && second)) = true
    rw [hlt]; rfl
  · show (decide (n + 1 < n) || (decide (n = n + 1) && second)) = false
    rw [hnlt, hne]; rfl

def lpPbcCompositionText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 11(1)"
    pdfFile := lpPdf
    pdfPage := 13
    verbatim := "The Pakistan Bar Council shall consist of the Attorney General for Pakistan, ex-officio and twenty-three members, who shall be elected on the basis of a single transferable vote by the members of the Provincial Bar Councils as hereinafter specified- | Baluchistan … … … … 1 The North-West Frontier Province | 4 The Punjab … … … 11 Sind … … … … … 6 Islamabad Capital Territory 01" }

/-- Electoral units returning members to the Pakistan Bar Council (s. 11(1)). -/
inductive LpPbcUnit where
  | baluchistan
  | northWestFrontierProvince
  | punjab
  | sind
  | islamabadCapitalTerritory
  deriving DecidableEq, Repr

def lpPbcSeats : LpPbcUnit → Nat
  | .baluchistan => 1
  | .northWestFrontierProvince => 4
  | .punjab => 11
  | .sind => 6
  | .islamabadCapitalTerritory => 1

def lpPbcElectedMembers : Nat := 23

/-- **Section 11(1) reconciles:** the unit allocation 1 + 4 + 11 + 6 + 1 equals the
`"twenty-three members"`; with the Attorney-General ex officio the Council is 24 persons;
and no single unit holds a majority of the elected members (Punjab's 11 is one short of
the 12 needed). -/
theorem lpPbc_composition :
    lpPbcSeats .baluchistan + lpPbcSeats .northWestFrontierProvince + lpPbcSeats .punjab +
      lpPbcSeats .sind + lpPbcSeats .islamabadCapitalTerritory = lpPbcElectedMembers ∧
    lpPbcElectedMembers + 1 = 24 ∧
    2 * lpPbcSeats .punjab < lpPbcElectedMembers ∧
    lpPbcElectedMembers < 2 * (lpPbcSeats .punjab + 1) := by
  decide

def lpAppealToPbcText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 13(2)–(3)"
    pdfFile := lpPdf
    pdfPage := 17
    verbatim := "(2) Any person aggrieved by an order or decision of a Provincial Bar Council and Islamabad Bar Council,the Supreme Court Bar Association or a Bar Association at the national level may, within thirty days of such order or decision, prefer an appeal to the Pakistan Bar Council, whose decision in such appeal shall be final. | (3) The provisions of sections 5 and 12 of the Limitation Act, 1908 (IX of 1908), shall apply to appeals under sub-section (2)." }

/-- An appeal clock to which ss. 5 and 12 of the Limitation Act, 1908 are applied. The
Limitation Act is not formalized here: `excludedDays` is the time s. 12 excludes (as
computed under that Act) and `delayCondoned` is the appellate forum's s. 5 decision,
both supplied by the caller. Condonation never validates an appeal dated before the
order. -/
def lpLimitationAppealTimely (limitDays triggerDay appealDay excludedDays : Nat)
    (delayCondoned : Bool) : Bool :=
  decide (triggerDay ≤ appealDay) &&
    (decide (appealDay ≤ triggerDay + limitDays + excludedDays) || delayCondoned)

def lpAppealToPbcDays : Nat := 30

/-- Section 13(2): thirty days from the order or decision of a Provincial or Islamabad
Bar Council, the Supreme Court Bar Association or a national Bar Association. -/
def lpAppealToPbcTimely (orderDay appealDay excludedDays : Nat) (delayCondoned : Bool) : Bool :=
  lpLimitationAppealTimely lpAppealToPbcDays orderDay appealDay excludedDays delayCondoned

def lpDisciplinaryAppealText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Sections 47(1), 48, 49, 50"
    pdfFile := lpPdf
    pdfPage := 29
    verbatim := "(1) Any person aggrieved by an order of a Provincial Tribunal under section 43 may, within sixty days from the date on which the order is communicated to him, prefer an appeal to the Pakistan Bar Council. | Any person aggrieved by an order made by the disciplinary committee of the Pakistan Bar Council under sub-section (3) of section 46 or sub-section (2) of section 47 or a final order of a Tribunal of the Pakistan Bar Council may, within sixty days from the date on which the order is communicated to him, prefer an appeal to the Supreme Court which may pass such order thereon as it may deem fit. | The provisions of sections 5 and 12 of the Limitation Act, 1908 (IX of 1908) shall, so far as may be, apply to appeals made under section 47 or section 48. | An appeal made under section 47 or section 48 shall not operate as a stay of the order appealed against" }

def lpDisciplinaryAppealDays : Nat := 60

/-- Sections 47–49: sixty days from communication of the order, for both the appeal to
the Pakistan Bar Council (from a Provincial Tribunal) and the further appeal to the
Supreme Court. -/
def lpDisciplinaryAppealTimely (communicatedDay appealDay excludedDays : Nat)
    (delayCondoned : Bool) : Bool :=
  lpLimitationAppealTimely lpDisciplinaryAppealDays communicatedDay appealDay excludedDays
    delayCondoned

/-- Section 50: neither appeal stays the order unless the appellate forum so directs for
sufficient cause. -/
def lpOrderStayedPendingAppeal (stayDirectedForSufficientCause : Bool) : Bool :=
  stayDirectedForSufficientCause

def lpComplaintRejectionAppealText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 41(5)"
    pdfFile := lpPdf
    pdfPage := 26
    verbatim := "(5) Any person whose complaint is rejected by the disciplinary committee under sub-section (4) may within thirty days of the day on which the order of the committee is communicated to him, prefer an appeal to the Tribunal, whose decision in such appeal shall be final." }

def lpComplaintRejectionAppealDays : Nat := 30

/-- Section 41(5): a complainant has thirty days from communication of the rejection to
appeal to the Tribunal. Neither s. 13(3) nor s. 49 extends ss. 5 and 12 of the Limitation
Act to this appeal, so the clock is modelled without exclusion or condonation inputs. -/
def lpComplaintRejectionAppealTimely (communicatedDay appealDay : Nat) : Bool :=
  withinWindow communicatedDay appealDay lpComplaintRejectionAppealDays

/-- **Appeal clocks of the Act (30 / 60 / 30 days):** each is inclusive of its last day
and late on the next, absent exclusion or condonation. -/
theorem lpAppeal_boundaries (d : Nat) :
    lpAppealToPbcTimely d (d + 30) 0 false = true ∧
    lpAppealToPbcTimely d (d + 31) 0 false = false ∧
    lpDisciplinaryAppealTimely d (d + 60) 0 false = true ∧
    lpDisciplinaryAppealTimely d (d + 61) 0 false = false ∧
    lpComplaintRejectionAppealTimely d (d + 30) = true ∧
    lpComplaintRejectionAppealTimely d (d + 30 + 1) = false := by
  have key : ∀ n : Nat, lpLimitationAppealTimely n d (d + n) 0 false = true ∧
      lpLimitationAppealTimely n d (d + (n + 1)) 0 false = false := by
    intro n
    refine ⟨?_, ?_⟩
    · show (decide (d ≤ d + n) && (decide (d + n ≤ d + n) || false)) = true
      rw [decide_eq_true (z_le_add_right d n), decide_eq_true (Nat.le_refl (d + n))]; rfl
    · show (decide (d ≤ d + n + 1) && (decide (d + n + 1 ≤ d + n) || false)) = false
      rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (d + n)))]
      exact z_and_false_right _
  exact ⟨(key 30).1, (key 30).2, (key 60).1, (key 60).2,
         (withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2⟩

/-- **Condonation and its limit:** a condoned appeal is timely however late, but no
appeal lodged before the order is ever timely, condoned or not. -/
theorem lpLimitationAppeal_condonation (n t a e : Nat) (c : Bool) :
    (t ≤ a → lpLimitationAppealTimely n t a e true = true) ∧
    (a < t → lpLimitationAppealTimely n t a e c = false) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show (decide (t ≤ a) && (decide (a ≤ t + n + e) || true)) = true
    rw [decide_eq_true h, z_or_true_right]; rfl
  · show (decide (t ≤ a) && (decide (a ≤ t + n + e) || c)) = false
    rw [decide_eq_false (Nat.not_le_of_gt h)]; rfl

def lpEnrolmentFeeSplitText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 17(2)"
    pdfFile := lpPdf
    pdfPage := 18
    verbatim := "(2) Every person applying for enrolment as an advocate or an advocate of the High Court shall pay one-third of the prescribed fee to the Pakistan Bar Council and the balance to the Provincial Bar Council concerned" }

/-- Exact one-third / balance split of the prescribed enrolment fee (no rounding rule is
stated, so the split is defined only when the fee divides by three). -/
def lpEnrolmentFeeSplit (fee pbcShare provincialShare : Nat) : Prop :=
  3 * pbcShare = fee ∧ pbcShare + provincialShare = fee

/-- **The Provincial Council's balance is exactly twice the Pakistan Bar Council's
share.** -/
theorem lpEnrolmentFeeSplit_two_to_one {fee p q : Nat} (h : lpEnrolmentFeeSplit fee p q) :
    q = 2 * p := by
  have h1 : p + q = p + 2 * p := by
    rw [h.2, ← h.1, Nat.succ_mul 2 p, Nat.add_comm]
  exact z_add_left_cancel h1

def lpClassesAndPracticeText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Sections 21, 22(1)–(2)"
    pdfFile := lpPdf
    pdfPage := 19
    verbatim := "There shall be the following four classes of advocates, namely:- (a) senior Advocates of the Supreme Court; (b) advocates of the Supreme Court | (c) advocates of the High Court; and (d) other advocates. | (1) Save as otherwise provided in this Act, no person shall be entitled to practise the profession of law unless he is an advocate. | (a) an advocate of the Supreme Court shall be entitled as of right to practice throughout Pakistan and to appear, act and plead before any Court or Tribunal or any Judicial authority in Pakistan; (b) an advocate of a High Court shall be entitled as of right to practice throughout Pakistan and to appear, act and plead before any Court, Tribunal or any Judicial authority in Pakistan except the Supreme Court; and (c) any other advocate shall be entitled as of right to practice throughout the Province | where he is enrolled to appear, act and plead before any court, Tribunal or any Judicial authority in such Province | other than the High Court." }

def lpSupremeCourtRollText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 23"
    pdfFile := lpPdf
    pdfPage := 20
    verbatim := "The Pakistan Bar Council shall prepare and maintain a roll of advocates of the Supreme Court in which shall be entered the names of all persons who are senior advocates or advocates including advocates-on-record, entitled to practice in the Supreme Court." }

/-- The four classes of s. 21. -/
inductive LpAdvocateClass where
  | seniorSupremeCourt
  | supremeCourt
  | highCourt
  | other
  deriving DecidableEq, Repr

inductive LpForum where
  | supremeCourt
  | highCourt
  | otherCourtTribunalOrAuthority
  deriving DecidableEq, Repr

/-- Right of audience under s. 22(2), subject to the Act and rules (the s. 22(2A) High
Court conditions and the s. 22(3) written appointment are not modelled). Senior advocates
are on the s. 23 Supreme Court roll and so take the s. 22(2)(a) right. An `other`
advocate is confined to the Province (or Islamabad Capital Territory) of enrolment and
excluded from the High Court; since only persons on the s. 23 roll are `"entitled to
practice in the Supreme Court"`, the model also excludes him from that Court. -/
def lpEntitledToAppear (c : LpAdvocateClass) (f : LpForum) (inProvinceOfEnrolment : Bool) :
    Bool :=
  match c, f with
  | .seniorSupremeCourt, _ => true
  | .supremeCourt, _ => true
  | .highCourt, .supremeCourt => false
  | .highCourt, _ => true
  | .other, .otherCourtTribunalOrAuthority => inProvinceOfEnrolment
  | .other, _ => false

/-- **Audience ladder:** a High Court advocate is shut out of the Supreme Court only; an
`other` advocate is shut out of both superior courts everywhere and of every forum
outside his Province; and whatever an `other` advocate may do a High Court advocate may
do, and whatever a High Court advocate may do a Supreme Court advocate may do. -/
theorem lpAudience_ladder (f : LpForum) (p : Bool) :
    lpEntitledToAppear .highCourt .supremeCourt p = false ∧
    lpEntitledToAppear .highCourt .highCourt p = true ∧
    lpEntitledToAppear .other .highCourt p = false ∧
    lpEntitledToAppear .other .otherCourtTribunalOrAuthority false = false ∧
    (lpEntitledToAppear .other f p = true → lpEntitledToAppear .highCourt f p = true) ∧
    (lpEntitledToAppear .highCourt f p = true → lpEntitledToAppear .supremeCourt f p = true) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · cases f
    · intro h; exact Bool.noConfusion h
    · intro _; rfl
    · intro _; rfl
  · intro _; cases f <;> rfl

def lpAdmissionText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 26(a)–(b)"
    pdfFile := lpPdf
    pdfPage := 20
    verbatim := "Subject to the provisions of this Act and the rules made thereunder, a person shall be qualified to be admitted as an advocate if he fulfils the following conditions, namely:- (a) he is a citizen of Pakistan or a person deriving his nationality from the State of Jammu and Kashmir: | Provided that, subject to the other provisions of this Act, a national of any other country | who has resided in Pakistan for a period of not less than one year immediately preceding the day on which he applies for admission | may be admitted as an advocate if citizens of Pakistan duly qualified are permitted to practise law in that other country; (b) he has completed the age of twenty" }

def lpAdmissionQualificationText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 26(c)–(e)"
    pdfFile := lpPdf
    pdfPage := 21
    verbatim := "(c) he is a Barrister or is or was enrolled as an advocate of a High Court | (iii) a bachelor degree in law from a university or institute recognized by the Higher Education Commission and the Pakistan Bar Council; | (cc) he has passed an assessment test conducted by an organization appointed by the Federal Government; | (d) he has undergone such course of training and passed such examination after the training as may be prescribed by the Pakistan Bar Council: Provided that this clause shall not apply to any class of persons who, by reason of their legal training or experience, are declared by the Pakistan Bar Council to be exempt from the provisions of this clause; and (e) he has paid such enrolment fee and fulfils such other conditions as may be prescribed by the Pakistan Bar Council." }

def lpEnrolmentBarText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Sections 28A, 29"
    pdfFile := lpPdf
    pdfPage := 22
    verbatim := "28A. Person disqualified to be enrolled as advocate.___A persons shall be disqualified from being admitted as an advocate of any court if__ (a) he was dismissed or removed from service of Government or of a public statutory corporation on a charge involving misconduct or moral turpitude; or (b) he has been convicted for an offence involving moral turpitude by a court; or (c) he has been declared a tout and such declaration has not been withdrawn. | 29. Eligibility of women for admission. -No woman shall be disqualified for admission as an advocate for reason only of her sex." }

/-- Facts about an applicant for admission as an advocate. -/
structure LpApplicant where
  /-- Citizen of Pakistan, or deriving nationality from the State of Jammu and Kashmir. -/
  citizenOrJammuKashmirNational : Bool
  /-- For a national of another country: Pakistanis are permitted to practise there. -/
  reciprocity : Bool
  /-- Completed months of residence in Pakistan immediately preceding the application. -/
  monthsResidentBeforeApplication : Nat
  completedAgeYears : Nat
  /-- Any of the s. 26(c) qualifications (Barrister, pre-1947 High Court enrolment, or a
  qualifying law degree). -/
  holdsLegalQualification : Bool
  passedAssessmentTest : Bool
  /-- Training and examination under s. 26(d), or exempted under its proviso. -/
  trainingDoneOrExempt : Bool
  feePaidAndConditionsMet : Bool
  /-- Any s. 28A ground: dismissal or removal from Government or statutory-corporation
  service on a misconduct or moral-turpitude charge, a moral-turpitude conviction, or a
  subsisting declaration as a tout. -/
  section28ADisqualified : Bool
  isWoman : Bool
  deriving DecidableEq, Repr

def lpAdmissionMinAgeYears : Nat := 21

def lpForeignNationalMinResidenceMonths : Nat := 12

/-- Section 26 read with s. 28A. A national of another country qualifies under the
s. 26(a) proviso only with reciprocity and a full year's immediately preceding residence. -/
def lpQualifiedForAdmission (a : LpApplicant) : Bool :=
  (a.citizenOrJammuKashmirNational ||
    (a.reciprocity &&
      decide (lpForeignNationalMinResidenceMonths ≤ a.monthsResidentBeforeApplication))) &&
  decide (lpAdmissionMinAgeYears ≤ a.completedAgeYears) &&
  a.holdsLegalQualification && a.passedAssessmentTest && a.trainingDoneOrExempt &&
  a.feePaidAndConditionsMet && !a.section28ADisqualified

/-- **Age 21 and the foreign-national proviso:** a citizen who has completed 21 years
qualifies and one aged 20 does not; a foreign national needs both reciprocity and twelve
months' residence; a s. 28A ground defeats an otherwise complete application. -/
theorem lpAdmission_boundaries :
    lpQualifiedForAdmission ⟨true, false, 0, 21, true, true, true, true, false, false⟩ = true ∧
    lpQualifiedForAdmission ⟨true, false, 0, 20, true, true, true, true, false, false⟩ = false ∧
    lpQualifiedForAdmission ⟨false, true, 12, 21, true, true, true, true, false, false⟩ = true ∧
    lpQualifiedForAdmission ⟨false, true, 11, 21, true, true, true, true, false, false⟩ = false ∧
    lpQualifiedForAdmission ⟨false, false, 12, 21, true, true, true, true, false, false⟩ = false ∧
    lpQualifiedForAdmission ⟨true, false, 0, 21, true, true, true, true, true, false⟩ = false := by
  decide

/-- **Section 29:** the applicant's sex never changes the outcome. -/
theorem lpAdmission_sex_irrelevant (a : LpApplicant) :
    lpQualifiedForAdmission { a with isWoman := true } =
      lpQualifiedForAdmission { a with isWoman := false } := rfl

def lpHighCourtAdmissionText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 27"
    pdfFile := lpPdf
    pdfPage := 21
    verbatim := "27. Persons qualified for admission as advocates of a High Court.- Subject to the provisions of this Act and the rules made thereunder, a person shall be qualified to be admitted as an advocate of a High Court if he fulfils the following conditions, namely:- (a) he has practised as an advocate, vakil or pleader before subordinate courts in Pakistan for a period of not less than two years; or (b) he has practised outside Pakistan as an advocate before any High Court specified in this behalf by the Pakistan Bar Council; or (c) he has, for reason of his legal training or experience, been exempted by the Provincial Bar Council | with the previous approval of the High Court, from the requirements of clause (a) and clause (b); and (d) he has paid such enrolment fee and fulfils such other conditions as may be prescribed by the Pakistan Bar Council." }

def lpSupremeCourtAdmissionText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 28"
    pdfFile := lpPdf
    pdfPage := 22
    verbatim := "28. Persons qualified for admission as advocates of the Supreme Court.__Subject to the provisions of this Act and the rules made thereunder, a person shall be qualified to be admitted as a senior advocate and an advocate of the Supreme Court including an advocate-on-record if he fulfils such conditions as may be laid down in this behalf from time to time by the Rules of Pakistan Bar Council and has paid such enrolment fee or other dues as may be prescribed by that Council." }

def lpHighCourtMinSubordinatePracticeYears : Nat := 2

/-- Section 27: one of three alternative routes — (a) two years' practice before
subordinate courts in Pakistan, (b) practice before a specified High Court outside
Pakistan, or (c) exemption by the Bar Council with the High Court's previous approval —
and, cumulatively, (d) the fee and prescribed conditions. Section 28, by contrast, fixes
no period for the Supreme Court and leaves every condition to Pakistan Bar Council rules. -/
def lpQualifiedForHighCourt (yearsBeforeSubordinateCourts : Nat)
    (practisedBeforeSpecifiedForeignHighCourt exemptedWithHighCourtApproval
      feePaidAndConditionsMet : Bool) : Bool :=
  (decide (lpHighCourtMinSubordinatePracticeYears ≤ yearsBeforeSubordinateCourts) ||
    practisedBeforeSpecifiedForeignHighCourt || exemptedWithHighCourtApproval) &&
  feePaidAndConditionsMet

/-- **Two years' standing is one route, not the only one, and the fee is always
required.** -/
theorem lpHighCourt_routes :
    lpQualifiedForHighCourt 2 false false true = true ∧
    lpQualifiedForHighCourt 1 false false true = false ∧
    lpQualifiedForHighCourt 0 true false true = true ∧
    lpQualifiedForHighCourt 0 false true true = true ∧
    lpQualifiedForHighCourt 10 true true false = false := by
  decide

def lpFeeDefaultText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 34(4) and proviso"
    pdfFile := lpPdf
    pdfPage := 23
    verbatim := "(4) If an advocate fails to pay an instalment of fee or the annual fee payable by him by the prescribed date he shall be liable to pay such further fee for late payment as may be prescribed: Provided that, if he fails to pay such instalment or fee within a period of six months following the date on which it becomes due, he shall by notice be asked to show cause why his name be not struck off the roll of advocates and if the explanation is unsatisfactory his name shall be struck off the roll of advocates and shall not be restored except upon payment of the instalment or fee due and such penalty not exceeding the amount of such instalment or fee as may be prescribed, unless the enrolment committee, having regard to the circumstances of the case, exempts any person from the payment of such penalty." }

def lpFeeDefaultGraceMonths : Nat := 6

/-- The show-cause stage is reached once the instalment or annual fee is still unpaid
after the six months following its due date (months counted from the due month). -/
def lpStrikeOffShowCauseDue (dueMonth currentMonth : Nat) (paid : Bool) : Bool :=
  !paid && decide (dueMonth + lpFeeDefaultGraceMonths < currentMonth)

/-- Restoration requires the sum due plus a prescribed penalty that may not exceed that
sum, unless the enrolment committee exempts the advocate from the penalty. -/
def lpRestorationPaymentSufficient (feeDue penaltyPrescribed paid : Nat)
    (penaltyExempted : Bool) : Bool :=
  decide (penaltyPrescribed ≤ feeDue) &&
    decide ((if penaltyExempted then feeDue else feeDue + penaltyPrescribed) ≤ paid)

/-- **Fee-default boundary and penalty cap:** the show-cause stage opens only after the
sixth month; a prescribed penalty above the fee itself is unlawful; and on exemption the
bare fee restores the advocate. -/
theorem lpFeeDefault_boundaries :
    lpStrikeOffShowCauseDue 0 6 false = false ∧
    lpStrikeOffShowCauseDue 0 7 false = true ∧
    lpStrikeOffShowCauseDue 0 7 true = false ∧
    lpRestorationPaymentSufficient 1000 1000 2000 false = true ∧
    lpRestorationPaymentSufficient 1000 1000 1999 false = false ∧
    lpRestorationPaymentSufficient 1000 1001 5000 false = false ∧
    lpRestorationPaymentSufficient 1000 1000 1000 true = true := by
  decide

def lpMisconductPenaltiesText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 41(1)"
    pdfFile := lpPdf
    pdfPage := 25
    verbatim := "(1) An advocate may, in the manner hereinafter provided, be reprimanded, suspended or removed from practice or be made to pay such amount of compensation, fine or penalty as may be ordered, if he is found guilty of professional or other misconduct." }

def lpInterimSuspensionText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 41(4), second proviso"
    pdfFile := lpPdf
    pdfPage := 26
    verbatim := "Provided further that if the disciplinary committee while referring the matter to the Tribunal is of the opinion that the advocate has committed an act of grave indiscipline or grave professional misconduct and his immediate suspension from practice is expedient or necessary in the interest of administration of justice, it may suspend him for the maximum period of three months and in such a case the Tribunal shall decide the complaint within a period of three months after receipt of reference from the disciplinary committee." }

def lpCourtSuspensionText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 54(1)"
    pdfFile := lpPdf
    pdfPage := 29
    verbatim := "The Supreme Court or a High Court may, while making a complaint under sub-section (2) of section 41 against an advocate, make an order for the suspension of the advocate from practice | for a period of three months | if, after hearing such Advocate, the Court is of the opinion that he has committed an act of grave indiscipline in the view of the Court or grave professional misconduct in relation to any proceeding before it, and his immediate suspension is expedient or necessary in the interest of administration of justice." }

def lpCourtComplaintClockText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 54(1A)"
    pdfFile := lpPdf
    pdfPage := 30
    verbatim := "(1A) The Bar Council concerned on receipt of a complaint from the Court under sub-section (1) shall ensure that it is decided within a period of three months by its disciplinary committee and the Tribunal, in case the complaint has been referred to the Tribunal." }

/-- The disciplinary outcomes s. 41(1) allows on a finding of professional or other
misconduct. The Act sets no ceiling on the compensation, fine or penalty. -/
inductive LpDisciplinaryPenalty where
  | reprimand
  | suspension
  | removalFromPractice
  | compensationFineOrPenalty
  deriving DecidableEq, Repr

def lpInterimSuspensionMaxMonths : Nat := 3

/-- Interim suspension by the disciplinary committee on referring a complaint (s. 41(4),
second proviso): needs its opinion of grave indiscipline or grave professional misconduct
and of expediency, and may run for at most three months. -/
def lpCommitteeInterimSuspensionLawful (graveMisconductOpinion : Bool) (months : Nat) : Bool :=
  graveMisconductOpinion && decide (0 < months) && decide (months ≤ lpInterimSuspensionMaxMonths)

/-- Interim suspension by the Supreme Court or a High Court when it makes the complaint
(s. 54(1)): after hearing the advocate, on the same grave-misconduct opinion, and for the
fixed period of three months. -/
def lpCourtInterimSuspensionLawful (advocateHeard graveMisconductOpinion : Bool)
    (months : Nat) : Bool :=
  advocateHeard && graveMisconductOpinion && decide (months = lpInterimSuspensionMaxMonths)

/-- Decision clock that follows either interim suspension: three months from the
Tribunal's receipt of the reference (s. 41(4)) or from the Bar Council's receipt of the
Court's complaint (s. 54(1A)). Months are abstract month indices. -/
def lpSuspensionCaseDecidedInTime (receiptMonth decisionMonth : Nat) : Bool :=
  withinWindow receiptMonth decisionMonth 3

/-- **Interim suspension is capped at three months on both routes:** the committee may
choose any period up to three months, the Court's period is exactly three, and a
four-month order is unlawful on either route; the matching decision clock closes at the
end of the third month. -/
theorem lpInterimSuspension_cap (r : Nat) :
    lpCommitteeInterimSuspensionLawful true 1 = true ∧
    lpCommitteeInterimSuspensionLawful true 3 = true ∧
    lpCommitteeInterimSuspensionLawful true 4 = false ∧
    lpCommitteeInterimSuspensionLawful false 3 = false ∧
    lpCourtInterimSuspensionLawful true true 3 = true ∧
    lpCourtInterimSuspensionLawful true true 1 = false ∧
    lpCourtInterimSuspensionLawful false true 3 = false ∧
    lpSuspensionCaseDecidedInTime r (r + 3) = true ∧
    lpSuspensionCaseDecidedInTime r (r + 3 + 1) = false :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   (withinWindow_boundary r 3).1, (withinWindow_boundary r 3).2⟩

def lpIllegalPracticeText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 58"
    pdfFile := lpPdf
    pdfPage := 33
    verbatim := "(1) Any person who is not an advocate and practices the profession of law or any person who is not entitled under this Act to practice in the Supreme Court, a High Court or any other Court or Tribunal subordinate thereto practices before the said Court or Tribunal shall be punished with imprisonment for a term which may extend to three years, or with fine upto fifty thousand rupees, or with both. | (2) Any advocate who practises the profession of law, or acts or appears as agent for any other person, while he is suspended from practice shall be punished with imprisonment for a term which may extend to one year, or with fine, or with both." }

/-- Section 58(1): practising without being an advocate, or before a court one is not
entitled to practise in — up to three years, or fine up to Rs. 50,000, or both. -/
def lpIllegalPracticeBand : SentenceBand :=
  { minMonths := 0, maxMonths := 36, minFineRs := 0, maxFineRs := some 50000,
    mode := .eitherOrBoth }

/-- Section 58(2): practising while suspended — up to one year, or fine (no stated
ceiling), or both. -/
def lpSuspendedPracticeBand : SentenceBand :=
  { minMonths := 0, maxMonths := 12, minFineRs := 0, maxFineRs := none,
    mode := .eitherOrBoth }

def lpToutOffenceText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 59(6), (8)"
    pdfFile := lpPdf
    pdfPage := 34
    verbatim := "(6) Any person who acts as a tout whilst his name is included in any such list shall be punishable with imprisonment which may extend to three years, or with fine, or with both. | (8) An offence under sub-section (6) shall be non-bailable:" }

/-- Section 59(6): acting as a tout while listed — up to three years, or fine (no stated
ceiling), or both; non-bailable under s. 59(8). -/
def lpToutBand : SentenceBand :=
  { minMonths := 0, maxMonths := 36, minFineRs := 0, maxFineRs := none,
    mode := .eitherOrBoth }

def lpToutOffenceBailable : Bool := false

/-- **Penal ceilings of the Act:** 36 months / Rs. 50,000 for illegal practice, 12 months
for practising under suspension, 36 months for touting, each universally. -/
theorem lpOffence_ceilings {m f : Nat} :
    (sentenceLawful lpIllegalPracticeBand m f = true → m ≤ 36 ∧ f ≤ 50000) ∧
    (sentenceLawful lpSuspendedPracticeBand m f = true → m ≤ 12) ∧
    (sentenceLawful lpToutBand m f = true → m ≤ 36) :=
  ⟨fun h => ⟨sentenceLawful_term_le h, sentenceLawful_fine_le rfl h⟩,
   fun h => sentenceLawful_term_le h, fun h => sentenceLawful_term_le h⟩

/-- **Band edges:** three years or Rs. 50,000 (or both) is open under s. 58(1) and one
unit more of either is not; s. 58(2) stops at one year but leaves the fine uncapped. -/
theorem lpOffence_band_edges :
    sentenceLawful lpIllegalPracticeBand 36 50000 = true ∧
    sentenceLawful lpIllegalPracticeBand 37 0 = false ∧
    sentenceLawful lpIllegalPracticeBand 0 50001 = false ∧
    sentenceLawful lpSuspendedPracticeBand 12 0 = true ∧
    sentenceLawful lpSuspendedPracticeBand 13 0 = false ∧
    sentenceLawful lpSuspendedPracticeBand 0 1000000 = true ∧
    lpToutOffenceBailable = false := by
  decide

def lpBarAssociationRemovalText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 59B(1)"
    pdfFile := lpPdf
    pdfPage := 34
    verbatim := "(1) An advocate who has once been admitted as a member of a Bar Association shall not be removed from such membership except on the ground that he has either incurred any of the disqualifications for the membership of a Bar Council under this Act or been in default in paying the fees of the Bar Association for a period of not less than twelve months:" }

def lpBarAssociationRestorationText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 59B(1), proviso"
    pdfFile := lpPdf
    pdfPage := 35
    verbatim := "Provided that the membership of an advocate who is removed on the ground of his having been in such default shall stand restored if he pays up the fees due within sixty days of such removal." }

/-- The only two grounds for removing an advocate from a Bar Association: a Bar Council
membership disqualification, or fee default of at least twelve months. -/
def lpBarAssociationRemovalPermitted (incursBarCouncilDisqualification : Bool)
    (monthsInFeeDefault : Nat) : Bool :=
  incursBarCouncilDisqualification || decide (12 ≤ monthsInFeeDefault)

/-- Membership lost for fee default revives on payment within sixty days of removal. -/
def lpBarAssociationMembershipRestored (removalDay paymentDay : Nat) : Bool :=
  withinWindow removalDay paymentDay 60

/-- **Twelve-month default floor and sixty-day cure.** -/
theorem lpBarAssociation_boundaries (d : Nat) :
    lpBarAssociationRemovalPermitted false 11 = false ∧
    lpBarAssociationRemovalPermitted false 12 = true ∧
    lpBarAssociationRemovalPermitted true 0 = true ∧
    lpBarAssociationMembershipRestored d (d + 60) = true ∧
    lpBarAssociationMembershipRestored d (d + 60 + 1) = false :=
  ⟨by decide, by decide, by decide, (withinWindow_boundary d 60).1,
   (withinWindow_boundary d 60).2⟩

def lpGroupInsuranceText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 61(1)"
    pdfFile := lpPdf
    pdfPage := 35
    verbatim := "(1) The Pakistan Bar Council may from time to time arrange for the insurance of the life of such advocates of the Supreme Court who are borne on its roll as have not attained the age of sixty-five years, and a Provincial Bar Council | wise arrange for the insurance of the life of such advocates borne on its rolls as have not attained the age of sixty-two years, and for such period as it deems fit." }

/-- Group life insurance may cover only advocates who `"have not attained"` the age
limit: sixty-five on the Pakistan Bar Council's Supreme Court roll, sixty-two on a
Provincial or the Islamabad roll. -/
def lpGroupInsuranceAgeLimit (pakistanBarCouncil : Bool) : Nat :=
  if pakistanBarCouncil then 65 else 62

def lpGroupInsuranceEligible (pakistanBarCouncil : Bool) (completedAgeYears : Nat) : Bool :=
  decide (completedAgeYears < lpGroupInsuranceAgeLimit pakistanBarCouncil)

/-- **Strict age cut-offs, three years apart.** -/
theorem lpGroupInsurance_boundaries :
    lpGroupInsuranceEligible true 64 = true ∧
    lpGroupInsuranceEligible true 65 = false ∧
    lpGroupInsuranceEligible false 61 = true ∧
    lpGroupInsuranceEligible false 62 = false ∧
    lpGroupInsuranceAgeLimit true = lpGroupInsuranceAgeLimit false + 3 := by
  decide

def lpVoterText : StatutoryText :=
  { act := "Legal Practitioners and Bar Councils Act, 1973 (XXXV of 1973)"
    citation := "Section 2(o)(i)"
    pdfFile := lpPdf
    pdfPage := 8
    verbatim := "an advocate whose name for the time being appears on the roll of group of districts and to whom an identity card has been issued by a Provincial Bar Council | and who is not in arrears of dues of the Provincial Bar Council | for a period exceeding six months; and" }

/-- A voter at a Provincial or Islamabad Bar Council election: on the roll of the group
of districts, holding the Council's identity card, and not in arrears for a period
`"exceeding six months"` (exactly six months of arrears is still within the franchise). -/
def lpProvincialVoter (onGroupRoll hasIdentityCard : Bool) (monthsInArrears : Nat) : Bool :=
  onGroupRoll && hasIdentityCard && decide (monthsInArrears ≤ 6)

/-- **Arrears boundary of the franchise.** -/
theorem lpVoter_arrears_boundary :
    lpProvincialVoter true true 6 = true ∧
    lpProvincialVoter true true 7 = false ∧
    lpProvincialVoter true false 0 = false ∧
    lpProvincialVoter false true 0 = false := by
  decide

/-! ## 2. Police Order, 2002 (Chief Executive's Order No. 22 of 2002)

Verified against the official federal consolidated PDF (footer `RGN Date: 14-02-2025`).
Article 184 lets a Province amend the Order for itself, and the Provinces have since
amended or replaced it; this section formalizes only the federal text as printed. -/

def poExtentText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 1(2)–(3)"
    pdfFile := poPdf
    pdfPage := 10
    verbatim := "(2) It extends to the whole of Pakistan. (3) It shall come into force at once | except in the Islamabad Capital Territory where it shall come into force on the date the local governments assume office in the said territory" }

def poProvincialAmendmentText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 184"
    pdfFile := poPdf
    pdfPage := 64
    verbatim := "184. Power to amend.-Without prejudice to the power of the Federal Government to amend this Order, any Provincial government may, with the approval of the Chief Executive of the Islamic Republic of Pakistan, amend, vary or modify any provision of this Order relating to the Province on the basis of its specific requirements and circumstances." }

/-- Commencement under Art. 1(3): at once everywhere except the Islamabad Capital
Territory, where the Order waits for the local governments to assume office. Later
Provincial amendment or replacement under Art. 184 is outside the model. -/
def poInForce (islamabadCapitalTerritory localGovernmentsAssumedOffice : Bool) : Bool :=
  !islamabadCapitalTerritory || localGovernmentsAssumedOffice

/-- **Deferred commencement in the Capital:** in force at once outside Islamabad, and in
Islamabad only once local governments have assumed office. -/
theorem poInForce_cases (l : Bool) :
    poInForce false l = true ∧ poInForce true false = false ∧ poInForce true true = true :=
  ⟨rfl, rfl, rfl⟩

def poRankScheduleText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "First Schedule"
    pdfFile := poPdf
    pdfPage := 66
    verbatim := "1. Senior Police Ranks (i) Inspector-General (ii) Additional Inspector General (iii) Deputy Inspector General (iv) Assistant Inspector General/Senior Superintendent (v) Superintendent (vi) Assistant Superintendent/Deputy Superintendent 2. Junior Police Ranks (i) Inspector (ii) Sub-Inspector (iii) Assistant Sub-Inspector (iv) Head Constable (v) Constable" }

def poJuniorRanksText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 2(1)(xii)"
    pdfFile := poPdf
    pdfPage := 11
    verbatim := "means members of the police of and below the rank of Inspector as set out in the First Schedule;" }

def poSeniorRanksText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 2(1)(xxv)"
    pdfFile := poPdf
    pdfPage := 12
    verbatim := "means members of the police above the rank of Inspector as set out in the First Schedule;" }

/-- The eleven rank lines of the First Schedule. Two lines pair equivalent ranks
(`Assistant Inspector General/Senior Superintendent` and
`Assistant Superintendent/Deputy Superintendent`). -/
inductive PoliceRank where
  | constable
  | headConstable
  | assistantSubInspector
  | subInspector
  | inspector
  | assistantOrDeputySuperintendent
  | superintendent
  | seniorSuperintendent
  | deputyInspectorGeneral
  | additionalInspectorGeneral
  | inspectorGeneral
  deriving DecidableEq, Repr

/-- Position in the First Schedule, lowest rank first. -/
def PoliceRank.level : PoliceRank → Nat
  | .constable => 1
  | .headConstable => 2
  | .assistantSubInspector => 3
  | .subInspector => 4
  | .inspector => 5
  | .assistantOrDeputySuperintendent => 6
  | .superintendent => 7
  | .seniorSuperintendent => 8
  | .deputyInspectorGeneral => 9
  | .additionalInspectorGeneral => 10
  | .inspectorGeneral => 11

/-- `"not below the rank of"` a stated floor. -/
def rankNotBelow (r floor : PoliceRank) : Bool := decide (floor.level ≤ r.level)

/-- Junior ranks: `"of and below the rank of Inspector"`. -/
def poJuniorRank (r : PoliceRank) : Bool := decide (r.level ≤ PoliceRank.inspector.level)

/-- Senior ranks: `"above the rank of Inspector"`. -/
def poSeniorRank (r : PoliceRank) : Bool := decide (PoliceRank.inspector.level < r.level)

/-- **The two definitions partition the Schedule** with Inspector as the highest junior
rank: every rank is junior or senior and never both. -/
theorem poRank_partition (r : PoliceRank) :
    poSeniorRank r = !poJuniorRank r ∧
    poJuniorRank .inspector = true ∧
    poSeniorRank .assistantOrDeputySuperintendent = true := by
  refine ⟨?_, rfl, rfl⟩
  cases r <;> rfl

def poHeadsCapitalText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 2(1)(ii)"
    pdfFile := poPdf
    pdfPage := 10
    verbatim := "means the head of police of a general police area of the capital city district who is not below the rank of Additional Inspector General of Police and is posted under Article 11;" }

def poHeadsText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 2(1)(iii), (vii), (xvii)"
    pdfFile := poPdf
    pdfPage := 11
    verbatim := "means the head of police of a general police area of the city district who is not below the rank of Deputy Inspector General of Police and is posted under Article 15; | means the head of police of a district who is not below the rank of Senior Superintendent of Police and is posted under Article 15; | means head of the police of a general police area of the rank of Inspector General of Police posted under Article 11;" }

inductive PoHeadPost where
  | provincialPoliceOfficer
  | capitalCityPoliceOfficer
  | cityPoliceOfficer
  | districtPoliceOfficer
  deriving DecidableEq, Repr

/-- Rank each head of police must hold: the Provincial Police Officer is `"of the rank
of"` Inspector General exactly; the other three have floors. -/
def poHeadRankLawful : PoHeadPost → PoliceRank → Bool
  | .provincialPoliceOfficer, r => decide (r = .inspectorGeneral)
  | .capitalCityPoliceOfficer, r => rankNotBelow r .additionalInspectorGeneral
  | .cityPoliceOfficer, r => rankNotBelow r .deputyInspectorGeneral
  | .districtPoliceOfficer, r => rankNotBelow r .seniorSuperintendent

/-- **Descending rank floors:** each floor admits the stated rank and rejects the rank
immediately below it. -/
theorem poHeadRank_floors :
    poHeadRankLawful .provincialPoliceOfficer .inspectorGeneral = true ∧
    poHeadRankLawful .provincialPoliceOfficer .additionalInspectorGeneral = false ∧
    poHeadRankLawful .capitalCityPoliceOfficer .additionalInspectorGeneral = true ∧
    poHeadRankLawful .capitalCityPoliceOfficer .deputyInspectorGeneral = false ∧
    poHeadRankLawful .cityPoliceOfficer .deputyInspectorGeneral = true ∧
    poHeadRankLawful .cityPoliceOfficer .seniorSuperintendent = false ∧
    poHeadRankLawful .districtPoliceOfficer .seniorSuperintendent = true ∧
    poHeadRankLawful .districtPoliceOfficer .superintendent = false := by
  decide

def poRecruitmentText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 7(3) and provisos"
    pdfFile := poPdf
    pdfPage := 14
    verbatim := "(3) The recruitment in the police other than ministerial and specialist cadres shall be in the rank of Constable, Assistant Sub-Inspector and Assistant Superintendent of Police: Provided that selection for direct recruitment in the rank of Assistant Sub-Inspector shall be through the appropriate Public Service Commission and shall not exceed twenty-five percent of total posts in that rank: Provided further that 25% of the quota for departmental promotions to the rank of Assistant Sub-Inspector shall be filled, subject to rules, through selection by the appropriate Public Service Commission from graduate Constables or Head Constables of clean record." }

/-- Direct recruits in the rank of Assistant Sub-Inspector may not exceed twenty-five
percent of the total posts in that rank (first proviso). -/
def poAsiDirectRecruitmentLawful (totalPosts directRecruits : Nat) : Bool :=
  decide (4 * directRecruits ≤ totalPosts)

/-- The second proviso sets aside exactly 25% of the departmental-promotion quota for
selection by the Public Service Commission from graduate Constables and Head Constables
of clean record. No rounding rule is stated, so the share is exact. -/
def poAsiGraduateShareExact (promotionQuota selectedByCommission : Nat) : Prop :=
  4 * selectedByCommission = promotionQuota

/-- **Twenty-five percent cap:** 25 of 100 posts may be filled directly; 26 may not. -/
theorem poAsiDirectRecruitment_boundary :
    poAsiDirectRecruitmentLawful 100 25 = true ∧
    poAsiDirectRecruitmentLawful 100 26 = false ∧
    poAsiGraduateShareExact 100 25 :=
  ⟨by decide, by decide, (rfl : 4 * 25 = 100)⟩

def poPanelText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 11(1)"
    pdfFile := poPdf
    pdfPage := 16
    verbatim := "(1) The Provincial Government shall, out of a panel of three police officers recommended by the National Public Safety Commission from a list provided by the Federal Government, post a police officer of the rank of Inspector General of Police as Provincial Police Officer of the Province:" }

def poPpoTenureText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 12(1)–(3), (5) proviso"
    pdfFile := poPdf
    pdfPage := 17
    verbatim := "(1) The term of office of Provincial Police Officer, Capital City Police Officer and Head of a Federal Law Enforcement Agency posted under Article 11 shall be three years from the date of his posting. (2) The Provincial Government, with agreement of Provincial Public Safety Commission and the Capital City Public Safety Commission may transfer the Provincial Police Officer or Capital City Police Officer before the expiry of his tenure as the case may be. (3) The Provincial Government or the respective Public Safety Commission may initiate the case of premature transfer of the officers mentioned in clause (2) for unsatisfactory performance of duties. | Provided that before premature transfer of the officers mentioned in clause (3) and clause (5) the appropriate Commission shall give the concerned officer an opportunity of being heard in person." }

def poDpoTenureText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 15(2)–(3)"
    pdfFile := poPdf
    pdfPage := 18
    verbatim := "(2) The term of office of City Police Officer or District Police Officer, as the case may be, shall be three years from the date of his posting. (3) The City Police Officer or District Police Officer may be transferred before completion of normal tenure of three years on specific grounds such as inefficiency and ineffectiveness with the concurrence both of the Zila Nazim and the District Public Safety Commission, after he has been heard in person by the District Public Safety Commission." }

def poPpoRecallText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 12(6)"
    pdfFile := poPdf
    pdfPage := 17
    verbatim := "(6) The Federal Government may with the agreement of the National Public Safety Commission recall a Provincial Police Officer or the Capital City Police Officer." }

/-- Size of the National Public Safety Commission's panel for a Provincial Police
Officer, Capital City Police Officer or head of a Federal Law Enforcement Agency. -/
def poPostingPanelSize : Nat := 3

/-- Term of office of the Provincial Police Officer, Capital City Police Officer and
heads of Federal Law Enforcement Agencies (Art. 12(1)) and of City and District Police
Officers (Art. 15(2)): three years from the date of posting. -/
def poTenureYears : Nat := 3

/-- Premature transfer of a Provincial or Capital City Police Officer (Art. 12(2), (3)
and the proviso to clause (5)): the relevant Public Safety Commission must agree, the
ground is unsatisfactory performance of duties, and the Commission must first hear the
officer in person. -/
def poPpoPrematureTransferLawful (commissionAgrees unsatisfactoryPerformance
    heardInPersonByCommission : Bool) : Bool :=
  commissionAgrees && unsatisfactoryPerformance && heardInPersonByCommission

/-- Premature transfer of a City or District Police Officer (Art. 15(3)): specific
grounds such as inefficiency and ineffectiveness, the concurrence of both the Zila Nazim
and the District Public Safety Commission, and a personal hearing by that Commission. -/
def poDpoPrematureTransferLawful (specificGrounds zilaNazimConcurs commissionConcurs
    heardInPersonByCommission : Bool) : Bool :=
  specificGrounds && zilaNazimConcurs && commissionConcurs && heardInPersonByCommission

/-- Recall of a Provincial Police Officer or Capital City Police Officer (Art. 12(6)):
the Federal Government may recall him with the agreement of the National Public Safety
Commission. The clause states no ground, and the hearing proviso to clause (5) reaches
only premature transfer under clauses (3) and (5), so neither is modelled as a condition
of recall. -/
def poPpoRecallLawful (byFederalGovernment nationalCommissionAgrees : Bool) : Bool :=
  byFederalGovernment && nationalCommissionAgrees

/-- A transfer is in order once the three-year term has run, or earlier only through the
premature-transfer gate applicable to the post. This predicate covers transfer only: a
Provincial or Capital City Police Officer's posting can also end before three years by
recall under Art. 12(6) (`poPpoRecallLawful`), a separate Federal power that needs the
National Public Safety Commission's agreement and none of the premature-transfer
conditions. -/
def poTransferLawful (completedYearsInPost : Nat) (prematureGateSatisfied : Bool) : Bool :=
  decide (poTenureYears ≤ completedYearsInPost) || prematureGateSatisfied

/-- **Security of tenure:** before three years no transfer is lawful without the gate;
for a District Police Officer neither the Zila Nazim's nor the Commission's concurrence
suffices alone, and a hearing cannot be skipped. Alongside premature transfer, the
Federal Government may recall a Provincial or Capital City Police Officer under
Art. 12(6), but only with the National Public Safety Commission's agreement. -/
theorem poTenure_protection :
    poTransferLawful 2 false = false ∧
    poTransferLawful 3 false = true ∧
    poTransferLawful 0 (poDpoPrematureTransferLawful true true true true) = true ∧
    poDpoPrematureTransferLawful true true false true = false ∧
    poDpoPrematureTransferLawful true false true true = false ∧
    poDpoPrematureTransferLawful true true true false = false ∧
    poPpoPrematureTransferLawful true true false = false ∧
    poPpoPrematureTransferLawful false true true = false ∧
    poPpoRecallLawful true true = true ∧
    poPpoRecallLawful true false = false ∧
    poPpoRecallLawful false true = false := by
  decide

def poInvestigationText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 18(4) proviso, (6)"
    pdfFile := poPdf
    pdfPage := 19
    verbatim := "Provided that the Government may, by a special or general order, may entrust investigation of offences under Local and Special Laws as defined in the Pakistan Penal Code and punishable with imprisonment for a term not exceeding three years with or without any other punishment, to the police station staff. | (6) Investigation shall not be changed except after due deliberations and recommendations by a board headed by an officer not below the rank of Senior Superintendent of Police and two Superintendents of Police, one being in-charge of the investigation of the concerned district: Provided that the final order for the change of investigation shall be passed by head of investigation in the general police area who shall record reasons for change of such investigation: Provided further that the second change of investigation may only be allowed with the approval of the Provincial Police Officer, or the Capital City Police Officer, as the case may be." }

/-- Offences that may be entrusted to police-station staff rather than the investigation
staff: those under local and special laws punishable with imprisonment `"not exceeding
three years"`. -/
def poStationStaffInvestigationPermitted (localOrSpecialLaw : Bool)
    (maxImprisonmentYears : Nat) : Bool :=
  localOrSpecialLaw && decide (maxImprisonmentYears ≤ 3)

/-- The board that must recommend any change of investigation: one officer not below
Senior Superintendent heading it and two Superintendents. -/
def poChangeOfInvestigationBoardSize : Nat := 3

/-- Change of investigation (Art. 18(6)): board recommendation and a reasoned final
order of the head of investigation of the general police area; a second change needs, in
addition, the approval of the Provincial or Capital City Police Officer. The Order does
not address a third change. -/
def poChangeOfInvestigationLawful (secondChange boardRecommended reasonedFinalOrder
    provincialOrCapitalCityOfficerApproved : Bool) : Bool :=
  boardRecommended && reasonedFinalOrder &&
    (!secondChange || provincialOrCapitalCityOfficerApproved)

/-- **Investigation safeguards:** a four-year offence stays with the investigation
staff; a first change needs board and reasons only; a second change fails without the
higher approval. -/
theorem poInvestigation_gates :
    poStationStaffInvestigationPermitted true 3 = true ∧
    poStationStaffInvestigationPermitted true 4 = false ∧
    poStationStaffInvestigationPermitted false 1 = false ∧
    1 + 2 = poChangeOfInvestigationBoardSize ∧
    poChangeOfInvestigationLawful false true true false = true ∧
    poChangeOfInvestigationLawful true true true false = false ∧
    poChangeOfInvestigationLawful true true true true = true ∧
    poChangeOfInvestigationLawful false false true true = false := by
  decide

def poRegionText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 21(3)"
    pdfFile := poPdf
    pdfPage := 20
    verbatim := "(3) A police region under clause (1) shall be headed by a police officer not below the rank of Deputy Inspector General of Police: Provided that where the size of police establishment is more than ten thousand the region shall be headed by a police officer not below the rank of Additional Inspector General of Police." }

/-- A police region is headed by an officer not below Deputy Inspector General, or not
below Additional Inspector General where the establishment is `"more than ten
thousand"`. -/
def poRegionHeadRankLawful (establishmentSize : Nat) (r : PoliceRank) : Bool :=
  if 10000 < establishmentSize then rankNotBelow r .additionalInspectorGeneral
  else rankNotBelow r .deputyInspectorGeneral

/-- **Ten-thousand threshold is strict:** at exactly 10,000 a Deputy Inspector General
may head the region; at 10,001 he may not. -/
theorem poRegionHead_threshold :
    poRegionHeadRankLawful 10000 .deputyInspectorGeneral = true ∧
    poRegionHeadRankLawful 10001 .deputyInspectorGeneral = false ∧
    poRegionHeadRankLawful 10001 .additionalInspectorGeneral = true ∧
    poRegionHeadRankLawful 500 .seniorSuperintendent = false := by
  decide

def poEnquiryReportText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 35(3)"
    pdfFile := poPdf
    pdfPage := 23
    verbatim := "(3) Head of District Police shall without delay inform the Zila Nazim and appropriate Public Safety Commission of the action taken by him pursuant to the directions given under clause (1) and forward a copy of the final report of enquiry within forty five days of such directions." }

def poFirReportText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 44(g)"
    pdfFile := poPdf
    pdfPage := 26
    verbatim := "(g) direct the District Police Officer or City Police Officer in writing, where the District Public Safety Commission has reasons to believe that the head of the police station has unjustifiably refused or avoided to register any First Information Report, to conduct an inquiry into the matter and cause the registration of the First Information Report under section 154 of the Code, if any cognizable case is made out from the allegations of the complainant and report to the District Public Safety Commission within forty-eight hours the action taken by him;" }

/-- Final enquiry report on a Zila Nazim's direction about police neglect, failure or
excess: within forty-five days of the direction. -/
def poEnquiryReportTimely (directionDay reportDay : Nat) : Bool :=
  withinWindow directionDay reportDay 45

/-- Report to the District Public Safety Commission on a refused First Information
Report: within forty-eight hours of its written direction. -/
def poFirRefusalReportTimely (directionHour reportHour : Nat) : Bool :=
  withinWindow directionHour reportHour 48

/-- **Accountability clocks (45 days / 48 hours).** -/
theorem poAccountability_clocks (t : Nat) :
    poEnquiryReportTimely t (t + 45) = true ∧
    poEnquiryReportTimely t (t + 45 + 1) = false ∧
    poFirRefusalReportTimely t (t + 48) = true ∧
    poFirRefusalReportTimely t (t + 48 + 1) = false :=
  ⟨(withinWindow_boundary t 45).1, (withinWindow_boundary t 45).2,
   (withinWindow_boundary t 48).1, (withinWindow_boundary t 48).2⟩

def poDistrictCommissionText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 37, 38(1)–(3)"
    pdfFile := poPdf
    pdfPage := 24
    verbatim := "37. Establishment.-The Provincial Government shall establish a District Public Safety Commission in each district consisting of 8, 10 or 12 members depending upon the area and population of the district. | (1) Half of the members of the District Public Safety Commission shall be elected by the Zila Council, from amongst its councillors on the basis of each member casting only one vote in favour of any contesting candidate through secret ballot. (2) The other half comprising independent members shall be appointed by the Governor from a list of names recommended by the District Selection Panel. (3) One third of both the elected and the independent members of the District Public Safety Commission shall be women." }

def poCapitalCityCommissionText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 49, 50(1)–(4)"
    pdfFile := poPdf
    pdfPage := 28
    verbatim := "49. Establishment.-The Provincial Government shall establish a Capital City District Public Safety Commission in each district consisting 12 members depending upon the area and population of the district. 50. Composition.-(1) Three members of the Capital City District Public Safety Commission shall be elected by the Zila Council, from amongst its councillors on the basis of each member casting only one vote in favour of any contesting candidate through secret ballot. (2) Three members shall be nominated by the Speaker of the Provincial Assembly from amongst its members two from the treasury and one from the opposition in consultation with the Leader of the House and the Leader of the Opposition. (3) The remaining six members shall be independent members and shall be appointed by the Governor from a list of names recommended by the Capital City District Selection Panel. (4) One third of both the elected and independent members of the Commission shall be women." }

def poIslamabadCommissionSizeText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 61"
    pdfFile := poPdf
    pdfPage := 32
    verbatim := "61. Establishment.-The Federal Government shall establish Islamabad District Public Safety Commission for Islamabad Capital Territory consisting of 12 members." }

def poIslamabadCommissionText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 62(1)–(4)"
    pdfFile := poPdf
    pdfPage := 33
    verbatim := "62. Composition.-(1) Three members of the Islamabad District Public Safety Commission shall be elected by the District Council, from amongst its councillors on the basis of each member casting only one vote in favour of any contesting candidate through secret ballot. (2) Three members shall be nominated by the Speaker of National Assembly from amongst its members two from the treasury and one from the opposition in consultation with the Leader of the House and the Leader of the Opposition. (3) The remaining six members shall be independent members and shall be appointed by the President from a list of names recommended by the Islamabad District Selection Panel. (4) One third of both the elected and independent members of the Islamabad District Public Safety Commission shall be women." }

def poProvincialCommissionText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 73, 74(1)–(3)"
    pdfFile := poPdf
    pdfPage := 37
    verbatim := "73. Establishment.-There shall be a Provincial Public Safety Commission, consisting of twelve members and the ex officio Chairperson. | (1) Half of the members of the Provincial Public Safety Commission shall be nominated by the Speaker of the Provincial Assembly from amongst its members three each from the treasury and opposition in consultation with the Leader of the House and the Leader of the Opposition: Provided that at least two members shall be women. (2) The other half comprising independent members shall be appointed by the Governor from a list of names recommended by the Provincial Selection Panel: Provided that at least two members shall be women. (3) Notwithstanding any thing contained in clause (1), independent members appointed under clause (2) shall constitute the Provincial Public Safety Commission when the Provincial Assembly is not in existence." }

def poNationalCommissionText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 85, 86(1)–(3)"
    pdfFile := poPdf
    pdfPage := 42
    verbatim := "85. Establishment.-There shall be a National Public Safety Commission consisting of twelve members and the ex officio Chairperson. | (1) Half of the members of the National Public Safety Commission shall be nominated by the Speaker of the National Assembly from amongst its members three each from the treasury and the opposition in consultation with the Leader of the House and the Leader of the Opposition: Provided that at least one member shall belong to each Province, and to Islamabad Capital Territory: Provided further that at least two members shall be women. (2) The other half comprising independent members shall be appointed by the President from a list of names recommended by the National Selection Panel: Provided that at least one member shall belong to each Province, and to Islamabad Capital Territory: Provided further that at least two members shall be women. (3) Notwithstanding any-thing contained in clause (1), independent members appointed under clause (2) shall constitute the National Public Safety Commission when the National Assembly is not in existence." }

/-- Seats of a Public Safety Commission by source. The ex officio Chairperson of the
Provincial and National Commissions (the Home / Interior Minister) is additional to the
twelve members and is not counted here. -/
structure PoCommissionSeats where
  electedCouncillors : Nat
  assemblyTreasury : Nat
  assemblyOpposition : Nat
  independent : Nat
  deriving DecidableEq, Repr

def PoCommissionSeats.total (s : PoCommissionSeats) : Nat :=
  s.electedCouncillors + s.assemblyTreasury + s.assemblyOpposition + s.independent

/-- A District Public Safety Commission has 8, 10 or 12 members (Art. 37). -/
def poDistrictCommissionSizeLawful (n : Nat) : Bool :=
  decide (n = 8) || decide (n = 10) || decide (n = 12)

/-- District Commission of size `n`: half elected by the Zila Council, half independent. -/
def poDistrictCommissionSeats (n : Nat) : PoCommissionSeats :=
  { electedCouncillors := n / 2, assemblyTreasury := 0, assemblyOpposition := 0,
    independent := n / 2 }

/-- Capital City District (Art. 50) and Islamabad District (Art. 62) Commissions: three
councillors, three assembly members (two treasury, one opposition), six independent. -/
def poCapitalOrIslamabadCommissionSeats : PoCommissionSeats :=
  { electedCouncillors := 3, assemblyTreasury := 2, assemblyOpposition := 1, independent := 6 }

/-- Provincial (Art. 74) and National (Art. 86) Commissions: three treasury and three
opposition assembly members, six independent. -/
def poProvincialOrNationalCommissionSeats : PoCommissionSeats :=
  { electedCouncillors := 0, assemblyTreasury := 3, assemblyOpposition := 3, independent := 6 }

/-- **Every Commission is half independent:** the three lawful District sizes split
evenly, and each fixed Commission has exactly twelve members of whom six are independent;
at Provincial and National level treasury and opposition are balanced three to three. -/
theorem poCommission_composition :
    poDistrictCommissionSizeLawful 8 = true ∧ poDistrictCommissionSizeLawful 10 = true ∧
    poDistrictCommissionSizeLawful 12 = true ∧ poDistrictCommissionSizeLawful 9 = false ∧
    poDistrictCommissionSizeLawful 14 = false ∧
    (poDistrictCommissionSeats 8).total = 8 ∧ (poDistrictCommissionSeats 10).total = 10 ∧
    (poDistrictCommissionSeats 12).total = 12 ∧
    poCapitalOrIslamabadCommissionSeats.total = 12 ∧
    2 * poCapitalOrIslamabadCommissionSeats.independent = 12 ∧
    poProvincialOrNationalCommissionSeats.total = 12 ∧
    2 * poProvincialOrNationalCommissionSeats.independent = 12 ∧
    poProvincialOrNationalCommissionSeats.assemblyTreasury =
      poProvincialOrNationalCommissionSeats.assemblyOpposition := by
  decide

/-- `"One third … shall be women"`, taken exactly: `women` is one third of `group`. -/
def poExactOneThird (group women : Nat) : Bool := decide (3 * women = group)

/-- **Arithmetic of the one-third women's share.** For the Capital City and Islamabad
Commissions it is exact: 1 of the 3 councillors and 2 of the 6 independents. For a
District Commission it is exact only at twelve members (2 of each half of 6); at eight or
ten members one third of a half (4 or 5) falls strictly between one and two members, and
the Order states no rounding rule. -/
theorem poWomenShare_arithmetic :
    poExactOneThird 3 1 = true ∧ poExactOneThird 6 2 = true ∧
    poExactOneThird (poDistrictCommissionSeats 12).independent 2 = true ∧
    (3 * 1 < (poDistrictCommissionSeats 8).independent ∧
      (poDistrictCommissionSeats 8).independent < 3 * 2) ∧
    (3 * 1 < (poDistrictCommissionSeats 10).independent ∧
      (poDistrictCommissionSeats 10).independent < 3 * 2) := by
  decide

/-- Provincial and National Commissions instead require `"at least two"` women in each
half (Arts. 74, 86). -/
def poProvincialOrNationalWomenQuotaMet (womenAmongAssemblyMembers womenAmongIndependent : Nat) :
    Bool :=
  decide (2 ≤ womenAmongAssemblyMembers) && decide (2 ≤ womenAmongIndependent)

/-- Art. 86 also requires each half of the National Commission to include at least one
member from each Province and from the Islamabad Capital Territory. With `provinces`
Provinces that fixes `provinces + 1` of the six seats in the half. -/
def poNationalTerritorialQuotaFeasible (provinces : Nat) : Bool :=
  decide (provinces + 1 ≤ poProvincialOrNationalCommissionSeats.independent)

/-- **Quota floors:** two women in each half means at least four of twelve members (one
third); with four Provinces the territorial quota fixes five of the six seats in each
half of the National Commission. -/
theorem poQuota_floors :
    poProvincialOrNationalWomenQuotaMet 2 2 = true ∧
    poProvincialOrNationalWomenQuotaMet 1 3 = false ∧
    3 * (2 + 2) = poProvincialOrNationalCommissionSeats.total ∧
    poNationalTerritorialQuotaFeasible 4 = true ∧
    poNationalTerritorialQuotaFeasible 6 = false := by
  decide

def poSelectionPanelText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 41(3)"
    pdfFile := poPdf
    pdfPage := 24
    verbatim := "(3) The selection process shall be completed within thirty days from the commencement of the selection process." }

def poSelectionCriteriaText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 42, 43(a)"
    pdfFile := poPdf
    pdfPage := 25
    verbatim := "forward names of persons twice the number of appointments to be made to the Governor of the Province. | (a) is an activist of any political party or has held any representative office or has remained a public servant in the six months immediately preceding such appointment;" }

/-- Selection of independent members must finish within thirty days of its start
(Arts. 41(3), 53(3), 65(3), 77(3), 89(3)). -/
def poSelectionCompletedInTime (startDay completionDay : Nat) : Bool :=
  withinWindow startDay completionDay 30

/-- The Selection Panel forwards twice as many names as there are appointments. -/
def poSelectionNamesForwarded (appointments : Nat) : Nat := 2 * appointments

/-- Cooling-off bar on independent members: holding representative office or being a
public servant within the six months immediately preceding appointment disqualifies.
`none` means the person never held such a position. -/
def poCoolingOffBar (monthsSinceRepresentativeOrPublicOffice : Option Nat) : Bool :=
  match monthsSinceRepresentativeOrPublicOffice with
  | some m => decide (m < 6)
  | none => false

/-- **Selection rules:** twelve names for the six independent seats; the thirty-day
clock; and the six-month cooling-off bar lifts once six full months have passed. -/
theorem poSelection_rules (d : Nat) :
    poSelectionNamesForwarded poCapitalOrIslamabadCommissionSeats.independent = 12 ∧
    poSelectionCompletedInTime d (d + 30) = true ∧
    poSelectionCompletedInTime d (d + 30 + 1) = false ∧
    poCoolingOffBar (some 5) = true ∧
    poCoolingOffBar (some 6) = false ∧
    poCoolingOffBar none = false :=
  ⟨by decide, (withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2,
   by decide, by decide, by decide⟩

def poDistrictTermText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 45(1)–(2), 46(i), 47(2)–(3)"
    pdfFile := poPdf
    pdfPage := 27
    verbatim := "(1) The term of office of a member shall be three years unless he resigns at any time before the expiry of his term or ceases to be a member of the Zila Council. (2) No member shall be eligible for a second term. | (i) fails to attend its three consecutive meetings without any reasonable cause. | (2) The meeting may be convened by the Chairperson or on the requisition of three members. (3) Quorum for a meeting of the District Public Safety Commission shall be two third of its total membership." }

def poDistrictMeetingsText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 47(4)–(5)"
    pdfFile := poPdf
    pdfPage := 28
    verbatim := "(4) Members shall attend meetings of the Commission as and when required for which at least a week’s notice, with agenda, shall be given. There shall be minimum of one meeting in a month provided an emergency meeting may be held at a short notice not exceeding twenty four hours. (5) Decisions of the Commission shall be by simple majority." }

def poProvincialTermText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 81(1)–(2)"
    pdfFile := poPdf
    pdfPage := 40
    verbatim := "(1) The term of office of a member shall be the same as that of the Provincial Assembly unless he resigns at any time before the expiry of his term, or ceases to be a member of the Provincial Assembly. (2) No member shall be eligible for a second term." }

def poProvincialMeetingsText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 83(2)–(6)"
    pdfFile := poPdf
    pdfPage := 41
    verbatim := "(2) The meeting may be convened by the chairperson or on the requisition of three members (3) Quorum for the meeting of the Commission shall be two-third of its membership. (4) Members shall attend meetings of the Commission as and when required for which at least a week’s notice, with agenda, shall be given. There shall be minimum of one meeting in a month, provided an emergency meeting may be held at a short notice not exceeding twenty four hours. (5) The ex officio Chairperson shall not have the right of vote, except in case of a tie. (6) Decisions of the Commission shall be by simple majority." }

def poNationalMeetingsText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 95(2)–(6)"
    pdfFile := poPdf
    pdfPage := 46
    verbatim := "(2) The meeting may be convened by the Chairperson or on the requisition of three members. (3) Quorum for the meeting of the Commission shall be two-third of its membership. | (5) The ex officio Chairperson will not have the right of vote, except in case of a tie. (6) Decisions of the Commission shall be by simple majority." }

/-- Term of a District, Capital City District or Islamabad District Commission member
(Arts. 45, 57, 69). Provincial and National members instead serve for the life of the
Assembly (Arts. 81, 93), so no number is modelled for them. -/
def poDistrictCommissionTermYears : Nat := 3

/-- No member of any Commission is eligible for a second term. -/
def poCommissionMemberEligible (previousTerms : Nat) : Bool := decide (previousTerms = 0)

/-- Members whose requisition convenes a meeting. -/
def poMeetingRequisitionMembers : Nat := 3

/-- Quorum of every Public Safety Commission: two thirds of its membership (for the
Provincial and National Commissions, Arts. 83(3) and 95(3)). `totalMembers` is the
membership the fraction is taken of. The Provincial and National Commissions consist of
`"twelve members and the ex officio Chairperson"` (Arts. 73, 85), and the Order does not
say whether `"its membership"` counts that Chairperson. This file applies the fraction
to the twelve members, leaving out the ex officio Chairperson (who votes only on a tie):
a quorum of 8. That is a modelling choice; if the Chairperson is counted the membership
is 13 and the quorum is 9. -/
def poCommissionQuorumMet (totalMembers present : Nat) : Bool :=
  fractionMet 2 3 totalMembers present

/-- Ordinary meetings need at least a week's notice with agenda. -/
def poOrdinaryMeetingNoticeLawful (noticeDays : Nat) (agendaGiven : Bool) : Bool :=
  decide (7 ≤ noticeDays) && agendaGiven

/-- An emergency meeting may be held `"at a short notice not exceeding twenty four
hours"`. -/
def poEmergencyMeetingNoticeLawful (noticeHours : Nat) : Bool := decide (noticeHours ≤ 24)

/-- At least one meeting a month. -/
def poMonthlyMeetingDutyMet (meetingsInMonth : Nat) : Bool := decide (1 ≤ meetingsInMonth)

/-- Removal ground: absence from three consecutive meetings without reasonable cause. -/
def poAbsenceRemovalGround (consecutiveMeetingsMissed : Nat) (reasonableCause : Bool) : Bool :=
  decide (3 ≤ consecutiveMeetingsMissed) && !reasonableCause

/-- Decisions are by simple majority, modelled over the votes cast. In the Provincial
and National Commissions the ex officio Chairperson votes only on a tie, which
`chairTieVoteFor` records; for the other Commissions pass `false` (their Chairperson is a
member and his vote is already counted). -/
def poDecisionCarried (votesFor votesAgainst : Nat) (chairTieVoteFor : Bool) : Bool :=
  decide (votesAgainst < votesFor) || (decide (votesFor = votesAgainst) && chairTieVoteFor)

/-- **Two-thirds quorum by size:** 6 of 8, 7 of 10 and 8 of 12 members, each one more
than fails; when an Assembly is not in existence the six independent members constitute
the Provincial or National Commission and four of them form the quorum. The 8-of-12
figure for the Provincial and National Commissions leaves the ex officio Chairperson out
of the membership (see `poCommissionQuorumMet`); on a membership of 13 the quorum is 9. -/
theorem poCommissionQuorum_thresholds :
    poCommissionQuorumMet 8 6 = true ∧ poCommissionQuorumMet 8 5 = false ∧
    poCommissionQuorumMet 10 7 = true ∧ poCommissionQuorumMet 10 6 = false ∧
    poCommissionQuorumMet 12 8 = true ∧ poCommissionQuorumMet 12 7 = false ∧
    poCommissionQuorumMet 6 4 = true ∧ poCommissionQuorumMet 6 3 = false ∧
    poCommissionQuorumMet 12 13 = false ∧
    poCommissionQuorumMet 13 9 = true ∧ poCommissionQuorumMet 13 8 = false := by
  decide

/-- **Meeting rules:** seven days' notice with agenda, or at most twenty-four hours in
an emergency; single term; the third consecutive unexplained absence is a removal ground;
and the ex officio Chairperson's vote matters only on a tie. -/
theorem poCommission_meeting_rules :
    poOrdinaryMeetingNoticeLawful 7 true = true ∧
    poOrdinaryMeetingNoticeLawful 6 true = false ∧
    poOrdinaryMeetingNoticeLawful 7 false = false ∧
    poEmergencyMeetingNoticeLawful 24 = true ∧
    poEmergencyMeetingNoticeLawful 25 = false ∧
    poMonthlyMeetingDutyMet 0 = false ∧
    poCommissionMemberEligible 0 = true ∧
    poCommissionMemberEligible 1 = false ∧
    poAbsenceRemovalGround 3 false = true ∧
    poAbsenceRemovalGround 2 false = false ∧
    poAbsenceRemovalGround 5 true = false ∧
    poDecisionCarried 6 6 true = true ∧
    poDecisionCarried 6 6 false = false ∧
    poDecisionCarried 7 5 false = true ∧
    poDecisionCarried 5 7 true = false := by
  decide

def poReconstitutionText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 80(2)(k)"
    pdfFile := poPdf
    pdfPage := 40
    verbatim := "(k) evaluate the performance of the District and Capital City Public Safety Commissions on annual basis. If on the basis of the evaluation conducted by the Provincial Public Safety Commission, the performance of the Commission is found unsatisfactory, it may recommend the dissolution of such Commission and on dissolution of the Commission the government shall reconstitute the same in accordance with the provisions of this Order within forty five days of such decision;" }

/-- A dissolved District or Capital City Commission must be reconstituted within
forty-five days of the decision (Art. 80(2)(k), (l); Art. 92(3)(j) for Islamabad). -/
def poReconstitutionTimely (decisionDay reconstitutionDay : Nat) : Bool :=
  withinWindow decisionDay reconstitutionDay 45

/-- **Forty-five-day reconstitution clock.** -/
theorem poReconstitution_boundary (d : Nat) :
    poReconstitutionTimely d (d + 45) = true ∧
    poReconstitutionTimely d (d + 45 + 1) = false ∧
    poReconstitutionTimely (d + 1) d = false :=
  ⟨(withinWindow_boundary d 45).1, (withinWindow_boundary d 45).2,
   withinWindow_before_trigger (Nat.lt_succ_self d)⟩

def poFederalComplaintsAuthorityText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 98"
    pdfFile := poPdf
    pdfPage := 46
    verbatim := "98. Composition.-(1) The Federal Police Complaints Authority shall consist of a Chairperson and six members. (2) The President shall appoint the Chairperson of the Federal Police Complaints Authority. (3) The Government shall appoint the members of the Federal Police Complaints Authority on the recommendation of the Federal Public Service Commission." }

def poFederalComplaintsTermText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 99(3)–(4)"
    pdfFile := poPdf
    pdfPage := 47
    verbatim := "(3) A person shall not be appointed for a period of more than three years. (4) No member or the Chairperson shall be eligible for a second term." }

def poProvincialComplaintsAuthorityText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 101(2), 104(1), 105(3)–(4)"
    pdfFile := poPdf
    pdfPage := 48
    verbatim := "(2) The Secretariat shall be headed by an officer not below BS 19 who shall be appointed in consultation with the Authority. | (1) The Provincial Police Complaints Authority shall consist of a Chairperson and six members. | (3) A person shall not be appointed for a period of more than three years. (4) No member or the Chairperson shall be eligible for a second term." }

def poDistrictSecretariatText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 48(2)"
    pdfFile := poPdf
    pdfPage := 28
    verbatim := "(2) The Secretariat shall be headed by an officer of BPS 17 who shall be appointed in consultation with the Commission by the Provincial Government." }

/-- Each Police Complaints Authority, Federal (Art. 98) or Provincial (Art. 104), is a
Chairperson and six members. -/
def poComplaintsAuthoritySize : Nat := 1 + 6

def poComplaintsAuthorityMaxTermYears : Nat := 3

/-- An appointment to a Police Complaints Authority: for not more than three years, and
never a second term (Arts. 99, 105). -/
def poComplaintsAuthorityAppointmentLawful (periodYears previousTerms : Nat) : Bool :=
  decide (0 < periodYears) && decide (periodYears ≤ poComplaintsAuthorityMaxTermYears) &&
    decide (previousTerms = 0)

/-- Minimum pay scale of the head of an Authority's secretariat (`"not below BS 19"`,
Arts. 101(2), 107(2)). -/
def poComplaintsAuthoritySecretaryMinScale : Nat := 19

/-- Pay scale of the head of a District-level Commission secretariat (`"an officer of BPS
17"`, Arts. 48(2), 60(2), 72(2)). -/
def poDistrictCommissionSecretaryScale : Nat := 17

/-- **Seven-member Authority, one term of at most three years,** with a secretariat
headed two pay scales above a District Commission's. -/
theorem poComplaintsAuthority_rules :
    poComplaintsAuthoritySize = 7 ∧
    poDistrictCommissionSecretaryScale + 2 = poComplaintsAuthoritySecretaryMinScale ∧
    poComplaintsAuthorityAppointmentLawful 3 0 = true ∧
    poComplaintsAuthorityAppointmentLawful 4 0 = false ∧
    poComplaintsAuthorityAppointmentLawful 1 1 = false ∧
    poComplaintsAuthorityAppointmentLawful 0 0 = false := by
  decide

def poCoordinationCommitteeText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 110"
    pdfFile := poPdf
    pdfPage := 50
    verbatim := "110. Composition.-The Criminal Justice Coordination Committee shall consist of- (a) District and Sessions Judge (Chairperson) (b) Head of District Police (c) District Public Prosecutor (d) District Superintendent Jail (e) District Probation Officer (f) District Parole Officer (g) Head of Investigation (Secretary)" }

def poCoordinationMeetingText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 111(2)"
    pdfFile := poPdf
    pdfPage := 51
    verbatim := "(2) The meeting of the Criminal Justice Coordination Committee shall be held at least once a month." }

/-- Members of the district Criminal Justice Coordination Committee, in the order of
Art. 110(a)–(g). -/
inductive PoCoordinationMember where
  | districtAndSessionsJudge
  | headOfDistrictPolice
  | districtPublicProsecutor
  | districtSuperintendentJail
  | districtProbationOfficer
  | districtParoleOfficer
  | headOfInvestigation
  deriving DecidableEq, Repr

def poCoordinationCommittee : List PoCoordinationMember :=
  [.districtAndSessionsJudge, .headOfDistrictPolice, .districtPublicProsecutor,
   .districtSuperintendentJail, .districtProbationOfficer, .districtParoleOfficer,
   .headOfInvestigation]

def poCoordinationChairperson : PoCoordinationMember := .districtAndSessionsJudge

def poCoordinationSecretary : PoCoordinationMember := .headOfInvestigation

/-- **Seven-member committee meeting at least monthly,** chaired by the District and
Sessions Judge with the Head of Investigation as Secretary. -/
theorem poCoordinationCommittee_shape :
    poCoordinationCommittee.length = 7 ∧
    poCoordinationCommittee.head? = some poCoordinationChairperson ∧
    poCoordinationCommittee.getLast? = some poCoordinationSecretary ∧
    poMonthlyMeetingDutyMet 1 = true := by
  decide

def poResignationText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 116(2)"
    pdfFile := poPdf
    pdfPage := 51
    verbatim := "(2) No police officer shall resign his office unless he has given to his superior officer notice in writing for a period of not less than two months of his intention to resign." }

def poDirectionPowersText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 119 (opening words)"
    pdfFile := poPdf
    pdfPage := 52
    verbatim := "Subject to rules, a police officer not below the rank of a Sub-Inspector may, give such directions as may be necessary to:" }

def poDisorderPowersText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 122(1), 123(1)"
    pdfFile := poPdf
    pdfPage := 53
    verbatim := "(1) Head of District Police may, whenever and for such time as he may consider necessary but not exceeding two days by notification publicly promulgated or addressed to individuals prohibit in any urban or rural area, the carrying of arms, | any police officer of the rank of Assistant Sub Inspector or above, present at such place of public amusement," }

/-- A police officer must give at least two months' written notice of resignation. -/
def poResignationNoticeSufficient (noticeMonths : Nat) : Bool := decide (2 ≤ noticeMonths)

/-- Directions to the public under Art. 119 may be given only by an officer not below
Sub-Inspector; directions at places of amusement under Art. 123 by an officer of the rank
of Assistant Sub-Inspector or above. -/
def poMayDirectPublic (r : PoliceRank) : Bool := rankNotBelow r .subInspector

def poMayDirectAtAmusement (r : PoliceRank) : Bool := rankNotBelow r .assistantSubInspector

/-- An Art. 122 prohibition on carrying arms may not run beyond two days. -/
def poArmsProhibitionDurationLawful (days : Nat) : Bool :=
  decide (0 < days) && decide (days ≤ 2)

/-- **Rank floors and short clocks of Chapters XII–XIII.** -/
theorem poDirectionPowers_boundaries :
    poResignationNoticeSufficient 2 = true ∧
    poResignationNoticeSufficient 1 = false ∧
    poMayDirectPublic .subInspector = true ∧
    poMayDirectPublic .assistantSubInspector = false ∧
    poMayDirectAtAmusement .assistantSubInspector = true ∧
    poMayDirectAtAmusement .headConstable = false ∧
    poArmsProhibitionDurationLawful 2 = true ∧
    poArmsProhibitionDurationLawful 3 = false := by
  decide

def poUnclaimedPropertyText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 135(1)–(2)"
    pdfFile := poPdf
    pdfPage := 55
    verbatim := "(1) Where any property has been taken charge of under Article 134, Head of District Police shall issue a proclamation within fifteen days in the prescribed manner specifying the articles of which such property consists and requiring that any person who may have a claim thereto shall appear before him or some other officer not below the rank of Assistant Superintendent of Police or Deputy Superintendent of Police especially authorised in this behalf and establish his claim within three months from the date of such proclamation. (2) If the property, or any part thereof, is subject to speedy and natural decay or if the property appears to be of the value of less than one thousand rupees, it may forthwith be disposed off in the prescribed manner under the orders of Head of District Police and the net proceeds of such sale shall be dealt with in the manner provided in Articles 136 and 137." }

/-- Proclamation of unclaimed property: within fifteen days of taking charge. -/
def poProclamationTimely (chargeDay proclamationDay : Nat) : Bool :=
  withinWindow chargeDay proclamationDay 15

/-- Claim to proclaimed property: within three months of the proclamation (abstract
month indices). -/
def poPropertyClaimTimely (proclamationMonth claimMonth : Nat) : Bool :=
  withinWindow proclamationMonth claimMonth 3

/-- Property may be disposed of forthwith when subject to speedy and natural decay or
when it `"appears to be of the value of less than one thousand rupees"`. -/
def poForthwithDisposalPermitted (perishable : Bool) (apparentValueRs : Nat) : Bool :=
  perishable || decide (apparentValueRs < 1000)

/-- **Unclaimed-property clocks and the Rs. 1,000 line (strict).** -/
theorem poUnclaimedProperty_rules (t : Nat) :
    poProclamationTimely t (t + 15) = true ∧
    poProclamationTimely t (t + 15 + 1) = false ∧
    poPropertyClaimTimely t (t + 3) = true ∧
    poPropertyClaimTimely t (t + 3 + 1) = false ∧
    poForthwithDisposalPermitted false 999 = true ∧
    poForthwithDisposalPermitted false 1000 = false ∧
    poForthwithDisposalPermitted true 50000 = true :=
  ⟨(withinWindow_boundary t 15).1, (withinWindow_boundary t 15).2,
   (withinWindow_boundary t 3).1, (withinWindow_boundary t 3).2,
   by decide, by decide, by decide⟩

def poStreetOffencesText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 141, 142"
    pdfFile := poPdf
    pdfPage := 56
    verbatim := "141. Penalty for offences under Articles 138 to 140.-Any person who contravenes any of the provisions of Articles 138 to 140 shall, on conviction, be punished with fine, which may extend to ten thousand rupees, or, in default of payment, with imprisonment for a term not exceeding thirty days. | 142. Suffering disorderly conduct.-Whoever being the keeper of any place of public amusement or public entertainment, knowingly permits or suffers disorderly behaviour or any gambling or any other criminal act, whatsoever, in such place, shall, on conviction be punished with fine which may extend to ten thousand rupees." }

def poPublicOffencesText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 143–150"
    pdfFile := poPdf
    pdfPage := 57
    verbatim := "143. Penalty for contravening orders, etc. under Article 118.-Whoever contravenes or abets the contravention of any order made under Article 118 or any of the condition of the licence issued under such regulations shall on conviction be fined up to ten thousand rupees. | (1) Whoever contravenes, disobeys, opposes or fails to conform to any order given by a police officer under Article 119, and Article 123 shall, on conviction, be punished with fine, which may extend to ten thousand rupees. (2) Whoever contravenes a notification or an order made under clause (1) of Article 122 shall be punished with imprisonment for a term which shall not be less than three months but may extend to two years and with fine up to one hundred thousands rupees. | 145. Penalty for contravention of orders under Articles 131 and 132.-Whoever contravenes any order made under Article 131 and Article 132 shall, on conviction, be punished with imprisonment for a term, which may extend to three years, or with fine up to one hundred thousand rupees, or with both. | 146. Penalty for obtaining employment as a police officer through fraudulent means.-Any person who makes a false statement or a statement which is misleading in material particulars or uses a false document for the purpose of obtaining employment as a police officer shall on conviction be punished with imprisonment for a term which may extend to one year, or with fine up to fifty thousand rupees, or with both. | 147. Warning to first offender.-It shall be lawful for Head of District Police or any other officer authorized by him not below the rank of Inspector, to request the relevant court to issue in lieu of prosecution, a warning in writing to the accused in relation to first commission of any offence mentioned in Articles 138 to 140: Provided that for any subsequent offence mentioned in this Article the offender on conviction will be awarded at least half of the prescribed punishment. | 148. Defiling water in public wells, etc.-Whoever shall defile or cause to be defiled water in any public well, tank, reservoir, pond, pool, aqueduct or part of a river, stream, nullah or other source or means of water supply, so as to render the same unfit for the purpose for which it is set apart, shall on conviction be punished with imprisonment for a term which may extend to six months or with fine which may extend to thirty thousand rupees, or with both. | 149. False alarm of fire, etc.-Whoever knowingly gives or causes to be given a false alarm of fire to the fire brigade or to any officer or fireman thereof shall on conviction be punished with imprisonment for a term which may extend to three months or with fine which may extend to fifteen thousand rupees, or with both. | 150. Penalty for contravention of orders made under Article 124.-Whoever contravenes, or abets the contravention of any order made under Article 124 shall, on conviction, be punished with imprisonment which may extend to three months, or with fine which may extend to ten thousand rupees or with both." }

def poUniformAndComplaintOffencesText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 151–153"
    pdfFile := poPdf
    pdfPage := 58
    verbatim := "151. Penalty for unauthorized use of police uniform.-If any person not being a member of the police wears without authorisation, the uniform of police or any dress having the appearance or bearing any of the distinctive marks of police uniform, he shall, on conviction, be punished with imprisonment for a term which may extend to three years, or with fine up to one hundred thousand rupees, or with both. | 152. Penalty for frivolous or vexatious complaint.-Any person who files a complaint against the police, which on enquiry by the Police Complaints Authority is held frivolous or vexatious, shall be punished on conviction with imprisonment for six months, or with fine, which may extend to fifty thousand rupees, or with both. | 153. Certain offences to be cognizable.-Notwithstanding anything contained in the Code, offences falling under Articles 148 to 152 shall be cognizable." }

/-- Offences against the Order by members of the public (Chapter XVI), by Article. -/
inductive PoPublicOffence where
  /-- Arts. 138–140 (street mischief, obstruction, dogs), punished by Art. 141. -/
  | streetOffence
  /-- Art. 142: keeper suffering disorderly conduct. -/
  | sufferingDisorderlyConduct
  /-- Art. 143: contravening an Art. 118 emergency order. -/
  | contraveningEmergencyOrder
  /-- Art. 144(1): disobeying directions under Arts. 119 and 123. -/
  | disobeyingDirections
  /-- Art. 144(2): contravening an Art. 122 arms prohibition. -/
  | contraveningArmsProhibition
  /-- Art. 145: contravening uniform (Art. 131) or camp/parade (Art. 132) orders. -/
  | contraveningUniformOrParadeOrder
  /-- Art. 146: obtaining police employment by fraud. -/
  | fraudulentEmployment
  /-- Art. 148: defiling public water. -/
  | defilingWater
  /-- Art. 149: false fire alarm. -/
  | falseFireAlarm
  /-- Art. 150: contravening an Art. 124 barrier order. -/
  | contraveningBarrierOrder
  /-- Art. 151: unauthorized use of police uniform. -/
  | unauthorizedUniform
  /-- Art. 152: frivolous or vexatious complaint against the police. -/
  | frivolousComplaint
  deriving DecidableEq, Repr

/-- The Article creating the punishment for each offence. -/
def PoPublicOffence.article : PoPublicOffence → Nat
  | .streetOffence => 141
  | .sufferingDisorderlyConduct => 142
  | .contraveningEmergencyOrder => 143
  | .disobeyingDirections => 144
  | .contraveningArmsProhibition => 144
  | .contraveningUniformOrParadeOrder => 145
  | .fraudulentEmployment => 146
  | .defilingWater => 148
  | .falseFireAlarm => 149
  | .contraveningBarrierOrder => 150
  | .unauthorizedUniform => 151
  | .frivolousComplaint => 152

/-- Sentence band for each Chapter XVI offence.

* Arts. 141–144(1) are fine-only (the Art. 141 default term is modelled separately).
* Art. 144(2) is conjunctive with a three-month floor: `"not be less than three months
  but may extend to two years and with fine up to one hundred thousands rupees"`.
* Art. 152 says `"imprisonment for six months"`, not `"which may extend to"`; the band
  follows the words literally and fixes the term at six months when imprisonment is
  imposed. Either way six months is the ceiling. -/
def poPublicOffenceBand : PoPublicOffence → SentenceBand
  | .streetOffence =>
      { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 10000, mode := .fineOnly }
  | .sufferingDisorderlyConduct =>
      { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 10000, mode := .fineOnly }
  | .contraveningEmergencyOrder =>
      { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 10000, mode := .fineOnly }
  | .disobeyingDirections =>
      { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 10000, mode := .fineOnly }
  | .contraveningArmsProhibition =>
      { minMonths := 3, maxMonths := 24, minFineRs := 0, maxFineRs := some 100000,
        mode := .imprisonmentAndFine }
  | .contraveningUniformOrParadeOrder =>
      { minMonths := 0, maxMonths := 36, minFineRs := 0, maxFineRs := some 100000,
        mode := .eitherOrBoth }
  | .fraudulentEmployment =>
      { minMonths := 0, maxMonths := 12, minFineRs := 0, maxFineRs := some 50000,
        mode := .eitherOrBoth }
  | .defilingWater =>
      { minMonths := 0, maxMonths := 6, minFineRs := 0, maxFineRs := some 30000,
        mode := .eitherOrBoth }
  | .falseFireAlarm =>
      { minMonths := 0, maxMonths := 3, minFineRs := 0, maxFineRs := some 15000,
        mode := .eitherOrBoth }
  | .contraveningBarrierOrder =>
      { minMonths := 0, maxMonths := 3, minFineRs := 0, maxFineRs := some 10000,
        mode := .eitherOrBoth }
  | .unauthorizedUniform =>
      { minMonths := 0, maxMonths := 36, minFineRs := 0, maxFineRs := some 100000,
        mode := .eitherOrBoth }
  | .frivolousComplaint =>
      { minMonths := 6, maxMonths := 6, minFineRs := 0, maxFineRs := some 50000,
        mode := .eitherOrBoth }

/-- Art. 141: imprisonment in default of paying the fine may not exceed thirty days. -/
def poStreetOffenceDefaultMaxDays : Nat := 30

def poStreetOffenceDefaultTermLawful (fineUnpaid : Bool) (days : Nat) : Bool :=
  if fineUnpaid then decide (days ≤ poStreetOffenceDefaultMaxDays) else decide (days = 0)

/-- Art. 153: only the offences under Arts. 148 to 152 are made cognizable by the Order. -/
def poCognizableUnderOrder (o : PoPublicOffence) : Bool :=
  decide (148 ≤ o.article) && decide (o.article ≤ 152)

/-- Art. 147: for a first offence under Arts. 138–140 the court may, at the request of
the Head of District Police or an authorized officer not below Inspector, issue a written
warning in lieu of prosecution. -/
def poWarningInLieuAvailable (o : PoPublicOffence) (firstOffence : Bool)
    (requestingOfficer : PoliceRank) (isHeadOfDistrictPoliceOrAuthorized : Bool) : Bool :=
  decide (o = .streetOffence) && firstOffence && isHeadOfDistrictPoliceOrAuthorized &&
    rankNotBelow requestingOfficer .inspector

/-- Art. 147 proviso: a subsequent offender is `"awarded at least half of the prescribed
punishment"`. Reading the prescribed punishment as the Art. 141 maximum fine, the fine
for a repeat street offence lies between Rs. 5,000 and Rs. 10,000 (a modelling reading). -/
def poRepeatStreetOffenceBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 5000, maxFineRs := some 10000,
    mode := .fineOnly }

/-- **Universal ceilings for every Chapter XVI offence:** no sentence exceeds three
years' imprisonment or a fine of Rs. 100,000, and the four fine-only provisions
(Arts. 141, 142, 143 and 144(1)) never carry a substantive term. -/
theorem poPublicOffence_ceilings (o : PoPublicOffence) {m f : Nat}
    (h : sentenceLawful (poPublicOffenceBand o) m f = true) :
    m ≤ 36 ∧ f ≤ 100000 ∧
    (o = .streetOffence ∨ o = .sufferingDisorderlyConduct ∨
      o = .contraveningEmergencyOrder ∨ o = .disobeyingDirections → m = 0) := by
  have hm := sentenceLawful_term_le h
  have hzero : (poPublicOffenceBand o).maxMonths = 0 → m = 0 :=
    fun hz => Nat.eq_zero_of_le_zero (Nat.le_trans hm (Nat.le_of_eq hz))
  have hfine : o = .streetOffence ∨ o = .sufferingDisorderlyConduct ∨
      o = .contraveningEmergencyOrder ∨ o = .disobeyingDirections → m = 0 := by
    intro ho
    cases ho with
    | inl h1 => subst h1; exact hzero rfl
    | inr ho =>
      cases ho with
      | inl h2 => subst h2; exact hzero rfl
      | inr ho =>
        cases ho with
        | inl h3 => subst h3; exact hzero rfl
        | inr h4 => subst h4; exact hzero rfl
  refine ⟨?_, ?_, hfine⟩
  · cases o <;> exact Nat.le_trans hm (by decide)
  · cases o
    all_goals first
      | exact Nat.le_trans (sentenceLawful_fine_le (F := 10000) rfl h) (by decide)
      | exact Nat.le_trans (sentenceLawful_fine_le (F := 15000) rfl h) (by decide)
      | exact Nat.le_trans (sentenceLawful_fine_le (F := 30000) rfl h) (by decide)
      | exact Nat.le_trans (sentenceLawful_fine_le (F := 50000) rfl h) (by decide)
      | exact Nat.le_trans (sentenceLawful_fine_le (F := 100000) rfl h) (by decide)

/-- **Band edges of Chapter XVI.** Art. 144(2) needs both limbs and at least three
months; Art. 152's term is six months or nothing; the Art. 141 default term stops at
thirty days; a repeat street offender's fine cannot fall below Rs. 5,000. -/
theorem poPublicOffence_band_edges :
    sentenceLawful (poPublicOffenceBand .contraveningArmsProhibition) 3 1 = true ∧
    sentenceLawful (poPublicOffenceBand .contraveningArmsProhibition) 2 1 = false ∧
    sentenceLawful (poPublicOffenceBand .contraveningArmsProhibition) 24 100000 = true ∧
    sentenceLawful (poPublicOffenceBand .contraveningArmsProhibition) 25 100000 = false ∧
    sentenceLawful (poPublicOffenceBand .contraveningArmsProhibition) 3 0 = false ∧
    sentenceLawful (poPublicOffenceBand .frivolousComplaint) 6 0 = true ∧
    sentenceLawful (poPublicOffenceBand .frivolousComplaint) 5 0 = false ∧
    sentenceLawful (poPublicOffenceBand .frivolousComplaint) 7 0 = false ∧
    sentenceLawful (poPublicOffenceBand .frivolousComplaint) 0 50000 = true ∧
    sentenceLawful (poPublicOffenceBand .streetOffence) 0 10000 = true ∧
    sentenceLawful (poPublicOffenceBand .streetOffence) 1 10000 = false ∧
    sentenceLawful (poPublicOffenceBand .streetOffence) 0 10001 = false ∧
    poStreetOffenceDefaultTermLawful true 30 = true ∧
    poStreetOffenceDefaultTermLawful true 31 = false ∧
    poStreetOffenceDefaultTermLawful false 1 = false ∧
    sentenceLawful poRepeatStreetOffenceBand 0 5000 = true ∧
    sentenceLawful poRepeatStreetOffenceBand 0 4999 = false := by
  decide

/-- **Cognizability and warnings:** exactly the five offences of Arts. 148–152 are
cognizable under Art. 153; the warning in lieu of prosecution exists only for a first
street offence and only on the request of an officer not below Inspector. -/
theorem poCognizable_and_warning :
    poCognizableUnderOrder .defilingWater = true ∧
    poCognizableUnderOrder .falseFireAlarm = true ∧
    poCognizableUnderOrder .contraveningBarrierOrder = true ∧
    poCognizableUnderOrder .unauthorizedUniform = true ∧
    poCognizableUnderOrder .frivolousComplaint = true ∧
    poCognizableUnderOrder .fraudulentEmployment = false ∧
    poCognizableUnderOrder .contraveningArmsProhibition = false ∧
    poWarningInLieuAvailable .streetOffence true .inspector true = true ∧
    poWarningInLieuAvailable .streetOffence true .subInspector true = false ∧
    poWarningInLieuAvailable .streetOffence false .inspector true = false ∧
    poWarningInLieuAvailable .defilingWater true .inspector true = false := by
  decide

def poOfficerMisconductText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 155(1)"
    pdfFile := poPdf
    pdfPage := 58
    verbatim := "155. Penalty for certain types of misconduct by police officers.-(1) Any police officer who- (a) makes for obtaining release from service as police officer, a false statement or a statement which is misleading in material particulars or uses a false document for the purpose; (b) is guilty of cowardice, or being a police officer of junior rank, resigns his office or withdraws himself from duties without permission; (c) is guilty of any wilful breach or neglect of any provision of law or of any rule or regulation or any order which he is bound to observe or obey; (d) is guilty of any violation of duty; (e) is found in a state of intoxication, while on duty; (f) malingers or feigns or voluntarily causes hurt to himself with the intention to render himself unfit for duty; (g) is grossly insubordinate to his superior officer or uses criminal force against a superior officer; or (h) engages himself or participates in any demonstration, procession or strike or resorts to or in any way abets any form of strike or coercion or physical duress to force any authority to concede anything, shall, on conviction, for every such offence be punished with imprisonment for a term which may extend to three years and with fine." }

def poOfficerOffencesText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 155(2), 156, 157"
    pdfFile := poPdf
    pdfPage := 59
    verbatim := "(2) Prosecution under this Article shall require a report on writing by an officer authorized in this behalf under the rules. | 156. Penalty for vexatious entry, search, arrest, seizure of property, torture, etc. Whoever, being a police officer- (a) without lawful authority, or reasonable cause, enters or searches or causes to be entered or searched any building, vessel, tent or place; (b) vexatiously and unnecessarily seizes the property of any person; (c) vexatiously and unnecessarily detains, searches or arrests any person; or (d) inflicts torture or violence to any person in his custody; shall, for every such offence, on conviction, be punished with imprisonment for a term, which may extend to five years and with fine. | 157. Penalty for unnecessary delay in producing arrested persons in courts.-Any police officer who vexatiously and unnecessarily delays the forwarding to a court or to any other authority to whom he is legally bound to forward any arrested person, shall, on conviction, be punished with imprisonment for a term which may extend to one year and with fine." }

/-- Offences by police officers (Chapter XVII). -/
inductive PoOfficerOffence where
  /-- Art. 155: the eight listed forms of misconduct. -/
  | misconduct
  /-- Art. 156: vexatious entry, search, seizure, detention or arrest; torture or
  violence to a person in custody. -/
  | vexatiousActOrTorture
  /-- Art. 157: vexatious and unnecessary delay in forwarding an arrested person. -/
  | delayInProducingArrested
  deriving DecidableEq, Repr

/-- Each Chapter XVII punishment is imprisonment `"and with fine"`: both limbs are
imposed (conjunctive reading of the words) and the fine has no stated ceiling. -/
def poOfficerOffenceBand : PoOfficerOffence → SentenceBand
  | .misconduct =>
      { minMonths := 0, maxMonths := 36, minFineRs := 0, maxFineRs := none,
        mode := .imprisonmentAndFine }
  | .vexatiousActOrTorture =>
      { minMonths := 0, maxMonths := 60, minFineRs := 0, maxFineRs := none,
        mode := .imprisonmentAndFine }
  | .delayInProducingArrested =>
      { minMonths := 0, maxMonths := 12, minFineRs := 0, maxFineRs := none,
        mode := .imprisonmentAndFine }

/-- An Art. 155 prosecution needs a written report by an officer authorized under the
rules; Arts. 156 and 157 state no such precondition. -/
def poOfficerProsecutionMayProceed (o : PoOfficerOffence) (authorizedOfficerWrittenReport : Bool) :
    Bool :=
  match o with
  | .misconduct => authorizedOfficerWrittenReport
  | .vexatiousActOrTorture | .delayInProducingArrested => true

/-- **Chapter XVII ceilings (3 / 5 / 1 years) with a compulsory fine:** every sentence
carries both imprisonment and fine and stays within the Article's term. -/
theorem poOfficerOffence_ceilings (o : PoOfficerOffence) {m f : Nat}
    (h : sentenceLawful (poOfficerOffenceBand o) m f = true) :
    0 < m ∧ 0 < f ∧ m ≤ (poOfficerOffenceBand o).maxMonths ∧ m ≤ 60 := by
  have hm := sentenceLawful_term_le h
  have hboth : 0 < m ∧ 0 < f := by
    cases o <;> exact sentenceLawful_and_mode_both_positive rfl h
  refine ⟨hboth.1, hboth.2, hm, ?_⟩
  cases o <;> exact Nat.le_trans hm (by decide)

/-- **Gradation and the report gate:** torture and vexatious arrest (60 months) outrank
general misconduct (36), which outranks delay in production (12); only Art. 155 is gated
by the written report. -/
theorem poOfficerOffence_gradation :
    (poOfficerOffenceBand .delayInProducingArrested).maxMonths <
      (poOfficerOffenceBand .misconduct).maxMonths ∧
    (poOfficerOffenceBand .misconduct).maxMonths <
      (poOfficerOffenceBand .vexatiousActOrTorture).maxMonths ∧
    sentenceLawful (poOfficerOffenceBand .vexatiousActOrTorture) 60 1 = true ∧
    sentenceLawful (poOfficerOffenceBand .vexatiousActOrTorture) 61 1 = false ∧
    sentenceLawful (poOfficerOffenceBand .vexatiousActOrTorture) 60 0 = false ∧
    sentenceLawful (poOfficerOffenceBand .delayInProducingArrested) 13 1 = false ∧
    poOfficerProsecutionMayProceed .misconduct false = false ∧
    poOfficerProsecutionMayProceed .vexatiousActOrTorture false = true := by
  decide

def poManagementBoardCompositionText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 159"
    pdfFile := poPdf
    pdfPage := 59
    verbatim := "159. Composition.-The National Police Management Board shall consist of the following heads of the police establishments and the Federal Law Enforcement Agencies:- (a) Provincial Police Officers of Punjab, Sindh, NWFP and Balochistan; (b) Inspectors General of Railways Police, Pakistan Motorway and Highway Police, Northern Areas and AJK; (c) Capital City Police Officers of Islamabad, Lahore, Karachi, Peshawar and Quetta; (d) Directors General of Federal Investigation Agency and Anti Narcotics Force; (e) Commandants of National Police Academy and Frontier Constabulary; (f) Director General of National Police Bureau (Member Secretary); and (g) any other member that the Federal Government may nominate." }

def poManagementBoardMeetingsText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 161(1)–(3)"
    pdfFile := poPdf
    pdfPage := 60
    verbatim := "(1) Normally two meetings shall be held in a year. Meetings may, however, be convened by the Secretary of the board on the requisition by half of the members of the board. (2) Quorum for the meeting will be three quarters of the total membership and no participation by proxy shall be allowed. (3) Members shall attend the meetings as and when required for which at least one month’s notice, with agenda shall be given." }

/-- Ex officio members of the National Police Management Board named in Art. 159(a)–(f):
4 Provincial Police Officers, 4 Inspectors General (Railways, Motorway, Northern Areas,
AJK), 5 Capital City Police Officers, 2 Directors General (FIA, ANF), 2 Commandants
(National Police Academy, Frontier Constabulary) and the Director General of the National
Police Bureau as Member Secretary. -/
def poManagementBoardNamedMembers : Nat := 4 + 4 + 5 + 2 + 2 + 1

/-- Board size with `nominated` further members under Art. 159(g). -/
def poManagementBoardSize (nominated : Nat) : Nat := poManagementBoardNamedMembers + nominated

/-- Quorum: three quarters of the total membership, proxies not allowed. -/
def poManagementBoardQuorumMet (totalMembers presentInPerson : Nat) : Bool :=
  fractionMet 3 4 totalMembers presentInPerson

/-- A meeting may be requisitioned by half of the members. -/
def poManagementBoardRequisitionValid (totalMembers requisitioning : Nat) : Bool :=
  fractionMet 1 2 totalMembers requisitioning

/-- **Board arithmetic:** eighteen named members; three quarters of eighteen is 13.5, so
fourteen must attend in person; nine may requisition a meeting. -/
theorem poManagementBoard_thresholds :
    poManagementBoardNamedMembers = 18 ∧
    poManagementBoardQuorumMet (poManagementBoardSize 0) 14 = true ∧
    poManagementBoardQuorumMet (poManagementBoardSize 0) 13 = false ∧
    poManagementBoardRequisitionValid (poManagementBoardSize 0) 9 = true ∧
    poManagementBoardRequisitionValid (poManagementBoardSize 0) 8 = false ∧
    poManagementBoardQuorumMet (poManagementBoardSize 2) 15 = true ∧
    poManagementBoardQuorumMet (poManagementBoardSize 2) 14 = false := by
  decide

def poPromotionBoardsText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Article 165, proviso"
    pdfFile := poPdf
    pdfPage := 61
    verbatim := "shall be headed by an officers not below the rank of- (a) Assistant Superintendent of Police or Deputy Superintendent of Police for promotion to the rank of Head Constable; (b) Superintendent of Police for promotion to the rank of Assistant Sub-Inspector and Sub-Inspector; (c) Deputy Inspector General of Police for promotion to the rank of Inspector. (d) Additional Inspector General of Police for promotion to the rank of Deputy Superintendent of Police; and (c) Inspector General for promotion to the rank of Superintendent of Police." }

/-- Minimum rank of the head of the departmental promotion committee or board for
promotion *to* each rank covered by the Art. 165 proviso (`none` where the proviso is
silent). The proviso's last clause is lettered `(c)` a second time in the print. -/
def poPromotionBoardHeadFloor : PoliceRank → Option PoliceRank
  | .headConstable => some .assistantOrDeputySuperintendent
  | .assistantSubInspector => some .superintendent
  | .subInspector => some .superintendent
  | .inspector => some .deputyInspectorGeneral
  | .assistantOrDeputySuperintendent => some .additionalInspectorGeneral
  | .superintendent => some .inspectorGeneral
  | _ => none

/-- **The board head always outranks the rank being filled,** by at least three lines of
the First Schedule. -/
theorem poPromotionBoard_head_outranks (target head : PoliceRank)
    (h : poPromotionBoardHeadFloor target = some head) : target.level + 3 ≤ head.level := by
  cases target <;> first
    | exact Option.noConfusion h
    | (cases Option.some.inj h; decide)

def poSuitLimitationText : StatutoryText :=
  { act := "Police Order, 2002 (C.E.O. 22 of 2002)"
    citation := "Articles 172, 173(1)"
    pdfFile := poPdf
    pdfPage := 63
    verbatim := "the prosecution or suit shall not be entertained, or shall be dismissed, if instituted after more than six months from the date of the action complained of. | the person intending to sue shall give two month’s notice as prescribed in section 80 of Civil Procedure Code 1908, of the intended suit with sufficient description of the wrong complained of." }

def laNoticePeriodExclusionText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 15(2)"
    pdfFile := laPdf
    pdfPage := 8
    verbatim := "(2) In computing the period of limitation prescribed for any suit of which notice has been given in accordance with the requirements of any enactment for the time being in force, the period of such notice shall be excluded." }

def laSpecialLawPeriodText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 29(2)"
    pdfFile := laPdf
    pdfPage := 13
    verbatim := "(2) Where any special or local law prescribes for any suit, appeal or application a period of limitation different from the period prescribed therefor by the first schedule, the provisions of section 3 shall apply, as if such period were prescribed therefor in that schedule, and for the purpose of determining any period of limitation prescribed for any suit, appeal or application by any special or local law (a) the provisions contained in section 4, sections 9 to 18, and section 22 shall apply only in so far as, and to the extent to which, they are not expressly excluded by such special or local law; and (b) the remaining provisions of this Act shall not apply." }

/-- A prosecution or suit against a police officer for an act done under colour of duty
must be instituted not more than six months after the act (abstract month indices). This
is the Art. 172 period itself, with nothing excluded; s. 15(2) of the Limitation Act
speaks only of suits, so it never lengthens the time for a prosecution. -/
def poProceedingAgainstOfficerEntertainable (actMonth institutedMonth : Nat) : Bool :=
  withinWindow actMonth institutedMonth 6

/-- Notice a suit needs under Art. 173(1): two months. -/
def poSuitNoticeMonths : Nat := 2

/-- Months from the act within which a *suit* may be instituted.

* `false` — the literal Art. 172 text read on its own: six months.
* `true` — s. 15(2) of the Limitation Act applied: the two-month period of the Art. 173
  notice is excluded in computing the six months, so the suit may be instituted up to
  eight months after the act. Section 29(2)(a) of that Act applies ss. 9 to 18 to a
  period fixed by a special law unless that law expressly excludes them, and Arts. 172
  and 173 contain no such exclusion. -/
def poSuitLimitationMonths (excludeNoticePeriodUnderLimitationS15 : Bool) : Nat :=
  match excludeNoticePeriodUnderLimitationS15 with
  | false => 6
  | true => 6 + poSuitNoticeMonths

/-- A suit additionally needs two months' prior notice (Art. 173, applying s. 80 of the
Code of Civil Procedure). `excludeNoticePeriodUnderLimitationS15` selects how the
Art. 172 period is computed for the suit (see `poSuitLimitationMonths`): `false` models
Arts. 172 and 173 alone, `true` models them together with s. 15(2) of the Limitation
Act. -/
def poSuitAgainstOfficerMaintainable (excludeNoticePeriodUnderLimitationS15 : Bool)
    (actMonth noticeMonth institutedMonth : Nat) : Bool :=
  decide (actMonth ≤ noticeMonth) &&
    beforeDeadline noticeMonth institutedMonth poSuitNoticeMonths &&
    withinWindow actMonth institutedMonth
      (poSuitLimitationMonths excludeNoticePeriodUnderLimitationS15)

/-- **On the literal text of Arts. 172 and 173, without the s. 15(2) exclusion, the
notice must itself be served within four months of the act:** six months to sue less two
months' notice leaves at most four. This is not the position once s. 15(2) of the
Limitation Act is applied; see `poSuit_notice_within_six_months_with_s15_exclusion`. -/
theorem poSuit_notice_within_four_months {act notice instituted : Nat}
    (h : poSuitAgainstOfficerMaintainable false act notice instituted = true) :
    notice ≤ act + 4 := by
  have h1 : notice + 2 ≤ instituted := of_decide_eq_true (z_and_right (z_and_left h))
  have h2 : instituted ≤ act + 6 := of_decide_eq_true (z_and_right (z_and_right h))
  exact z_le_of_add_le_add_right (Nat.le_trans h1 h2)

/-- **With the notice period excluded under s. 15(2) of the Limitation Act, the suit may
be instituted up to eight months after the act, so the notice may be served at any time
within the full six months.** -/
theorem poSuit_notice_within_six_months_with_s15_exclusion {act notice instituted : Nat}
    (h : poSuitAgainstOfficerMaintainable true act notice instituted = true) :
    notice ≤ act + 6 ∧ instituted ≤ act + 8 := by
  have h1 : notice + 2 ≤ instituted := of_decide_eq_true (z_and_right (z_and_left h))
  have h2 : instituted ≤ act + 8 := of_decide_eq_true (z_and_right (z_and_right h))
  exact ⟨z_le_of_add_le_add_right (Nat.le_trans h1 h2), h2⟩

/-- **Section 15(2) in action:** notice at month 6 and suit at month 8 is timely once the
notice period is excluded, and out of time on the Order's words alone; the exclusion is
of the two-month notice period only (notice at month 7, suit at month 9 is late), it
does not shorten the notice (a suit one month after notice still fails), and a suit that
is timely on the literal text stays timely. -/
theorem poSuit_s15_exclusion_cases :
    poSuitAgainstOfficerMaintainable true 0 6 8 = true ∧
    poSuitAgainstOfficerMaintainable false 0 6 8 = false ∧
    poSuitAgainstOfficerMaintainable true 0 7 9 = false ∧
    poSuitAgainstOfficerMaintainable true 0 6 7 = false ∧
    poSuitAgainstOfficerMaintainable true 0 4 6 = true ∧
    poSuitLimitationMonths false = 6 ∧ poSuitLimitationMonths true = 8 := by
  decide

/-- **Six-month bar boundary** (for the suit, on the literal text of Arts. 172 and 173). -/
theorem poProceeding_limitation_boundary (a : Nat) :
    poProceedingAgainstOfficerEntertainable a (a + 6) = true ∧
    poProceedingAgainstOfficerEntertainable a (a + 6 + 1) = false ∧
    poSuitAgainstOfficerMaintainable false 0 4 6 = true ∧
    poSuitAgainstOfficerMaintainable false 0 5 6 = false :=
  ⟨(withinWindow_boundary a 6).1, (withinWindow_boundary a 6).2, by decide, by decide⟩

/-! ## 3. Prisons Act, 1894 (Act No. IX of 1894)

Verified against the official PDF (footer `Date: 05-09-2024`). The Act leaves the period
and weight of handcuffs and fetters (s. 46(6)–(7)), the period of change of labour
(s. 46(2)) and the loss of remission privileges (s. 46(4)) to Provincial rules, so no
number is modelled for them. The PDF's footnotes record Provincial amendments that are
not reproduced in this federal text.

Whipping. The PDF still prints whipping as a prison punishment (s. 46(12), the s. 47
exception (4), s. 50(1), the s. 52 reference to `"any of the punishments enumerated in
section 46"`, and s. 53). Every definition and theorem below that treats whipping as
available (`paPunishmentAvailable`, `paWhippingLawful`, `paPunishment_caps`,
`paRefusesPartner`, `paWhipping_partners`, `paCombination_cases`,
`paNeedsMedicalCertificate`, `paExecutionPermitted`, `paAward_gates`,
`paLighterRatanRequired`) models that historical 1894 text as printed, not the law now
in force: s. 3 of the Abolition of the Punishment of Whipping Act, 1996 abolished every
sentence of whipping not provided for as hadd. The overlay is modelled at the end of
this section (`paPunishmentSurvives1996Act`, `paWhippingLawfulAfter1996Act`). -/

def paExtentText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Section 1(2), (4)"
    pdfFile := paPdf
    pdfPage := 6
    verbatim := "(2) It extends to the whole of Pakistan. | (4) Nothing in this Act shall apply to civil jails in Sind and the Karachi Division and those jails shall continue to be administered under the provisions of Section 9 to 16 (both inclusive) of" }

/-- The Act extends to the whole of Pakistan but not to civil jails in Sind and the
Karachi Division (s. 1(4)). -/
def paActApplies (civilJail inSindOrKarachiDivision : Bool) : Bool :=
  !(civilJail && inSindOrKarachiDivision)

/-- **Territorial carve-out:** only a civil jail in Sind or the Karachi Division falls
outside the Act. -/
theorem paActApplies_cases :
    paActApplies true true = false ∧ paActApplies true false = true ∧
    paActApplies false true = true ∧ paActApplies false false = true := by
  decide

def paSeparationText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Section 27"
    pdfFile := paPdf
    pdfPage := 12
    verbatim := "27. Separation of prisoners. The requisitions of this Act with respect to the separation of prisoners are as follows:- (1) in a prison containing female as well as male prisoners, the females shall be imprisoned in separate buildings, or separate parts of the same building, in such manner as to prevent their seeing, or conversing or holding any intercourse with, the male prisoners: (2) in a prison where male prisoners under the age of twenty-one are confined, means shall be provided for separating them altogether from the other prisoners and for separating those of them who have arrived at the age of puberty from those who have not: (3) unconvicted criminal prisoners shall be kept apart from convicted criminal prisoners; and (4) civil prisoners shall be kept apart from criminal prisoners." }

/-- Classification facts about a prisoner relevant to s. 27. -/
structure PaPrisoner where
  female : Bool
  completedAgeYears : Nat
  pubertyAttained : Bool
  /-- A civil prisoner (s. 3(4)); otherwise a criminal prisoner. -/
  civil : Bool
  /-- For a criminal prisoner: convicted (as opposed to unconvicted). -/
  convicted : Bool
  deriving DecidableEq, Repr

/-- A male prisoner `"under the age of twenty-one"`. -/
def paYoungMale (p : PaPrisoner) : Bool := !p.female && decide (p.completedAgeYears < 21)

private def paSeparationCore (f₁ y₁ p₁ c₁ v₁ f₂ y₂ p₂ c₂ v₂ : Bool) : Bool :=
  (f₁ != f₂) || (y₁ != y₂) || (y₁ && y₂ && (p₁ != p₂)) || (c₁ != c₂) ||
    (!c₁ && !c₂ && (v₁ != v₂))

private theorem paSeparationCore_symm (f₁ y₁ p₁ c₁ v₁ f₂ y₂ p₂ c₂ v₂ : Bool) :
    paSeparationCore f₁ y₁ p₁ c₁ v₁ f₂ y₂ p₂ c₂ v₂ =
      paSeparationCore f₂ y₂ p₂ c₂ v₂ f₁ y₁ p₁ c₁ v₁ := by
  cases f₁ <;> cases y₁ <;> cases p₁ <;> cases c₁ <;> cases v₁ <;>
    cases f₂ <;> cases y₂ <;> cases p₂ <;> cases c₂ <;> cases v₂ <;> rfl

/-- Whether s. 27 requires two prisoners to be kept apart: (1) females from males;
(2) males under twenty-one from all other prisoners, and among them those who have
reached puberty from those who have not; (3) unconvicted from convicted criminal
prisoners; (4) civil from criminal prisoners. -/
def paMustSeparate (a b : PaPrisoner) : Bool :=
  paSeparationCore a.female (paYoungMale a) a.pubertyAttained a.civil a.convicted
    b.female (paYoungMale b) b.pubertyAttained b.civil b.convicted

/-- **Separation is symmetric.** -/
theorem paMustSeparate_symm (a b : PaPrisoner) : paMustSeparate a b = paMustSeparate b a :=
  paSeparationCore_symm _ _ _ _ _ _ _ _ _ _

/-- **The four s. 27 lines, and the age line at twenty-one:** a male of 20 is kept from
a male of 21 with otherwise identical status, while two convicted men of 21 and 40 need
not be separated; sex, conviction status and civil status each force separation. -/
theorem paSeparation_lines :
    paMustSeparate ⟨false, 20, true, false, true⟩ ⟨false, 21, true, false, true⟩ = true ∧
    paMustSeparate ⟨false, 21, true, false, true⟩ ⟨false, 40, true, false, true⟩ = false ∧
    paMustSeparate ⟨false, 17, true, false, true⟩ ⟨false, 17, false, false, true⟩ = true ∧
    paMustSeparate ⟨true, 30, true, false, true⟩ ⟨false, 30, true, false, true⟩ = true ∧
    paMustSeparate ⟨false, 30, true, false, false⟩ ⟨false, 30, true, false, true⟩ = true ∧
    paMustSeparate ⟨false, 30, true, true, false⟩ ⟨false, 30, true, false, false⟩ = true := by
  decide

def paCellVisitText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Section 29"
    pdfFile := paPdf
    pdfPage := 12
    verbatim := "29. Solitary confinement. No cell shall be used for solitary confinement unless it is furnished with the means of enabling the prisoners to communicate at any time with an officer of the prison, and every prisoner so confined in a cell for more than twenty-four hours, whether as a punishment or otherwise, shall be visited at least once a day by the Medical Officer or Medical Subordinate." }

def paClothingAndLabourText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Sections 33(2), 35(1)–(2)"
    pdfFile := paPdf
    pdfPage := 13
    verbatim := "(2) When any civil prisoner has been committed to prison in execution of a decree in favour of a private person, such person, or his representative, shall within forty-eight hours after the receipt by him of a demand in writing, pay to the Superintendent the cost of the clothing and bedding so supplied to the prisoner; and in default of such payment the prisoner may be released. | (1) No criminal prisoner sentenced to labour or employed on labour at his own desire shall, except on an emergency with the sanction in writing of the Superintendent, be kept to labour for more than nine hours in any one day. (2) The Medical Officer shall from time to time examine the labouring prisoners while they are employed, and shall at least once in every fortnight cause to be recorded upon the history-ticket of each prisoner employed on labour the weight of such prisoner at the time." }

/-- A prisoner kept in a cell for `"more than twenty-four hours"` must be visited at
least once a day by the Medical Officer or Medical Subordinate. -/
def paDailyMedicalVisitRequired (hoursInCell : Nat) : Bool := decide (24 < hoursInCell)

/-- The decree-holder must pay for a civil prisoner's clothing and bedding `"within
forty-eight hours after the receipt by him of a demand in writing"` (s. 33(2)): the
clock runs from the hour the decree-holder or his representative *receives* the demand,
not from the hour it is written or sent. In default the prisoner may be released. -/
def paCivilPrisonerReleasableForDefault (demandReceivedHour nowHour : Nat) (costPaid : Bool) :
    Bool :=
  !costPaid && decide (demandReceivedHour + 48 < nowHour)

/-- Daily labour of a criminal prisoner: not more than nine hours in any one day, except
on an emergency with the Superintendent's written sanction. -/
def paDailyLabourLawful (hours : Nat) (emergencyWithWrittenSanction : Bool) : Bool :=
  decide (hours ≤ 9) || emergencyWithWrittenSanction

/-- Labouring prisoners are weighed, and the weight recorded on the history-ticket, at
least once in every fortnight. -/
def paWeightRecordIntervalLawful (daysSinceLastRecord : Nat) : Bool :=
  decide (daysSinceLastRecord ≤ 14)

/-- **Welfare limits:** the medical visit duty starts after the twenty-fourth hour; the
release power arises only after forty-eight hours from receipt of an unpaid demand; a
tenth hour of labour needs the emergency sanction; and a fifteen-day gap between
weighings is too long. -/
theorem paWelfare_boundaries :
    paDailyMedicalVisitRequired 24 = false ∧ paDailyMedicalVisitRequired 25 = true ∧
    paCivilPrisonerReleasableForDefault 0 48 false = false ∧
    paCivilPrisonerReleasableForDefault 0 49 false = true ∧
    paCivilPrisonerReleasableForDefault 0 49 true = false ∧
    paDailyLabourLawful 9 false = true ∧ paDailyLabourLawful 10 false = false ∧
    paDailyLabourLawful 10 true = true ∧
    paWeightRecordIntervalLawful 14 = true ∧ paWeightRecordIntervalLawful 15 = false := by
  decide

def paProhibitedArticleText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Section 42"
    pdfFile := paPdf
    pdfPage := 15
    verbatim := "42. Penalty for introduction or removal of prohibited article into or from prison and communication with prisoners. | shall, on conviction before a Magistrate, be liable to imprisonment for a term not exceeding six months, or to fine not exceeding two hundred rupees, or to both." }

def paSubordinateOffenceText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Section 54"
    pdfFile := paPdf
    pdfPage := 19
    verbatim := "(1) Every Jailer or officer of a prison subordinate to him who shall be guilty of any violation of duty or wilful breach or neglect of any rule or regulation or lawful order made by competent authority, or who shall withdraw from the duties of his office without permission, or without having given previous notice in writing of his intention for the period of two months, or who shall wilfully overstay any leave granted to him, or who shall engage without authority in any employment other than his prison-duty, or who shall be guilty of cowardice, shall be liable, on conviction before a Magistrate, to fine not exceeding two hundred rupees, or to imprisonment for a period not exceeding three months, or to both. | (2) No person shall under this section be punished twice for the same offence." }

/-- Section 42 (prohibited articles and unauthorized communication): up to six months,
or fine up to Rs. 200, or both. -/
def paProhibitedArticleBand : SentenceBand :=
  { minMonths := 0, maxMonths := 6, minFineRs := 0, maxFineRs := some 200,
    mode := .eitherOrBoth }

/-- Section 54 (offences by the Jailer and subordinate officers, including quitting
without two months' written notice): fine up to Rs. 200, or up to three months, or both. -/
def paSubordinateOffenceBand : SentenceBand :=
  { minMonths := 0, maxMonths := 3, minFineRs := 0, maxFineRs := some 200,
    mode := .eitherOrBoth }

/-- Notice a prison subordinate must give before withdrawing from duty (s. 54(1)). -/
def paSubordinateResignationNoticeMonths : Nat := 2

/-- **Court-imposed ceilings under ss. 42 and 54:** six months / Rs. 200 and three
months / Rs. 200, universally. -/
theorem paCourtOffence_ceilings {m f : Nat} :
    (sentenceLawful paProhibitedArticleBand m f = true → m ≤ 6 ∧ f ≤ 200) ∧
    (sentenceLawful paSubordinateOffenceBand m f = true → m ≤ 3 ∧ f ≤ 200) :=
  ⟨fun h => ⟨sentenceLawful_term_le h, sentenceLawful_fine_le rfl h⟩,
   fun h => ⟨sentenceLawful_term_le h, sentenceLawful_fine_le rfl h⟩⟩

def paPunishmentsAText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Section 46(1)–(5)"
    pdfFile := paPdf
    pdfPage := 16
    verbatim := "46. Punishment of such offences. The Superintendent may examine any person touching any such offence, and determine thereupon, and punish such offence by- (1) a formal warning | (2) change of labour to some more irksome or severe form | (3) hard labour for a period not exceeding seven days in the case of convicted criminal prisoners not sentenced to rigorous imprisonment; | (4) such loss of privileges admissible under the remission system for the time being in force as may be prescribed by rules made by the | (5) the substitution of gunny or other coarse fabric for clothing of other material, not being woolen, for a period which shall not exceed three months;" }

def paPunishmentsBText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Section 46(6)–(12) and final proviso"
    pdfFile := paPdf
    pdfPage := 17
    verbatim := "(6) imposition of handcuffs of such pattern and weight, in such manner and for such period, as may be prescribed by rules made by the | (7) imposition of fetters of such pattern and weight, in such manner and for such period, as may be prescribed by rules made by the | (8) separate confinement for any period not exceeding three months | Separate confinement means such confinement with or without labour as secludes a prisoner from communication with, but not from sight of, other prisoners, and allows him not less than one hour’s exercise per diem and to have his meals in association with one or more other prisoners; | (9) penal diet, that is, restriction of diet in such manner and subject to such conditions regarding labour as may be prescribed by the | Provided that such restriction of diet shall in no case be applied to a prisoner for more than ninety-six consecutive hours, and shall not be repeated except for a fresh offence nor until after an interval of one week; | (10) cellular confinement for any period not exceeding fourteen days: Provided that after each period of cellular confinement an interval of not less duration than such period must elapse before the prisoner is again sentenced to cellular or solitary confinement: Explanation.-Cellular confinement means such confinement with or without labour as entirely secludes a prisoner from communication with, but not from sight of, other prisoners; | penal diet as defined in clause (9) combined with | whipping, provided that the number of stripes shall not exceed thirty; Provided that nothing in this section shall render any female or civil prisoner liable to the imposition of any form of handcuffs or fetters, or to whipping." }

/-- The twelve punishments a Superintendent may award under s. 46 as printed, by clause
number. Clause (12), whipping, is kept because the 1894 text prints it; it did not
survive the Abolition of the Punishment of Whipping Act, 1996
(`paPunishmentSurvives1996Act`). -/
inductive PaPunishment where
  | formalWarning
  | changeOfLabour
  | hardLabour
  | lossOfPrivileges
  | gunnyClothing
  | handcuffs
  | fetters
  | separateConfinement
  | penalDiet
  | cellularConfinement
  | penalDietWithCellular
  | whipping
  deriving DecidableEq, Repr

def PaPunishment.clause : PaPunishment → Nat
  | .formalWarning => 1
  | .changeOfLabour => 2
  | .hardLabour => 3
  | .lossOfPrivileges => 4
  | .gunnyClothing => 5
  | .handcuffs => 6
  | .fetters => 7
  | .separateConfinement => 8
  | .penalDiet => 9
  | .cellularConfinement => 10
  | .penalDietWithCellular => 11
  | .whipping => 12

def paHardLabourMaxDays : Nat := 7
def paGunnyClothingMaxMonths : Nat := 3
def paSeparateConfinementMaxMonths : Nat := 3
def paPenalDietMaxConsecutiveHours : Nat := 96
def paPenalDietRepeatIntervalDays : Nat := 7
def paCellularConfinementMaxDays : Nat := 14
def paWhippingMaxStripes : Nat := 30

/-- Status limits on who may receive a punishment: handcuffs, fetters and whipping are
never available against a female or civil prisoner (final proviso), and hard labour
under clause (3) is confined to convicted criminal prisoners not sentenced to rigorous
imprisonment. For whipping this is the 1894 text as printed; since the 1996 Act it is
available against no prisoner (`paPunishmentSurvives1996Act`). -/
def paPunishmentAvailable (p : PaPunishment) (female civil convicted sentencedToRigorous : Bool) :
    Bool :=
  match p with
  | .handcuffs | .fetters | .whipping => !female && !civil
  | .hardLabour => !civil && convicted && !sentencedToRigorous
  | _ => true

/-- **Protected classes:** no female and no civil prisoner can be handcuffed, fettered or
whipped under s. 46, whatever the other facts. -/
theorem paProtected_classes (female civil convicted rigorous : Bool)
    (h : female = true ∨ civil = true) :
    paPunishmentAvailable .handcuffs female civil convicted rigorous = false ∧
    paPunishmentAvailable .fetters female civil convicted rigorous = false ∧
    paPunishmentAvailable .whipping female civil convicted rigorous = false := by
  cases h with
  | inl hf => rw [hf]; exact ⟨rfl, rfl, rfl⟩
  | inr hc => rw [hc]; cases female <;> exact ⟨rfl, rfl, rfl⟩

/-- Clause (9) proviso: a penal diet runs for at most ninety-six consecutive hours. A
repeat needs both a fresh offence and an interval of one week; `daysSincePreviousEnded =
none` marks a first award. -/
def paPenalDietAwardLawful (consecutiveHours : Nat) (daysSincePreviousEnded : Option Nat)
    (freshOffence : Bool) : Bool :=
  decide (0 < consecutiveHours) && decide (consecutiveHours ≤ paPenalDietMaxConsecutiveHours) &&
    (match daysSincePreviousEnded with
     | none => true
     | some d => freshOffence && decide (paPenalDietRepeatIntervalDays ≤ d))

/-- Clause (10): cellular confinement for at most fourteen days, and after each period
an interval `"of not less duration than such period"` before the next. `previous = none`
marks a first award; otherwise it carries the previous period and the days elapsed since
it ended. -/
def paCellularAwardLawful (days : Nat) (previous : Option (Nat × Nat)) : Bool :=
  decide (0 < days) && decide (days ≤ paCellularConfinementMaxDays) &&
    (match previous with
     | none => true
     | some (previousDays, daysSinceEnded) => decide (previousDays ≤ daysSinceEnded))

/-- Clause (12) with s. 53, modelling the historical 1894 text as printed: at most
thirty stripes, never in instalments, and only in the presence of the Superintendent and
the Medical Officer or Medical Subordinate. This is not a test of present-day
lawfulness: s. 3 of the Abolition of the Punishment of Whipping Act, 1996 abolished the
punishment, and `paWhippingLawfulAfter1996Act` gives the result under that Act. -/
def paWhippingLawful (stripes : Nat) (inInstalments superintendentPresent
    medicalOfficerOrSubordinatePresent : Bool) : Bool :=
  decide (0 < stripes) && decide (stripes ≤ paWhippingMaxStripes) && !inInstalments &&
    superintendentPresent && medicalOfficerOrSubordinatePresent

/-- **Numeric caps of s. 46:** 96 hours of penal diet with a week before any repeat for
a fresh offence; 14 days of cellular confinement with an equal interval; 30 stripes. The
four `paWhippingLawful` conjuncts state the cap of the 1894 text as printed; whipping
itself was abolished in 1996 (`paWhipping_superseded_by_1996Act`). -/
theorem paPunishment_caps :
    paPenalDietAwardLawful 96 none false = true ∧
    paPenalDietAwardLawful 97 none false = false ∧
    paPenalDietAwardLawful 48 (some 7) true = true ∧
    paPenalDietAwardLawful 48 (some 6) true = false ∧
    paPenalDietAwardLawful 48 (some 30) false = false ∧
    paCellularAwardLawful 14 none = true ∧
    paCellularAwardLawful 15 none = false ∧
    paCellularAwardLawful 7 (some (14, 14)) = true ∧
    paCellularAwardLawful 7 (some (14, 13)) = false ∧
    paWhippingLawful 30 false true true = true ∧
    paWhippingLawful 31 false true true = false ∧
    paWhippingLawful 10 true true true = false ∧
    paWhippingLawful 10 false true false = false ∧
    paHardLabourMaxDays = 7 ∧ paGunnyClothingMaxMonths = 3 := by
  decide

def paPluralityAText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Section 47(1), exceptions (1)–(2)"
    pdfFile := paPdf
    pdfPage := 17
    verbatim := "Any two of the punishments enumerated in the last foregoing section may be awarded for any such offence in combination, subject to the following exceptions, namely:- (1) formal warning shall not be combined with any other punishment except loss of privileges under clause (4) of that section; (2) penal diet shall not be combined with change of labour under clause (2) of that section, nor shall any additional period of penal diet awarded singly be combined with any period of penal diet awarded in combination with cellular confinement;" }

def paPluralityBText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Section 47(1), exceptions (3)–(5); 47(2)"
    pdfFile := paPdf
    pdfPage := 18
    verbatim := "confinement shall not be combined with separate confinement, so as to prolong the total period of seclusion to which the prisoner shall be liable | (4) whipping shall not be combined with any other form of punishment except cellular | separate confinement and loss of privileges admissible under the remission system; | (5) no punishment will be combined with any other punishment in contravention of rules made by the | (2) No punishment shall be awarded for any such offence so as to combine, with the punishment awarded for any other such offence, two of the punishments which may not be awarded in combination for any such offence." }

/-- One direction of the s. 47(1) exceptions: whether punishment `a` refuses `b` as a
partner. Clause (11) is itself penal diet with cellular confinement, so the model
applies to it the penal-diet bar of exception (2) and the seclusion bar of exception
(3); that extension is a modelling reading. `prolongsSeclusion` is the fact on which
exception (3) turns. The whipping rows are exception (4) of the 1894 text as printed. -/
def paRefusesPartner (a b : PaPunishment) (prolongsSeclusion : Bool) : Bool :=
  match a, b with
  | .formalWarning, .lossOfPrivileges => false
  | .formalWarning, _ => true
  | .whipping, .cellularConfinement => false
  | .whipping, .separateConfinement => false
  | .whipping, .lossOfPrivileges => false
  | .whipping, _ => true
  | .penalDiet, .changeOfLabour => true
  | .penalDietWithCellular, .changeOfLabour => true
  | .penalDiet, .penalDietWithCellular => true
  | .cellularConfinement, .separateConfinement => prolongsSeclusion
  | .penalDietWithCellular, .separateConfinement => prolongsSeclusion
  | _, _ => false

/-- Whether two distinct s. 46 punishments may be awarded in combination under s. 47(1)
(`"any two"`: never more than two). `contravenesRules` is exception (5). By s. 47(2) the
same test governs punishments for two different prison-offences. -/
def paCombinable (a b : PaPunishment) (prolongsSeclusion contravenesRules : Bool) : Bool :=
  decide (a ≠ b) && !contravenesRules &&
    !(paRefusesPartner a b prolongsSeclusion || paRefusesPartner b a prolongsSeclusion)

/-- **Combination is symmetric.** -/
theorem paCombinable_symm (a b : PaPunishment) (s r : Bool) :
    paCombinable a b s r = paCombinable b a s r := by
  cases a <;> cases b <;> cases s <;> cases r <;> rfl

/-- **Formal warning pairs only with loss of privileges** (exception (1)). -/
theorem paFormalWarning_only_with_loss_of_privileges (b : PaPunishment) (s r : Bool)
    (h : paCombinable .formalWarning b s r = true) : b = .lossOfPrivileges := by
  cases b <;> cases s <;> cases r <;> first | rfl | exact Bool.noConfusion h

/-- **Whipping pairs only with cellular confinement, separate confinement or loss of
privileges** (exception (4)). This is a statement about the 1894 text as printed; under
the 1996 Act whipping cannot be awarded at all, alone or in combination. -/
theorem paWhipping_partners (b : PaPunishment) (s r : Bool)
    (h : paCombinable .whipping b s r = true) :
    b = .cellularConfinement ∨ b = .separateConfinement ∨ b = .lossOfPrivileges := by
  cases b <;> cases s <;> cases r <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact Bool.noConfusion h

/-- **Remaining s. 47 exceptions in action:** penal diet never joins change of labour;
cellular and separate confinement combine only when the total seclusion is not
prolonged; a rule-based bar defeats any pair; and a punishment is never "combined" with
itself. The two whipping conjuncts are the 1894 text as printed. -/
theorem paCombination_cases :
    paCombinable .penalDiet .changeOfLabour false false = false ∧
    paCombinable .penalDiet .penalDietWithCellular false false = false ∧
    paCombinable .cellularConfinement .separateConfinement false false = true ∧
    paCombinable .cellularConfinement .separateConfinement true false = false ∧
    paCombinable .whipping .cellularConfinement false false = true ∧
    paCombinable .whipping .fetters false false = false ∧
    paCombinable .hardLabour .gunnyClothing false false = true ∧
    paCombinable .hardLabour .gunnyClothing false true = false ∧
    paCombinable .fetters .fetters false false = false := by
  decide

def paAwardText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Sections 48, 49, 50(1)"
    pdfFile := paPdf
    pdfPage := 18
    verbatim := "48. Award of punishments under sections 46 and 47.___ (1) The Superintendent shall have power to award any of the punishments enumerated in the two last foregoing sections, subject, in the case of separate confinement for a period exceeding one month, to the previous confirmation of the Inspector General. (2) No officer subordinate to the Superintendent shall have power to award any punishment whatever. | 49. Punishments to be in accordance with foregoing sections. Except by order of a Court of Justice, no punishment other than the punishments specified in the foregoing sections shall be inflicted on any prisoner, and no punishment shall be inflicted on any prisoner otherwise than in accordance with the provisions of those sections. | (1) No punishment of penal diet, either singly or in combination, or of whipping, or of change of labour under section 46, clause (2), shall be executed until the prisoner to whom such punishment has been awarded has been examined by the Medical Officer, who, if he considers the prisoner fit to undergo the punishment, shall certify accordingly in the appropriate column of the punishment-book prescribed in section 12." }

/-- Separate confinement (clause (8) with s. 48(1)), in whole months: at most three, and
any period exceeding one month needs the Inspector General's previous confirmation. -/
def paSeparateConfinementAwardLawful (months : Nat) (inspectorGeneralConfirmed : Bool) : Bool :=
  decide (0 < months) && decide (months ≤ paSeparateConfinementMaxMonths) &&
    (decide (months ≤ 1) || inspectorGeneralConfirmed)

/-- Only the Superintendent may award punishment; no subordinate officer may (s. 48(2)). -/
def paMayAwardPunishment (isSuperintendent : Bool) : Bool := isSuperintendent

/-- Section 50(1): penal diet (alone or combined), whipping and change of labour may not
be executed until the Medical Officer has examined the prisoner and certified fitness.
Whipping is listed because s. 50(1) as printed lists it. -/
def paNeedsMedicalCertificate : PaPunishment → Bool
  | .penalDiet | .penalDietWithCellular | .whipping | .changeOfLabour => true
  | _ => false

/-- The s. 50(1) gate alone, on the 1894 text as printed. `paExecutionPermitted .whipping
true = true` therefore says only that the medical certificate is in order; it does not
say whipping may be executed today, which s. 3 of the 1996 Act forbids
(`paPunishmentSurvives1996Act .whipping = false`). -/
def paExecutionPermitted (p : PaPunishment) (medicalOfficerCertifiedFit : Bool) : Bool :=
  !paNeedsMedicalCertificate p || medicalOfficerCertifiedFit

/-- **Award and execution gates:** one month of separate confinement is the
Superintendent's own power, two or three need confirmation and four are never lawful;
exactly four punishments wait on a medical certificate. The two whipping conjuncts are
the s. 50(1) gate of the 1894 text as printed. -/
theorem paAward_gates :
    paSeparateConfinementAwardLawful 1 false = true ∧
    paSeparateConfinementAwardLawful 2 false = false ∧
    paSeparateConfinementAwardLawful 3 true = true ∧
    paSeparateConfinementAwardLawful 4 true = false ∧
    paMayAwardPunishment false = false ∧
    paExecutionPermitted .whipping false = false ∧
    paExecutionPermitted .penalDietWithCellular false = false ∧
    paExecutionPermitted .cellularConfinement false = true ∧
    paExecutionPermitted .whipping true = true := by
  decide

def paHeinousOffenceText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Sections 52, 53"
    pdfFile := paPdf
    pdfPage := 19
    verbatim := "If any prisoner is guilty of any offence against prison discipline which, by reason of his having frequently committed such offences or otherwise, in the opinion of the Superintendent, is not adequately punishable by the infliction of any punishment which he has power under this Act to award, the Superintendent may forward such prisoner to the Court of the District Magistrate or of any Magistrate of the first class | having jurisdiction, together with a statement of the circumstances, and such Magistrate shall thereupon inquire into and try the charge so brought against the prisoner, and, upon conviction, may sentence him to imprisonment which may extend to one year, such term to be in addition to any term for which such prisoner was undergoing imprisonment when he committed such offence, or may sentence him to any of the punishments enumerated in section 46 | Provided also that no person shall be punished twice for the same offence. | 53. Whipping.___ (1) No punishment of whipping shall be inflicted in installments, or except in the presence of the Superintendent and Medical Officer or Medical Subordinate. (2) Whipping shall be inflicted with a light ratan not less than half an inch in diameter on the buttocks, and in case of prisoners under the age of sixteen it shall be inflicted, in the way of school discipline, with a lighter ratan." }

def paMagistrateAdditionalMaxMonths : Nat := 12

/-- On a s. 52 reference the Magistrate may add imprisonment of up to one year (in
addition to the term being served) or award any s. 46 punishment; in either case nobody
is punished twice for the same offence. -/
def paMagistrateAdditionalTermLawful (additionalMonths : Nat)
    (alreadyPunishedForSameOffence : Bool) : Bool :=
  !alreadyPunishedForSameOffence && decide (0 < additionalMonths) &&
    decide (additionalMonths ≤ paMagistrateAdditionalMaxMonths)

/-- The additional term is consecutive: `"in addition to any term for which such prisoner
was undergoing imprisonment"`. -/
def paTotalTermAfterReference (existingMonths additionalMonths : Nat) : Nat :=
  existingMonths + additionalMonths

/-- Prisoners under sixteen are whipped, `"in the way of school discipline"`, with a
lighter ratan (s. 53(2), 1894 text as printed; superseded with the rest of s. 53 by the
1996 Act). -/
def paLighterRatanRequired (completedAgeYears : Nat) : Bool := decide (completedAgeYears < 16)

/-- **Section 52 ceiling and double-punishment bar:** twelve further months at most,
never a thirteenth, never anything after a punishment already awarded for the same
offence; and the total can only grow by the added term. -/
theorem paMagistrate_reference (existing : Nat) :
    paMagistrateAdditionalTermLawful 12 false = true ∧
    paMagistrateAdditionalTermLawful 13 false = false ∧
    paMagistrateAdditionalTermLawful 1 true = false ∧
    paTotalTermAfterReference existing 12 = existing + 12 ∧
    paLighterRatanRequired 15 = true ∧ paLighterRatanRequired 16 = false :=
  ⟨by decide, by decide, by decide, rfl, by decide, by decide⟩

/-! ### Overlay: Abolition of the Punishment of Whipping Act, 1996 (Act No. VII of 1996)

Verified against the official PDF. The Act came into force at once (s. 1(3)). Section 3
reaches `"the sentence of whipping provided under any law, rule or regulation"`, which
covers the Prisons Act; the only saving is for whipping `"provided for as hadd"`. The
print spells the defined expression `“had”` in s. 2 and `hadd` in s. 3. -/

def paWhippingAbolitionText : StatutoryText :=
  { act := "Abolition of the Punishment of Whipping Act, 1996 (VII of 1996)"
    citation := "Sections 2, 3"
    pdfFile := wpPdf
    pdfPage := 2
    verbatim := "expression “had” means the punishment of crimes laid down in the Holy Quran and Sunnah. | 3. Abolition of punishment of whipping.-Except in cases where the punishment of whipping is provided for as hadd, the sentence of whipping provided under any law, rule or regulation for the time being in force shall stand abolished: Provided that where, on the commencement of this Act, the sentence of whipping awarded by any Court or Tribunal has not been executed, such sentence of whipping shall stand remitted." }

/-- Section 3 of the 1996 Act: a sentence of whipping provided under any law, rule or
regulation survives only where the whipping is provided for as hadd. -/
def whippingSurvives1996Act (providedAsHadd : Bool) : Bool := providedAsHadd

/-- Whipping under s. 46(12) of the Prisons Act is a disciplinary punishment for a
prison-offence, awarded by the Superintendent (or by a Magistrate on a s. 52 reference).
Nothing in the Prisons Act provides for it as hadd, the punishment of crimes laid down
in the Holy Quran and Sunnah. -/
def paPrisonWhippingProvidedAsHadd : Bool := false

/-- Whether a s. 46 punishment is still open after the 1996 Act: every clause except
clause (12). This gate sits on top of the 1894 tests (`paPunishmentAvailable`,
`paCombinable`, `paExecutionPermitted`), whether the punishment is awarded by the
Superintendent or by a Magistrate under s. 52. -/
def paPunishmentSurvives1996Act : PaPunishment → Bool
  | .whipping => whippingSurvives1996Act paPrisonWhippingProvidedAsHadd
  | _ => true

/-- Lawfulness of a prison whipping once the 1996 Act is applied to the 1894 text: the
s. 46(12) / s. 53 conditions of `paWhippingLawful` no longer matter, because the
punishment is not hadd and so stands abolished. -/
def paWhippingLawfulAfter1996Act (stripes : Nat) (inInstalments superintendentPresent
    medicalOfficerOrSubordinatePresent : Bool) : Bool :=
  paPunishmentSurvives1996Act .whipping &&
    paWhippingLawful stripes inInstalments superintendentPresent
      medicalOfficerOrSubordinatePresent

/-- **The 1996 Act supersedes prison whipping:** no number of stripes and no compliance
with s. 53 makes a prison-discipline whipping lawful after the Act, including the
thirty-stripe award that the 1894 text as printed allows. -/
theorem paWhipping_superseded_by_1996Act (stripes : Nat) (inInstalments superintendentPresent
    medicalOfficerOrSubordinatePresent : Bool) :
    paWhippingLawfulAfter1996Act stripes inInstalments superintendentPresent
      medicalOfficerOrSubordinatePresent = false ∧
    paWhippingLawful 30 false true true = true ∧
    paWhippingLawfulAfter1996Act 30 false true true = false :=
  ⟨rfl, by decide, rfl⟩

/-- **Only clause (12) falls:** whipping is the one s. 46 punishment the 1996 Act
removes, leaving eleven of the twelve; hadd whipping under other laws is what s. 3
saves, and a medical certificate under s. 50(1) does not revive prison whipping. -/
theorem paPunishment_1996Act_overlay (p : PaPunishment) :
    (paPunishmentSurvives1996Act p = false ↔ p = .whipping) ∧
    whippingSurvives1996Act true = true ∧ whippingSurvives1996Act false = false ∧
    (paExecutionPermitted .whipping true && paPunishmentSurvives1996Act .whipping) = false := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, rfl, rfl, rfl⟩
  · cases p <;> first | rfl | exact Bool.noConfusion h
  · rw [h]; rfl

def paLiferFettersText : StatutoryText :=
  { act := "Prisons Act, 1894 (IX of 1894)"
    citation := "Sections 57, 59(5)"
    pdfFile := paPdf
    pdfPage := 20
    verbatim := "Prisoners under sentence of imprisonment for life may, subject to any rules made under section 59, be confined in fetters for the first three months after admission to prison. | (2) Should the Superintendent consider it necessary, either for the safe custody of the prisoner himself or for any other reason, that fetters should be retained on any such prisoner for more than three months, he shall apply to the Inspector General for sanction to their retention for the period for which he considers their retention necessary, and the Inspector General may sanction such retention accordingly. | (5) for the award of marks and the shortening of sentences | so, however, that a sentence of imprisonment for life is not shortened to a period of imprisonment less than fifteen years" }

/-- A prisoner sentenced to imprisonment for life may be kept in fetters for the first
three months after admission; retention beyond that needs the Inspector General's
sanction (s. 57). -/
def paLiferFettersLawful (monthsSinceAdmission : Nat) (inspectorGeneralSanction : Bool) : Bool :=
  decide (monthsSinceAdmission ≤ 3) || inspectorGeneralSanction

/-- Remission rules may not shorten a life sentence below fifteen years (s. 59(5)). -/
def paLifeSentenceRemissionFloorYears : Nat := 15

def paLifeRemissionRuleLawful (yearsToBeServed : Nat) : Bool :=
  decide (paLifeSentenceRemissionFloorYears ≤ yearsToBeServed)

/-- **Three-month fetter window and fifteen-year remission floor.** -/
theorem paLifer_rules :
    paLiferFettersLawful 3 false = true ∧ paLiferFettersLawful 4 false = false ∧
    paLiferFettersLawful 4 true = true ∧
    paLifeRemissionRuleLawful 15 = true ∧ paLifeRemissionRuleLawful 14 = false := by
  decide

/-! ## 4. Prisoners Act, 1900 (Act No. III of 1900)

Verified against the official PDF (footer `Date: 11-09-2024`). Parts III, V and VII are
omitted in the consolidated text; the operative numbers are the three distance lines of
Part IX (five, ten and one hundred miles). -/

def prExtentText : StatutoryText :=
  { act := "Prisoners Act, 1900 (III of 1900)"
    citation := "Section 1(2)"
    pdfFile := prPdf
    pdfPage := 4
    verbatim := "(2) It extends to the whole of Pakistan." }

def prLunaticText : StatutoryText :=
  { act := "Prisoners Act, 1900 (III of 1900)"
    citation := "Section 30(1), (3)"
    pdfFile := prPdf
    pdfPage := 9
    verbatim := "order his removal to a lunatic asylum or other place of safe custody within the Province, there to be kept and treated as the Provincial Government directs during the remainder of the term for which he has been ordered or sentenced to be detained or imprisoned, or, if on the expiration of that term it is certified by a medical officer that it is necessary for the safety of the prisoner or others that he should be further detained under medical care or treatment, then until he is discharged according to law. | and the time during which a prisoner is confined in a lunatic asylum under that sub-section shall be reckoned as part of the term of detention or imprisonment which he may have been ordered or sentenced by the Court to undergo." }

/-- The Act extends to the whole of Pakistan (s. 1(2)). -/
def prExtendsToWholeOfPakistan : Bool := true

/-- Time spent in an asylum under s. 30(1) counts towards the sentence, so the term
still to be served is the sentence less time in prison and time in the asylum. -/
def prTermRemainingMonths (sentenceMonths servedInPrisonMonths inAsylumMonths : Nat) : Nat :=
  sentenceMonths - (servedInPrisonMonths + inAsylumMonths)

/-- Detention in the asylum after the term expires is authorized only on a medical
officer's certificate that it is necessary for the safety of the prisoner or others. -/
def prAsylumDetentionAuthorised (termExpired medicalCertificateOfNecessity : Bool) : Bool :=
  !termExpired || medicalCertificateOfNecessity

/-- **Asylum time is sentence time:** a prisoner on a 24-month term who spent 6 months
in prison and 10 in the asylum has 8 left; once the term is spent the remainder is zero
and further detention needs the medical certificate. -/
theorem prLunatic_term_accounting :
    prTermRemainingMonths 24 6 10 = 8 ∧
    prTermRemainingMonths 24 6 18 = 0 ∧
    prTermRemainingMonths 24 6 30 = 0 ∧
    prAsylumDetentionAuthorised true false = false ∧
    prAsylumDetentionAuthorised true true = true ∧
    prAsylumDetentionAuthorised false false = true := by
  decide

def prCivilOrderText : StatutoryText :=
  { act := "Prisoners Act, 1900 (III of 1900)"
    citation := "Section 35"
    pdfFile := prPdf
    pdfPage := 10
    verbatim := "35. Power for Civil Courts to require appearance of prisoner to give evidence. Subject to the provisions of section 39, any Civil Court may, if it thinks that the evidence of any person confined in any prison within the local limits of its appellate jurisdiction, if it is a High Court, or, if it is not a High Court, then within the local limits of the appellate jurisdiction of the High Court to which it is subordinate, is material in any matter pending before it, make an order in the form set forth in the first schedule, directed to the officer in charge of the prison." }

def prCountersignAndDistanceText : StatutoryText :=
  { act := "Prisoners Act, 1900 (III of 1900)"
    citation := "Sections 36(1)–(2), 37, 39(1)"
    pdfFile := prPdf
    pdfPage := 11
    verbatim := "Where an order under section 35 is made in any civil matter pending___ (a) in a Court subordinate to the District Judge, or (b) in a Court of Small Causes | it shall not be forwarded to the officer to whom it is directed, or acted upon by him, until it has been submitted to, and countersigned by,- (i) the District Judge to which the Court is subordinate, or (ii) the District Judge within the local limits of whose jurisdiction the Court of Small Causes is situate. (2) Every order submitted to the District Judge under subsection (1) shall be accompanied by a statement, under the hand of the Judge of the subordinate Court or Court of Small Causes, as the case may be, of the facts which in his opinion render the order necessary, and the District Judge may, after considering such statement, decline to countersign the order. | 37. Power for certain Criminal Courts to require attendance of prisoner to give evidence or answer to charge. Subject to the provisions of section 39, any Criminal Court may, if it thinks that the evidence of any person confined in any prison within the local limits of its appellate jurisdiction, if it is a High Court, or, if it is not a High Court, then within the local limits of the appellate jurisdiction of the High Court to which it is subordinate, is material in any matter pending before it, or if a charge of an offence against such person is made or pending, make an order in the form set forth in the first or second schedule, as the case may be, directed to the officer in charge of the prison: Provided that if such Criminal Court is inferior to the Court of a Magistrate of the first class, the order shall be submitted to, and countersigned by, the District Magistrate to whose Court such Criminal Court is subordinate or within the local limits of whose jurisdiction such Criminal Court is situated. | in a prison more than one hundred miles distant from the place where any Court, subordinate to a High Court in which his evidence is required, is held, the Judge or presiding officer of the Court in which the evidence is so required shall, if he thinks that such person should be removed under this Part for the purpose of giving evidence in such Court, and if the prison is within the local limits of the appellate jurisdiction of the High Court to which such Court is subordinate, apply in writing to the High Court, and the High Court may, if it thinks fit, make an order in the form set forth in the first schedule, directed to the officer in charge of the prison." }

def prBeyondJurisdictionText : StatutoryText :=
  { act := "Prisoners Act, 1900 (III of 1900)"
    citation := "Section 40"
    pdfFile := prPdf
    pdfPage := 12
    verbatim := "40. Persons confined beyond limits of appellate jurisdiction of High Court. Where a person is confined in a prison beyond the local limits of the appellate jurisdiction of a High Court, any Judge of such Court may, if he thinks that such person should be removed under this Part for the purpose of answering a charge of an offence or of giving evidence in any criminal matter in such Court or in any Court subordinate thereto, apply in writing to the Provincial Government of the territories within which the prison is situate, and the Provincial Government may, if it thinks fit, direct that the person be so removed," }

def prCommissionBeyondJurisdictionText : StatutoryText :=
  { act := "Prisoners Act, 1900 (III of 1900)"
    citation := "Sections 44(b)–(c), 45"
    pdfFile := prPdf
    pdfPage := 14
    verbatim := "(b) where it appears to any such Court as aforesaid that the evidence of a person confined in any prison so situate and more than ten miles distant from the place at which such Court is held, is material in any such matter; or (c) where the District Judge declines, under section 36, to countersign an order for removal; | the Court may, if it thinks fit, issue a commission, | 45. Commissions for examination of prisoners beyond limits of appellate jurisdiction of High Court. Where it appears to a High Court that the evidence of a person confined in a prison beyond the local limits of its appellate jurisdiction is material in any civil matter pending before it or before any Court subordinate to it, the High Court may, if it thinks fit, issue a commission," }

/-- How a prisoner's attendance is to be procured under Part IX. -/
inductive PrRoute where
  /-- The court's own order in the First or Second Schedule form (ss. 35, 37). -/
  | ownOrder
  /-- Written application to the High Court, which may itself order production (s. 39). -/
  | highCourtOnApplication
  /-- Written application by a High Court Judge to the Provincial Government (s. 40). -/
  | provincialGovernmentOnApplication
  /-- No removal power: only a High Court commission to examine in prison (s. 45). -/
  | commissionOnly
  deriving DecidableEq, Repr

def prHighCourtRouteMiles : Nat := 100

/-- Route to production. Sections 35 and 37 reach only prisons within the local limits
of the relevant High Court's appellate jurisdiction and are `"subject to"` s. 39: where a
court subordinate to a High Court needs the prisoner's evidence and the prison is more
than one hundred miles from where that court sits, the request goes to the High Court.
Beyond the appellate limits, removal is possible only in criminal matters through the
Provincial Government (s. 40); for civil matters only a commission is provided (s. 45). -/
def prProductionRoute (civilMatter courtIsHighCourt prisonWithinAppellateLimits
    toGiveEvidence : Bool) (distanceMiles : Nat) : PrRoute :=
  if !prisonWithinAppellateLimits then
    (if civilMatter then .commissionOnly else .provincialGovernmentOnApplication)
  else if !courtIsHighCourt && toGiveEvidence && decide (prHighCourtRouteMiles < distanceMiles)
  then .highCourtOnApplication
  else .ownOrder

/-- Countersignature needed before the court's own order may be forwarded or acted on:
the District Judge for a civil court subordinate to him or a Court of Small Causes
(s. 36), the District Magistrate for a criminal court inferior to a Magistrate of the
first class (s. 37 proviso). -/
def prCountersignatureRequired (civilMatter subordinateToDistrictJudgeOrSmallCauses
    inferiorToFirstClassMagistrate : Bool) : Bool :=
  if civilMatter then subordinateToDistrictJudgeOrSmallCauses else inferiorToFirstClassMagistrate

def prOwnOrderActionable (countersignatureRequired countersigned : Bool) : Bool :=
  !countersignatureRequired || countersigned

/-- **One-hundred-mile line (strict) and the jurisdictional split:** at exactly 100
miles a subordinate court orders production itself, at 101 it must apply to the High
Court; a High Court, or a court requiring the prisoner to answer a charge, is not sent
to s. 39; and beyond the appellate limits a civil matter has no removal route at all. -/
theorem prProductionRoute_cases :
    prProductionRoute false false true true 100 = .ownOrder ∧
    prProductionRoute false false true true 101 = .highCourtOnApplication ∧
    prProductionRoute true false true true 101 = .highCourtOnApplication ∧
    prProductionRoute false true true true 500 = .ownOrder ∧
    prProductionRoute false false true false 500 = .ownOrder ∧
    prProductionRoute false false false true 10 = .provincialGovernmentOnApplication ∧
    prProductionRoute true false false true 10 = .commissionOnly ∧
    prOwnOrderActionable (prCountersignatureRequired true true false) false = false ∧
    prOwnOrderActionable (prCountersignatureRequired false true false) false = true := by
  decide

def prAbstainText : StatutoryText :=
  { act := "Prisoners Act, 1900 (III of 1900)"
    citation := "Section 43"
    pdfFile := prPdf
    pdfPage := 13
    verbatim := "43. Officer in charge of prison when to abstain from carrying out order. In any of the following cases, that is to say,___ (a) where the person named in any order made under section 35, section 37 or section 39 appears to be, from sickness or other infirmity, unfit to be removed, the officer in charge of the prison in which he is confined, shall apply to the District or sub-divisional Magistrate within the local limits of whose jurisdic-tion the prison is situate, and if such Magistrate, by writing under his hand, declares himself to be of opinion that the person named in the order is, from sickness or other infirmity, unfit to be removed; or (b) where the person named in any such order is under committal for trial; or (c) where the person named in any such order is under a remand pending trial or pending a preliminary investigation; or (d) where the person named in any such order is in custody for a period which would expire before the expiration of the time required for removing him under this Part and for taking him back to the prison in which he is confined; the officer in charge of the prison shall abstain from carrying out the order, and shall send to the Court from which the order has been issued a statement of the reason for so abstaining; Provided that such officer as aforesaid shall not so abstain where- (i) the order has been made under section 37; and (ii) the person named in the order is confined under committal for trial, or under a remand pending trial or pending a preliminary investigation, and does not appear to be, from sickness or other infirmity unfit to be removed; and (iii) the place, where the evidence of the person named in the order is required, is not more than five miles distant from the prison in which he is confined." }

/-- The prisoner's apparent fitness for removal. `declaredUnfit` is s. 43(a): he appears
unfit and the District or Sub-divisional Magistrate has so declared in writing. -/
inductive PrFitness where
  | fit
  | appearsUnfitNotDeclared
  | declaredUnfit
  deriving DecidableEq, Repr

structure PrOrderFacts where
  /-- The order was made by a criminal court under s. 37 (not s. 35 or s. 39). -/
  madeUnderSection37 : Bool
  fitness : PrFitness
  underCommittalForTrial : Bool
  underRemand : Bool
  /-- Custody would expire before he could be removed and brought back (s. 43(d)). -/
  custodyExpiresBeforeReturn : Bool
  /-- Distance from the prison to the place where the evidence is required. -/
  distanceMiles : Nat
  deriving DecidableEq, Repr

def prNearbyCourtMiles : Nat := 5

/-- The proviso to s. 43: all three limbs cumulatively. -/
def prSection43ProvisoApplies (f : PrOrderFacts) : Bool :=
  f.madeUnderSection37 && (f.underCommittalForTrial || f.underRemand) &&
    decide (f.fitness = .fit) && decide (f.distanceMiles ≤ prNearbyCourtMiles)

/-- Whether the officer in charge must abstain from carrying out the order and report
his reason to the court (s. 43(a)–(d)), unless the proviso requires him to comply. -/
def prOfficerMustAbstain (f : PrOrderFacts) : Bool :=
  (decide (f.fitness = .declaredUnfit) || f.underCommittalForTrial || f.underRemand ||
    f.custodyExpiresBeforeReturn) && !prSection43ProvisoApplies f

/-- **Five-mile proviso:** an under-trial prisoner required by a criminal court not more
than five miles away must be produced; at six miles, or on a civil court's order, or if
he appears unfit, the officer abstains. A convicted prisoner with none of the s. 43
causes is always produced. -/
theorem prAbstain_cases :
    prOfficerMustAbstain ⟨true, .fit, true, false, false, 5⟩ = false ∧
    prOfficerMustAbstain ⟨true, .fit, true, false, false, 6⟩ = true ∧
    prOfficerMustAbstain ⟨false, .fit, true, false, false, 1⟩ = true ∧
    prOfficerMustAbstain ⟨true, .appearsUnfitNotDeclared, false, true, false, 1⟩ = true ∧
    prOfficerMustAbstain ⟨true, .declaredUnfit, false, false, false, 1⟩ = true ∧
    prOfficerMustAbstain ⟨true, .fit, false, false, true, 1⟩ = true ∧
    prOfficerMustAbstain ⟨false, .fit, false, false, false, 90⟩ = false := by
  decide

/-- **The proviso only ever helps under-trial prisoners:** if it applies, the order was
made under s. 37, the prisoner is under committal for trial or under remand, he is fit,
and the place where he is required is within five miles. -/
theorem prSection43Proviso_scope (f : PrOrderFacts) (h : prSection43ProvisoApplies f = true) :
    f.madeUnderSection37 = true ∧
    (f.underCommittalForTrial = true ∨ f.underRemand = true) ∧
    f.fitness = .fit ∧ f.distanceMiles ≤ 5 :=
  ⟨z_and_left (z_and_left (z_and_left h)),
   z_or_elim (z_and_right (z_and_left (z_and_left h))),
   of_decide_eq_true (z_and_right (z_and_left h)),
   of_decide_eq_true (z_and_right h)⟩

def prCommissionText : StatutoryText :=
  { act := "Prisoners Act, 1900 (III of 1900)"
    citation := "Section 44(a)"
    pdfFile := prPdf
    pdfPage := 13
    verbatim := "44. Commissions for examination of prisoners. In any of the following cases, that is to say,- (a) where it appears to any Civil Court that the evidence of a person confined in any prison within the local limits of the appellate jurisdiction of such Court, if it is a High Court, or if it is not a High Court, then within the local limits of the appellate jurisdiction of the High Court to which it is subordinate, who, for any of the causes mentioned in section 42 or section 43, cannot be removed, is material in any matter pending before it" }

def prCostsText : StatutoryText :=
  { act := "Prisoners Act, 1900 (III of 1900)"
    citation := "Section 50"
    pdfFile := prPdf
    pdfPage := 15
    verbatim := "50. Deposit of costs. No order in any civil matter shall be made by a Court under any of the provisions of this Part until the amount of the costs and charges of the execution of such order (to be determined by the Court) is deposited in such Court: | Provided that, if upon any application for such order it appears to the Court to which the application is made, that the applicant has not sufficient means to meet the said costs and charges, the Court may pay the same out of any fund applicable to the contingent expenses of such Court," }

def prCommissionMiles : Nat := 10

/-- A civil court may examine a prisoner on commission in the prison (s. 44) when his
evidence is material and (a) he cannot be removed for a s. 42 or s. 43 cause, or (b) the
prison is more than ten miles from where the court sits, or (c) the District Judge has
declined to countersign an order for removal. -/
def prCommissionAvailable (evidenceMaterial cannotBeRemoved : Bool) (distanceMiles : Nat)
    (districtJudgeDeclined : Bool) : Bool :=
  evidenceMaterial &&
    (cannotBeRemoved || decide (prCommissionMiles < distanceMiles) || districtJudgeDeclined)

/-- No order in a civil matter issues until the costs of executing it are deposited,
unless the court meets them from its contingent fund for an applicant without means. -/
def prCivilOrderMayIssue (costsDeposited courtPaysForApplicantWithoutMeans : Bool) : Bool :=
  costsDeposited || courtPaysForApplicantWithoutMeans

/-- **Ten-mile line (strict), and the ordering of the three distance lines:** a
commission by distance alone is open at 11 miles but not at 10; and 5 < 10 < 100. -/
theorem prCommission_and_distance_lines :
    prCommissionAvailable true false 10 false = false ∧
    prCommissionAvailable true false 11 false = true ∧
    prCommissionAvailable true true 0 false = true ∧
    prCommissionAvailable true false 0 true = true ∧
    prCommissionAvailable false true 50 true = false ∧
    prNearbyCourtMiles < prCommissionMiles ∧ prCommissionMiles < prHighCourtRouteMiles ∧
    prCivilOrderMayIssue false false = false ∧ prCivilOrderMayIssue false true = true := by
  decide

/-! ## 5. Probation of Offenders Ordinance, 1960 (Ordinance No. XLV of 1960)

Verified against the official PDF (`Updated till 17.04.2023`). The Ordinance extends to
the whole of Pakistan but comes into force area by area on notified dates (s. 1(3)). -/

def pbExtentText : StatutoryText :=
  { act := "Probation of Offenders Ordinance, 1960 (XLV of 1960)"
    citation := "Section 1(2)–(3)"
    pdfFile := pbPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. (3) It shall come into force on such date or dates as the Federal Government may, by notification in the official Gazette, appoint, and different dates may be appointed for different areas." }

/-- The Ordinance operates in an area only once a commencement date has been notified
for that area and has arrived. -/
def pbInForceInArea (commencementNotifiedAndArrived : Bool) : Bool := commencementNotifiedAndArrived

def pbCourtsHeadText : StatutoryText :=
  { act := "Probation of Offenders Ordinance, 1960 (XLV of 1960)"
    citation := "Section 3(1)(a)"
    pdfFile := pbPdf
    pdfPage := 2
    verbatim := "(1) The following courts shall be the courts empowered to exercise powers under this Ordinance, namely:__ (a) a High Court" }

def pbCourtsText : StatutoryText :=
  { act := "Probation of Offenders Ordinance, 1960 (XLV of 1960)"
    citation := "Section 3(1)(b)–(f), (2)"
    pdfFile := pbPdf
    pdfPage := 3
    verbatim := "(b) a Court of Sessions | (e) a Magistrate of the 1st Class; and (f) any other magistrate specially empowered in this behalf. | (2) A Court may exercise powers under this Ordinance, whether the case comes before it for original hearing or on appeal or in revision." }

inductive PbCourt where
  | highCourt
  | courtOfSessions
  | magistrateFirstClass
  | magistrateSpeciallyEmpowered
  | otherMagistrate
  deriving DecidableEq, Repr

/-- Courts empowered under s. 3(1) (clauses (c) and (d) stand omitted). A Magistrate who
is not empowered must submit the proceedings to a Magistrate of the first class
(s. 3(3)). -/
def pbCourtEmpowered : PbCourt → Bool
  | .otherMagistrate => false
  | _ => true

/-- **Four empowered courts; an unempowered Magistrate cannot act himself.** -/
theorem pbCourts_empowered :
    pbCourtEmpowered .highCourt = true ∧ pbCourtEmpowered .courtOfSessions = true ∧
    pbCourtEmpowered .magistrateFirstClass = true ∧
    pbCourtEmpowered .magistrateSpeciallyEmpowered = true ∧
    pbCourtEmpowered .otherMagistrate = false ∧
    pbInForceInArea false = false := by
  decide

def pbConditionalDischargeText : StatutoryText :=
  { act := "Probation of Offenders Ordinance, 1960 (XLV of 1960)"
    citation := "Section 4(1)"
    pdfFile := pbPdf
    pdfPage := 3
    verbatim := "(1) Where a court by which a person, not proved to have been previously convicted, is convicted of an offence punishable with imprisonment for not more than two years is of opinion, having regard to:__ (a) the age, character, antecedents or physical or mental condition of the offender, and (b) the nature of the offence or any extenuating circumstances attending the commission of the offence, that it is inexpedient to inflict punishment and that a probation order is not appropriate, the court may, after recording its reasons in writing, make an order discharging him after due admonition, or, if the court thinks fit, it may likewise make an order discharging him subject to the condition that he enters into a bond, with or without sureties, for committing no offence and being of good behaviour during such period not exceeding one year from the date of the order as may be specified therein." }

/-- The gravest punishment the offence carries. Offences not punishable with
imprisonment at all are outside the model. -/
inductive PbPunishment where
  | imprisonmentMonths (months : Nat)
  | imprisonmentForLife
  | death
  deriving DecidableEq, Repr

/-- Section 4 reaches only a person `"not proved to have been previously convicted"`
who is convicted of an offence `"punishable with imprisonment for not more than two
years"`, by an empowered court that records its reasons. -/
def pbDischargeAvailable (court : PbCourt) (previousConvictionProved : Bool)
    (p : PbPunishment) (reasonsRecorded : Bool) : Bool :=
  pbCourtEmpowered court && !previousConvictionProved && reasonsRecorded &&
    (match p with
     | .imprisonmentMonths m => decide (m ≤ 24)
     | _ => false)

def pbConditionalDischargeMaxMonths : Nat := 12

/-- The bond on a conditional discharge runs for a period `"not exceeding one year from
the date of the order"`. -/
def pbConditionalDischargeBondLawful (months : Nat) : Bool :=
  decide (0 < months) && decide (months ≤ pbConditionalDischargeMaxMonths)

/-- **Section 4 ceilings:** a two-year offence qualifies and a 25-month offence does
not; a proved previous conviction excludes the section; the bond may run twelve months
but not thirteen. -/
theorem pbDischarge_boundaries :
    pbDischargeAvailable .magistrateFirstClass false (.imprisonmentMonths 24) true = true ∧
    pbDischargeAvailable .magistrateFirstClass false (.imprisonmentMonths 25) true = false ∧
    pbDischargeAvailable .magistrateFirstClass true (.imprisonmentMonths 6) true = false ∧
    pbDischargeAvailable .otherMagistrate false (.imprisonmentMonths 6) true = false ∧
    pbDischargeAvailable .highCourt false (.imprisonmentMonths 6) false = false ∧
    pbConditionalDischargeBondLawful 12 = true ∧
    pbConditionalDischargeBondLawful 13 = false := by
  decide

def pbProbationOrderText : StatutoryText :=
  { act := "Probation of Offenders Ordinance, 1960 (XLV of 1960)"
    citation := "Section 5(1) and provisos"
    pdfFile := pbPdf
    pdfPage := 4
    verbatim := "(a) any male person is convicted of an offence not being an offence under Chapter VI or Chapter VII of the Pakistan Penal Code (Act XLV of 1860), or under sections 216A, 328, 382, 386, 387,388, 389, 392, 393, 397, 398, 399, 401, 402, 455, or 458 of that Code, or an offence punishable with death or imprisonment for life, or (b) any female person is convicted of any offence other than an offence punishable with death, is of opinion that, having regard to the circumstances including the nature of the offence and the character of the offender, it is expedient to do so, the Court may, for reasons to be recorded in writing, instead of sentencing the person at once, make a probation order, that is to say, an order requiring him or her to be under the supervision of a probation officer for such period, not being less than one year or more than three years, as may be specified in the order: | Provided that the Court shall not pass a probation order unless the offender enters into a bond, with or without sureties, to commit no offence and to keep the peace and be of good behaviour during the period of the bond and to appear and receive sentence if called upon to do so during that period: Provided further that the Court shall not pass a probation order under this section unless it is satisfied that the offender or one of his sureties, if any, has a fixed place of abode or a regular occupation within the local limits of its jurisdiction and is likely to continue in such place of abode or such occupation, during the period of the bond." }

/-- Facts about the offence of conviction. `ppcSection` gives the Pakistan Penal Code
section number and whether it carries the suffix `A` (as in `216A`); `none` for an
offence under another law. -/
structure PbOffence where
  underPpcChapterVIorVII : Bool
  ppcSection : Option (Nat × Bool)
  punishment : PbPunishment
  deriving DecidableEq, Repr

/-- The sixteen Penal Code sections named in s. 5(1)(a). -/
def pbExcludedPpcSections : List (Nat × Bool) :=
  [(216, true), (328, false), (382, false), (386, false), (387, false), (388, false),
   (389, false), (392, false), (393, false), (397, false), (398, false), (399, false),
   (401, false), (402, false), (455, false), (458, false)]

def pbSectionExcluded (s : Option (Nat × Bool)) : Bool :=
  match s with
  | some x => pbExcludedPpcSections.contains x
  | none => false

/-- Offence-based eligibility for a probation order (s. 5(1)). A male offender is
excluded for Chapter VI or VII offences, the sixteen listed sections, and offences
punishable with death or imprisonment for life; a female offender is excluded only for
an offence punishable with death. -/
def pbProbationEligible (female : Bool) (o : PbOffence) : Bool :=
  if female then decide (o.punishment ≠ .death)
  else !o.underPpcChapterVIorVII && !pbSectionExcluded o.ppcSection &&
    decide (o.punishment ≠ .death) && decide (o.punishment ≠ .imprisonmentForLife)

def pbProbationMinMonths : Nat := 12
def pbProbationMaxMonths : Nat := 36

/-- A lawful probation order: eligible offence, empowered court recording reasons, a
supervision period of one to three years, the offender's bond, and a fixed abode or
regular occupation (of the offender or a surety) within the court's local limits. -/
def pbProbationOrderLawful (court : PbCourt) (female : Bool) (o : PbOffence)
    (reasonsRecorded : Bool) (periodMonths : Nat) (bondEntered abodeOrOccupationInLimits : Bool) :
    Bool :=
  pbCourtEmpowered court && pbProbationEligible female o && reasonsRecorded &&
    decide (pbProbationMinMonths ≤ periodMonths) && decide (periodMonths ≤ pbProbationMaxMonths) &&
    bondEntered && abodeOrOccupationInLimits

/-- **Sixteen listed sections.** -/
theorem pbExcludedSections_count :
    pbExcludedPpcSections.length = 16 ∧
    pbSectionExcluded (some (216, true)) = true ∧
    pbSectionExcluded (some (216, false)) = false ∧
    pbSectionExcluded (some (392, false)) = true ∧
    pbSectionExcluded (some (379, false)) = false ∧
    pbSectionExcluded none = false := by
  decide

/-- **A woman is eligible wherever a man is:** s. 5(1)(b) is strictly wider than
s. 5(1)(a). -/
theorem pbProbation_female_at_least_as_wide (o : PbOffence)
    (h : pbProbationEligible false o = true) : pbProbationEligible true o = true :=
  z_and_right (z_and_left h)

/-- **Where the two limbs part:** robbery (s. 392), a Chapter VI offence and an offence
punishable with imprisonment for life are open to probation for a woman but closed for a
man; an offence punishable with death is closed for both; ordinary theft (s. 379, three
years) is open for both. -/
theorem pbProbation_sex_gap :
    pbProbationEligible true ⟨false, some (392, false), .imprisonmentMonths 120⟩ = true ∧
    pbProbationEligible false ⟨false, some (392, false), .imprisonmentMonths 120⟩ = false ∧
    pbProbationEligible true ⟨true, none, .imprisonmentMonths 84⟩ = true ∧
    pbProbationEligible false ⟨true, none, .imprisonmentMonths 84⟩ = false ∧
    pbProbationEligible true ⟨false, none, .imprisonmentForLife⟩ = true ∧
    pbProbationEligible false ⟨false, none, .imprisonmentForLife⟩ = false ∧
    pbProbationEligible true ⟨false, none, .death⟩ = false ∧
    pbProbationEligible false ⟨false, none, .death⟩ = false ∧
    pbProbationEligible false ⟨false, some (379, false), .imprisonmentMonths 36⟩ = true := by
  decide

/-- **One-to-three-year window and the two provisos:** twelve and thirty-six months are
lawful, eleven and thirty-seven are not, and neither the bond nor the abode condition
can be dispensed with. -/
theorem pbProbationOrder_boundaries :
    pbProbationOrderLawful .courtOfSessions false ⟨false, none, .imprisonmentMonths 36⟩
      true 12 true true = true ∧
    pbProbationOrderLawful .courtOfSessions false ⟨false, none, .imprisonmentMonths 36⟩
      true 36 true true = true ∧
    pbProbationOrderLawful .courtOfSessions false ⟨false, none, .imprisonmentMonths 36⟩
      true 11 true true = false ∧
    pbProbationOrderLawful .courtOfSessions false ⟨false, none, .imprisonmentMonths 36⟩
      true 37 true true = false ∧
    pbProbationOrderLawful .courtOfSessions false ⟨false, none, .imprisonmentMonths 36⟩
      true 24 false true = false ∧
    pbProbationOrderLawful .courtOfSessions false ⟨false, none, .imprisonmentMonths 36⟩
      true 24 true false = false := by
  decide

def pbCompensationText : StatutoryText :=
  { act := "Probation of Offenders Ordinance, 1960 (XLV of 1960)"
    citation := "Section 6(1), proviso"
    pdfFile := pbPdf
    pdfPage := 4
    verbatim := "Provided that the amount of compensation, damages and costs so awarded shall in no case exceed the amount of fine which the court might have imposed in respect of the offence." }

def pbBreachText : StatutoryText :=
  { act := "Probation of Offenders Ordinance, 1960 (XLV of 1960)"
    citation := "Sections 7(3)–(4), 8 proviso, 10(1) first proviso"
    pdfFile := pbPdf
    pdfPage := 5
    verbatim := "(3) If the court, after hearing the case, is satisfied that the offender has failed to observe any of the conditions of his bond, including any conditions which may have been imposed under sub-section (2) of section 5, it may forthwith__ (a) sentence him for the original offence, or (b) without prejudice to the continuance in force of the bond, impose upon him a fine not exceeding one thousand rupees: Provided that the court imposing the fine shall take into account the amount of compensation, damages or costs ordered to be paid under section 6. (4) If a fine imposed under clause (b) of sub-section (3) is not paid within such period as the court may fix, the court may sentence the offender for the original offence. | Provided that the appellate court or the court sitting in revision shall not impose a greater punishment than the punishment which might have been imposed by the court by which the offender was convicted. | Provided that in no case shall the duration of the bond be less than one year or more than three years from the date of the original order:" }

/-- Compensation, damages and costs ordered under s. 6 may not together exceed the fine
the court could have imposed for the offence. -/
def pbCompensationOrderLawful (compensationAndDamagesRs costsRs maxFineForOffenceRs : Nat) : Bool :=
  decide (compensationAndDamagesRs + costsRs ≤ maxFineForOffenceRs)

def pbBreachFineMaxRs : Nat := 1000

/-- What a court may do on a proved breach of a probation bond (s. 7(3)). -/
inductive PbBreachOutcome where
  /-- Sentence for the original offence (within that offence's own limits). -/
  | sentenceForOriginalOffence
  /-- A fine, the bond continuing in force. -/
  | fineBondContinues (fineRs : Nat)
  deriving DecidableEq, Repr

def pbBreachOutcomeLawful : PbBreachOutcome → Bool
  | .sentenceForOriginalOffence => true
  | .fineBondContinues f => decide (0 < f) && decide (f ≤ pbBreachFineMaxRs)

/-- If the breach fine is not paid within the time the court fixes, the court may fall
back on sentencing for the original offence (s. 7(4)). -/
def pbMaySentenceAfterUnpaidFine (finePaidWithinFixedPeriod : Bool) : Bool :=
  !finePaidWithinFixedPeriod

/-- A varied bond (s. 10(1)) must still end between one and three years after the
original order, and a surety's bond cannot be varied without the surety's consent (a
fresh bond being required instead). -/
def pbBondVariationLawful (totalMonthsFromOriginalOrder : Nat)
    (hasSureties suretiesConsent : Bool) : Bool :=
  decide (pbProbationMinMonths ≤ totalMonthsFromOriginalOrder) &&
    decide (totalMonthsFromOriginalOrder ≤ pbProbationMaxMonths) &&
    (!hasSureties || suretiesConsent)

/-- **Money and duration ceilings on breach and variation:** compensation plus costs
capped by the available fine; breach fine capped at Rs. 1,000; a varied bond held to the
same one-to-three-year window. -/
theorem pbBreach_and_variation_boundaries :
    pbCompensationOrderLawful 700 300 1000 = true ∧
    pbCompensationOrderLawful 700 301 1000 = false ∧
    pbBreachOutcomeLawful (.fineBondContinues 1000) = true ∧
    pbBreachOutcomeLawful (.fineBondContinues 1001) = false ∧
    pbBreachOutcomeLawful (.fineBondContinues 0) = false ∧
    pbBreachOutcomeLawful .sentenceForOriginalOffence = true ∧
    pbMaySentenceAfterUnpaidFine false = true ∧
    pbBondVariationLawful 36 false false = true ∧
    pbBondVariationLawful 37 false false = false ∧
    pbBondVariationLawful 11 false false = false ∧
    pbBondVariationLawful 24 true false = false := by
  decide

def pbEffectText : StatutoryText :=
  { act := "Probation of Offenders Ordinance, 1960 (XLV of 1960)"
    citation := "Section 11(1) and proviso"
    pdfFile := pbPdf
    pdfPage := 6
    verbatim := "(1) A conviction of an offence, for which an order is made under section 4 or section 5 for discharging the offender after the due admonition or conditionally or placing him on probation, shall be deemed not to be a conviction for any purpose other than the purposes of the proceedings in which the order is made and of any subsequent proceedings which may be taken against the offender under the provisions of this Ordinance: Provided that where an offender, being not less than eighteen years of age at the time of his conviction of an offence for which an order discharging him conditionally or placing him on probation is made, is subsequently sentenced under this Ordinance for that offence, the provisions of this sub-section shall cease to apply to the conviction." }

def pbDisqualificationText : StatutoryText :=
  { act := "Probation of Offenders Ordinance, 1960 (XLV of 1960)"
    citation := "Section 11(2)"
    pdfFile := pbPdf
    pdfPage := 6
    verbatim := "(2) Without prejudice to the foregoing provisions of this section, the conviction of an offender who is discharged after due admonition or conditionally, or who is placed on probation, shall in any event be disregarded for the purposes of any law which imposes any disqualification or disability upon convicted persons, or authorizes or requires the imposition of any such disqualification or disability." }

/-- Whether the conviction is still `"deemed not to be a conviction"` for purposes
outside the proceedings (s. 11(1)). The shield falls away only for an offender who was
at least eighteen at conviction and is later sentenced under the Ordinance for that
offence; a younger offender keeps it even then. This is s. 11(1) only: where it returns
`false` the conviction is still disregarded for statutory disqualifications and
disabilities under s. 11(2) (`pbDisqualificationDisregardApplies`). -/
def pbConvictionShieldApplies (ageAtConvictionYears : Nat)
    (subsequentlySentencedForOffence : Bool) : Bool :=
  !(decide (18 ≤ ageAtConvictionYears) && subsequentlySentencedForOffence)

/-- Section 11(2): `"without prejudice"` to s. 11(1) and `"in any event"`, the conviction
of an offender discharged or placed on probation is disregarded for any law that imposes
a disqualification or disability on convicted persons. Neither the offender's age nor a
later sentence under the Ordinance matters, so the s. 11(1) proviso does not reach it. -/
def pbDisqualificationDisregardApplies (_ageAtConvictionYears : Nat)
    (_subsequentlySentencedForOffence : Bool) : Bool := true

/-- **Age-eighteen line in the proviso, and what survives it:** an adult offender later
sentenced for the offence loses the s. 11(1) shield but keeps the s. 11(2) disregard for
disqualifications. -/
theorem pbConvictionShield_age_line :
    pbConvictionShieldApplies 18 true = false ∧
    pbConvictionShieldApplies 17 true = true ∧
    pbConvictionShieldApplies 40 false = true ∧
    pbDisqualificationDisregardApplies 18 true = true := by
  decide

/-! ## 6. Contempt of Court Ordinance, 2003 (Ordinance No. V of 2003)

Verified against the official PDF (footer `RGN Date: 18-04-2025`). -/

def ccExtentText : StatutoryText :=
  { act := "Contempt of Court Ordinance, 2003 (V of 2003)"
    citation := "Section 1(2)–(3)"
    pdfFile := ccPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of Pakistan. (3) It shall come into force at once and shall be deemed to have taken effect from the ninth day of November, 2003." }

def ccJurisdictionText : StatutoryText :=
  { act := "Contempt of Court Ordinance, 2003 (V of 2003)"
    citation := "Sections 2(g), 3, 4"
    pdfFile := ccPdf
    pdfPage := 4
    verbatim := "means the Supreme Court or a High Court. | The contempt is of three type, namely, the | (1) Every superior court shall have the power to punish a contempt committed in relation to it. (2) Subject to sub-section (3), every High Court shall have the power to punish a contempt committed in relation to any court subordinate to it. (3) No High Court shall proceed in cases in which an alleged contempt is punishable by a subordinate court under the Pakistan Penal Code (Act No. XLV of 1860)." }

/-- The three types of contempt named in s. 3. -/
inductive CcKind where
  | civil
  | criminal
  | judicial
  deriving DecidableEq, Repr

/-- A High Court may punish contempt of a court subordinate to it, except where the
contempt is punishable by the subordinate court itself under the Penal Code (s. 4(2)–(3)). -/
def ccHighCourtMayPunishSubordinateContempt (punishableBySubordinateCourtUnderPpc : Bool) : Bool :=
  !punishableBySubordinateCourtUnderPpc

def ccPunishmentText : StatutoryText :=
  { act := "Contempt of Court Ordinance, 2003 (V of 2003)"
    citation := "Section 5"
    pdfFile := ccPdf
    pdfPage := 4
    verbatim := "(1) Subject to sub-section (2), any person who commits contempt of court shall be punished with imprisonment which may extend to six months simple imprisonment, or with fine which may extend to one hundred thousand rupees, or with both. (2) A person accused of having committed contempt of court may, at any stage, submit an apology and the court, if satisfied that it is bona fide, may discharge him or remit his sentence. Explanation.__ The fact that an accused person genuinely believes that he has not committed contempt and enters a defence shall not detract from the bona fides of an apology. (3) In the case of a contempt having been committed, or alleged to have been committed, by a company, the responsibility therefore shall extend to the persons in the company, directly or indirectly, responsible for the same, who shall also be liable to be punished accordingly. (4) Notwithstanding anything contained in any judgement, no court shall have the power to pass any order of punishment for or in relation to any act of contempt save and except in accordance with sub-section (1)." }

/-- Section 5(1): simple imprisonment up to six months, or fine up to Rs. 100,000, or
both. Section 5(4) makes this the only punishment any court may pass for contempt. -/
def ccPunishmentBand : SentenceBand :=
  { minMonths := 0, maxMonths := 6, minFineRs := 0, maxFineRs := some 100000,
    mode := .eitherOrBoth }

/-- Imprisonment for contempt is simple, never rigorous. -/
def ccImprisonmentIsSimple : Bool := true

/-- Section 5(2): an apology may be tendered at any stage; if the court is satisfied
that it is bona fide it may discharge the accused or remit the sentence. The Explanation
keeps a genuinely held defence from counting against the apology, so entering a defence
is not an input. -/
def ccDischargeOrRemissionOpen (apologySubmitted courtSatisfiedBonaFide : Bool) : Bool :=
  apologySubmitted && courtSatisfiedBonaFide

/-- **Exclusive contempt ceiling:** no sentence exceeds six months or Rs. 100,000. -/
theorem ccPunishment_ceiling {m f : Nat} (h : sentenceLawful ccPunishmentBand m f = true) :
    m ≤ 6 ∧ f ≤ 100000 :=
  ⟨sentenceLawful_term_le h, sentenceLawful_fine_le rfl h⟩

/-- **Band edges and the apology route:** six months with Rs. 100,000 is the top of the
band; seven months or Rs. 100,001 is outside it; an apology helps only if the court finds
it bona fide; and the High Court's reach over subordinate-court contempt stops where the
Penal Code lets the subordinate court punish. -/
theorem ccPunishment_edges :
    sentenceLawful ccPunishmentBand 6 100000 = true ∧
    sentenceLawful ccPunishmentBand 7 0 = false ∧
    sentenceLawful ccPunishmentBand 0 100001 = false ∧
    sentenceLawful ccPunishmentBand 0 1 = true ∧
    ccDischargeOrRemissionOpen true true = true ∧
    ccDischargeOrRemissionOpen true false = false ∧
    ccDischargeOrRemissionOpen false true = false ∧
    ccHighCourtMayPunishSubordinateContempt true = false ∧
    ccHighCourtMayPunishSubordinateContempt false = true := by
  decide

def ccJudicialContemptText : StatutoryText :=
  { act := "Contempt of Court Ordinance, 2003 (V of 2003)"
    citation := "Sections 11(3)–(4), 14"
    pdfFile := ccPdf
    pdfPage := 6
    verbatim := "(3) Judicial contempt proceedings initiated by a judge, or relating to a judge, shall not be heard by the said judge, | (4) No proceedings for judicial contempt shall be initiated after the expiry of one year. | 14. Expunged material.__ No material which has been expunged from the record under the orders of__ (i) a court of competent jurisdiction; or (ii) the presiding officer of the Senate, the National Assembly or a Provincial Assembly, shall be admissible in evidence unless it is otherwise ordered by the court." }

def ccJudicialContemptLimitationMonths : Nat := 12

/-- Limitation on initiating proceedings. Only judicial contempt is time-barred, and
s. 11(4) says `"after the expiry of one year"` without naming the event from which the
year runs; `referenceMonth` is therefore an input the caller must fix (for example the
alleged contempt). Civil and criminal contempt carry no limitation in the Ordinance. -/
def ccInitiationInTime (k : CcKind) (referenceMonth initiationMonth : Nat) : Bool :=
  match k with
  | .judicial => withinWindow referenceMonth initiationMonth ccJudicialContemptLimitationMonths
  | .civil | .criminal => decide (referenceMonth ≤ initiationMonth)

/-- A judge who initiated judicial-contempt proceedings, or to whom they relate, may not
hear them (s. 11(3)). -/
def ccJudgeMayHearJudicialContempt (initiatedByOrRelatesToThatJudge : Bool) : Bool :=
  !initiatedByOrRelatesToThatJudge

/-- Expunged material is inadmissible unless the court orders otherwise (s. 14). -/
def ccExpungedMaterialAdmissible (courtOrdersOtherwise : Bool) : Bool := courtOrdersOtherwise

/-- **One-year bar confined to judicial contempt:** month 12 is in time and month 13 is
not for judicial contempt, while civil and criminal contempt are never barred by lapse
of time under the Ordinance. -/
theorem ccLimitation_only_judicial (r n : Nat) :
    ccInitiationInTime .judicial r (r + 12) = true ∧
    ccInitiationInTime .judicial r (r + 12 + 1) = false ∧
    ccInitiationInTime .civil r (r + n) = true ∧
    ccInitiationInTime .criminal r (r + n) = true ∧
    ccJudgeMayHearJudicialContempt true = false ∧
    ccExpungedMaterialAdmissible false = false :=
  ⟨(withinWindow_boundary r 12).1, (withinWindow_boundary r 12).2,
   decide_eq_true (z_le_add_right r n), decide_eq_true (z_le_add_right r n), rfl, rfl⟩

def ccSubstantialDetrimentText : StatutoryText :=
  { act := "Contempt of Court Ordinance, 2003 (V of 2003)"
    citation := "Sections 15, 18"
    pdfFile := ccPdf
    pdfPage := 7
    verbatim := "15. Innocent publication.__ No person shall be guilty of contempt of court for making any statement, or publishing any material, pertaining to any matter which forms the subject of pending proceedings, if he was not aware of the pendency thereof. | (1) No person shall be found guilty of contempt of court, or punished accordingly, unless the court is satisfied that the contempt is one which is substantially detrimental to the administration of justice or scandalizes the court or otherwise tends to bring the court or Judge of the court into a hatred or ridicule. | (3) Subject to the provisions of this Ordinance, truth shall be a valid defence in cases of contempt of court." }

/-- The s. 18(1) threshold: the court must be satisfied that the contempt is
substantially detrimental to the administration of justice, or scandalizes the court, or
otherwise tends to bring the court or a Judge into hatred or ridicule. -/
def ccGuiltThresholdMet (substantiallyDetrimental scandalizesCourt
    bringsCourtIntoHatredOrRidicule : Bool) : Bool :=
  substantiallyDetrimental || scandalizesCourt || bringsCourtIntoHatredOrRidicule

/-- A statement about pending proceedings is no contempt if its maker was unaware of
the pendency (s. 15). -/
def ccInnocentPublicationDefence (concernsPendingProceedings awareOfPendency : Bool) : Bool :=
  concernsPendingProceedings && !awareOfPendency

/-- **No finding of guilt below the s. 18 threshold.** -/
theorem ccGuiltThreshold_cases :
    ccGuiltThresholdMet false false false = false ∧
    ccGuiltThresholdMet true false false = true ∧
    ccGuiltThresholdMet false true false = true ∧
    ccGuiltThresholdMet false false true = true ∧
    ccInnocentPublicationDefence true false = true ∧
    ccInnocentPublicationDefence true true = false := by
  decide

def ccAppealText : StatutoryText :=
  { act := "Contempt of Court Ordinance, 2003 (V of 2003)"
    citation := "Section 19"
    pdfFile := ccPdf
    pdfPage := 8
    verbatim := "(1) Notwithstanding anything contained in any other law or the rules for the time being in force, orders passed by a superior court in cases of contempt shall be appealable in the following manner:__ (i) in the case of an order passed by a single judge of a High Court an intra-court appeal shall lie to a bench of two or more judges; (ii) in a case in which the original order has been passed by a division or larger bench of a High Court an appeal shall lie to the Supreme Court; and (iii) in the case of an original order passed by a single judge or a bench of two judges of the Supreme Court an intra-court appeal shall lie to a bench of three judges and in case the original order was passed by a bench of three or more judges an intra-court appeal shall lie to a bench of five or more judges. (2) The appellate court may suspend the impugned order pending disposal of the appeal. (3) The limitation period for filing an appeal shall be thirty days." }

/-- Where an appeal from a contempt order lies (s. 19(1)). -/
inductive CcAppealRoute where
  /-- Intra-court appeal in the High Court to a bench of two or more judges. -/
  | highCourtBenchOfTwoOrMore
  /-- Appeal to the Supreme Court. -/
  | supremeCourt
  /-- Intra-court appeal in the Supreme Court to a bench of three judges. -/
  | supremeCourtBenchOfThree
  /-- Intra-court appeal in the Supreme Court to a bench of five or more judges. -/
  | supremeCourtBenchOfFiveOrMore
  deriving DecidableEq, Repr

/-- Appeal route by the court and the size of the bench that passed the original order. -/
def ccAppealRoute (originalInSupremeCourt : Bool) (originalBench : Nat) : CcAppealRoute :=
  if originalInSupremeCourt then
    (if originalBench ≤ 2 then .supremeCourtBenchOfThree else .supremeCourtBenchOfFiveOrMore)
  else
    (if originalBench ≤ 1 then .highCourtBenchOfTwoOrMore else .supremeCourt)

/-- Smallest bench the route requires for an intra-court appeal (`none` for the appeal
from a High Court bench to the Supreme Court, whose composition s. 19 does not fix). -/
def ccAppealMinBench : CcAppealRoute → Option Nat
  | .highCourtBenchOfTwoOrMore => some 2
  | .supremeCourt => none
  | .supremeCourtBenchOfThree => some 3
  | .supremeCourtBenchOfFiveOrMore => some 5

def ccAppealLimitationDays : Nat := 30

def laAppealCopyTimeText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 12(2)"
    pdfFile := laPdf
    pdfPage := 7
    verbatim := "(2) In computing the period of limitation prescribed for an appeal, an application for leave to appeal and an application for a review of judgment, the day on which the judgment complained of was pronounced, and the time requisite for obtaining a copy of the decree, sentence or order appealed from or sought to be reviewed, shall be excluded." }

/-- The appeal must be filed within thirty days (s. 19(3)), counted here from the day of
the order appealed against, that day being excluded. This is the bare s. 19(3) count.
Section 19 does not expressly exclude s. 12 of the Limitation Act, so by s. 29(2)(a) of
that Act (`laSpecialLawPeriodText`) s. 12(2) applies and the time requisite for
obtaining a copy of the order appealed from is excluded as well;
`ccAppealTimelyExcludingCopyTime` adds that exclusion. -/
def ccAppealTimely (orderDay appealDay : Nat) : Bool :=
  withinWindow orderDay appealDay ccAppealLimitationDays

/-- The thirty-day clock with the s. 12(2) exclusion applied: `requisiteCopyDays`, the
time requisite for obtaining a copy of the order appealed from, is left out of the
count, so the last day for filing moves back by that many days. -/
def ccAppealTimelyExcludingCopyTime (orderDay appealDay requisiteCopyDays : Nat) : Bool :=
  withinWindow orderDay appealDay (ccAppealLimitationDays + requisiteCopyDays)

/-- **Routing table of s. 19(1).** -/
theorem ccAppealRoute_table :
    ccAppealRoute false 1 = .highCourtBenchOfTwoOrMore ∧
    ccAppealRoute false 2 = .supremeCourt ∧
    ccAppealRoute false 5 = .supremeCourt ∧
    ccAppealRoute true 1 = .supremeCourtBenchOfThree ∧
    ccAppealRoute true 2 = .supremeCourtBenchOfThree ∧
    ccAppealRoute true 3 = .supremeCourtBenchOfFiveOrMore ∧
    ccAppealRoute true 9 = .supremeCourtBenchOfFiveOrMore := by
  decide

/-- **The appellate bench is strictly larger for original benches of up to four judges,
but not guaranteed beyond that:** s. 19(1)(iii) asks only for `"five or more"`, so an
order of a five-judge (or larger) Supreme Court bench can lawfully go to a bench no
larger than the one that made it. -/
theorem ccAppeal_bench_growth :
    ccAppealMinBench (ccAppealRoute false 1) = some 2 ∧
    ccAppealMinBench (ccAppealRoute true 1) = some 3 ∧
    ccAppealMinBench (ccAppealRoute true 2) = some 3 ∧
    ccAppealMinBench (ccAppealRoute true 3) = some 5 ∧
    ccAppealMinBench (ccAppealRoute true 4) = some 5 ∧
    ccAppealMinBench (ccAppealRoute true 5) = some 5 ∧
    ccAppealMinBench (ccAppealRoute true 7) = some 5 := by
  decide

/-- **Thirty-day appeal clock** on the bare s. 19(3) count, before any exclusion of copy
time under s. 12(2) of the Limitation Act. -/
theorem ccAppeal_boundary (d : Nat) :
    ccAppealTimely d (d + 30) = true ∧
    ccAppealTimely d (d + 30 + 1) = false ∧
    ccAppealTimely (d + 1) d = false :=
  ⟨(withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2,
   withinWindow_before_trigger (Nat.lt_succ_self d)⟩

/-- **Copy time under s. 12(2) of the Limitation Act:** with `c` days requisite for the
copy, day `30 + c` is the last timely day; with none the test is the bare one; and an
appeal on day 37 is late on the bare count but timely where seven days went on the copy. -/
theorem ccAppeal_copy_time_exclusion (d c : Nat) :
    ccAppealTimelyExcludingCopyTime d (d + (30 + c)) c = true ∧
    ccAppealTimelyExcludingCopyTime d (d + (30 + c) + 1) c = false ∧
    ccAppealTimelyExcludingCopyTime d c 0 = ccAppealTimely d c ∧
    ccAppealTimely 0 37 = false ∧
    ccAppealTimelyExcludingCopyTime 0 37 7 = true ∧
    ccAppealTimelyExcludingCopyTime 0 38 7 = false :=
  ⟨(withinWindow_boundary d (30 + c)).1, (withinWindow_boundary d (30 + c)).2, rfl,
   by decide, by decide, by decide⟩

/-! ## 7. Prevention of Corruption Act, 1947 (Act No. II of 1947)

Verified against the official PDF (footer `Date: 10-01-2025`, incorporating Act LII of
2021). Section 6 (previous sanction for prosecution) stands omitted, so the Act as
printed contains no sanction requirement. Sections 5B and 5C are noted in the PDF as
inserted in the Act's application to the former Province of West Pakistan. -/

def pcExtentText : StatutoryText :=
  { act := "Prevention of Corruption Act, 1947 (II of 1947)"
    citation := "Sections 1(2), 3"
    pdfFile := pcPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan and applies to all citizens of Pakistan and persons in the service of Government wherever they may be. | An offence punishable under Section 161, 162, 163, 164, 165 or 165-A of the Pakistan Penal Code (XLV of 1860) shall be deemed to be a cognizable offence for the purposes of the Code of Criminal Procedure, 1898 (V of 1898), notwithstanding anything to the contrary contained therein:" }

/-- The Penal Code offences that s. 3 deems cognizable, as (section number, `A` suffix). -/
def pcDeemedCognizableSections : List (Nat × Bool) :=
  [(161, false), (162, false), (163, false), (164, false), (165, false), (165, true)]

/-- The Act applies throughout Pakistan and, outside it, to citizens of Pakistan and
persons in the service of Government (s. 1(2)). -/
def pcActApplies (withinPakistan citizenOfPakistan inServiceOfGovernment : Bool) : Bool :=
  withinPakistan || citizenOfPakistan || inServiceOfGovernment

/-- **Six deemed-cognizable offences; extraterritorial reach follows the person.** -/
theorem pcExtent_and_cognizable :
    pcDeemedCognizableSections.length = 6 ∧
    pcActApplies false true false = true ∧
    pcActApplies false false true = true ∧
    pcActApplies false false false = false := by
  decide

def pcPresumptionText : StatutoryText :=
  { act := "Prevention of Corruption Act, 1947 (II of 1947)"
    citation := "Section 4(3)"
    pdfFile := pcPdf
    pdfPage := 3
    verbatim := "(3) Notwithstanding anything contained in sub-sections (1) and (2), the court may decline to draw the presumption referred to in either of the said sub-sections if the gratification or thing aforesaid is, in its opinion, so trivial that no inference of corruption may fairly be drawn." }

/-- The s. 4 presumption arises once acceptance (or giving) of the gratification or
valuable thing is proved, but the court may decline to draw it where the thing is so
trivial that no inference of corruption may fairly be drawn. -/
def pcPresumptionDrawn (gratificationProved courtDeclinesAsTrivial : Bool) : Bool :=
  gratificationProved && !courtDeclinesAsTrivial

def pcCriminalMisconductHeadText : StatutoryText :=
  { act := "Prevention of Corruption Act, 1947 (II of 1947)"
    citation := "Section 5(1) (opening words)"
    pdfFile := pcPdf
    pdfPage := 3
    verbatim := "A public servant is said to commit the offence of criminal misconduct" }

def pcCriminalMisconductText : StatutoryText :=
  { act := "Prevention of Corruption Act, 1947 (II of 1947)"
    citation := "Section 5(1)(e), 5(2)"
    pdfFile := pcPdf
    pdfPage := 4
    verbatim := "(e) if he, or any of his dependants, is in possession, for which the public servant cannot reasonably account, of pecuniary resources or of property disproportionate to his known sources of income. | (2) Any public servant who commits or attempts to commit criminal misconduct | shall be punishable with imprisonment for a term which may extend to ten years but not less than seven years" }

/-- The five heads of criminal misconduct in s. 5(1)(a)–(e). -/
inductive PcMisconductHead where
  | habitualGratification
  | valuableThingWithoutConsideration
  | misappropriationOfEntrustedProperty
  | abuseOfPositionForAdvantage
  | disproportionateAssets
  deriving DecidableEq, Repr

/-- Section 5(2) as substituted by Act LII of 2021: imprisonment of not less than seven
and up to ten years for committing or attempting criminal misconduct. The sub-section
names no fine. -/
def pcCriminalMisconductBand : SentenceBand :=
  { minMonths := 84, maxMonths := 120, minFineRs := 0, maxFineRs := none,
    mode := .imprisonmentOnly }

/-- **Seven-year floor, ten-year ceiling:** every s. 5(2) sentence lies between 84 and
120 months and carries no fine under that sub-section. -/
theorem pcCriminalMisconduct_band {m f : Nat}
    (h : sentenceLawful pcCriminalMisconductBand m f = true) : 84 ≤ m ∧ m ≤ 120 ∧ f = 0 := by
  have hpos : 0 < m := of_decide_eq_true (z_and_left (z_and_left h))
  exact ⟨sentenceLawful_term_ge h hpos, sentenceLawful_term_le h,
         of_decide_eq_true (z_and_right (z_and_left h))⟩

theorem pcCriminalMisconduct_edges :
    sentenceLawful pcCriminalMisconductBand 84 0 = true ∧
    sentenceLawful pcCriminalMisconductBand 83 0 = false ∧
    sentenceLawful pcCriminalMisconductBand 120 0 = true ∧
    sentenceLawful pcCriminalMisconductBand 121 0 = false ∧
    sentenceLawful pcCriminalMisconductBand 96 5000 = false ∧
    pcPresumptionDrawn true false = true ∧
    pcPresumptionDrawn true true = false := by
  decide

def pcInvestigationRankText : StatutoryText :=
  { act := "Prevention of Corruption Act, 1947 (II of 1947)"
    citation := "Section 5-A"
    pdfFile := pcPdf
    pdfPage := 4
    verbatim := "Notwithstanding anything contained in the Code of Criminal Procedure, 1898 (Act V of 1898), no officer below the rank of Inspector of Police shall investigate any offence punishable under any of the sections of the Pakistan Penal Code (Act XLV of 1860), mentioned in section 3 or any offence punishable under section 5 without an order of a Magistrate of the first class or make an arrest therefor without a warrant:" }

/-- Section 5-A: an officer below Inspector may investigate a s. 3 or s. 5 offence only
on the order of a Magistrate of the first class. Ranks are those of the Police Order
First Schedule above. -/
def pcInvestigationLawful (r : PoliceRank) (firstClassMagistrateOrder : Bool) : Bool :=
  rankNotBelow r .inspector || firstClassMagistrateOrder

/-- Likewise such an officer may arrest for those offences only with a warrant. -/
def pcArrestLawful (r : PoliceRank) (warrant : Bool) : Bool :=
  rankNotBelow r .inspector || warrant

/-- **Inspector floor:** an Inspector investigates and arrests on his own authority; a
Sub-Inspector needs the Magistrate's order to investigate and a warrant to arrest. -/
theorem pcInvestigationRank_floor :
    pcInvestigationLawful .inspector false = true ∧
    pcInvestigationLawful .subInspector false = false ∧
    pcInvestigationLawful .subInspector true = true ∧
    pcArrestLawful .inspector false = true ∧
    pcArrestLawful .subInspector false = false ∧
    pcArrestLawful .subInspector true = true := by
  decide

def pcWestPakistanNoteText : StatutoryText :=
  { act := "Prevention of Corruption Act, 1947 (II of 1947)"
    citation := "Editorial footnote to sections 5B and 5C"
    pdfFile := pcPdf
    pdfPage := 4
    verbatim := "Section 5B and 5C, have been ins. In its application to the Province of W. Pakistan by W.P. Ordinance No. XVII of 1960" }

def pcAssetsOffencesText : StatutoryText :=
  { act := "Prevention of Corruption Act, 1947 (II of 1947)"
    citation := "Sections 5B(2), 5C(1), 6, 7"
    pdfFile := pcPdf
    pdfPage := 5
    verbatim := "he shall be punishable with imprisonment for a term which may extend to ten years but not less than five years and shall also be liable to fine. | 5C. Possession of property disproportionate to known sources of income.-(1) Any public servant who has in his possession any property, movable or immovable, either in his own name or in the name of any other person, which there is reason to believe to have been acquired by improper means and which is proved to be disproportionate to the known sources of income of such public servant shall, if he fails to account for such possession to the satisfaction of the Court trying him, be punishable with imprisonment for a term which may extend to ten years but not less than five years and with fine, and on such conviction the property found to be disproportionate to the known sources of income of the accused by the Court shall be forfeited to the Government concerned | 6. Omitted | 7. Accused person to be competent witness. Any person charged with an offence punishable under section 161 or section 165 of the Pakistan Penal Code or under sub-section (2) of section 5 of this Act shall be competent witness for the defence and may give evidence on oath in disproof of the charges made against him or any person charged together with him at the same trial: Provided that- (a) he shall not be called as a witness except on his own request," }

/-- Section 5B(2) (false or withheld declaration of assets): five to ten years'
imprisonment, and the offender `"shall also be liable to fine"`. The imprisonment is
compulsory; the fine is a liability, which the model reads as leaving its imposition to
the court, so a sentence of imprisonment with no fine is within the band. No fine
ceiling is stated. -/
def pcFalseDeclarationBand : SentenceBand :=
  { minMonths := 60, maxMonths := 120, minFineRs := 0, maxFineRs := none,
    mode := .imprisonmentWithLiabilityToFine }

/-- Section 5C(1) (unexplained disproportionate property): five to ten years'
imprisonment `"and with fine"`, read conjunctively, so both limbs are imposed. No fine
ceiling is stated. -/
def pcDisproportionatePropertyBand : SentenceBand :=
  { minMonths := 60, maxMonths := 120, minFineRs := 0, maxFineRs := none,
    mode := .imprisonmentAndFine }

/-- On a s. 5C conviction the property found disproportionate is forfeited to the
Government concerned; the forfeiture is not discretionary. -/
def pcForfeitureFollowsConviction (convictedUnder5C : Bool) : Bool := convictedUnder5C

/-- Section 6 stands omitted: the Act as printed makes no previous sanction a condition
of prosecution. (Sanction requirements in other laws are outside this model.) -/
def pcPreviousSanctionRequiredByThisAct : Bool := false

/-- The accused is a competent defence witness but may be called only at his own
request (s. 7, proviso (a)). -/
def pcAccusedMayBeCalledAsWitness (ownRequest : Bool) : Bool := ownRequest

/-- **Five-to-ten-year band for both assets offences,** two years lower at the floor
than s. 5(2) but sharing its ten-year ceiling. The fine is compulsory only under s. 5C;
under s. 5B(2) nothing follows about the fine. -/
theorem pcAssetsOffence_band {m f : Nat} :
    (sentenceLawful pcFalseDeclarationBand m f = true → 60 ≤ m ∧ m ≤ 120) ∧
    (sentenceLawful pcDisproportionatePropertyBand m f = true →
      60 ≤ m ∧ m ≤ 120 ∧ 0 < f) :=
  ⟨fun h =>
     ⟨sentenceLawful_term_ge h (sentenceLawful_liability_mode_term_positive rfl h),
      sentenceLawful_term_le h⟩,
   fun h =>
     have hb := sentenceLawful_and_mode_both_positive rfl h
     ⟨sentenceLawful_term_ge h hb.1, sentenceLawful_term_le h, hb.2⟩⟩

/-- **Band edges, and the difference in the fine wording:** five years with no fine is a
lawful sentence under s. 5B(2) (`"shall also be liable to fine"`) and not under s. 5C
(`"and with fine"`); neither provision allows a fine without imprisonment. -/
theorem pcAssetsOffence_edges :
    sentenceLawful pcFalseDeclarationBand 60 0 = true ∧
    sentenceLawful pcFalseDeclarationBand 60 1 = true ∧
    sentenceLawful pcFalseDeclarationBand 59 0 = false ∧
    sentenceLawful pcFalseDeclarationBand 120 0 = true ∧
    sentenceLawful pcFalseDeclarationBand 121 0 = false ∧
    sentenceLawful pcFalseDeclarationBand 0 1 = false ∧
    sentenceLawful pcDisproportionatePropertyBand 60 0 = false ∧
    sentenceLawful pcDisproportionatePropertyBand 60 1 = true ∧
    sentenceLawful pcDisproportionatePropertyBand 59 1 = false ∧
    sentenceLawful pcDisproportionatePropertyBand 120 1 = true ∧
    sentenceLawful pcDisproportionatePropertyBand 121 1 = false ∧
    sentenceLawful pcDisproportionatePropertyBand 0 1 = false ∧
    pcFalseDeclarationBand.minMonths + 24 = pcCriminalMisconductBand.minMonths ∧
    pcDisproportionatePropertyBand.minMonths + 24 = pcCriminalMisconductBand.minMonths ∧
    pcFalseDeclarationBand.maxMonths = pcCriminalMisconductBand.maxMonths ∧
    pcDisproportionatePropertyBand.maxMonths = pcCriminalMisconductBand.maxMonths ∧
    pcPreviousSanctionRequiredByThisAct = false ∧
    pcAccusedMayBeCalledAsWitness false = false := by
  decide

/-! ## 8. Federal Investigation Agency Act, 1974 (Act No. VIII of 1975)

Verified against the official PDF (footer `RGN. Dated. 06-01-2026`). The Act creates a
single offence (s. 5(6)); the Schedule lists the offences the Agency may investigate and
is amendable by notification (s. 6). The section inserted between ss. 5 and 6 is printed
in this PDF with the number `57`. -/

def fiaExtentText : StatutoryText :=
  { act := "Federal Investigation Agency Act, 1974 (VIII of 1975)"
    citation := "Section 1(2)"
    pdfFile := fiaPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan and also applies to all citizens of Pakistan and public servants, wherever they may be." }

def fiaPowersText : StatutoryText :=
  { act := "Federal Investigation Agency Act, 1974 (VIII of 1975)"
    citation := "Sections 3(2), 5(2)–(3), 5(5)"
    pdfFile := fiaPdf
    pdfPage := 3
    verbatim := "(2) The Agency shall consist of a Director-General to be appointed by the Federal Government and such number of other officers as the Federal Government may, from time to time, appoint to be members of the Agency. | (2) Subject to rules, if any, a member of the Agency not below the rank of a Sub-Inspector may, for the purposes of any inquiry or investigation under this Act, exercise any of the powers of an officer in charge of a police-station in any area in which he is for the time being and, when so exercising such powers, shall be deemed to be an officer-in-charge of a police-station discharging his functions as such within the limits of his station. (3) Without prejudice to the generality of the provisions of sub-section (1) and sub-section (2), any member of the Agency not below the rank of a Sub-Inspector authorised by the Director-General in this behalf may arrest without warrant any person who has committed, or against whom a reasonable suspicion exists that he has committed, any of the offences referred to in sub-section (I) of section 3. | (5) If, in the opinion of a member of the Agency conducting an investigation, any property which is the subject-matter of the investigation is likely to be removed, transferred or otherwise disposed of before an order of the appropriate authority for its seizure is obtained, such member may, by order in writing, direct the owner or any person who is, for the time being, in possession thereof not to remove, transfer or otherwise dispose of such property in any manner except with the previous permission of that member and such order shall be subject to any order made by the Court having jurisdiction in the matter." }

/-- The Act reaches the whole of Pakistan and, wherever they are, citizens of Pakistan
and public servants (s. 1(2)). -/
def fiaActApplies (withinPakistan citizenOfPakistan publicServant : Bool) : Bool :=
  withinPakistan || citizenOfPakistan || publicServant

/-- Powers of an officer in charge of a police station may be exercised by a member of
the Agency not below the rank of Sub-Inspector (s. 5(2)). The Agency's own rank
structure is not in the Act, so the floor is supplied as a fact. -/
def fiaStationHousePowers (notBelowSubInspector : Bool) : Bool := notBelowSubInspector

/-- Arrest without warrant under s. 5(3): the member must be not below Sub-Inspector
and authorized by the Director-General, and the person must have committed, or be
reasonably suspected of, a Schedule offence. -/
def fiaArrestWithoutWarrantLawful (notBelowSubInspector authorisedByDirectorGeneral
    scheduleOffenceCommittedOrReasonablySuspected : Bool) : Bool :=
  notBelowSubInspector && authorisedByDirectorGeneral &&
    scheduleOffenceCommittedOrReasonablySuspected

/-- A restraint order over property under s. 5(5): made in writing by the member
conducting the investigation, over property that is the subject-matter of the
investigation and likely to be disposed of before a seizure order can be obtained. -/
def fiaRestraintOrderLawful (memberConductingInvestigation subjectMatterOfInvestigation
    likelyDisposedBeforeSeizureOrder inWriting : Bool) : Bool :=
  memberConductingInvestigation && subjectMatterOfInvestigation &&
    likelyDisposedBeforeSeizureOrder && inWriting

/-- Dealing with restrained property contravenes the order unless that member gave
previous permission; the order itself yields to any order of the court having
jurisdiction. -/
def fiaDealingContravenesOrder (restraintOrderInForce previousPermissionOfMember
    courtOrderPermits : Bool) : Bool :=
  restraintOrderInForce && !previousPermissionOfMember && !courtOrderPermits

/-- **Rank and authorization gates:** a Sub-Inspector exercises station-house powers on
rank alone but arrests without warrant only with the Director-General's authorization;
an oral restraint direction is not an order under s. 5(5); and a court order overrides
the restraint. -/
theorem fiaPowers_gates :
    fiaStationHousePowers true = true ∧
    fiaStationHousePowers false = false ∧
    fiaArrestWithoutWarrantLawful true true true = true ∧
    fiaArrestWithoutWarrantLawful true false true = false ∧
    fiaArrestWithoutWarrantLawful false true true = false ∧
    fiaRestraintOrderLawful true true true false = false ∧
    fiaRestraintOrderLawful true true true true = true ∧
    fiaDealingContravenesOrder true false false = true ∧
    fiaDealingContravenesOrder true true false = false ∧
    fiaDealingContravenesOrder true false true = false ∧
    fiaActApplies false false true = true := by
  decide

def fiaPenaltyText : StatutoryText :=
  { act := "Federal Investigation Agency Act, 1974 (VIII of 1975)"
    citation := "Sections 5(6), 57 (as printed), 6, 8"
    pdfFile := fiaPdf
    pdfPage := 4
    verbatim := "(6) Any contravention of an order made under sub-section (5) shall be punishable with rigorous imprisonment for a term which may extend to one year, or with fine, or with both. | 57. Certain Officers of the Agency deemed to be Public Prosecutors.- Notwithstanding anything contained in any order law for the time being in force the Assistant Directors (Legal) and the Deputy Directors (Law) of the Agency shall be deemed to be Public Prosecutors and shall be competent to institute and conduct any proceedings in cases sent up for trial by the Agency in the Special Courts constituted under any law and the courts subordinate to the High Court. | 6. Power to amend the Schedule.- The Federal Government may, by notification in the official Gazette, amend the Schedule so as to add any entry thereto or modify or omit any entry therein. | 8. Indemnity.- No suit, prosecution or other legal proceeding shall lie against the Federal Government, any member of the Agency or any other person exercising any power or performing any function under this Act or the rules for anything which is in good faith done or intended to be done under this Act or the rules." }

/-- Section 5(6), the Act's only penal provision: rigorous imprisonment up to one year,
or fine (no stated ceiling), or both. -/
def fiaRestraintContraventionBand : SentenceBand :=
  { minMonths := 0, maxMonths := 12, minFineRs := 0, maxFineRs := none,
    mode := .eitherOrBoth }

def fiaRestraintContraventionImprisonmentRigorous : Bool := true

/-- The officers deemed Public Prosecutors by the section printed as `57`: Assistant
Directors (Legal) and Deputy Directors (Law). -/
inductive FiaDeemedProsecutor where
  | assistantDirectorLegal
  | deputyDirectorLaw
  deriving DecidableEq, Repr

/-- Section 8: no suit, prosecution or other proceeding lies for anything done, or
intended to be done, in good faith under the Act or rules. -/
def fiaProceedingBarred (doneInGoodFaithUnderAct : Bool) : Bool := doneInGoodFaithUnderAct

/-- **One-year ceiling for defying a restraint order; indemnity only for good faith.** -/
theorem fiaPenalty_and_indemnity {m f : Nat} :
    (sentenceLawful fiaRestraintContraventionBand m f = true → m ≤ 12) ∧
    sentenceLawful fiaRestraintContraventionBand 12 0 = true ∧
    sentenceLawful fiaRestraintContraventionBand 13 0 = false ∧
    sentenceLawful fiaRestraintContraventionBand 0 250000 = true ∧
    fiaProceedingBarred true = true ∧ fiaProceedingBarred false = false :=
  ⟨fun h => sentenceLawful_term_le h, by decide, by decide, by decide, rfl, rfl⟩

def fiaAbsorptionText : StatutoryText :=
  { act := "Federal Investigation Agency Act, 1974 (VIII of 1975)"
    citation := "Section 10(4)"
    pdfFile := fiaPdf
    pdfPage := 5
    verbatim := "(4) On the recommendation of the Director-General, and with the concurrence of the Provincial Government concerned, the Federal Government may direct that such of the specified persons referred to in sub-section (3) as may, within thirty days of the commencement of this Act, express their willingness to serve in or under the Agency shall be appointed to posts in or under the Agency." }

/-- Specified persons could opt into the Agency only by expressing willingness within
thirty days of the Act's commencement (s. 10(4)). -/
def fiaWillingnessExpressedInTime (commencementDay expressionDay : Nat) : Bool :=
  withinWindow commencementDay expressionDay 30

/-- **Thirty-day transitional option.** -/
theorem fiaWillingness_boundary (d : Nat) :
    fiaWillingnessExpressedInTime d (d + 30) = true ∧
    fiaWillingnessExpressedInTime d (d + 30 + 1) = false :=
  withinWindow_boundary d 30

def fiaScheduleText : StatutoryText :=
  { act := "Federal Investigation Agency Act, 1974 (VIII of 1975)"
    citation := "Schedule, entries (1), 1-A, 5, 13, 21"
    pdfFile := fiaPdf
    pdfPage := 6
    verbatim := "THE SCHEDULE | (1) Offences punishable under sections | 161, 162, 163, 164, 165, 165-A, 168, 169 | of the Pakistan Penal Code (Act XLV of 1860). | and Section 29 of Telegraphic Act, 1885. | Offences punishable under the Prevention of Corruption Act, 1947 (II of 1947). | Offences punishable under the National Registration Act 1973(LVI of 1973). (Omitted) | Offences punishable under the Anti-Terrorism Act, 1997(XXVII of 1997) to the extent of dealing with cases which: | have Inter-provincial scope, or | are entrusted to the Agency by the Federal Government" }

def fiaScheduleEndText : StatutoryText :=
  { act := "Federal Investigation Agency Act, 1974 (VIII of 1975)"
    citation := "Schedule, entry 36"
    pdfFile := fiaPdf
    pdfPage := 7
    verbatim := "36 Offences punishable under Public Properties (Removal of Encroachment) Ordinance," }

/-- Highest numbered Schedule entry as printed. -/
def fiaScheduleLastEntry : Nat := 36

/-- Printed entries not marked `(Omitted)`: the 36 numbered entries, plus entry 1-A,
less entry 13 which is printed as `(Omitted)`. This counts the print, not the laws
currently in force: the Schedule still lists entries for enactments that were later
replaced (entries 27 and 28, the Prevention of Electronic Crime Ordinance 2007 and the
Anti-Money Laundering Ordinance, 2007, stand beside entries 32 and 31 for the 2016 and
2010 Acts). -/
def fiaSchedulePrintedEntriesNotOmitted : Nat := fiaScheduleLastEntry + 1 - 1

/-- The bribery group of Penal Code sections in Schedule entry (1), as (section, `A`
suffix): 161–165, 165-A, 168 and 169. -/
def fiaScheduleBriberySections : List (Nat × Bool) :=
  [(161, false), (162, false), (163, false), (164, false), (165, false), (165, true),
   (168, false), (169, false)]

/-- Entry 21 brings in Anti-Terrorism Act offences only for cases of inter-provincial
scope or cases entrusted to the Agency by the Federal Government. -/
def fiaAntiTerrorismCaseScheduled (interProvincialScope entrustedByFederalGovernment : Bool) :
    Bool :=
  interProvincialScope || entrustedByFederalGovernment

/-- Entry 5 schedules every offence punishable under the Prevention of Corruption Act. -/
def fiaPreventionOfCorruptionActScheduled : Bool := true

/-- **The Schedule covers the whole anti-corruption field of the 1947 Act:** each Penal
Code offence that s. 3 of that Act deems cognizable is in entry (1), and the Act's own
offences are in entry 5; an ordinary single-province terrorism case not entrusted by the
Federal Government stays outside entry 21. -/
theorem fiaSchedule_covers_corruption :
    pcDeemedCognizableSections.all (fun s => fiaScheduleBriberySections.contains s) = true ∧
    fiaPreventionOfCorruptionActScheduled = true ∧
    fiaSchedulePrintedEntriesNotOmitted = 36 ∧
    fiaAntiTerrorismCaseScheduled false false = false ∧
    fiaAntiTerrorismCaseScheduled true false = true ∧
    fiaAntiTerrorismCaseScheduled false true = true := by
  decide

/-! ## 9. Prevention of Gambling Act, 1977 (Act No. XXVIII of 1977)

Verified against the official PDF (`Last Uploaded on 12.10.2023`). The PDF's own
editorial footnotes say that the Act ceased to have effect in 1978 except in the
Islamabad Capital Territory, and that the s. 11 Tourist Complex saving does not apply in
that Territory; both notes are quoted and modelled as editorial statements, not enacted
text. -/

def gmExtentText : StatutoryText :=
  { act := "Prevention of Gambling Act, 1977 (XXVIII of 1977)"
    citation := "Section 1(2)–(3) and editorial footnote 1"
    pdfFile := gmPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. (3) It shall come into force at once. | This Act has ceased to have effect w.e.f. 15-3-78 clue to the revocation of Proclamation of Emergency on 15-9-77, under Article 232 of the Constitution of Pakistan. 1973 except the Islamabad Capital Territory." }

def gmSavingText : StatutoryText :=
  { act := "Prevention of Gambling Act, 1977 (XXVIII of 1977)"
    citation := "Section 11 and its editorial footnote"
    pdfFile := gmPdf
    pdfPage := 4
    verbatim := "Nothing in this Act shall apply to games played in a Tourist Complex which is established and maintained under, and in accordance with the terms of, a licence granted by the Provincial Government and to which only foreigners are admitted. | This section is not applicable in ICT vide (Amdt.) Act, 1987 (Act No. XIII of 1987) s.2." }

/-- Where the Act still operates according to the PDF's first footnote: only in the
Islamabad Capital Territory. -/
def gmActOperative (islamabadCapitalTerritory : Bool) : Bool := islamabadCapitalTerritory

/-- The s. 11 saving for a licensed Tourist Complex admitting only foreigners, which the
PDF's footnote to s. 11 says is not applicable in the Islamabad Capital Territory. -/
def gmTouristComplexSavingApplies (islamabadCapitalTerritory licensedComplexForeignersOnly : Bool) :
    Bool :=
  !islamabadCapitalTerritory && licensedComplexForeignersOnly

/-- **The two footnotes together leave the saving with no field of operation:** wherever
the Act is still operative, the Tourist Complex saving is unavailable. -/
theorem gmSaving_never_operative (territory licensed : Bool)
    (h : gmActOperative territory = true) :
    gmTouristComplexSavingApplies territory licensed = false := by
  have ht : territory = true := h
  rw [ht]; rfl

def gmGamingHouseText : StatutoryText :=
  { act := "Prevention of Gambling Act, 1977 (XXVIII of 1977)"
    citation := "Section 2(a)"
    pdfFile := gmPdf
    pdfPage := 2
    verbatim := "means any house, room, tent, enclosure, vehicle, vessel or other place whatsoever in which any instruments of gaming are kept or used for gaming purposes- (i) with a view of profit or gain of any person owning, occupying or keeping such house, room, tent, enclosure, vehicle, vessel or other place, whether by way of charge for the use of such house, room, tent, enclosure, vehicle, vessel or place or instruments or otherwise howsoever; or (ii) with or without a view of such profit or gain, if the gaming for the purpose of which such instruments are so kept or used is gaming on any figures or numbers or dates to be subsequently ascertained or disclosed, or on the occurrence or non-occurrence of any natural event;" }

/-- A place is a common gaming-house when instruments of gaming are kept or used there
for gaming and either (i) this is with a view to the keeper's profit or gain, or (ii) the
gaming is on figures, numbers or dates to be later ascertained or on a natural event,
in which case profit is immaterial. -/
def gmCommonGamingHouse (instrumentsKeptOrUsedForGaming viewOfProfitOrGain
    gamingOnFiguresDatesOrNaturalEvents : Bool) : Bool :=
  instrumentsKeptOrUsedForGaming && (viewOfProfitOrGain || gamingOnFiguresDatesOrNaturalEvents)

/-- **Profit is needed only under limb (i).** -/
theorem gmCommonGamingHouse_limbs :
    gmCommonGamingHouse true true false = true ∧
    gmCommonGamingHouse true false true = true ∧
    gmCommonGamingHouse true false false = false ∧
    gmCommonGamingHouse false true true = false := by
  decide

def gmPenaltiesText : StatutoryText :=
  { act := "Prevention of Gambling Act, 1977 (XXVIII of 1977)"
    citation := "Sections 3(1), 4, 5, 6, 7"
    pdfFile := gmPdf
    pdfPage := 3
    verbatim := "(a) being the owner or occupier, or having the use, of any house, room, tent, enclosure, vehicle, vessel or other place, keeps or uses, or knowingly or wilfully permits the same to be occupied, kept or used by any other person as a common gaming-house; or (b) has the care or management, or in any manner assists in conducting the business, of any common gaming house; or (c) advances or furnishes money for the purpose of gaming with persons frequenting any common-gaming-house, shall be punishable with imprisonment for a term which shall not be less than one month nor more than one year, or with fine which shall not be less than one hundred rupees nor more than one thousand rupees, or with both. | (1) Whoever is found in any common gaming-house playing or gaming with cards, dice, counters, money or other instruments of gaming, or for the purpose of gaming, whether for any money, wager or stake or otherwise, shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to five thousand rupees, or with both. | (2) Any person found in any common gaming-house during any gaming or playing therein shall be presumed, until the contrary be proved, to have been there for the purpose of gaming. | 5. Penalty for gaming in a public place. Whoever is found gaming in any public place, street or thoroughfare, shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to five hundred rupees, or with both. | 6. Penalty for gaming in private places, etc. Whoever is found gaming in any house, room, tent, enclosure, vehicle, vessel or other place shall be punishable with imprisonment for a term which may extend to two years, or with fine which may extend to one thousand rupees, or with both. | 7. Enhanced punishment for subsequent offences. Whoever, having been convicted of any offence under this Act, again commits any such offence shall be punishable for every such subsequent offence with imprisonment for a term which may extend to three years, or with fine which may extend to two thousand rupees, or with both." }

/-- The four substantive offences. -/
inductive GmOffence where
  /-- s. 3: owning, keeping, managing or financing a common gaming-house. -/
  | keepingCommonGamingHouse
  /-- s. 4: being found gaming in a common gaming-house. -/
  | foundInCommonGamingHouse
  /-- s. 5: gaming in a public place, street or thoroughfare. -/
  | gamingInPublicPlace
  /-- s. 6: gaming in any house, room, tent, enclosure, vehicle, vessel or other place. -/
  | gamingInPrivatePlace
  deriving DecidableEq, Repr

/-- First-conviction bands. Section 3 alone has floors (one month; Rs. 100). -/
def gmBand : GmOffence → SentenceBand
  | .keepingCommonGamingHouse =>
      { minMonths := 1, maxMonths := 12, minFineRs := 100, maxFineRs := some 1000,
        mode := .eitherOrBoth }
  | .foundInCommonGamingHouse =>
      { minMonths := 0, maxMonths := 12, minFineRs := 0, maxFineRs := some 5000,
        mode := .eitherOrBoth }
  | .gamingInPublicPlace =>
      { minMonths := 0, maxMonths := 12, minFineRs := 0, maxFineRs := some 500,
        mode := .eitherOrBoth }
  | .gamingInPrivatePlace =>
      { minMonths := 0, maxMonths := 24, minFineRs := 0, maxFineRs := some 1000,
        mode := .eitherOrBoth }

/-- Section 7: every subsequent offence under the Act after a conviction — up to three
years, or fine up to Rs. 2,000, or both. The section does not say whether it displaces
the s. 3 floors or the higher s. 4 fine, and the model does not decide that. -/
def gmSubsequentBand : SentenceBand :=
  { minMonths := 0, maxMonths := 36, minFineRs := 0, maxFineRs := some 2000,
    mode := .eitherOrBoth }

/-- **Universal first-conviction ceilings:** no first sentence under ss. 3–6 exceeds two
years or Rs. 5,000. -/
theorem gmFirstConviction_ceilings (o : GmOffence) {m f : Nat}
    (h : sentenceLawful (gmBand o) m f = true) : m ≤ 24 ∧ f ≤ 5000 := by
  have hm := sentenceLawful_term_le h
  cases o
  · exact ⟨Nat.le_trans hm (by decide),
           Nat.le_trans (sentenceLawful_fine_le (F := 1000) rfl h) (by decide)⟩
  · exact ⟨Nat.le_trans hm (by decide), sentenceLawful_fine_le (F := 5000) rfl h⟩
  · exact ⟨Nat.le_trans hm (by decide),
           Nat.le_trans (sentenceLawful_fine_le (F := 500) rfl h) (by decide)⟩
  · exact ⟨hm, Nat.le_trans (sentenceLawful_fine_le (F := 1000) rfl h) (by decide)⟩

/-- **Subsequent-offence ceiling:** three years and Rs. 2,000. -/
theorem gmSubsequent_ceiling {m f : Nat} (h : sentenceLawful gmSubsequentBand m f = true) :
    m ≤ 36 ∧ f ≤ 2000 :=
  ⟨sentenceLawful_term_le h, sentenceLawful_fine_le rfl h⟩

/-- **Section 3 floors:** a keeper sentenced to imprisonment gets at least one month and
a keeper fined pays at least Rs. 100; the other offences have no floor. -/
theorem gmKeeper_floors :
    sentenceLawful (gmBand .keepingCommonGamingHouse) 1 0 = true ∧
    sentenceLawful (gmBand .keepingCommonGamingHouse) 0 100 = true ∧
    sentenceLawful (gmBand .keepingCommonGamingHouse) 0 99 = false ∧
    sentenceLawful (gmBand .keepingCommonGamingHouse) 12 1000 = true ∧
    sentenceLawful (gmBand .keepingCommonGamingHouse) 13 0 = false ∧
    sentenceLawful (gmBand .keepingCommonGamingHouse) 0 1001 = false ∧
    sentenceLawful (gmBand .gamingInPublicPlace) 0 1 = true ∧
    sentenceLawful (gmBand .gamingInPublicPlace) 0 501 = false ∧
    sentenceLawful (gmBand .gamingInPrivatePlace) 24 0 = true ∧
    sentenceLawful (gmBand .gamingInPrivatePlace) 25 0 = false := by
  decide

/-- **Three features of the scale as enacted.** (1) Gaming in a private place (s. 6)
carries twice the term and twice the fine of gaming in a public place (s. 5). (2) The
s. 7 term exceeds every first-conviction term. (3) The s. 7 fine ceiling of Rs. 2,000 is
nevertheless below the Rs. 5,000 available on a first conviction under s. 4, and s. 7
repeats neither of the s. 3 floors. -/
theorem gmScale_features (o : GmOffence) :
    (gmBand .gamingInPrivatePlace).maxMonths = 2 * (gmBand .gamingInPublicPlace).maxMonths ∧
    (gmBand .gamingInPrivatePlace).maxFineRs = some 1000 ∧
    (gmBand .gamingInPublicPlace).maxFineRs = some 500 ∧
    (gmBand o).maxMonths < gmSubsequentBand.maxMonths ∧
    sentenceLawful (gmBand .foundInCommonGamingHouse) 0 5000 = true ∧
    sentenceLawful gmSubsequentBand 0 5000 = false ∧
    gmSubsequentBand.minMonths = 0 ∧ gmSubsequentBand.minFineRs = 0 := by
  refine ⟨by decide, rfl, rfl, ?_, by decide, by decide, rfl, rfl⟩
  cases o <;> decide

def gmSearchHeadText : StatutoryText :=
  { act := "Prevention of Gambling Act, 1977 (XXVIII of 1977)"
    citation := "Section 8 (opening words)"
    pdfFile := gmPdf
    pdfPage := 3
    verbatim := "If a District Magistrate, Sub-divisional Magistrate, Magistrate of the first class upon information and after such inquiry as he thinks necessary, has reason to believe that any place is used as a common gaming-house, or that an offence under section 6 is being committed at or in any place, he may" }

def gmSearchText : StatutoryText :=
  { act := "Prevention of Gambling Act, 1977 (XXVIII of 1977)"
    citation := "Section 8(b), (d)"
    pdfFile := gmPdf
    pdfPage := 4
    verbatim := "(b) search such place for any instruments of gaming kept or concealed therein, and also the person of all those who are found in that place, except the women; | (d) take into custody all persons, except women, found in that place, whether or not then actually gaming." }

/-- Who may enter and search under s. 8. -/
inductive GmSearchAuthority where
  | districtMagistrate
  | subDivisionalMagistrate
  | magistrateFirstClass
  deriving DecidableEq, Repr

/-- The power arises on reason to believe that the place is a common gaming-house or
that a s. 6 offence is being committed there. -/
def gmSearchPowerArises (reasonToBelieveCommonGamingHouse reasonToBelieveSection6Offence : Bool) :
    Bool :=
  reasonToBelieveCommonGamingHouse || reasonToBelieveSection6Offence

/-- Women found in the place may be neither searched in person nor taken into custody. -/
def gmMaySearchPerson (isWoman : Bool) : Bool := !isWoman

def gmMayTakeIntoCustody (isWoman : Bool) : Bool := !isWoman

/-- **Women are exempt from personal search and custody under s. 8.** -/
theorem gmSearch_women_exempt :
    gmMaySearchPerson true = false ∧ gmMayTakeIntoCustody true = false ∧
    gmMaySearchPerson false = true ∧ gmMayTakeIntoCustody false = true ∧
    gmSearchPowerArises false false = false ∧ gmSearchPowerArises false true = true := by
  decide

/-! ## 10. Notaries Ordinance, 1961 (Ordinance No. XIX of 1961)

Verified against the official PDF. -/

def ntExtentText : StatutoryText :=
  { act := "Notaries Ordinance, 1961 (XIX of 1961)"
    citation := "Section 1(2) and editorial footnote 1"
    pdfFile := ntPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. | This Ordinance has been brought into force in the Province of West Pakistan except the Tribal Areas with effect from the 5th January," }

def ntCertificateText : StatutoryText :=
  { act := "Notaries Ordinance, 1961 (XIX of 1961)"
    citation := "Sections 5, 6"
    pdfFile := ntPdf
    pdfPage := 3
    verbatim := "(b) to a certificate authorizing him to practise for a period of three years from the date on which the certificate is issued to him. | (2) Every such notary who wishes to continue to practise after the expiry of the period of three years referred to in clause (b) of sub-section (1) shall, at such time before expiry of the said period as may be prescribed, submit to the Provincial Government an application for renewal of his certificate of practice accompanied by the prescribed fee. (3) On receipt of an application under sub-section (2) from a notary, the Provincial Government may, if, after such inquiry as it may deem fit, it is satisfied that the conduct of the notary during the preceding three years has been unobjectionable, renew the certificate of practice for a period of three years. (4) A person who has been in practice as a notary for a continuous period of six years shall not beappointed as a notary unless a period of not less than three years has elapsed since the expiry of the period for which his certificate of practice was renewed. | Provincial Government shall, not later than the end of January each year, publish in the official Gazette a list of notaries appointed by that Government and in practice at the beginning of that year" }

/-- The Ordinance extends to the whole of Pakistan but comes into force only on a
notified date (s. 1(3)); the PDF records commencement in the former West Pakistan,
except the Tribal Areas, on 5 January 1966. -/
def ntInForce (commencementNotifiedForArea : Bool) : Bool := commencementNotifiedForArea

/-- A certificate of practice, and each renewal, runs for three years. -/
def ntCertificateYears : Nat := 3

def ntCertificateMonths : Nat := 12 * ntCertificateYears

/-- A certificate issued in `issueMonth` is in force through the thirty-sixth month
after issue (abstract month indices). -/
def ntCertificateInForce (issueMonth nowMonth : Nat) : Bool :=
  withinWindow issueMonth nowMonth ntCertificateMonths

/-- Renewal under s. 5(2)–(3) is discretionary and needs an application made before
expiry at the prescribed time with the prescribed fee, and the Government's satisfaction
that the notary's conduct over the preceding three years has been unobjectionable. -/
def ntRenewalMayBeGranted (appliedBeforeExpiryAtPrescribedTime feePaid
    conductUnobjectionable : Bool) : Bool :=
  appliedBeforeExpiryAtPrescribedTime && feePaid && conductUnobjectionable

/-- Section 5(4): a person who has practised as a notary for a continuous six years may
not be appointed again until at least three years have passed since the expiry of his
renewed certificate. -/
def ntReappointmentPermitted (continuousYearsInPractice yearsSinceExpiry : Nat) : Bool :=
  decide (continuousYearsInPractice < 6) || decide (3 ≤ yearsSinceExpiry)

/-- The annual list of notaries must be gazetted not later than the end of January. -/
def ntAnnualListTimely (dayOfYear : Nat) : Bool :=
  decide (1 ≤ dayOfYear) && decide (dayOfYear ≤ 31)

/-- **Three-year certificate and six-year cycle:** month 36 is the last month of a
certificate; one certificate plus one renewal is exactly the six continuous years of
s. 5(4), after which a three-year gap (one full certificate term) is required. -/
theorem ntCertificate_cycle (i : Nat) :
    ntCertificateInForce i (i + 36) = true ∧
    ntCertificateInForce i (i + 36 + 1) = false ∧
    ntCertificateYears + ntCertificateYears = 6 ∧
    ntReappointmentPermitted 6 2 = false ∧
    ntReappointmentPermitted 6 3 = true ∧
    ntReappointmentPermitted 5 0 = true ∧
    ntRenewalMayBeGranted true true false = false ∧
    ntAnnualListTimely 31 = true ∧ ntAnnualListTimely 32 = false :=
  ⟨(withinWindow_boundary i 36).1, (withinWindow_boundary i 36).2,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def ntPracticeBarText : StatutoryText :=
  { act := "Notaries Ordinance, 1961 (XIX of 1961)"
    citation := "Sections 8(2), 9(1), 10"
    pdfFile := ntPdf
    pdfPage := 4
    verbatim := "(2) No act specified in subsection (1) shall be deemed to be a notarial act except when it is done by a notary under his signature and official seal. | (1) Subject to the provisions of this section, no person shall practise as a notary or do any notarial act under the official seal of a notary unless he holds a certificate of practice in force issued to him under section 5: Provided that nothing in this sub-section shall apply to the presentation of any promissory note, hundi or bill of exchange for acceptance or payment by the clerk of a notary acting on behalf of such notary. | may, by order, remove from the Register maintained by it under section 4 the name of the notary if he (a) makes a request to that effect; or (b) has not paid any prescribed fee required to be paid by him; or (c) is an undischarged insolvent; or (d) has been found, upon inquiry in the prescribed manner, to be guilty of such professional orother misconduct as, in the opinion of the Government, renders him unfit to practise as a notary." }

def ntNegotiableInstrumentsSavingText : StatutoryText :=
  { act := "Notaries Ordinance, 1961 (XIX of 1961)"
    citation := "Section 16"
    pdfFile := ntPdf
    pdfPage := 6
    verbatim := "16. Saving of Act XXVI of 1881. Nothing in this Ordinance affects the provisions of the Negotiable Instruments Act, 1881 (XXVI of 1881), or any appointment made in pursuance of section 138 of that Act or the powers of any person so appointed." }

/-- An act counts as a notarial act only when done by a notary under both his signature
and his official seal (s. 8(2)). -/
def ntIsNotarialAct (doneByNotary underSignature underOfficialSeal : Bool) : Bool :=
  doneByNotary && underSignature && underOfficialSeal

/-- Section 9(1): no practice and no notarial act under seal without a certificate in
force; the proviso lets a notary's clerk present a promissory note, hundi or bill of
exchange for acceptance or payment on the notary's behalf. This is the s. 9(1) bar and
its own proviso only. Section 16 separately saves any appointment made in pursuance of
s. 138 of the Negotiable Instruments Act, 1881 and the powers of a person so appointed,
who is therefore not caught by a `false` result here. -/
def ntActPermitted (holdsCertificateInForce clerkPresentingInstrumentForNotary : Bool) : Bool :=
  holdsCertificateInForce || clerkPresentingInstrumentForNotary

/-- Grounds on which the Provincial Government may remove a name from the Register
(s. 10(a)–(d)). -/
inductive NtRemovalGround where
  | ownRequest
  | prescribedFeeUnpaid
  | undischargedInsolvent
  | misconductFoundOnInquiry
  deriving DecidableEq, Repr

def ntRemovalGrounds : List NtRemovalGround :=
  [.ownRequest, .prescribedFeeUnpaid, .undischargedInsolvent, .misconductFoundOnInquiry]

/-- **Seal and signature are both needed; within s. 9(1) the clerk proviso is the only
exception to the certificate requirement; four removal grounds.** Outside s. 9, s. 16
also saves persons appointed under s. 138 of the Negotiable Instruments Act, 1881. -/
theorem ntPractice_rules :
    ntIsNotarialAct true true false = false ∧
    ntIsNotarialAct true false true = false ∧
    ntIsNotarialAct true true true = true ∧
    ntActPermitted false false = false ∧
    ntActPermitted false true = true ∧
    ntRemovalGrounds.length = 4 := by
  decide

def ntPenaltyText : StatutoryText :=
  { act := "Notaries Ordinance, 1961 (XIX of 1961)"
    citation := "Sections 12, 13"
    pdfFile := ntPdf
    pdfPage := 5
    verbatim := "12. Penalty for falsely representing to be a notary, etc. Any person who- (a) falsely represents that he is a notary without being appointed as such, or (b) practises as a notary or does any notarial act in contravention of section 9, shall be punishable with imprisonment for a term which may extend to three months, or with fine, or with both. | (1) No court shall take cognizance of any offence committed by a notary in the exercise or purported exercise of his functions under this Ordinance save upon complaint in writing made by an officer authorized by the | (2) No magistrate other than a magistrate of the first class shall try an offence punishable under this Ordinance." }

/-- Section 12: falsely representing oneself to be a notary, or practising or doing a
notarial act in contravention of s. 9 — up to three months, or fine (no stated ceiling),
or both. -/
def ntOffenceBand : SentenceBand :=
  { minMonths := 0, maxMonths := 3, minFineRs := 0, maxFineRs := none,
    mode := .eitherOrBoth }

/-- Cognizance of an offence committed by a notary in the exercise or purported exercise
of his functions needs a written complaint by an authorized officer; other offences
under the Ordinance (such as impersonating a notary) do not. -/
def ntCognizancePermitted (committedByNotaryInExerciseOfFunctions
    writtenComplaintByAuthorisedOfficer : Bool) : Bool :=
  !committedByNotaryInExerciseOfFunctions || writtenComplaintByAuthorisedOfficer

/-- Only a Magistrate of the first class may try an offence under the Ordinance. -/
def ntTrialForumCompetent (magistrateFirstClass : Bool) : Bool := magistrateFirstClass

/-- **Three-month ceiling and the procedural gates.** -/
theorem ntOffence_rules {m f : Nat} :
    (sentenceLawful ntOffenceBand m f = true → m ≤ 3) ∧
    sentenceLawful ntOffenceBand 3 0 = true ∧
    sentenceLawful ntOffenceBand 4 0 = false ∧
    sentenceLawful ntOffenceBand 0 75000 = true ∧
    ntCognizancePermitted true false = false ∧
    ntCognizancePermitted true true = true ∧
    ntCognizancePermitted false false = true ∧
    ntTrialForumCompetent false = false ∧
    ntInForce false = false :=
  ⟨fun h => sentenceLawful_term_le h, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 11. Suits Valuation Act, 1887 (Act No. VII of 1887)

Verified against the official PDF (footer `Date: 04-06-2024`). Part I (land suits)
extends only to notified local areas; Part II and s. 11 extend to the whole of Pakistan.
The PDF prints `"or"` between clauses (a) and (b) of s. 11(1); this section formalizes
the text as printed and records how sub-sections (2) and (3) then relate to it. -/

def svPartOneExtentText : StatutoryText :=
  { act := "Suits Valuation Act, 1887 (VII of 1887)"
    citation := "Section 2"
    pdfFile := svPdf
    pdfPage := 2
    verbatim := "2. Extent and commencement of Part I. This part shall extend to such local areas, and come into force therein on such dates, as the" }

def svLandAndPartTwoText : StatutoryText :=
  { act := "Suits Valuation Act, 1887 (VII of 1887)"
    citation := "Sections 4, 5(2), 7, 8, 9"
    pdfFile := svPdf
    pdfPage := 3
    verbatim := "4. Valuation of relief in certain suits relating to land not to exceed the value of the land. Where a suit mentioned in the Court-fees Act, 1870, (VII of 1870) section 7, paragraph iv, or Schedule II, article 17, relates to land or an interest in land of which the value has been determined by rules under the last foregoing section, the amount at which for purposes of jurisdiction the relief sought in the suit is valued shall not exceed the value of the land or interest as determined by those rules. | (2) A rule under that section shall not take effect till the expiration of one month after the rule has been published in the | 7. Extent and commencement of Part II. This Part extends to the whole of Pakistan, and shall come into force on the first day of July, 1887. | 8. Court-fee value and jurisdictional value to be the same in certain suits. Where in suits other than those referred to in the Court-fees Act, 1870, (VII of 1870) section 7, paragraphs, v, vi and ix, and paragraph x, clause (d), court-fees are payable ad valorem under the Court-fees Act, 1870, the value as determinable for the computation of court-fees and the value for purposes of jurisdiction shall be the same. | 9. Determination of value of certain suits by High Court. When the subject-matter of suits of any class, other than suits mentioned in the Court-fees Act, 1870, (VII of 1870) section 7, paragraphs v and vi, and paragraph x, clause (d), is such that in the opinion of the High Court it does not | of being satisfactorily valued, the High Court may, with the previous sanction of the Provincial Government, direct that suits of that class shall, of for the purposes of the Court-fees Act, 1870, (VII of 1870) and of this Act and any other enactment for the time being in force, be treated as if their subject-matter were of such value as the High Court thinks fit to specify in this behalf." }

/-- Which Part of the Act is in force in an area: Part I only where the Provincial
Government has notified it; Part II (and s. 11) everywhere. -/
def svPartInForce (partOne areaNotifiedForPartOne : Bool) : Bool :=
  !partOne || areaNotifiedForPartOne

/-- Section 4: in the listed land suits, where rules have fixed the land's value, the
value put on the relief for jurisdiction may not exceed that value. -/
def svLandReliefValuationLawful (reliefValueForJurisdiction landValueUnderRules : Nat) : Bool :=
  decide (reliefValueForJurisdiction ≤ landValueUnderRules)

/-- Section 5(2): a valuation rule takes effect only after one month has expired since
its Gazette publication. -/
def svRuleInEffect (completeMonthsSincePublication : Nat) : Bool :=
  decide (1 ≤ completeMonthsSincePublication)

/-- How the Court-fees Act, 1870 classifies the suit, so far as ss. 8 and 9 care. -/
inductive SvCourtFeesClass where
  /-- Section 7, paragraph v. -/
  | paragraphV
  /-- Section 7, paragraph vi. -/
  | paragraphVI
  /-- Section 7, paragraph ix. -/
  | paragraphIX
  /-- Section 7, paragraph x, clause (d). -/
  | paragraphXd
  | other
  deriving DecidableEq, Repr

/-- Suits taken out of s. 8: paragraphs v, vi, ix and x(d). -/
def svExcludedFromSection8 : SvCourtFeesClass → Bool
  | .paragraphV | .paragraphVI | .paragraphIX | .paragraphXd => true
  | .other => false

/-- Suits taken out of s. 9: paragraphs v, vi and x(d) only. -/
def svExcludedFromSection9 : SvCourtFeesClass → Bool
  | .paragraphV | .paragraphVI | .paragraphXd => true
  | .paragraphIX | .other => false

/-- Section 8 applies where court-fees are payable ad valorem and the suit is not one of
the excluded classes. -/
def svSection8Applies (c : SvCourtFeesClass) (adValoremCourtFeesPayable : Bool) : Bool :=
  adValoremCourtFeesPayable && !svExcludedFromSection8 c

/-- Where s. 8 applies, the value for court-fees and the value for jurisdiction `"shall
be the same"`; elsewhere the section imposes nothing. -/
def svValuationConsistent (c : SvCourtFeesClass) (adValoremCourtFeesPayable : Bool)
    (courtFeeValue jurisdictionalValue : Nat) : Bool :=
  !svSection8Applies c adValoremCourtFeesPayable || decide (courtFeeValue = jurisdictionalValue)

/-- Section 9: the High Court may fix a notional value for a class of suits it considers
incapable of satisfactory valuation, with the Provincial Government's previous sanction,
except for the s. 9 excluded classes. -/
def svNotionalValueDirectionLawful (c : SvCourtFeesClass)
    (highCourtOpinionNotSatisfactorilyValuable provincialGovernmentPreviousSanction : Bool) :
    Bool :=
  !svExcludedFromSection9 c && highCourtOpinionNotSatisfactorilyValuable &&
    provincialGovernmentPreviousSanction

/-- **Equality rule of s. 8:** where it applies, the two values are consistent exactly
when they are equal. -/
theorem svSection8_equality (c : SvCourtFeesClass) (v w : Nat)
    (happ : svSection8Applies c true = true) :
    svValuationConsistent c true v w = true ↔ v = w := by
  have hrw : svValuationConsistent c true v w = (!true || decide (v = w)) := by
    show (!svSection8Applies c true || decide (v = w)) = (!true || decide (v = w))
    rw [happ]
  rw [hrw]
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- **Reach of ss. 4, 5, 8 and 9:** differing values are tolerated only outside s. 8;
paragraph ix suits are outside s. 8 yet within the High Court's s. 9 power; the land
value caps the jurisdictional valuation; a rule is inoperative during its first month;
Part I needs a notification while Part II does not. -/
theorem svValuation_cases :
    svValuationConsistent .other true 5000 5000 = true ∧
    svValuationConsistent .other true 5000 9000 = false ∧
    svValuationConsistent .paragraphIX true 5000 9000 = true ∧
    svValuationConsistent .other false 5000 9000 = true ∧
    svExcludedFromSection8 .paragraphIX = true ∧
    svNotionalValueDirectionLawful .paragraphIX true true = true ∧
    svNotionalValueDirectionLawful .paragraphV true true = false ∧
    svNotionalValueDirectionLawful .other true false = false ∧
    svLandReliefValuationLawful 1000 1000 = true ∧
    svLandReliefValuationLawful 1001 1000 = false ∧
    svRuleInEffect 0 = false ∧ svRuleInEffect 1 = true ∧
    svPartInForce true false = false ∧ svPartInForce false false = true := by
  decide

def svObjectionText : StatutoryText :=
  { act := "Suits Valuation Act, 1887 (VII of 1887)"
    citation := "Section 11(1)–(4)"
    pdfFile := svPdf
    pdfPage := 4
    verbatim := "an objection that by reason of the overvaluation or under-valuation of a suit or appeal a Court of first instance or lower appellate Court which had not jurisdiction with respect to the suit or appeal exercised jurisdiction with respect thereto shall not be entertained by an appellate Court unless- (a) the objection was taken in the Court of first instance at or before the hearing at which issues were first framed and recorded, or in the lower appellate Court in the memorandum of appeal to that Court, or (b) the appellate Court is satisfied, for reasons to be recorded by it in writing, that the suit or appeal was over-valued or under-valued, and that the over-valuation or under-valuation thereof has prejudicially affected the disposal of the suit or appeal on its merits. | (2) If the objection was taken in the manner mentioned in clause (a) of sub-section (1), but the appellate Court is not satisfied as to both the matters mentioned in clause (b) of that sub-section and has before it the materials necessary for the determination of the other grounds of appeal to itself, it shall dispose of the appeal as if their had been no defect of jurisdiction in the Court of first instance or lower appellate Court. (3) If the objection was taken in that manner and the appellate Court is satisfied as to both those matters and has not those materials before it, it shall proceed to deal with the appeal under the rules applicable to the Court with respect to the hearing of appeals; but if it remands the suit or appeal, or frames and refers issues for trial, or requires additional evidence to be taken, it shall direct its order to a Court competent to entertain the suit or appeal. | (4) The provisions of this section with respect to an appellate Court shall, so far as they can be made applicable, apply to a Court exercising revisional jurisdiction under section" }

/-- Facts about a valuation-based objection to jurisdiction raised on appeal (or, by
s. 11(4), in revision). -/
structure SvObjection where
  /-- Clause (a): taken in the court of first instance at or before the hearing at which
  issues were first framed and recorded, or in the lower appellate court in the
  memorandum of appeal. -/
  takenInTimeBelow : Bool
  /-- Clause (b), first matter: the appellate court is satisfied, for reasons recorded
  in writing, that the suit or appeal was over- or under-valued. -/
  satisfiedMisvalued : Bool
  /-- Clause (b), second matter: the misvaluation prejudicially affected the disposal of
  the suit or appeal on its merits. -/
  satisfiedPrejudiceOnMerits : Bool
  deriving DecidableEq, Repr

/-- The appellate court is satisfied `"as to both the matters mentioned in clause (b)"`. -/
def svClauseBSatisfied (o : SvObjection) : Bool :=
  o.satisfiedMisvalued && o.satisfiedPrejudiceOnMerits

/-- Section 11(1) as printed in the official PDF: the objection `"shall not be
entertained … unless"` clause (a) `"or"` clause (b) is met. -/
def svObjectionEntertainable (o : SvObjection) : Bool :=
  o.takenInTimeBelow || svClauseBSatisfied o

/-- What sub-sections (2) and (3) direct. -/
inductive SvDisposal where
  /-- s. 11(2): dispose of the appeal as if there had been no defect of jurisdiction. -/
  | asIfNoDefectOfJurisdiction
  /-- s. 11(3): deal with the appeal under the ordinary appellate rules, any remand,
  reference of issues or additional evidence going to a court competent to entertain the
  suit or appeal. -/
  | underAppellateRulesRemandToCompetentCourt
  deriving DecidableEq, Repr

/-- Disposal directed by s. 11(2)–(3). Both sub-sections begin `"If the objection was
taken in the manner mentioned in clause (a)"`: (2) covers the case where the court is
not satisfied on both clause (b) matters and has the materials to decide the other
grounds; (3) the case where it is so satisfied and lacks those materials. `none` marks
combinations on which the two sub-sections say nothing. -/
def svDisposal (o : SvObjection) (materialsForOtherGrounds : Bool) : Option SvDisposal :=
  if o.takenInTimeBelow && !svClauseBSatisfied o && materialsForOtherGrounds then
    some .asIfNoDefectOfJurisdiction
  else if o.takenInTimeBelow && svClauseBSatisfied o && !materialsForOtherGrounds then
    some .underAppellateRulesRemandToCompetentCourt
  else none

/-- **The appellate gate as printed:** a timely objection passes on clause (a) alone; a
late one passes only if the court is satisfied on both clause (b) matters; a late
objection with misvaluation but no prejudice on the merits is shut out. -/
theorem svObjection_gate :
    svObjectionEntertainable ⟨true, false, false⟩ = true ∧
    svObjectionEntertainable ⟨false, true, true⟩ = true ∧
    svObjectionEntertainable ⟨false, true, false⟩ = false ∧
    svObjectionEntertainable ⟨false, false, true⟩ = false ∧
    svObjectionEntertainable ⟨false, false, false⟩ = false := by
  decide

/-- **Sub-sections (2) and (3) presuppose clause (a):** whatever disposal they direct,
the objection was taken in time below; and a jurisdiction-based remand is directed only
when the court is also satisfied on both clause (b) matters. -/
theorem svDisposal_presupposes_clause_a (o : SvObjection) (mat : Bool) (d : SvDisposal)
    (h : svDisposal o mat = some d) :
    o.takenInTimeBelow = true ∧
    (d = .underAppellateRulesRemandToCompetentCourt → svClauseBSatisfied o = true) := by
  cases o with
  | mk a m p =>
    cases a <;> cases m <;> cases p <;> cases mat <;> first
      | exact Option.noConfusion h
      | (cases Option.some.inj h; exact ⟨rfl, fun _ => rfl⟩)
      | (cases Option.some.inj h; exact ⟨rfl, fun hd => SvDisposal.noConfusion hd⟩)

/-- **A timely objection without prejudice changes nothing; and the printed text leaves
gaps.** Under s. 11(2) a timely objection on which the court is not satisfied as to
clause (b) leads to disposal as if there were no defect. An objection that is
entertainable only through clause (b), or a timely one where the court is satisfied and
already has the materials, receives no direction from sub-sections (2)–(3). -/
theorem svDisposal_cases :
    svDisposal ⟨true, false, false⟩ true = some .asIfNoDefectOfJurisdiction ∧
    svDisposal ⟨true, true, false⟩ true = some .asIfNoDefectOfJurisdiction ∧
    svDisposal ⟨true, true, true⟩ false = some .underAppellateRulesRemandToCompetentCourt ∧
    svObjectionEntertainable ⟨false, true, true⟩ = true ∧
    svDisposal ⟨false, true, true⟩ true = none ∧
    svDisposal ⟨false, true, true⟩ false = none ∧
    svDisposal ⟨true, true, true⟩ true = none ∧
    svDisposal ⟨true, false, false⟩ false = none := by
  decide

/-! ## 12. Fatal Accidents Act, 1855 (Act No. XIII of 1855)

Verified against the official PDF (footer `Date: 13-09-2024`). The Act's own
twelve-month limitation was repealed in 1871 (the PDF's footnote refers to the
Limitation Act, 1908), so no limitation period is modelled here. -/

def faActionText : StatutoryText :=
  { act := "Fatal Accidents Act, 1855 (XIII of 1855)"
    citation := "Section 1"
    pdfFile := faPdf
    pdfPage := 2
    verbatim := "Whenever the death of a person shall be caused by wrongful act, neglect or default, and the act, neglect or default is such as would (if death had not ensued) have entitled the party injured to maintain an action and recover damages in respect thereof, the party who would have been liable if death had not ensued shall be liable to an action or suit for damages, notwithstanding the death of the person injured, and although the death shall have been caused under such circumstances as amount in law to felony or other crime. | Every such action or suit shall be for the benefit of the wife, husband, parent and child, if any, of the person whose death shall have been so caused, and shall be brought by and in the name of the executor, administrator or representative of the person deceased; and in every such action the Court may give such damages as it may think proportioned to the loss resulting from such death to the parties respectively, for whom and for whose benefit such action shall be brought; and the amount so recovered, after deducting all costs and expenses, including the costs not recovered from the defendant, shall be divided amongst the before mentioned parties, or any of them, in such shares as the Court by its judgment or decree shall direct." }

def faSingleActionText : StatutoryText :=
  { act := "Fatal Accidents Act, 1855 (XIII of 1855)"
    citation := "Sections 2, 3 and editorial footnote 4"
    pdfFile := faPdf
    pdfPage := 2
    verbatim := "Provided always that not more than one action or suit shall be brought for, and in respect of the same subject-matter of complaint | Provided that, in any such action or suit, the executor, administrator or representative of the deceased may insert a claim for and recover any pecuniary loss to the estate of the deceased occasioned by such wrongful act, neglect or default, which sum, when recovered, shall be deemed part of the assets of the estate of the deceased. | 3. Plaintiff shall deliver particulars, etc. The plaint in any such action or suit shall give a full particular of the person or persons for whom, or on whose behalf, such action or suit shall be brought, and of the nature of the claim in respect of which damages shall be sought to be recovered. | and that every such action shall be brought within twelve calendar months after the death of such deceased person\" rep. by the Indian Limitation Act, 1871 (9 of 1871). For limitation, see now the Limitation Act, 1908 (9 of 1908)." }

def faInterpretationText : StatutoryText :=
  { act := "Fatal Accidents Act, 1855 (XIII of 1855)"
    citation := "Section 4 and editorial footnote 2"
    pdfFile := faPdf
    pdfPage := 3
    verbatim := "shall apply to bodies politic and corporate; and the word | shall include father and mother and grand-father and grand-mother; and the word | shall include son and daughter and grandson and grand-daughter and step-son and step-daughter. | Step-father and step-mother are designedly omitted." }

/-- The action lies when the death was caused by a wrongful act, neglect or default that
would have entitled the injured person to sue had death not ensued. That the
circumstances also amount to a crime is immaterial. -/
def faActionLies (deathCausedByWrongfulActNeglectOrDefault deceasedCouldHaveSued
    _amountsToCrime : Bool) : Bool :=
  deathCausedByWrongfulActNeglectOrDefault && deceasedCouldHaveSued

/-- **Criminality neither creates nor bars the action.** -/
theorem faAction_crime_irrelevant (w s c₁ c₂ : Bool) :
    faActionLies w s c₁ = faActionLies w s c₂ ∧
    faActionLies true true c₁ = true ∧
    faActionLies true false c₁ = false ∧
    faActionLies false true c₁ = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Relationship of a claimant to the deceased. -/
inductive FaRelation where
  | wife
  | husband
  | father
  | mother
  | grandfather
  | grandmother
  | son
  | daughter
  | grandson
  | granddaughter
  | stepson
  | stepdaughter
  | stepfather
  | stepmother
  | brother
  | sister
  | otherRelativeOrDependant
  deriving DecidableEq, Repr

/-- The four statutory classes of s. 1. -/
inductive FaClass where
  | wife
  | husband
  | parent
  | child
  deriving DecidableEq, Repr

/-- Class of beneficiary, with the s. 4 extensions: `parent` takes in grandparents and
`child` takes in grandchildren and step-children. Step-parents, siblings and all other
persons are outside the Act. -/
def faBeneficiaryClass : FaRelation → Option FaClass
  | .wife => some .wife
  | .husband => some .husband
  | .father | .mother | .grandfather | .grandmother => some .parent
  | .son | .daughter | .grandson | .granddaughter | .stepson | .stepdaughter => some .child
  | .stepfather | .stepmother | .brother | .sister | .otherRelativeOrDependant => none

def faIsBeneficiary (r : FaRelation) : Bool := (faBeneficiaryClass r).isSome

def faAllRelations : List FaRelation :=
  [.wife, .husband, .father, .mother, .grandfather, .grandmother, .son, .daughter, .grandson,
   .granddaughter, .stepson, .stepdaughter, .stepfather, .stepmother, .brother, .sister,
   .otherRelativeOrDependant]

/-- **Twelve relationships in four classes:** exactly twelve of the listed relationships
qualify — two spouses, four in `parent`, six in `child`. -/
theorem faBeneficiary_count :
    (faAllRelations.filter faIsBeneficiary).length = 12 ∧
    (faAllRelations.filter (fun r => decide (faBeneficiaryClass r = some .parent))).length = 4 ∧
    (faAllRelations.filter (fun r => decide (faBeneficiaryClass r = some .child))).length = 6 := by
  decide

/-- **The step-relationship runs one way only:** a step-child of the deceased benefits,
a step-parent does not (the PDF's footnote calls the omission deliberate); brothers and
sisters are likewise outside the Act. -/
theorem faStepRelation_asymmetry :
    faIsBeneficiary .stepson = true ∧ faIsBeneficiary .stepdaughter = true ∧
    faIsBeneficiary .stepfather = false ∧ faIsBeneficiary .stepmother = false ∧
    faIsBeneficiary .brother = false ∧ faIsBeneficiary .sister = false ∧
    faIsBeneficiary .grandmother = true ∧ faIsBeneficiary .granddaughter = true := by
  decide

/-- Who may be made liable: s. 4 applies `"person"` to bodies politic and corporate. -/
inductive FaDefendantKind where
  | individual
  | bodyPoliticOrCorporate
  deriving DecidableEq, Repr

def faMayBeLiable (_ : FaDefendantKind) : Bool := true

/-- The suit is brought by and in the name of the executor, administrator or
representative of the deceased, not by the beneficiaries in their own names. That is the
literal text; `"representative"` has been construed judicially to include the heirs of
the deceased, so an heir who is also a beneficiary sues as `.representative`. -/
inductive FaPlaintiff where
  | executor
  | administrator
  | representative
  | beneficiaryInOwnName
  deriving DecidableEq, Repr

/-- Standing on the literal text: a beneficiary suing purely in his own name is not a
proper plaintiff. Under the judicial construction of `"representative"` an heir of the
deceased is classified as `.representative`, not `.beneficiaryInOwnName`. -/
def faProperPlaintiff : FaPlaintiff → Bool
  | .beneficiaryInOwnName => false
  | _ => true

/-- Section 2: not more than one action for the same subject-matter of complaint. -/
def faFurtherActionPermitted (actionsAlreadyBroughtOnSameSubjectMatter : Nat) : Bool :=
  decide (actionsAlreadyBroughtOnSameSubjectMatter = 0)

/-- The plaint must give full particulars of the persons for whom the action is brought
and of the nature of the claim (s. 3). -/
def faPlaintSufficient (particularsOfBeneficiaries particularsOfClaim : Bool) : Bool :=
  particularsOfBeneficiaries && particularsOfClaim

/-- The Act as printed states no limitation period of its own. -/
def faLimitationPeriodInAct : Option Nat := none

/-- **Single-action bar and standing:** a first action is permitted and a second is not;
a beneficiary cannot sue in his own name (literal text; an heir sues as
`"representative"`); a corporation may be a defendant; and the Act
itself carries no limitation period. -/
theorem faProcedure_rules (k : FaDefendantKind) :
    faFurtherActionPermitted 0 = true ∧
    faFurtherActionPermitted 1 = false ∧
    faProperPlaintiff .executor = true ∧
    faProperPlaintiff .representative = true ∧
    faProperPlaintiff .beneficiaryInOwnName = false ∧
    faMayBeLiable k = true ∧
    faPlaintSufficient true false = false ∧
    faLimitationPeriodInAct = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Sum of the shares the decree directs. -/
def faSharesTotal : List Nat → Nat
  | [] => 0
  | s :: rest => s + faSharesTotal rest

/-- Section 1, last paragraph: the amount recovered for the family's loss, `"after
deducting all costs and expenses, including the costs not recovered from the
defendant"`, is divided among the beneficiaries in the shares the court directs. A sum
recovered under the s. 2 proviso for pecuniary loss to the estate is not part of this
division: it is deemed part of the assets of the estate. -/
def faDivisionLawful (recoveredForFamilyRs costsAndExpensesRs : Nat) (sharesRs : List Nat) :
    Bool :=
  decide (costsAndExpensesRs ≤ recoveredForFamilyRs) &&
    decide (faSharesTotal sharesRs + costsAndExpensesRs = recoveredForFamilyRs)

/-- Where the estate-loss sum goes. -/
def faEstateLossFormsPartOfEstate : Bool := true

/-- **Nothing is lost or added in the division:** in any lawful division the shares add
up to the recovery less costs, so no beneficiary's share can exceed that net amount. -/
theorem faDivision_conserves {recovered costs : Nat} {shares : List Nat}
    (h : faDivisionLawful recovered costs shares = true) :
    faSharesTotal shares = recovered - costs := by
  have hsum : faSharesTotal shares + costs = recovered := of_decide_eq_true (z_and_right h)
  have hle : costs ≤ recovered := of_decide_eq_true (z_and_left h)
  have h2 : costs + faSharesTotal shares = costs + (recovered - costs) := by
    rw [Nat.add_comm costs (faSharesTotal shares), Nat.add_comm costs (recovered - costs),
        z_sub_add_cancel hle]
    exact hsum
  exact z_add_left_cancel h2

/-- **Worked division:** Rs. 1,000,000 recovered with Rs. 100,000 of costs leaves
Rs. 900,000, which a decree may split 450,000 / 300,000 / 150,000 but not so as to total
more or less. -/
theorem faDivision_example :
    faDivisionLawful 1000000 100000 [450000, 300000, 150000] = true ∧
    faDivisionLawful 1000000 100000 [450000, 300000, 150001] = false ∧
    faDivisionLawful 1000000 100000 [450000, 300000] = false ∧
    faEstateLossFormsPartOfEstate = true := by
  decide

end Statutes.CriminalJusticeAndCourts
