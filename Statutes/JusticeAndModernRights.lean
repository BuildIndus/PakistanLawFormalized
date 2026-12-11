import Statutes.Source

/-! # Modern federal justice, digital governance, parliamentary, and rights statutes (2017–2025)

Formalization of exact statutory governance compositions, quorums, tenures, procedural /
review / appeal clocks, leave / pension / privilege formulas, penalty bands, and rights
protections across twelve modern federal statutes, verified directly against the official
primary-source PDFs in `src-data/pdfs/`:

1. **Digital Nation Pakistan Act, 2025 (I of 2025)** — 18-seat baseline National Digital
   Commission (expandable by notification; counting S. No. 18, listed as `"Secretary"`, is
   a modeling reading — the 17-seat alternative is also checked), 6-month meeting cadence,
   3/4 quorum including Chair (at least 14 of 18, or 13 of 17), 1/4 requisition (at least
   5 of 18 or of 17) with 30-day convening clock; Pakistan Digital Authority (Chairperson +
   2 initial Members, max 5 Members), Bachelor's + 10-year experience floor and s. 7(5)
   disqualifications, non-extendable 5-year term, 90-day vacancy filling, 2-member quorum
   including Chair, at-least-half-of-present decision rule (under two explicitly labelled
   readings of `"including the Chairperson"`) with Chair's casting vote on an exact tie; 9-seat Oversight Committee (5 ex-officio incl. BPS-21 SIFC
   nominee + 4 private independent members for 3-year terms), quarterly meetings; annual
   Masterplan review, 90-day annual report, 10-working-day Commission compliance directive
   (subject to exceptional extension), and 6-month removal-of-difficulties sunset.
2. **Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020, updated to Act XI
   of 2021)** — 1-month court confirmation of non-court freezing/seizure orders, written
   reciprocity / Gazette notification and political-offence criminal-link gate, 48-hour
   custody cap on evidence-gathering arrest warrants, 3-day pre-hearing search-warrant
   execution report, temporary-transfer sentence credit, 14-day facsimile freezing-order
   registration lapse (registration day counted as day 1: `"commencing on"`), 30-day foreign confiscation objection, 3-year limitation bar on
   foreign fine enforcement, refusal grounds vs mandatory non-refusal overrides (bank
   secrecy and solely fiscal matters), confidentiality-breach penalties (6 months or fine
   up to Rs. 500,000 or both), 45-day expedited preservation lapse, 14-day electronic-data
   objection paired with a 14-day no-copy/no-extract freeze, and 6-monthly parliamentary
   oversight reports.
3. **Federal Prosecution Service Act, 2023 (LXV of 2023, updated to Act III of 2026)** —
   non-extendable 3-year Federal Prosecutor General term, citizen + age-45 floor + six
   alternative qualification tracks (10-yr HC advocate, 15-yr law-graduate civil service,
   15-yr judicial office, 5-yr Additional PG, 7-yr DPP, 15-yr prosecutor) with the
   advocate/judicial cross-crediting Explanation, tiered prosecution-withdrawal approval
   ladder (≤ 3 yrs forum-split DPP / prosecutor-in-charge; ≤ 7 yrs FPG; all other offences
   Government / ≥ Additional Secretary, always requiring court consent), the separate
   repeated-s. 8(2) executive `"shall not prosecute"` stay-and-discharge route (FPG or
   specifically authorized prosecutor, reasons in writing, no court consent, discharge not
   an acquittal unless the court directs otherwise), magistrate disagreement refusal
   approval ladder, 3-month annual report + 2-month parliamentary
   laying pipeline (5 months combined), and 12-month mandatory guidelines clock.
4. **Public Interest Disclosures Act, 2017 (XXXVI of 2017)** — good-faith substantiated
   disclosure bar against anonymous/pseudonymous complaints, BPS-17 designated officer
   floor, Rs. 500,000 anti-victimization non-compliance ceiling, Rs. 10,000/day report
   delay ceiling and Rs. 100,000 false/obstructive report ceiling (both subject to a
   hearing proviso) with 30-day appeal clock, 6-month / uncapped-fine identity-disclosure
   offence, false-disclosure penalty read as mandatory conjunctive (`"and also to fine"`:
   up to 1 year AND fine up to Rs. 100,000 — an explicit interpretive reading), and 3-year
   removal-of-difficulty sunset.
5. **Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025
   (P.O. 3 of 2025)** — service-for-pension 30-day leave cap, 2:1 full-to-half leave
   equivalence, 1/4 actual-service credit + double vacation-shortfall credit `2 × (30 - v)`,
   6-month opening credit cap, 36-month aggregate half-salary leave cap, 1/24 aggregate
   full-salary cap (excluding vacation-shortfall credit), 6-month / 16-month single-grant
   caps, 6-month once-in-service leave-not-due and unpaid extraordinary leave, 365-day
   credit → 12-month salary encashment (para 8 is silent below 365 days; `0` there is a
   modeling choice), pension eligibility ladders (10/7 yrs voluntary vs
   5/3 yrs ill-health/incapacity), payable pension formula `min(90, 75 + 5 × years)%`
   saturating at 3 completed years, High Court pension option, re-employment gross-pension
   offset, monthly tax-exempt allowances (Rs. 150,000 medical, Rs. 350,000 private house,
   Rs. 1,500,000 superior judicial allowance = Rs. 2,000,000 combined), 180-day post-term
   residence retention, 800 L/month serving vs 400 L/month retired petrol caps, retired
   utilities/calls and 8-hour security-guard shifts (with widow exclusions for APS and
   guard), and Schedule extraordinary injury/widow/child gratuities and annual pensions.
6. **Transgender Persons (Protection of Rights) Act, 2018 (XIII of 2018)** — formalizes
   the enacted text as printed in the official Pakistan Code PDF (the Federal Shariat
   Court's May 2023 judgment against several of its provisions is under appeal before the
   Shariat Appellate Bench; see § 6): age-18
   citizenship gate for self-perceived gender registration with NADRA, s. 7(2) CNIC-gender
   inheritance baseline and s. 7(3) exact inheritance share rules (including adult ambiguous-neither exact arithmetic average of man and woman
   shares, and under-18 medical-officer determination), forced-begging penalty ceiling
   (up to 6 months or Rs. 50,000 or both), and 2-year removal-of-difficulties sunset.
7. **Hajj and Umrah (Regulation) Act, 2024 (XVII of 2024)** — 9-member / 3-year Hajj
   Policy Committee, 4-member BPS-20-chaired Complaint Disposal Committee, 3-member
   BPS-21-chaired Appellate Committee, strict `< 5%` minor-penalty Hajj quota reduction
   boundary, and two-tier 30-day appeal clocks with a 30-day decision period extendable by
   at most 30 days with prior approval of the competent authority (60 days max decision).
8. **Apostille Act, 2024 (XXI of 2024)** — bilateral non-objection `"Convention State"`
   definition, origin-only (not content) certification scope, Hague Convention Art. 1
   public-document coverage vs diplomatic/consular and commercial/customs exclusions (outside
   the Convention, not thereby ineffective in Pakistan), s. 5 domestic non-recognition bar, Art. 7 register/verification fields, and Schedule I
   Hague Convention clocks (3 ratifications + 60-day entry into force, 6-month accession
   objection window + 60-day entry, 5-year tacit renewal with ≥ 6-month denunciation notice).
9. **Lawyers Welfare and Protection Act, 2023 (XII of 2023)** — s. 2(1)(a) `"act of
   violence"` definition (intent-to-prejudice element + six listed heads), first-offence
   violence band (up to 3 years or Rs. 100,000 or both) explicitly carving out s. 2(1)(a)(ii)
   harm/injury/hurt/danger to life while deeming s. 9(a) privileged-material arrest/detention
   an act of violence, second/subsequent band (1–5 years or Rs. 200,000 or both),
   non-bailable / court-compoundable / cognizable classification, Inspector rank floor and
   14-day investigation clock, 6-month trial target with recorded-reasons proviso, strict
   `> Rs. 20,000,000` paid-up-capital mandatory retainer rule and 3-entity advocate cap,
   and BPS-18 Shuhada Package equivalence.
10. **Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023 (XX of
    2023)** — preventive detention bar once session is summoned, 24-hour FIR/reference
    intimation clock, 1-week (7-day) pre-session arrest/detention immunity specifically for
    PM/CM election, confidence/no-confidence, or Annual Budget money-bill sessions (note:
    7 days pre-session, NOT 14 days before/after every session), and Parliament precincts
    arrest bar (with Chair/Speaker permission exception) vs unconditional process-service bar.
11. **International Court of Justice (Review and Re-consideration) Act, 2021 (XXIV of 2021)**
    — foreign-national military-court Art. 36 VCCR review eligibility and default Secretary
    Law standing, exact 60-day petition filing clock running from `max(commencement, order)`
    plus the s. 2(1) proviso deeming any petition already filed or pending at commencement
    to have been filed under s. 2, and defence/evidence/fair-trial prejudice review standard.
12. **Supreme Court (Review of Judgments and Orders) Act, 2023 (XXIII of 2023)** — formalizes
    the enacted text as printed in the official Pakistan Code PDF (historically invalidated
    by the Supreme Court in August 2023): Art. 184 review scope equated to Art. 185 appeal
    on facts and law, strictly larger review-bench mandate (with its Full-Court impossibility
    corollary), right to appoint any Supreme Court advocate of choice, and 60-day limitation
    for both prospective orders (s. 6) and prior Art. 184(3) orders from commencement (s. 5).

Every timeliness predicate enforces chronological order (`trigger ≤ action`). Clocks are
modelled at the statute's own granularity: days by default, hours for the MLA 48-hour
custody cap and Parliament's 24-hour intimation, working days for the DN s. 19(2)
directive, and whole calendar months / years (abstract month or year indices, no day-level
conversion) for the MLA 1-month confirmation (s. 2(m)), MLA 3-year fine limitation
(s. 15(3)), FPS report / laying / guidelines clocks (ss. 15, 17), and the LW 6-month trial
target (s. 7). Inclusive `withinWindow` clocks exclude the trigger day (General Clauses Act
s. 9 reading of `"from"` / `"within … of"`); the MLA s. 13(6) facsimile clock, which runs
`"commencing on"` the registration day, instead counts that day as day 1. Every
fractional/ratio predicate guards positive denominators (`0 < total`). Every formalized rule
sits directly below its verbatim `StatutoryText`, and every public theorem is kernel-checked
with zero axioms. -/

namespace Statutes.JusticeAndModernRights

private def dnPdf : String :=
  "pdfs/administrator2c2fd2fe7da1a657c40589a0705b3e20-6b1503ae98ef.pdf"

private def mlaPdf : String :=
  "pdfs/administrator39328fae75bf2d65d52342f56db24068-3f0b444bd1d6.pdf"

private def fpsPdf : String :=
  "pdfs/administrator92c0065f07a25d3f393abf4b272b9497-3313afb48401.pdf"

private def pidPdf : String :=
  "pdfs/administrator5cbc15aa43f455520177758b7645aac0-5517b090cb10.pdf"

private def fccPdf : String :=
  "pdfs/administrator5c61099d4645b24e5499f9b1a2fa0317-6c596694154e.pdf"

private def tpPdf : String :=
  "pdfs/administratoreca44c7ae7c0b932302259eec44aeb6c-f35d4ae72b73.pdf"

private def huPdf : String :=
  "pdfs/administrator7e3c852a3362c58f0a79cb8c2373bd8d-2d71c2fd28e4.pdf"

private def apoPdf : String :=
  "pdfs/administrator37f09153a3eb048c51386d7e1232a67f-3c532b3d323e.pdf"

private def lwPdf : String :=
  "pdfs/administrator5c6aca171da34e2e81abe63093d220a1-35d868f3db70.pdf"

private def parlPdf : String :=
  "pdfs/administrator44a2137e0a17b5d66c6d366acfd17291-d19984b75dd0.pdf"

private def icjPdf : String :=
  "pdfs/administrator4bc78113f2d88008d70db7fb756d68ad-038380c9f992.pdf"

private def scRevPdf : String :=
  "pdfs/administratora8223b3e3361822e4f85dedbd00b820c-14c3bcd4af02.pdf"

/-! ## 0. Shared zero-axiom Boolean, clock, and sentence-band primitives -/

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

private theorem z_add_le_add_left {a b : Nat} (h : a ≤ b) (k : Nat) : k + a ≤ k + b := by
  rw [Nat.add_comm k a, Nat.add_comm k b]
  exact Nat.add_le_add_right h k

private theorem z_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => rw [Nat.add_zero]; exact Nat.le_refl a
  | succ b ih => rw [Nat.add_succ]; exact Nat.le_trans ih (Nat.le_succ (a + b))

private theorem z_sub_eq_zero_of_le : ∀ (b a : Nat), a ≤ b → a - b = 0
  | 0, a, h => by
    have h0 : a = 0 := Nat.eq_zero_of_le_zero h
    rw [h0]
  | b + 1, 0, _ => by
    rw [Nat.sub_succ, z_sub_eq_zero_of_le b 0 (Nat.zero_le b)]; rfl
  | b + 1, a + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact z_sub_eq_zero_of_le b a (Nat.le_of_succ_le_succ h)

private theorem z_sub_le_self (a b : Nat) : a - b ≤ a := by
  induction b with
  | zero => rw [Nat.sub_zero]; exact Nat.le_refl a
  | succ b ih =>
    rw [Nat.sub_succ]
    exact Nat.le_trans (Nat.pred_le (a - b)) ih

private theorem z_sub_le_sub_left {a b : Nat} (c : Nat) (h : a ≤ b) : c - b ≤ c - a := by
  induction b generalizing a c with
  | zero =>
    have h0 : a = 0 := Nat.eq_zero_of_le_zero h
    rw [h0]; exact Nat.le_refl (c - 0)
  | succ b ih =>
    cases a with
    | zero =>
      rw [Nat.sub_zero]
      exact z_sub_le_self c (b + 1)
    | succ a =>
      cases c with
      | zero =>
        rw [z_sub_eq_zero_of_le (b + 1) 0 (Nat.zero_le _),
            z_sub_eq_zero_of_le (a + 1) 0 (Nat.zero_le _)]
        exact Nat.le_refl 0
      | succ c =>
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
        exact ih c (Nat.le_of_succ_le_succ h)

private theorem z_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_le_add ih h

private theorem z_two_mul (n : Nat) : 2 * n = n + n := by
  rw [Nat.succ_mul 1 n, Nat.one_mul]

/-- An action at `actionTime` after a statutory trigger at `triggerTime` is timely under
an inclusive clock of `limit` units iff `triggerTime ≤ actionTime ≤ triggerTime + limit`.
The chronological lower bound prevents pre-trigger actions from testing as timely. -/
def withinWindow (triggerTime actionTime limit : Nat) : Bool :=
  decide (triggerTime ≤ actionTime) && decide (actionTime ≤ triggerTime + limit)

/-- **Chronological lower bound:** an action strictly before its trigger is never timely. -/
theorem withinWindow_before_trigger {t a limit : Nat} (hlt : a < t) :
    withinWindow t a limit = false := by
  dsimp only [withinWindow]
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- **Inclusive clock boundary:** `trigger + limit` is the last timely unit;
`trigger + limit + 1` is late. -/
theorem withinWindow_boundary (t limit : Nat) :
    withinWindow t (t + limit) limit = true ∧
    withinWindow t (t + limit + 1) limit = false := by
  dsimp only [withinWindow]
  refine ⟨z_and_intro (decide_eq_true (z_le_add_right t limit))
            (decide_eq_true (Nat.le_refl (t + limit))), ?_⟩
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (t + limit))), z_and_false_right]

/-- **Timeliness monotonicity:** acting earlier (while still on or after the trigger)
preserves timeliness. -/
theorem withinWindow_earlier {t a₁ a₂ limit : Nat} (ht : t ≤ a₁) (hle : a₁ ≤ a₂)
    (h : withinWindow t a₂ limit = true) : withinWindow t a₁ limit = true := by
  dsimp only [withinWindow] at h ⊢
  exact z_and_intro (decide_eq_true ht)
    (decide_eq_true (Nat.le_trans hle (of_decide_eq_true (z_and_right h))))

/-- An action at `actionTime` satisfies a statutory lead-time requirement of at least
`minBefore` units before `deadlineTime` iff `actionTime + minBefore ≤ deadlineTime`. -/
def beforeDeadline (actionTime deadlineTime minBefore : Nat) : Bool :=
  decide (actionTime + minBefore ≤ deadlineTime)

/-- **Lead-time boundary:** acting exactly `minBefore` units before `deadline` succeeds;
acting 1 unit later fails. -/
theorem beforeDeadline_boundary (a minBefore : Nat) :
    beforeDeadline a (a + minBefore) minBefore = true ∧
    beforeDeadline (a + 1) (a + minBefore) minBefore = false := by
  dsimp only [beforeDeadline]
  have hlt : a + minBefore < a + 1 + minBefore := by
    rw [Nat.add_assoc, Nat.add_comm 1 minBefore, ← Nat.add_assoc]
    exact Nat.lt_succ_self (a + minBefore)
  exact ⟨decide_eq_true (Nat.le_refl (a + minBefore)),
         decide_eq_false (Nat.not_le_of_gt hlt)⟩

/-- Penalty combination modes found in Pakistan federal criminal and regulatory statutes:
* `eitherOrBoth` — imprisonment OR fine OR both (at least one positive; floor applies
  when that branch is imposed).
* `mandatoryBoth` — imprisonment AND fine (both must be positive and within bounds).
* `fineOnly` — administrative/pecuniary penalty only (must be positive and within ceiling). -/
inductive PenaltyMode where
  | eitherOrBoth
  | mandatoryBoth
  | fineOnly
  deriving DecidableEq, Repr

/-- Structured statutory sentence band in months of imprisonment and rupees of fine.
`maxMonths = none` or `maxFineRs = none` denotes no upper ceiling stated in the section. -/
structure SentenceBand where
  minMonths : Nat
  maxMonths : Option Nat
  minFineRs : Nat
  maxFineRs : Option Nat
  mode      : PenaltyMode
  deriving DecidableEq, Repr

/-- Exact statutory admissibility of a sentence `(months, fineRs)` under `b`. -/
def sentenceLawful (b : SentenceBand) (months fineRs : Nat) : Bool :=
  let impBounds :=
    decide (b.minMonths ≤ months) &&
      (match b.maxMonths with | some m => decide (months ≤ m) | none => true)
  let fineBounds :=
    decide (b.minFineRs ≤ fineRs) &&
      (match b.maxFineRs with | some f => decide (fineRs ≤ f) | none => true)
  match b.mode with
  | .eitherOrBoth =>
      (decide (0 < months) || decide (0 < fineRs)) &&
      (!decide (0 < months) || impBounds) &&
      (!decide (0 < fineRs) || fineBounds)
  | .mandatoryBoth =>
      decide (0 < months) && decide (0 < fineRs) && impBounds && fineBounds
  | .fineOnly =>
      decide (months = 0) && decide (0 < fineRs) && fineBounds

/-- **`(0, 0)` is never a lawful sentence** under any statutory penalty mode. -/
theorem sentenceLawful_zero_rejected (b : SentenceBand) :
    sentenceLawful b 0 0 = false := by
  dsimp only [sentenceLawful]
  cases b.mode <;> rfl

/-- **Mandatory conjunctive punishment:** under `mandatoryBoth`, every lawful sentence
imposes both positive imprisonment and a positive fine. -/
theorem sentenceLawful_mandatoryBoth_positive {b : SentenceBand} {m f : Nat}
    (hm : b.mode = .mandatoryBoth) (h : sentenceLawful b m f = true) :
    0 < m ∧ 0 < f := by
  unfold sentenceLawful at h
  rw [hm] at h
  have h1 := z_and_left (z_and_left h)
  exact ⟨of_decide_eq_true (z_and_left h1), of_decide_eq_true (z_and_right h1)⟩

/-! ## 1. Digital Nation Pakistan Act, 2025 (Act No. I of 2025)

Verified against the official PDF (`29th January, 2025`). Note that this Act establishes
no criminal offences or monetary fines; enforcement operates via Authority notices and
Commission directives (ss. 12(4), 19(2)), alongside a bar of jurisdiction (s. 29). -/

def dnCommissionCompositionText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 4(1)"
    pdfFile := dnPdf
    pdfPage := 6
    verbatim := "4. Composition of the Commission.-(1) The Commission shall consist of the following, namely:- | 1. Prime Minister of Pakistan; Chair | 2. Chief Minister of Balochistan; Member | 3. Chief Minister of Khyber Pakhtunkhwa; Member | 4. Chief Minister of Punjab; Member | 5. Chief Minister of Sindh; Member | 6. Minister-in-charge of the Division to which the Business of Information Technology and Telecommunications stands allocated; Member | 7. Minister-in-charge of the Division to which business of Planning and Development stands allocated; Member | 8. Minister-in-charge of the Division to which business of Finance stands allocated; Member | 9. Minister-in-charge of the Division to which business of Commerce stands allocated; Member | 10. Minister-in-charge of the Division to which business of Interior stands allocated; Member | 11. Minister-in-charge of the Division to which business of Economic Affairs stands allocated; Member | 12. Minister-in-charge of the Division to which business of Information and Broadcasting stands allocated; Member | 13. Chairman of the Federal Board of Revenue; | 14. Chairman of the National Database and Registration Authority; Member | 15. Chairman of the Pakistan Telecommunications Authority; Member | 16. Chairman of the Securities and Exchange Commission of Pakistan; Member | 17. Governor of the State Bank of Pakistan; and Member | 18. Chairperson of the Pakistan Digital Authority. Secretary" }

def dnCommissionCadenceText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 4(4), (6)"
    pdfFile := dnPdf
    pdfPage := 7
    verbatim := "(4) The Commission may, by notification in the official Gazette, appoint additional members to the Commission as deemed necessary to further the objectives of this Act. | (6) The Commission shall hold a meeting at least once every six months and may further meet as many times as necessary at the direction of the Chair." }

/-- Baseline statutory seats on the National Digital Commission (s. 4(1), S. Nos. 1–18):
1 Chair (Prime Minister) + 4 Provincial Chief Ministers + 7 Federal Ministers + 5 agency /
regulatory heads (FBR, NADRA, PTA, SECP, SBP) + 1 Secretary (Chairperson PDA) = 18.
Expandable by Gazette notification under s. 4(4).

**Modeling reading (18 vs 17).** The s. 4(1) table lists S. No. 18 (Chairperson of the
Pakistan Digital Authority) with status `"Secretary"` rather than `"Member"`. Whether the
Secretary counts among `"the members of the Commission"` for the s. 4(7) quorum and the
`"total membership"` for the s. 4(8) requisition is not settled by the text. This file
takes the 18-seat reading (quorum 14, requisition 5) as its baseline and also checks the
17-seat reading (quorum 13, requisition 5) in `dnCommission_alternative_17_thresholds`.
Under s. 4(2) a Chief Minister may, in their absence, nominate a Provincial Minister or the
Chief Secretary to attend; the quorum model counts attendance per seat and treats such a
nominee as occupying the Chief Minister's seat. -/
def dnCommissionBaselineMembers : Nat := 18
def dnCommissionMaxMeetingIntervalMonths : Nat := 6

/-- Exact statutory seat decomposition of the 18 baseline Commission entries. -/
theorem dnCommission_seat_breakdown :
    1 + 4 + 7 + 5 + 1 = dnCommissionBaselineMembers ∧
    dnCommissionMaxMeetingIntervalMonths = 6 := by
  decide +kernel

def dnCommissionQuorumAndRequisitionText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 4(7)–(8)"
    pdfFile := dnPdf
    pdfPage := 7
    verbatim := "(7) The quorum for a meeting of the Commission shall constitute at least three-fourths of the members of the Commission, and must include the presence of the Chair. | (8) Notwithstanding anything contained in sub-sections (6) and (7), a meeting of the Commission may also be convened upon a written requisition signed by at least one-fourth of the total membership of the Commission. Upon receipt of such a requisition, the Secretary shall promptly place the matter before the Chair, who shall convene the meeting within thirty (30) days." }

/-- Commission quorum (s. 4(7)): positive membership, `presentMembers ≤ totalMembers`,
`3/4` threshold (`3 * totalMembers ≤ 4 * presentMembers`), and the Chair must be present. -/
def dnCommissionQuorumMet (totalMembers presentMembers : Nat) (chairPresent : Bool) : Bool :=
  decide (0 < totalMembers) &&
  decide (presentMembers ≤ totalMembers) &&
  decide (3 * totalMembers ≤ 4 * presentMembers) &&
  chairPresent

/-- Valid written requisition for a Commission meeting (s. 4(8)): at least `1/4` of total
membership (`totalMembers ≤ 4 * signatories`), with `0 < totalMembers`. -/
def dnCommissionRequisitionValid (totalMembers signatories : Nat) : Bool :=
  decide (0 < totalMembers) &&
  decide (signatories ≤ totalMembers) &&
  decide (totalMembers ≤ 4 * signatories)

def dnCommissionRequisitionConveneDays : Nat := 30

/-- Chair convenes a requisitioned Commission meeting within 30 days of receipt (s. 4(8)). -/
def dnCommissionRequisitionTimely (receiptDay conveneDay : Nat) : Bool :=
  withinWindow receiptDay conveneDay dnCommissionRequisitionConveneDays

/-- **Chair necessity & zero-membership guard:** a Commission meeting cannot have quorum
with zero total members or without the Chair, regardless of attendance. -/
theorem dnCommissionQuorum_guards (total present : Nat) (chair : Bool) :
    dnCommissionQuorumMet 0 present chair = false ∧
    dnCommissionQuorumMet total present false = false := by
  refine ⟨?_, ?_⟩
  · dsimp only [dnCommissionQuorumMet]; rfl
  · dsimp only [dnCommissionQuorumMet]; exact z_and_false_right _

/-- **Baseline 18-member Commission thresholds:** 3/4 of 18 is 13.5, so 14 members
(including the Chair) is the exact minimum quorum; 1/4 of 18 is 4.5, so 5 signatories is
the exact minimum for a requisition. -/
theorem dnCommission_baseline_18_thresholds :
    dnCommissionQuorumMet 18 14 true = true ∧
    dnCommissionQuorumMet 18 13 true = false ∧
    dnCommissionQuorumMet 18 18 false = false ∧
    dnCommissionRequisitionValid 18 5 = true ∧
    dnCommissionRequisitionValid 18 4 = false := by
  decide +kernel

/-- **Alternative 17-member reading (S. No. 18 `"Secretary"` excluded):** 3/4 of 17 is
12.75, so 13 members (including the Chair) is the exact minimum quorum; 1/4 of 17 is 4.25,
so 5 signatories remains the exact minimum for a requisition. -/
theorem dnCommission_alternative_17_thresholds :
    dnCommissionQuorumMet 17 13 true = true ∧
    dnCommissionQuorumMet 17 12 true = false ∧
    dnCommissionRequisitionValid 17 5 = true ∧
    dnCommissionRequisitionValid 17 4 = false := by
  decide +kernel

/-- **Requisition convening 30-day clock boundary (s. 4(8)).** -/
theorem dnCommissionRequisitionTimely_boundary (d : Nat) :
    dnCommissionRequisitionTimely d (d + 30) = true ∧
    dnCommissionRequisitionTimely d (d + 31) = false :=
  withinWindow_boundary d 30

def dnAuthorityGovernanceText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 7(1), (3), (4), (7)"
    pdfFile := dnPdf
    pdfPage := 8
    verbatim := "7. Governance of the Authority.-(1) The Authority shall consist of a Chairperson and two additional Members to be appointed by the Prime Minister. The Commission may, upon a justified request from the Authority, increase or decrease the number of Members, subject to a maximum of five Members. | (3) The Chairperson and Members shall be eminent professionals with recognized expertise and integrity, holding at least a Bachelor’s degree and possessing at least ten years of experience in digital transformation, technology policy, and governance. | (4) The Prime Minister shall appoint the Chairperson and Members each for a term of five years, and shall not be eligible for extension. | (7) In the event of a vacancy due to the completion of tenure, death, resignation or removal of a Chairperson or any Member, the Prime Minister shall appoint a Chairperson or Member within ninety days." }

/-- Initial Authority size is 3 (1 Chairperson + 2 additional Members); the Commission may
adjust the number of Members subject to a maximum of 5 Members (s. 7(1)). Note the minor
drafting ambiguity between `"two additional Members"` in s. 7(1) and `"two Members
including the Chairperson"` in s. 7(12). -/
def dnAuthorityInitialSize : Nat := 3
def dnAuthorityMaxMembers : Nat := 5
def dnAuthorityMinExperienceYears : Nat := 10
def dnAuthorityTermYears : Nat := 5
def dnAuthorityTermExtendable : Bool := false
def dnAuthorityVacancyFillDays : Nat := 90

def dnAuthorityDisqualificationText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 7(5)"
    pdfFile := dnPdf
    pdfPage := 8
    verbatim := "(5) No person shall be appointed or continue to act as Chairperson or Member if they are- (a) by a competent court of law declared insolvent or an application for this purpose is pending adjudication; (b) by a competent court of law convicted for an offence involving moral turpitude; (c) by a competent court of law declared insane or of unsound mind; or (d) or has been dismissed, removed or compulsorily retired from service of a post in the service of Pakistan." }

/-- Appointment eligibility for PDA Chairperson or Member (s. 7(3) & s. 7(5) disqualifications).
`dismissedFromService` covers all three s. 7(5)(d) heads (dismissed, removed, or
compulsorily retired from a post in the service of Pakistan); s. 7(5) also bars
*continuing* to act, so the same predicate governs continued eligibility. -/
def dnAuthorityMemberEligible (hasBachelors : Bool) (experienceYears : Nat)
    (insolventOrPending moralTurpitudeConviction unsoundMind dismissedFromService : Bool) : Bool :=
  hasBachelors &&
  decide (dnAuthorityMinExperienceYears ≤ experienceYears) &&
  !insolventOrPending && !moralTurpitudeConviction && !unsoundMind && !dismissedFromService

/-- Prime Minister fills a PDA Chairperson/Member vacancy within 90 days (s. 7(7)). -/
def dnAuthorityVacancyTimely (vacancyDay appointDay : Nat) : Bool :=
  withinWindow vacancyDay appointDay dnAuthorityVacancyFillDays

/-- **PDA eligibility & vacancy boundaries (s. 7(3), (4), (7)).** -/
theorem dnAuthority_eligibility_and_vacancy (d : Nat) :
    dnAuthorityMemberEligible true 10 false false false false = true ∧
    dnAuthorityMemberEligible true 9 false false false false = false ∧
    dnAuthorityMemberEligible false 15 false false false false = false ∧
    dnAuthorityMemberEligible true 15 false true false false = false ∧
    dnAuthorityTermExtendable = false ∧
    dnAuthorityVacancyTimely d (d + 90) = true ∧
    dnAuthorityVacancyTimely d (d + 91) = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, rfl, (withinWindow_boundary d 90).1,
          (withinWindow_boundary d 90).2⟩

def dnAuthorityQuorumVotingText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 7(12)–(13)"
    pdfFile := dnPdf
    pdfPage := 9
    verbatim := "(12) At any meeting of the Authority, the quorum shall be two Members including the Chairperson. | (13)The Authority shall endeavour to reach a consensus on all questions arising at any meeting. However, if consensus cannot be achieved, decisions shall be made by a majority vote of at least half of the Members present, including the Chairperson: Provided that the Chairperson shall, in case of tie have a casting vote." }

/-- Authority quorum (s. 7(12)): at least 2 Members including the Chairperson. -/
def dnAuthorityQuorumMet (presentMembers : Nat) (chairPresent : Bool) : Bool :=
  decide (2 ≤ presentMembers) && chairPresent

/-- Interpretive readings of `"including the Chairperson"` in s. 7(13). The text does not
settle which is meant, so the decision rule is parameterized by the reading:
* `chairPresence` — the phrase qualifies `"Members present"`: the Chairperson is counted
  in the body of present Members (whose presence s. 7(12) already requires), and need not
  vote with the majority.
* `chairAffirmative` — the phrase qualifies `"majority vote"`: the Chairperson must be
  among the Members voting for the decision. -/
inductive DnChairReading where
  | chairPresence
  | chairAffirmative
  deriving DecidableEq, Repr

/-- Authority decision rule where consensus is not reached (s. 7(13)), following the
literal text `"majority vote of at least half of the Members present, including the
Chairperson: Provided that the Chairperson shall, in case of tie have a casting vote"`:
* quorum (s. 7(12)) and valid vote counts (`votesFor + votesAgainst ≤ presentMembers`);
* **at least half of the Members present** vote for: `presentMembers ≤ 2 * votesFor`.
  The casting vote never counts toward this threshold, so e.g. 1 for / 1 against with 3
  present fails even with a favourable casting vote (only 1 of 3 voted for);
* the `"including the Chairperson"` condition under the chosen `DnChairReading` (only
  `chairAffirmative` requires `chairVotedFor`);
* on an exact tie (`votesFor = votesAgainst`, which under the half threshold means every
  present Member voted and they split evenly), the decision carries only if the
  Chairperson's casting vote is cast for it (`chairCastingFor`). -/
def dnAuthorityDecisionCarries (reading : DnChairReading)
    (presentMembers votesFor votesAgainst : Nat)
    (chairPresent chairVotedFor chairCastingFor : Bool) : Bool :=
  dnAuthorityQuorumMet presentMembers chairPresent &&
  decide (votesFor + votesAgainst ≤ presentMembers) &&
  decide (presentMembers ≤ 2 * votesFor) &&
  (match reading with
   | .chairPresence => true
   | .chairAffirmative => chairVotedFor) &&
  (!decide (votesFor = votesAgainst) || chairCastingFor)

/-- **At-least-half threshold is necessary under both readings (s. 7(13)):** no decision
carries unless at least half of the Members present voted for it. -/
theorem dnAuthorityDecision_requires_half {reading : DnChairReading}
    {present vFor vAgainst : Nat} {chairPresent chairFor casting : Bool}
    (h : dnAuthorityDecisionCarries reading present vFor vAgainst
      chairPresent chairFor casting = true) :
    present ≤ 2 * vFor := by
  unfold dnAuthorityDecisionCarries at h
  exact of_decide_eq_true (z_and_right (z_and_left (z_and_left h)))

/-- **PDA quorum, half threshold & tie-break checks (s. 7(12)–(13)):** 2 members without
Chair fail quorum; a 1–1 split of 2 (or 2–2 of 4) is broken only by the Chair's casting
vote; 1 for out of 3 present never carries, casting vote or not; and the two readings of
`"including the Chairperson"` diverge only when the Chair votes against a half-plus
majority (2–1 of 3). -/
theorem dnAuthority_quorum_and_tiebreak :
    dnAuthorityQuorumMet 2 true = true ∧
    dnAuthorityQuorumMet 2 false = false ∧
    dnAuthorityQuorumMet 1 true = false ∧
    dnAuthorityDecisionCarries .chairAffirmative 2 1 1 true true true = true ∧
    dnAuthorityDecisionCarries .chairAffirmative 2 1 1 true true false = false ∧
    dnAuthorityDecisionCarries .chairPresence 2 1 1 true true true = true ∧
    dnAuthorityDecisionCarries .chairPresence 4 2 2 true true false = false ∧
    dnAuthorityDecisionCarries .chairPresence 4 2 2 true true true = true ∧
    dnAuthorityDecisionCarries .chairAffirmative 3 1 1 true true true = false ∧
    dnAuthorityDecisionCarries .chairPresence 3 1 1 true true true = false ∧
    dnAuthorityDecisionCarries .chairAffirmative 3 2 1 true true false = true ∧
    dnAuthorityDecisionCarries .chairAffirmative 3 2 1 true false false = false ∧
    dnAuthorityDecisionCarries .chairPresence 3 2 1 true false false = true ∧
    dnAuthorityDecisionCarries .chairPresence 4 2 1 true true false = true := by
  decide +kernel

def dnCommitteeText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 9(2), (4), (8)"
    pdfFile := dnPdf
    pdfPage := 11
    verbatim := "(2) The Committee shall consist of the following, namely:- | 1. Minister-in-charge of the Division to which the business of Information Technology and Telecommunications stands allocated; Convenor | 5. A representative of the Special Investment Facilitation Council not below the rank of an officer in BPS-21 or equivalent; Member | 6. Four independent members from the private sector with relevant experience. Members | (4) The Prime Minister shall appoint or remove the independent members against S. No. 6 of sub-section (2) for a term of three years, who shall serve at the pleasure of the Prime Minister. | (8) The Committee shall meet at least once every quarter and as often as needed to fulfil its responsibilities under this Act." }

/-- Oversight Committee (s. 9(2), (4), (8)): 5 ex-officio seats (S. Nos. 1–5) + 4 private
independent members (S. No. 6) = 9 members; SIFC rep ≥ BPS-21; 3-year term for independent
members; quarterly meetings (≥ 4 per year). The Act fixes no quorum for the Committee. -/
def dnCommitteeExOfficioSeats : Nat := 5
def dnCommitteeIndependentSeats : Nat := 4
def dnCommitteeTotalMembers : Nat := dnCommitteeExOfficioSeats + dnCommitteeIndependentSeats
def dnCommitteeSifcMinBps : Nat := 21
def dnCommitteeIndependentTermYears : Nat := 3
def dnCommitteeMeetingsPerYearMin : Nat := 4

def dnCommitteeSifcQualified (bps : Nat) : Bool :=
  decide (dnCommitteeSifcMinBps ≤ bps)

theorem dnCommittee_rules :
    dnCommitteeTotalMembers = 9 ∧
    dnCommitteeSifcQualified 21 = true ∧
    dnCommitteeSifcQualified 20 = false ∧
    dnCommitteeIndependentTermYears < dnAuthorityTermYears := by
  decide +kernel

def dnMasterplanReviewText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 11(5)"
    pdfFile := dnPdf
    pdfPage := 13
    verbatim := "(5) The Authority shall conduct a comprehensive review of the Masterplan at least annually, or as often as required, to account for digital trends, technological advancements, evolving national priorities and stakeholder feedback." }

def dnMasterplanReviewMaxMonths : Nat := 12

def dnAnnualReportText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 16(1)"
    pdfFile := dnPdf
    pdfPage := 15
    verbatim := "16. Annual report of the Authority.-(1)The Authority shall submit an annual report to the Commission, Committee and the Division concerned within ninety days after close of the financial year" }

def dnAnnualReportDays : Nat := 90

/-- Authority annual report submitted within 90 days after financial-year close (s. 16(1)). -/
def dnAnnualReportTimely (fyCloseDay submitDay : Nat) : Bool :=
  withinWindow fyCloseDay submitDay dnAnnualReportDays

def dnDirectiveClockText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 19(2)"
    pdfFile := dnPdf
    pdfPage := 16
    verbatim := "The Commission, upon reviewing the situation, may enforce compliance by directing the relevant agency or entity to provide the required assistance or information within a specified timeframe, not exceeding ten working days from the date of the Commission’s directive, unless an extension is granted under exceptional circumstances." }

def dnDirectiveMaxWorkingDays : Nat := 10

/-- Compliance with a Commission enforcement directive (s. 19(2)): within 10 working days
of the directive unless an exceptional-circumstances extension has been granted. -/
def dnDirectiveCompliant (directiveWorkDay complianceWorkDay : Nat)
    (exceptionalExtensionGranted : Bool) : Bool :=
  decide (directiveWorkDay ≤ complianceWorkDay) &&
  (decide (complianceWorkDay ≤ directiveWorkDay + dnDirectiveMaxWorkingDays) ||
   exceptionalExtensionGranted)

def dnRemovalOfDifficultiesText : StatutoryText :=
  { act := "Digital Nation Pakistan Act, 2025 (I of 2025)"
    citation := "Section 30"
    pdfFile := dnPdf
    pdfPage := 18
    verbatim := "30. Removal of difficulties.-If a procedural or operational difficulty arises in giving effect to any of the provisions of this Act, the Federal Government may, within six months of the commencement of this Act, make such order not inconsistent with the provisions of this Act, as may appear to it to be necessary or expedient for removing such difficulty." }

def dnRemovalOfDifficultiesMonths : Nat := 6

/-- **Digital Nation operational clocks (ss. 16(1), 19(2), 30):** 90-day annual report,
10-working-day compliance directive (overridden only by exceptional extension), and 6-month
removal-of-difficulties sunset. -/
theorem dn_operational_clocks (d : Nat) :
    dnAnnualReportTimely d (d + 90) = true ∧
    dnAnnualReportTimely d (d + 91) = false ∧
    dnDirectiveCompliant d (d + 10) false = true ∧
    dnDirectiveCompliant d (d + 11) false = false ∧
    dnDirectiveCompliant d (d + 11) true = true ∧
    dnRemovalOfDifficultiesMonths = 6 := by
  have h10 := withinWindow_boundary d 10
  have h11not : ¬ (d + 11 ≤ d + 10) := Nat.not_le_of_gt (Nat.lt_succ_self (d + 10))
  refine ⟨(withinWindow_boundary d 90).1, (withinWindow_boundary d 90).2, ?_, ?_, ?_, rfl⟩
  · dsimp only [dnDirectiveCompliant, dnDirectiveMaxWorkingDays]
    rw [decide_eq_true (z_le_add_right d 10), decide_eq_true (Nat.le_refl (d + 10))]; rfl
  · dsimp only [dnDirectiveCompliant, dnDirectiveMaxWorkingDays]
    rw [decide_eq_true (z_le_add_right d 11), decide_eq_false h11not]; rfl
  · dsimp only [dnDirectiveCompliant, dnDirectiveMaxWorkingDays]
    rw [decide_eq_true (z_le_add_right d 11)]
    cases decide (d + 11 ≤ d + 10) <;> rfl

/-! ## 2. Mutual Legal Assistance (Criminal Matters) Act, 2020 (Act No. XXII of 2020)

Verified against the official PDF (updated till `23.9.2021`, incorporating Act XI of 2021).
Drafting note: s. 13(1) on p. 14 refers to approving a country's request `"pursuant to
section 10"`, whereas foreign requests are approved under s. 8 (s. 10 governs limitation on
use of evidence). -/

def mlaFreezingConfirmText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 2(m) proviso"
    pdfFile := mlaPdf
    pdfPage := 5
    verbatim := "Provided that where the order of freezing and seizure is passed by an authority other than a court of law, the same shall be subject to confirmation by a court of competent jurisdiction within one month of passing the said order;" }

def mlaNonCourtFreezingConfirmMonths : Nat := 1

/-- Freezing/seizure order validity under s. 2(m) proviso: a court order needs no further
confirmation; an authority-issued order must be confirmed by a court within 1 month.
Month-granular: `orderMonth` / `confirmMonth` are abstract calendar-month indices. -/
def mlaFreezingOrderValid (issuedByCourt : Bool) (orderMonth confirmMonth : Nat) : Bool :=
  issuedByCourt || withinWindow orderMonth confirmMonth mlaNonCourtFreezingConfirmMonths

theorem mlaFreezingOrder_boundary (m : Nat) :
    mlaFreezingOrderValid false m (m + 1) = true ∧
    mlaFreezingOrderValid false m (m + 2) = false ∧
    mlaFreezingOrderValid true m (m + 99) = true := by
  dsimp only [mlaFreezingOrderValid, mlaNonCourtFreezingConfirmMonths]
  exact ⟨(withinWindow_boundary m 1).1, (withinWindow_boundary m 1).2, rfl⟩

def mlaReciprocityAndPoliticalText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 3(2)–(4)"
    pdfFile := mlaPdf
    pdfPage := 5
    verbatim := "(2) Subject to the provisions of this Act, the mutual legal assistance may be provided by Pakistan to a country on the principle of reciprocity reduced in writing." }

def mlaPoliticalCarveOutText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 3(3)–(4)"
    pdfFile := mlaPdf
    pdfPage := 6
    verbatim := "in a criminal matter to a country which has not entered into a reciprocal agreement with Pakistan, it may, by notification in the official Gazette, direct that the provisions of this Act shall, subject to such modifications and conditions as may be specified therein, have effect to that country. | (4) This Act shall not be applicable to any offence of a political nature unless directly linked to a criminal matter." }

/-- Threshold applicability of the MLA Act to a foreign state and offence (s. 3(2)–(4)):
requires either written reciprocity or a Federal Government Gazette notification, and
excludes offences of a political nature unless directly linked to a criminal matter. -/
def mlaApplicable (writtenReciprocity gazetteNotification : Bool)
    (politicalOffence directlyLinkedToCriminalMatter : Bool) : Bool :=
  (writtenReciprocity || gazetteNotification) &&
  (!politicalOffence || directlyLinkedToCriminalMatter)

theorem mlaApplicable_rules :
    mlaApplicable false false false false = false ∧
    mlaApplicable false true false false = true ∧
    mlaApplicable true false true false = false ∧
    mlaApplicable true false true true = true := by
  decide +kernel

def mlaDelegationText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 4(3)"
    pdfFile := mlaPdf
    pdfPage := 6
    verbatim := "(3) The central authority may, having regard to its functions and to exercise its powers efficiently, delegate its functions and powers to one or more subordinate officers not less than the rank of a Joint Secretary." }

/-- Subordinate rank ladder for Central Authority delegation under s. 4(3) (minimum:
Joint Secretary). -/
inductive MlaSubordinateRank where
  | sectionOfficer
  | deputySecretary
  | jointSecretary
  | additionalSecretary
  deriving DecidableEq, Repr

def mlaDelegationEligible : MlaSubordinateRank → Bool
  | .jointSecretary | .additionalSecretary => true
  | .sectionOfficer | .deputySecretary => false

theorem mlaDelegation_rank_floor :
    mlaDelegationEligible .deputySecretary = false ∧
    mlaDelegationEligible .jointSecretary = true ∧
    mlaDelegationEligible .additionalSecretary = true := by
  decide +kernel

def mlaArrestDetentionText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 9(9)"
    pdfFile := mlaPdf
    pdfPage := 10
    verbatim := "(9) A person arrested in pursuance of warrant issued under sub-section (8) shall forthwith be brought before the court, to ensure compliance with the order made under sub-section (2), and the court may pass order that the person be detained in custody for a period not exceeding forty-eight hours or released with or without production of sureties." }

def mlaArrestDetentionMaxHours : Nat := 48

/-- Custody order following arrest on an evidence-gathering bailable warrant (s. 9(9)):
detention cannot exceed 48 hours. -/
def mlaArrestDetentionLawful (detentionStartHour releaseHour : Nat) : Bool :=
  withinWindow detentionStartHour releaseHour mlaArrestDetentionMaxHours

def mlaSearchReportText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 9(11)(b)"
    pdfFile := mlaPdf
    pdfPage := 11
    verbatim := "(b) shall, at least three days before the time of the hearing to consider its execution, file in the court a written report concerning the execution of the warrant including a description of the records or things seized." }

def mlaSearchReportMinDaysBeforeHearing : Nat := 3

/-- Search-warrant execution report must be filed at least 3 days before the hearing
(s. 9(11)(b)). -/
def mlaSearchReportTimely (reportDay hearingDay : Nat) : Bool :=
  beforeDeadline reportDay hearingDay mlaSearchReportMinDaysBeforeHearing

theorem mla_warrant_clocks (h r : Nat) :
    mlaArrestDetentionLawful h (h + 48) = true ∧
    mlaArrestDetentionLawful h (h + 49) = false ∧
    mlaSearchReportTimely r (r + 3) = true ∧
    mlaSearchReportTimely (r + 1) (r + 3) = false :=
  ⟨(withinWindow_boundary h 48).1, (withinWindow_boundary h 48).2,
   (beforeDeadline_boundary r 3).1, (beforeDeadline_boundary r 3).2⟩

def mlaTransferSentenceCreditText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 11(4)"
    pdfFile := mlaPdf
    pdfPage := 13
    verbatim := "(4) The time spent in transit to and in custody of the requesting country by a person pursuant to transfer order under sub-section (2) shall be deemed to have been spent in service of the sentence." }

/-- Total sentence served including transit and foreign custody under a transfer order
(s. 11(4)). -/
def mlaEffectiveSentenceServed (domesticDays transitAndForeignDays : Nat) : Nat :=
  domesticDays + transitAndForeignDays

/-- **Transfer credit never reduces time served** and equals domestic time when no transfer
occurred. -/
theorem mlaEffectiveSentenceServed_ge (domestic foreign : Nat) :
    domestic ≤ mlaEffectiveSentenceServed domestic foreign ∧
    mlaEffectiveSentenceServed domestic 0 = domestic :=
  ⟨z_le_add_right domestic foreign, Nat.add_zero domestic⟩

def mlaFacsimileLapseText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 13(6)"
    pdfFile := mlaPdf
    pdfPage := 14
    verbatim := "(6) Registration effected by means of a facsimile shall cease to have effect at the end of a period of fourteen days commencing on the date of registration, unless a duly authenticated original order has been registered by that time." }

def mlaFacsimileDays : Nat := 14

/-- Whether a facsimile registration of a foreign freezing/seizure order remains effective
on `checkDay` (s. 13(6)). The period is `"fourteen days commencing on the date of
registration"`: unlike a period running `"from"` a date (General Clauses Act, 1897, s. 9,
which excludes the first day), `"commencing on"` includes `regDay` itself, so the 14 days
are `regDay, …, regDay + 13` and the registration has lapsed on `regDay + 14`. It remains
effective after that only if the duly authenticated original order was registered `"by
that time"` (`originalRegisteredInTime`). -/
def mlaFacsimileRegistrationEffective (regDay checkDay : Nat)
    (originalRegisteredInTime : Bool) : Bool :=
  decide (regDay ≤ checkDay) &&
  (decide (checkDay < regDay + mlaFacsimileDays) || originalRegisteredInTime)

def mlaConfiscationObjectionText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 14(3)"
    pdfFile := mlaPdf
    pdfPage := 15
    verbatim := "(3) Any person with an interest in the property against which the application for execution of the confiscation order has been filed may, within thirty days of receiving notice under sub-section (2), make an application objecting to the confiscation." }

def mlaConfiscationObjectionDays : Nat := 30

def mlaConfiscationObjectionTimely (noticeDay objectionDay : Nat) : Bool :=
  withinWindow noticeDay objectionDay mlaConfiscationObjectionDays

def mlaForeignFineLimitationText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 15(3)"
    pdfFile := mlaPdf
    pdfPage := 16
    verbatim := "(3) No proceedings under sub-section (1) shall be instituted after the expiry of three years from the date when the fine was imposed." }

def mlaForeignFineLimitationYears : Nat := 3

/-- Year-granular limitation (s. 15(3)): `imposedYear` / `instituteYear` are abstract year
indices, so `y + 3` is the last permitted year index. -/
def mlaForeignFineEnforcementTimely (imposedYear instituteYear : Nat) : Bool :=
  withinWindow imposedYear instituteYear mlaForeignFineLimitationYears

/-- **Facsimile 14-day lapse (s. 13(6), registration day = day 1), 30-day confiscation
objection (s. 14(3)), and 3-year fine limitation (s. 15(3)):** the facsimile registration
is effective on `d` and `d + 13` but has lapsed on `d + 14` unless the original was
registered in time. -/
theorem mla_asset_and_fine_clocks (d y : Nat) :
    mlaFacsimileRegistrationEffective d d false = true ∧
    mlaFacsimileRegistrationEffective d (d + 13) false = true ∧
    mlaFacsimileRegistrationEffective d (d + 14) false = false ∧
    mlaFacsimileRegistrationEffective d (d + 14) true = true ∧
    mlaConfiscationObjectionTimely d (d + 30) = true ∧
    mlaConfiscationObjectionTimely d (d + 31) = false ∧
    mlaForeignFineEnforcementTimely y (y + 3) = true ∧
    mlaForeignFineEnforcementTimely y (y + 4) = false := by
  have h14not : ¬ (d + 14 < d + 14) := Nat.lt_irrefl (d + 14)
  refine ⟨?_, ?_, ?_, ?_, (withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2,
          (withinWindow_boundary y 3).1, (withinWindow_boundary y 3).2⟩
  · dsimp only [mlaFacsimileRegistrationEffective, mlaFacsimileDays]
    have hlt : d < d + 14 :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self d) (z_add_le_add_left (by decide +kernel : 1 ≤ 14) d)
    rw [decide_eq_true (Nat.le_refl d), decide_eq_true hlt]; rfl
  · dsimp only [mlaFacsimileRegistrationEffective, mlaFacsimileDays]
    rw [decide_eq_true (z_le_add_right d 13), decide_eq_true (Nat.lt_succ_self (d + 13))]; rfl
  · dsimp only [mlaFacsimileRegistrationEffective, mlaFacsimileDays]
    rw [decide_eq_true (z_le_add_right d 14), decide_eq_false h14not]; rfl
  · dsimp only [mlaFacsimileRegistrationEffective, mlaFacsimileDays]
    rw [decide_eq_true (z_le_add_right d 14)]
    cases decide (d + 14 < d + 14) <;> rfl

def mlaRefusalGroundsText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 17(1)–(2)"
    pdfFile := mlaPdf
    pdfPage := 16
    verbatim := "17. Refusal of request for assistance.-(1) A request for mutual legal assistance to Pakistan under this Act may be refused by the central authority if,(a) granting the request is prejudicial to the sovereignty, security, public interest or national interests of Pakistan; | (c) the provision of assistance is prejudicial to an investigation or ongoing proceedings in Pakistan, the execution of the request for assistance may be postponed until the finalization of the investigation or proceedings; | (f) it would be contrary to the laws of Pakistan; or | (g) the request is in violation of international conventions of human rights. | (2) Notwithstanding anything contained in sub-section (1) or the provisions of any other law for the time being in force in Pakistan, assistance under this Act shall not be refused,- (a) on the ground of bank secrecy; or (b) on the sole ground that the offence for which assistance is sought is also" }

def mlaRefusalFiscalText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 17(2)(b)"
    pdfFile := mlaPdf
    pdfPage := 17
    verbatim := "considered to involve fiscal matters." }

/-- Grounds invoked in response to an MLA request (s. 17(1)–(2); note clause (1)(d) was
omitted by Act XI of 2021, and clause (1)(c) authorizes postponement rather than outright
refusal). -/
inductive MlaGround where
  | sovereigntyOrSecurity        -- s. 17(1)(a)
  | discriminatoryPunishment     -- s. 17(1)(b)
  | ongoingDomesticProceedings   -- s. 17(1)(c) — postponement only
  | domesticallyProhibitedAction -- s. 17(1)(e)
  | contraryToPakistanLaw        -- s. 17(1)(f)
  | humanRightsViolation         -- s. 17(1)(g)
  | bankSecrecy                  -- s. 17(2)(a) — barred as refusal ground
  | solelyFiscalMatters          -- s. 17(2)(b) — barred as refusal ground
  deriving DecidableEq, Repr

/-- Whether the Central Authority may outright refuse an MLA request on ground `g` (s. 17). -/
def mlaRefusalPermitted : MlaGround → Bool
  | .sovereigntyOrSecurity
  | .discriminatoryPunishment
  | .domesticallyProhibitedAction
  | .contraryToPakistanLaw
  | .humanRightsViolation => true
  | .ongoingDomesticProceedings
  | .bankSecrecy
  | .solelyFiscalMatters => false

/-- **Mandatory non-refusal overrides (s. 17(2)) & postponement distinction (s. 17(1)(c)):**
neither bank secrecy nor solely fiscal character can ever justify refusal. -/
theorem mla_non_refusal_overrides :
    mlaRefusalPermitted .bankSecrecy = false ∧
    mlaRefusalPermitted .solelyFiscalMatters = false ∧
    mlaRefusalPermitted .ongoingDomesticProceedings = false ∧
    mlaRefusalPermitted .sovereigntyOrSecurity = true ∧
    mlaRefusalPermitted .humanRightsViolation = true := by
  decide +kernel

def mlaConfidentialityPenaltyText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 18(2)–(3)"
    pdfFile := mlaPdf
    pdfPage := 17
    verbatim := "(2) Any person who contravenes the provision of sub-section (1), shall be deemed to have committed an offence and shall on conviction be punished with imprisonment of six months or with fine not exceeding five hundred thousand rupees or with both. | (3) The court may order the person providing a statement or testimony, or the custodian of evidence or information being provided under this Act, to keep confidential the fact of having such statement or testimony or having produced such evidence or information. The failure in this respect is liable to a sentence which on conviction may entail imprisonment of six months or with fine not exceeding five hundred thousand rupees or with both." }

def mlaConfidentialityMonths : Nat := 6
def mlaConfidentialityMaxFineRs : Nat := 500000

/-- Identical penalty band for both official non-disclosure (s. 18(2)) and witness /
custodian breach of a court confidentiality order (s. 18(3)). Note the literal phrasing
`"imprisonment of six months"` (fixed 6-month term when imprisonment is imposed, unlike
`"may extend to"`). -/
def mlaConfidentialityBand : SentenceBand :=
  { minMonths := mlaConfidentialityMonths
    maxMonths := some mlaConfidentialityMonths
    minFineRs := 0
    maxFineRs := some mlaConfidentialityMaxFineRs
    mode      := .eitherOrBoth }

theorem mlaConfidentialityBand_boundaries :
    sentenceLawful mlaConfidentialityBand 6 0 = true ∧
    sentenceLawful mlaConfidentialityBand 5 0 = false ∧
    sentenceLawful mlaConfidentialityBand 7 0 = false ∧
    sentenceLawful mlaConfidentialityBand 0 500000 = true ∧
    sentenceLawful mlaConfidentialityBand 0 500001 = false ∧
    sentenceLawful mlaConfidentialityBand 6 500000 = true ∧
    sentenceLawful mlaConfidentialityBand 0 0 = false := by
  decide +kernel

def mlaPreservationLapseText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 19(2)"
    pdfFile := mlaPdf
    pdfPage := 17
    verbatim := "(2) The order under sub-section (1) shall lapse if the request for production is not received within forty-five days of the request for preservation." }

def mlaPreservationLapseDays : Nat := 45

/-- Expedited electronic-data preservation order remains alive iff the follow-up production
request arrives within 45 days of the preservation request (s. 19(2)). -/
def mlaPreservationOrderAlive (preserveReqDay prodReqDay : Nat) : Bool :=
  withinWindow preserveReqDay prodReqDay mlaPreservationLapseDays

def mlaDataSeizureObjectionText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 20(4) & proviso"
    pdfFile := mlaPdf
    pdfPage := 18
    verbatim := "(4) The person in possession of the electronic data or information system sought to be searched, seized or produced, may file an application within fourteen days of notice of an order under sub-section (3) objecting to such seizure, copying, retaining or otherwise handing of such electronic data: Provided that until the expiry of the said fourteen days from the date of the notice of the order, the electronic data shall be kept secured and no copies or extracts from the data shall be allowed." }

def mlaDataObjectionDays : Nat := 14

/-- Objection to search/seizure/production of electronic data within 14 days of notice
(s. 20(4)). -/
def mlaDataObjectionTimely (noticeDay objectionDay : Nat) : Bool :=
  withinWindow noticeDay objectionDay mlaDataObjectionDays

/-- Under the s. 20(4) proviso, no copies or extracts from seized electronic data are
permitted until AFTER the expiry of the 14-day objection window (`noticeDay + 14 < copyDay`). -/
def mlaDataCopyPermitted (noticeDay copyDay : Nat) : Bool :=
  decide (noticeDay + mlaDataObjectionDays < copyDay)

/-- **Exact complementarity of s. 20(4) and its proviso:** for every day `d` on or after
`noticeDay`, copying is permitted if and only if the 14-day objection window has expired. -/
theorem mlaData_objection_copy_complement (noticeDay d : Nat) (hge : noticeDay ≤ d) :
    mlaDataCopyPermitted noticeDay d = !mlaDataObjectionTimely noticeDay d := by
  dsimp only [mlaDataCopyPermitted, mlaDataObjectionTimely, withinWindow, mlaDataObjectionDays]
  rw [decide_eq_true hge]
  by_cases h : d ≤ noticeDay + 14
  · rw [decide_eq_true h, decide_eq_false (Nat.not_lt_of_ge h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (Nat.lt_of_not_ge h)]; rfl

def mlaParliamentaryOversightText : StatutoryText :=
  { act := "Mutual Legal Assistance (Criminal Matters) Act, 2020 (XXII of 2020)"
    citation := "Section 26"
    pdfFile := mlaPdf
    pdfPage := 19
    verbatim := "26. Parliamentary oversight.-After every six months the central authority shall lay, in the form and manner as prescribed, before the National Assembly and the Senate, the statistics pertaining to mutual legal assistance undertaken by the central authority." }

def mlaParliamentaryReportMonths : Nat := 6

theorem mla_preservation_and_oversight (d : Nat) :
    mlaPreservationOrderAlive d (d + 45) = true ∧
    mlaPreservationOrderAlive d (d + 46) = false ∧
    mlaDataObjectionTimely d (d + 14) = true ∧
    mlaDataCopyPermitted d (d + 14) = false ∧
    mlaDataCopyPermitted d (d + 15) = true ∧
    mlaParliamentaryReportMonths = 6 := by
  have h14 := withinWindow_boundary d 14
  refine ⟨(withinWindow_boundary d 45).1, (withinWindow_boundary d 45).2,
          h14.1, ?_, ?_, rfl⟩
  · dsimp only [mlaDataCopyPermitted, mlaDataObjectionDays]
    exact decide_eq_false (Nat.lt_irrefl (d + 14))
  · dsimp only [mlaDataCopyPermitted, mlaDataObjectionDays]
    exact decide_eq_true (Nat.lt_succ_self (d + 14))

/-! ## 3. Federal Prosecution Service Act, 2023 (Act No. LXV of 2023)

Verified against the official PDF (updated to Act No. III of 2026; extends to ICT and all
cases triable in Federal courts established under any Federal law, s. 1(2)).
Drafting notes: s. 8 repeats sub-section numbers `(2)` and `(3)` after `(4)` (pp. 6–7);
s. 9(4) labels its four clauses `(f)`–`(i)` rather than `(a)`–`(d)` (p. 7); s. 14 was
omitted by Act III of 2026; and s. 15(4) retains `"the chief executive officer"` even after
Act III of 2026 substituted `"Federal Prosecutor General"` in s. 15(1). -/

def fpsFpgTenureText : StatutoryText :=
  { act := "Federal Prosecution Service Act, 2023 (LXV of 2023)"
    citation := "Section 5(2)"
    pdfFile := fpsPdf
    pdfPage := 4
    verbatim := "(2) The Federal Prosecutor General shall be appointed for a non-extendable term of three years." }

def fpsFpgTermYears : Nat := 3
def fpsFpgExtendable : Bool := false

theorem fpsFpg_tenure_fixed :
    fpsFpgTermYears = 3 ∧ fpsFpgExtendable = false := by
  decide +kernel

def fpsFpgQualificationText : StatutoryText :=
  { act := "Federal Prosecution Service Act, 2023 (LXV of 2023)"
    citation := "Section 6 & Explanation"
    pdfFile := fpsPdf
    pdfPage := 5
    verbatim := "6. Qualifications for the appointment of the Federal Prosecutor General.___ A person shall not be appointed as the Federal Prosecutor General unless he is a citizen of Pakistan and is not less than forty-five years of age and he___ | (a) has, for a period of or for periods aggregating to not less than ten years, been an advocate of a High Court; | (b) is a law graduate and has, for a period of not less than fifteen years, been a member of the prescribed civil service; | (c) has, for a period of not less than fifteen years held a judicial office in Pakistan; | (d) has, for a period of not less than five years performed functions of an Additional Prosecutor General; or | (e) has, for a period of not less than seven years, performed functions of a District Public Prosecutor, or has performed functions of a prosecutor in Pakistan for not less than fifteen years | Explanation: In computing the period during which a person has been an advocate of a High Court or held judicial office, there shall be included any period during which he held judicial office after he became an advocate or, as the case may be, the period during which he has been an advocate after having held judicial office." }

def fpsFpgMinAge : Nat := 45
def fpsFpgMinAdvocateYears : Nat := 10
def fpsFpgMinCivilServiceYears : Nat := 15
def fpsFpgMinJudicialYears : Nat := 15
def fpsFpgMinAddlPgYears : Nat := 5
def fpsFpgMinDppYears : Nat := 7
def fpsFpgMinProsecutorYears : Nat := 15

/-- Candidate profile for appointment as Federal Prosecutor General (s. 6).
Per the Explanation, `judicialAfterAdvocateYears` counts only when the candidate has
already become a High Court advocate (`0 < highCourtAdvocateYears`), and
`advocateAfterJudicialYears` counts only when the candidate has already held judicial
office (`0 < judicialOfficeYears`). -/
structure FpgCandidate where
  citizen                    : Bool
  age                        : Nat
  highCourtAdvocateYears     : Nat
  judicialAfterAdvocateYears : Nat
  lawGraduate                : Bool
  prescribedCivilYears       : Nat
  judicialOfficeYears        : Nat
  advocateAfterJudicialYears : Nat
  addlPgYears                : Nat
  dppYears                   : Nat
  prosecutorYears            : Nat
  deriving DecidableEq, Repr

/-- Exact statutory eligibility for Federal Prosecutor General across all 6 tracks (s. 6). -/
def fpsFpgQualified (c : FpgCandidate) : Bool :=
  let trackA :=
    decide (0 < c.highCourtAdvocateYears) &&
    decide (fpsFpgMinAdvocateYears ≤ c.highCourtAdvocateYears + c.judicialAfterAdvocateYears)
  let trackB :=
    c.lawGraduate && decide (fpsFpgMinCivilServiceYears ≤ c.prescribedCivilYears)
  let trackC :=
    decide (0 < c.judicialOfficeYears) &&
    decide (fpsFpgMinJudicialYears ≤ c.judicialOfficeYears + c.advocateAfterJudicialYears)
  let trackD := decide (fpsFpgMinAddlPgYears ≤ c.addlPgYears)
  let trackE1 := decide (fpsFpgMinDppYears ≤ c.dppYears)
  let trackE2 := decide (fpsFpgMinProsecutorYears ≤ c.prosecutorYears)
  c.citizen && decide (fpsFpgMinAge ≤ c.age) &&
    (trackA || trackB || trackC || trackD || trackE1 || trackE2)

/-- **FPG age/citizenship gates & Explanation cross-crediting (s. 6):**
age 44 always fails; 6 years HC advocate + 4 subsequent judicial years satisfies the 10-year
track (a) via the Explanation even though neither 6 nor 4 alone meets track (a) or (c);
and each of the 6 tracks is tested at its exact boundary. -/
theorem fpsFpgQualified_boundaries :
    let base : FpgCandidate :=
      { citizen := true, age := 45, highCourtAdvocateYears := 0,
        judicialAfterAdvocateYears := 0, lawGraduate := false, prescribedCivilYears := 0,
        judicialOfficeYears := 0, advocateAfterJudicialYears := 0,
        addlPgYears := 0, dppYears := 0, prosecutorYears := 0 }
    fpsFpgQualified { base with age := 44, highCourtAdvocateYears := 20 } = false ∧
    fpsFpgQualified { base with citizen := false, highCourtAdvocateYears := 20 } = false ∧
    fpsFpgQualified { base with highCourtAdvocateYears := 6, judicialAfterAdvocateYears := 4 } = true ∧
    fpsFpgQualified { base with highCourtAdvocateYears := 6, judicialAfterAdvocateYears := 3 } = false ∧
    fpsFpgQualified { base with lawGraduate := true, prescribedCivilYears := 15 } = true ∧
    fpsFpgQualified { base with lawGraduate := false, prescribedCivilYears := 20 } = false ∧
    fpsFpgQualified { base with addlPgYears := 5 } = true ∧
    fpsFpgQualified { base with addlPgYears := 4 } = false ∧
    fpsFpgQualified { base with dppYears := 7 } = true ∧
    fpsFpgQualified { base with dppYears := 6 } = false ∧
    fpsFpgQualified { base with prosecutorYears := 15 } = true ∧
    fpsFpgQualified { base with prosecutorYears := 14 } = false := by
  decide +kernel

def fpsWithdrawalApprovalText : StatutoryText :=
  { act := "Federal Prosecution Service Act, 2023 (LXV of 2023)"
    citation := "Section 8(4)(e)"
    pdfFile := fpsPdf
    pdfPage := 6
    verbatim := "(e) with the consent of the court, withdraw from the prosecution of any person either generally or in respect of any one or more offences for which he is being tried, after obtaining approval of- | (i) the District Public Prosecutor in cases of offences triable in court of sessions or court of magistrates and punishable with imprisonment of up to three years; | (ii) the prosecutor-in-charge of a court in case of offences triable by special courts and punishable with imprisonment of up to three years; | (iii) the Federal Prosecutor General where the offence is punishable by imprisonment of up to seven years; and | (iv) the Government or one or more officers of the division concerned not below the rank of Additional Secretary authorized by the Government in case of all other offences." }

inductive FpsCourtForum where
  | sessionsOrMagistrate
  | specialCourt
  deriving DecidableEq, Repr

inductive FpsOffenceGravity where
  | imprisonmentUpTo (maxYears : Nat)
  | lifeOrDeath
  deriving DecidableEq, Repr

inductive FpsApprovalAuthority where
  | dpp
  | prosecutorInCharge
  | fpg
  | governmentOrAddlSec
  deriving DecidableEq, Repr

def fpsLowerWithdrawalCeilingYears : Nat := 3
def fpsFpgWithdrawalCeilingYears : Nat := 7

/-- Whether `auth` is statutorily empowered to approve withdrawal from prosecution under
s. 8(4)(e) (given `courtConsent`). Note that clause (iii) literally says `"up to seven
years"` without excluding `≤ 3` years, so on `≤ 3`-year offences both the forum-specific
authority ((i)/(ii)) and the FPG ((iii)) satisfy the literal text, whereas offences above
7 years or punishable with life/death require Government / ≥ Additional Secretary (iv). -/
def fpsWithdrawalPermitted (forum : FpsCourtForum) (gravity : FpsOffenceGravity)
    (courtConsent : Bool) (auth : FpsApprovalAuthority) : Bool :=
  courtConsent &&
  match gravity, auth with
  | .imprisonmentUpTo y, .dpp =>
      decide (forum = .sessionsOrMagistrate) && decide (y ≤ fpsLowerWithdrawalCeilingYears)
  | .imprisonmentUpTo y, .prosecutorInCharge =>
      decide (forum = .specialCourt) && decide (y ≤ fpsLowerWithdrawalCeilingYears)
  | .imprisonmentUpTo y, .fpg =>
      decide (y ≤ fpsFpgWithdrawalCeilingYears)
  | .imprisonmentUpTo y, .governmentOrAddlSec =>
      decide (fpsFpgWithdrawalCeilingYears < y)
  | .lifeOrDeath, .governmentOrAddlSec => true
  | .lifeOrDeath, _ => false

/-- **Court consent is mandatory** for every s. 8(4)(e) withdrawal regardless of executive
approval. (The separate repeated-s. 8(2) executive discontinuance route below needs no
court consent; see `fpsExecutiveDiscontinuanceEffective`.) -/
theorem fpsWithdrawal_needs_court_consent (forum : FpsCourtForum)
    (gravity : FpsOffenceGravity) (auth : FpsApprovalAuthority) :
    fpsWithdrawalPermitted forum gravity false auth = false := by
  dsimp only [fpsWithdrawalPermitted]; rfl

theorem fpsWithdrawal_tier_boundaries :
    fpsWithdrawalPermitted .sessionsOrMagistrate (.imprisonmentUpTo 3) true .dpp = true ∧
    fpsWithdrawalPermitted .specialCourt (.imprisonmentUpTo 3) true .dpp = false ∧
    fpsWithdrawalPermitted .specialCourt (.imprisonmentUpTo 3) true .prosecutorInCharge = true ∧
    fpsWithdrawalPermitted .sessionsOrMagistrate (.imprisonmentUpTo 4) true .dpp = false ∧
    fpsWithdrawalPermitted .sessionsOrMagistrate (.imprisonmentUpTo 7) true .fpg = true ∧
    fpsWithdrawalPermitted .sessionsOrMagistrate (.imprisonmentUpTo 8) true .fpg = false ∧
    fpsWithdrawalPermitted .sessionsOrMagistrate (.imprisonmentUpTo 8) true .governmentOrAddlSec = true ∧
    fpsWithdrawalPermitted .sessionsOrMagistrate .lifeOrDeath true .fpg = false ∧
    fpsWithdrawalPermitted .sessionsOrMagistrate .lifeOrDeath true .governmentOrAddlSec = true := by
  decide +kernel

def fpsExecutiveDiscontinuanceText : StatutoryText :=
  { act := "Federal Prosecution Service Act, 2023 (LXV of 2023)"
    citation := "Section 8(2) (second, repeated sub-section (2))"
    pdfFile := fpsPdf
    pdfPage := 6
    verbatim := "(2) At any stage of a trial before any trial court sub-ordinate to a High Court before the judgement is passed, the Federal Prosecutor General or any prosecutor specifically authorized by him may, for reasons to be recorded in writing, inform the court on behalf of the Government that the prosecutor shall not prosecute the accused upon the charge and thereupon all proceedings against the accused shall be stayed and he shall be discharged of from the same:" }

def fpsExecutiveDiscontinuanceProvisoText : StatutoryText :=
  { act := "Federal Prosecution Service Act, 2023 (LXV of 2023)"
    citation := "Section 8(2) proviso (second, repeated sub-section (2))"
    pdfFile := fpsPdf
    pdfPage := 7
    verbatim := "Provided that such discharge shall not amount to an acquittal unless the court directs otherwise." }

/-- Effective executive discontinuance under the second (repeated) s. 8(2): before
judgment in a trial court subordinate to a High Court, the Federal Prosecutor General (or a
prosecutor specifically authorized by him), for reasons recorded in writing, informs the
court that the prosecutor `"shall not prosecute"`; proceedings are then stayed and the
accused discharged. Unlike s. 8(4)(e) withdrawal, no court consent and no tiered approval
is required. -/
def fpsExecutiveDiscontinuanceEffective (fpgOrSpecificallyAuthorized
    trialCourtSubordinateToHighCourt beforeJudgment reasonsRecordedInWriting : Bool) : Bool :=
  fpgOrSpecificallyAuthorized && trialCourtSubordinateToHighCourt &&
  beforeJudgment && reasonsRecordedInWriting

/-- Proviso to the repeated s. 8(2): the resulting discharge is an acquittal only if the
court so directs. -/
def fpsDischargeIsAcquittal (courtDirectsAcquittal : Bool) : Bool :=
  courtDirectsAcquittal

/-- **Two distinct discontinuance routes (s. 8):** the executive `"shall not prosecute"`
route is effective without court consent (whereas s. 8(4)(e) withdrawal never is), fails
without written reasons or after judgment, and yields a discharge that is not an acquittal
unless the court directs otherwise. -/
theorem fps_executive_discontinuance_route :
    fpsExecutiveDiscontinuanceEffective true true true true = true ∧
    fpsExecutiveDiscontinuanceEffective true true true false = false ∧
    fpsExecutiveDiscontinuanceEffective true true false true = false ∧
    fpsExecutiveDiscontinuanceEffective false true true true = false ∧
    fpsWithdrawalPermitted .sessionsOrMagistrate (.imprisonmentUpTo 3) false .dpp = false ∧
    fpsDischargeIsAcquittal false = false ∧
    fpsDischargeIsAcquittal true = true := by
  decide +kernel

def fpsMagistrateRefusalText : StatutoryText :=
  { act := "Federal Prosecution Service Act, 2023 (LXV of 2023)"
    citation := "Section 9(7)(a)–(c)"
    pdfFile := fpsPdf
    pdfPage := 7
    verbatim := "Where a magistrate acts differently than the recommendations of the Prosecutor, he may refuse to act on the directions of the magistrate subject to the approval of the- | (a) Federal Prosecutor General in case of offences punishable with death or life imprisonment; | (b) prosecutor-in-charge in case of special courts for all other offences; and" }

def fpsMagistrateRefusalClauseCText : StatutoryText :=
  { act := "Federal Prosecution Service Act, 2023 (LXV of 2023)"
    citation := "Section 9(7)(c)"
    pdfFile := fpsPdf
    pdfPage := 8
    verbatim := "(c) District Public Prosecutor in case of offences tribal before the court of sessions or the court of magistrates for all other offences." }

/-- Approving authority for a prosecutor refusing to act on differing magistrate directions
(s. 9(7)). -/
def fpsMagistrateRefusalAuthority (isDeathOrLife : Bool)
    (forum : FpsCourtForum) : FpsApprovalAuthority :=
  if isDeathOrLife then .fpg
  else match forum with
       | .specialCourt => .prosecutorInCharge
       | .sessionsOrMagistrate => .dpp

theorem fpsMagistrateRefusal_exhausts_forums :
    fpsMagistrateRefusalAuthority true .sessionsOrMagistrate = .fpg ∧
    fpsMagistrateRefusalAuthority true .specialCourt = .fpg ∧
    fpsMagistrateRefusalAuthority false .specialCourt = .prosecutorInCharge ∧
    fpsMagistrateRefusalAuthority false .sessionsOrMagistrate = .dpp := by
  decide +kernel

def fpsSpecialProsecutorText : StatutoryText :=
  { act := "Federal Prosecution Service Act, 2023 (LXV of 2023)"
    citation := "Section 13(2)"
    pdfFile := fpsPdf
    pdfPage := 10
    verbatim := "(2) Where a special federal prosecutor has been appointed in a case he shall not take decisions with regard to filing or withdrawal of a case." }

/-- A special federal prosecutor cannot decide on filing or withdrawing a case (s. 13(2)). -/
def fpsSpecialProsecutorCanDecideFilingOrWithdrawal : Bool := false

def fpsReportsAndGuidelinesText : StatutoryText :=
  { act := "Federal Prosecution Service Act, 2023 (LXV of 2023)"
    citation := "Section 15(1), (3)"
    pdfFile := fpsPdf
    pdfPage := 10
    verbatim := "15. Reports.___(1) The Federal Prosecutor General shall submit an annual report of the Service to the Government through the division concerned within three months of the conclusion of the calendar year to which the report pertains. | (3) The Government shall lay the report before the Majlis-e-Shoora (Parliament) within two months of its receipt." }

def fpsGuidelinesClockText : StatutoryText :=
  { act := "Federal Prosecution Service Act, 2023 (LXV of 2023)"
    citation := "Section 17(2)"
    pdfFile := fpsPdf
    pdfPage := 11
    verbatim := "(2) Notwithstanding anything contained in sub-section (l) the Federal Prosecutor General shall issue guidelines within 12 months of the commencement of this Act" }

def fpsAnnualReportSubmitMonths : Nat := 3
def fpsAnnualReportLayMonths : Nat := 2
def fpsGuidelinesMonths : Nat := 12

/-! FPS clocks (ss. 15(1), 15(3), 17(2)) are month-granular: all arguments below are
abstract calendar-month indices. -/

def fpsReportSubmittedTimely (yearEndMonth submitMonth : Nat) : Bool :=
  withinWindow yearEndMonth submitMonth fpsAnnualReportSubmitMonths

def fpsReportLaidTimely (receiptMonth layMonth : Nat) : Bool :=
  withinWindow receiptMonth layMonth fpsAnnualReportLayMonths

def fpsGuidelinesTimely (commencementMonth issueMonth : Nat) : Bool :=
  withinWindow commencementMonth issueMonth fpsGuidelinesMonths

/-- **Guidelines 12-month clock & special-prosecutor filing/withdrawal bar (ss. 13(2), 17(2)).** -/
theorem fps_guidelines_and_special_prosecutor (m : Nat) :
    fpsGuidelinesTimely m (m + 12) = true ∧
    fpsGuidelinesTimely m (m + 13) = false ∧
    fpsSpecialProsecutorCanDecideFilingOrWithdrawal = false :=
  ⟨(withinWindow_boundary m 12).1, (withinWindow_boundary m 12).2, rfl⟩

/-- **End-to-end parliamentary laying bound (s. 15(1) + s. 15(3)):** if the FPG submits
within 3 months of calendar year-end and the Government lays the report within 2 months
of receipt (assuming receipt coincides with submission), Parliament receives it within at
most 5 months of calendar year-end. -/
theorem fpsReport_pipeline_five_months {yearEnd submit lay : Nat}
    (h1 : fpsReportSubmittedTimely yearEnd submit = true)
    (h2 : fpsReportLaidTimely submit lay = true) :
    withinWindow yearEnd lay 5 = true := by
  have hs1 : yearEnd ≤ submit := of_decide_eq_true (z_and_left h1)
  have hs2 : submit ≤ yearEnd + 3 := of_decide_eq_true (z_and_right h1)
  have hl1 : submit ≤ lay := of_decide_eq_true (z_and_left h2)
  have hl2 : lay ≤ submit + 2 := of_decide_eq_true (z_and_right h2)
  have hlow : yearEnd ≤ lay := Nat.le_trans hs1 hl1
  have hhigh : lay ≤ yearEnd + 5 :=
    Nat.le_trans hl2 (Nat.add_le_add_right hs2 2)
  exact z_and_intro (decide_eq_true hlow) (decide_eq_true hhigh)

/-! ## 4. Public Interest Disclosures Act, 2017 (Act No. XXXVI of 2017)

Verified against the official PDF (`2nd November, 2017`). Inquiry timelines and financial
incentives are delegated to rules (s. 22(2)(b), (e)); the Act itself fixes the admissibility
gates, BPS-17 receiving-officer floor, penalty ceilings, 30-day appeal clock, and 3-year
removal-of-difficulty sunset.
Drafting notes in PDF: s. 2 repeats clause label `(c)` for both `"disclosure"` and
`"Government"` (p. 3); s. 5 omits `(1)` before its first sub-section (p. 5); s. 14(1)(a)
uses the internally tense phrase `"a minimum penalty which may extend to ten thousand rupees
for each day"`; and s. 22(2)(c) cites Civil Court powers `"under section 6"` instead of s. 7. -/

def pidAdmissibilityAndOfficerText : StatutoryText :=
  { act := "Public Interest Disclosures Act, 2017 (XXXVI of 2017)"
    citation := "Section 3(2), (5), (6)"
    pdfFile := pidPdf
    pdfPage := 4
    verbatim := "(2) A disclosure under sub-section (1) shall be made in good faith and shall be substantiated by a declaration that the information being disclosed or allegations being leveled by him are true to the best of his knowledge and belief. | (5) Anonymous or pseudonymous disclosures shall not be entertained or processed by the Competent Authority. | (6) The Competent Authority may designate or appoint such officers as may be notified any officer not below BPS-17 or equivalent to receive complaints." }

def pidReceivingOfficerMinBps : Nat := 17

/-- Disclosure admissibility gate (s. 3(2), (5)): must be in good faith, substantiated by
declaration, and neither anonymous nor pseudonymous. -/
def pidDisclosureEntertainable (goodFaith substantiated anonymousOrPseudonymous : Bool) : Bool :=
  goodFaith && substantiated && !anonymousOrPseudonymous

def pidReceivingOfficerQualified (bps : Nat) : Bool :=
  decide (pidReceivingOfficerMinBps ≤ bps)

/-- **Anonymous/pseudonymous disclosures are always barred**, even when made in good faith
and substantiated (s. 3(5)). -/
theorem pidDisclosure_anonymous_always_barred (gf sub : Bool) :
    pidDisclosureEntertainable gf sub true = false := by
  dsimp only [pidDisclosureEntertainable]
  exact z_and_false_right _

theorem pid_admissibility_and_bps :
    pidDisclosureEntertainable true true false = true ∧
    pidDisclosureEntertainable false true false = false ∧
    pidReceivingOfficerQualified 17 = true ∧
    pidReceivingOfficerQualified 16 = false := by
  decide +kernel

def pidVictimizationPenaltyText : StatutoryText :=
  { act := "Public Interest Disclosures Act, 2017 (XXXVI of 2017)"
    citation := "Section 10(3) proviso, (6)"
    pdfFile := pidPdf
    pdfPage := 7
    verbatim := "Provided that in any such hearing, the burden of proof that the alleged action on the part of the Organization is not victimisation, shall lie on the Organization. | (6) Any person who willfully does not comply with the direction of the Competent Authority under sub-section (2), shall be liable to a penalty which may extend up to five hundred thousand rupees." }

/-- Under s. 10(3) proviso, the statutory burden of proof that an adverse action is not
victimisation lies on the Organization (not the whistleblower). -/
def pidBurdenOnOrganization : Bool := true

def pidVictimizationMaxPenaltyRs : Nat := 500000

def pidVictimizationBand : SentenceBand :=
  { minMonths := 0
    maxMonths := some 0
    minFineRs := 0
    maxFineRs := some pidVictimizationMaxPenaltyRs
    mode      := .fineOnly }

theorem pid_victimization_rules :
    pidBurdenOnOrganization = true ∧
    sentenceLawful pidVictimizationBand 0 500000 = true ∧
    sentenceLawful pidVictimizationBand 0 500001 = false ∧
    sentenceLawful pidVictimizationBand 1 100000 = false ∧
    sentenceLawful pidVictimizationBand 0 0 = false := by
  decide +kernel

def pidReportPenaltyAndAppealText : StatutoryText :=
  { act := "Public Interest Disclosures Act, 2017 (XXXVI of 2017)"
    citation := "Section 14(1)–(2)"
    pdfFile := pidPdf
    pdfPage := 8
    verbatim := "(a) without any reasonable cause, has not furnished the report within the specified time or malafidely refused to submit the report, a minimum penalty which may extend to ten thousand rupees for each day till report is furnished; | (b) has knowingly given incomplete, incorrect or misleading or false report or destroyed record or information which was the subject of the disclosure or obstructed in any manner the furnishing of the report, a penalty which may extend to one hundred thousand rupees: | Provided that no penalty shall be imposed against any person unless he has been given an opportunity of being heard. | (2) Any person aggrieved by order of Competent Authority under sub-section (1) may within thirty days of order prefer an appeal to the next higher authority or an authority as may be prescribed for the purposes of this section." }

def pidReportDelayDailyMaxRs : Nat := 10000
def pidMisleadingReportMaxRs : Nat := 100000
def pidPenaltyAppealDays : Nat := 30

/-- Upper ceiling of the s. 14(1)(a) continuing daily penalty for `delayDays` days of
unexcused non-submission (`delayDays × Rs. 10,000`). -/
def pidReportDelayMaxPenaltyRs (delayDays : Nat) : Nat :=
  delayDays * pidReportDelayDailyMaxRs

/-- Lawfulness of a s. 14(1)(a) penalty order, respecting the s. 14(1) hearing proviso. -/
def pidReportDelayPenaltyLawful (delayDays penaltyRs : Nat) (heardOpportunity : Bool) : Bool :=
  heardOpportunity && decide (0 < delayDays) &&
  decide (0 < penaltyRs) && decide (penaltyRs ≤ pidReportDelayMaxPenaltyRs delayDays)

/-- Lawfulness of a s. 14(1)(b) penalty order, respecting the s. 14(1) hearing proviso. -/
def pidMisleadingReportPenaltyLawful (penaltyRs : Nat) (heardOpportunity : Bool) : Bool :=
  heardOpportunity && decide (0 < penaltyRs) && decide (penaltyRs ≤ pidMisleadingReportMaxRs)

/-- 30-day appeal clock against a s. 14(1) penalty order (s. 14(2)). -/
def pidPenaltyAppealTimely (orderDay appealDay : Nat) : Bool :=
  withinWindow orderDay appealDay pidPenaltyAppealDays

/-- **Hearing proviso & daily penalty milestones (s. 14):** no penalty is lawful without
opportunity of hearing; 10 days of maximum daily default matches the Rs. 100,000 s. 14(1)(b)
cap, and 50 days matches the Rs. 500,000 s. 10(6) anti-victimization cap. -/
theorem pid_s14_rules (d : Nat) :
    pidReportDelayMaxPenaltyRs 10 = pidMisleadingReportMaxRs ∧
    pidReportDelayMaxPenaltyRs 50 = pidVictimizationMaxPenaltyRs ∧
    pidReportDelayPenaltyLawful 5 50000 true = true ∧
    pidReportDelayPenaltyLawful 5 50000 false = false ∧
    pidReportDelayPenaltyLawful 5 50001 true = false ∧
    pidMisleadingReportPenaltyLawful 100000 true = true ∧
    pidMisleadingReportPenaltyLawful 100000 false = false ∧
    pidMisleadingReportPenaltyLawful 100001 true = false ∧
    pidPenaltyAppealTimely d (d + 30) = true ∧
    pidPenaltyAppealTimely d (d + 31) = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   (withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2⟩

def pidOffencesText : StatutoryText :=
  { act := "Public Interest Disclosures Act, 2017 (XXXVI of 2017)"
    citation := "Sections 15–16"
    pdfFile := pidPdf
    pdfPage := 8
    verbatim := "15. Punishment for revealing identity of complainant.__ Any person, who negligently or malafidely reveals the identity of a complainant shall, without prejudice to the other provisions of this Act, be punishable with imprisonment for a term which may extend to six months or with fine or with both. | 16. Punishment for false or frivolous disclosure.__ Any person who makes any disclosure malafidely and knowingly that it was incorrect or false or misleading shall be punishable with imprisonment for a term which may extend to one year and also to fine which may extend up to one hundred thousand rupees." }

def pidRevealIdentityMaxMonths : Nat := 6
def pidFalseDisclosureMaxMonths : Nat := 12
def pidFalseDisclosureMaxFineRs : Nat := 100000

/-- Revealing complainant identity (s. 15): imprisonment up to 6 months OR fine (no numeric
ceiling in s. 15) OR both. -/
def pidRevealIdentityBand : SentenceBand :=
  { minMonths := 0
    maxMonths := some pidRevealIdentityMaxMonths
    minFineRs := 0
    maxFineRs := none
    mode      := .eitherOrBoth }

/-- False or frivolous disclosure (s. 16): `"imprisonment for a term which may extend to one
year and also to fine which may extend up to one hundred thousand rupees"`. This file reads
`"and also to fine"` as **mandatory conjunctive** — both imprisonment (up to 12 months) AND
fine (up to Rs. 100,000) are required. That is an explicit interpretive reading: the text
fixes no minimum term, and `"also"` could alternatively be read as making the fine an
additional (not mandatory) limb. -/
def pidFalseDisclosureBand : SentenceBand :=
  { minMonths := 0
    maxMonths := some pidFalseDisclosureMaxMonths
    minFineRs := 0
    maxFineRs := some pidFalseDisclosureMaxFineRs
    mode      := .mandatoryBoth }

/-- **Contrast between s. 15 (alternative) and s. 16 (mandatory conjunctive):**
a fine-only or prison-only sentence is lawful under s. 15, but rejected under s. 16. -/
theorem pid_offence_bands_contrast :
    sentenceLawful pidRevealIdentityBand 6 0 = true ∧
    sentenceLawful pidRevealIdentityBand 7 0 = false ∧
    sentenceLawful pidRevealIdentityBand 0 250000 = true ∧
    sentenceLawful pidFalseDisclosureBand 12 100000 = true ∧
    sentenceLawful pidFalseDisclosureBand 12 0 = false ∧
    sentenceLawful pidFalseDisclosureBand 0 100000 = false ∧
    sentenceLawful pidFalseDisclosureBand 13 100000 = false ∧
    sentenceLawful pidFalseDisclosureBand 12 100001 = false := by
  decide +kernel

def pidSessionsCourtText : StatutoryText :=
  { act := "Public Interest Disclosures Act, 2017 (XXXVI of 2017)"
    citation := "Section 19(2)"
    pdfFile := pidPdf
    pdfPage := 9
    verbatim := "(2) No court inferior to that of a Court of Sessions shall try any offence punishable under this Act and the provisions of the Code of Criminal Procedure, 1898 (Act V of 1898) shall, mutatis mutandis, apply to the trial of such offences." }

inductive PidCriminalCourt where
  | magistrate
  | courtOfSessions
  | highCourt
  deriving DecidableEq, Repr

/-- Trial jurisdiction under s. 19(2): no court inferior to a Court of Sessions. -/
def pidCourtCanTryOffence : PidCriminalCourt → Bool
  | .magistrate => false
  | .courtOfSessions | .highCourt => true

theorem pidCourt_min_sessions :
    pidCourtCanTryOffence .magistrate = false ∧
    pidCourtCanTryOffence .courtOfSessions = true := by
  decide +kernel

def pidRemovalOfDifficultyText : StatutoryText :=
  { act := "Public Interest Disclosures Act, 2017 (XXXVI of 2017)"
    citation := "Section 26(1) proviso"
    pdfFile := pidPdf
    pdfPage := 10
    verbatim := "Provided that no such order shall be made after the expiry of a period of three years from the date of the commencement of this Act." }

def pidRemovalOfDifficultyYears : Nat := 3

/-! ## 5. Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025
(President's Order No. 3 of 2025)

Verified against the official PDF (`10th December, 2025`).
Notable drafting anomalies verified verbatim in the PDF:
* Paragraph 23 is missing (numbering jumps directly from para 22 to para 24 on p. 8).
* Paragraph 8 states `"with effect from the first day of July, 2012"` (carried over from
  the 1997 Supreme Court Order despite the FCC being created in 2025).
* Paragraph 20A prints `"with payment of rent"` (unlike `"without payment of rent"` in
  paras 20(1) and 20B) and `"no charge shall fail"`; para 20B repeats `"consisting of at
  payment of rent, to the use of single accommodation"`. -/

def fccServiceForPensionText : StatutoryText :=
  { act := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025 (P.O. 3 of 2025)"
    citation := "Paragraph 2(i)"
    pdfFile := fccPdf
    pdfPage := 3
    verbatim := "(i) “service for pension” means actual service and includes thirty days of the amount actually taken, whichever is less of each period of leave on full allowance;" }

def fccLeavePensionCapPerPeriodDays : Nat := 30

/-- Service for pension for an `actualDays` period plus one period of leave on full
allowance of `leaveTakenDays` (para 2(i)): adds `min 30 leaveTakenDays`. -/
def fccServiceForPension (actualDays leaveTakenDays : Nat) : Nat :=
  actualDays + min fccLeavePensionCapPerPeriodDays leaveTakenDays

/-- **30-day per-period leave cap in service for pension (para 2(i)).** -/
theorem fccServiceForPension_bounded (actual leave : Nat) :
    actual ≤ fccServiceForPension actual leave ∧
    fccServiceForPension actual leave ≤ actual + 30 :=
  ⟨z_le_add_right actual _,
   z_add_le_add_left (Statutes.z_min_le_left 30 leave) actual⟩

def fccLeaveAccountText : StatutoryText :=
  { act := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025 (P.O. 3 of 2025)"
    citation := "Paragraphs 3(2), 4"
    pdfFile := fccPdf
    pdfPage := 4
    verbatim := "(2) For the purposes of this part, any period of leave on full salary shall be reckoned as double that period of leave on half salary. | 4. Leave account.-A leave account shall be kept for each Judge showing therein the amount of leave due to him in terms of leave on half salary and in such account there shall be- | (a) a period equal to one-fourth of actual service; and | (b) where any duties are assigned to a Judge and, for reasons of such assignment, the Judge does not avail of any vacation or avails of less than thirty days of vacation in any calendar year, in addition to the leave credited under the preceding sub-clause, a further period equal to double the period by which the vacation availed of by him falls short of thirty days; | Provided that the opening credit at the commencement of this order shall not exceed six months in the case of any Judge." }

def fccOpeningCreditMaxMonths : Nat := 6
def fccVacationShortfallThresholdDays : Nat := 30

/-- Half-salary leave equivalent of `fullDays` on full salary + `halfDays` on half salary
(para 3(2)). -/
def fccHalfSalaryEquiv (fullDays halfDays : Nat) : Nat :=
  2 * fullDays + halfDays

/-- Additional half-salary leave credit in a calendar year when assigned duties prevent
availing 30 days of vacation (para 4(i)(b)): `2 × (30 - vacationAvailedDays)` (0 if ≥ 30). -/
def fccVacationShortfallCreditDays (vacationAvailedDays : Nat) : Nat :=
  2 * (fccVacationShortfallThresholdDays - vacationAvailedDays)

/-- Exact para 4(i)(a) credit numerator over 4 (`actualService / 4` without flooring). -/
def fccBaseLeaveCreditQuarterUnits (actualService : Nat) : Nat := actualService

/-- **Vacation shortfall credit laws (para 4(i)(b)):**
1. Availing ≥ 30 days gives 0 extra credit.
2. Credit never exceeds 60 half-salary days (attained when 0 vacation days are availed).
3. Availing more vacation monotonically lowers extra credit. -/
theorem fccVacationShortfallCredit_zero_at_30 {v : Nat} (hv : 30 ≤ v) :
    fccVacationShortfallCreditDays v = 0 := by
  dsimp only [fccVacationShortfallCreditDays, fccVacationShortfallThresholdDays]
  rw [z_sub_eq_zero_of_le v 30 hv, Nat.mul_zero]

theorem fccVacationShortfallCredit_max_60 (v : Nat) :
    fccVacationShortfallCreditDays v ≤ 60 ∧ fccVacationShortfallCreditDays 0 = 60 := by
  refine ⟨?_, by decide +kernel⟩
  dsimp only [fccVacationShortfallCreditDays, fccVacationShortfallThresholdDays]
  exact z_mul_le_mul_left 2 (z_sub_le_self 30 v)

theorem fccVacationShortfallCredit_anti_mono {v₁ v₂ : Nat} (h : v₁ ≤ v₂) :
    fccVacationShortfallCreditDays v₂ ≤ fccVacationShortfallCreditDays v₁ := by
  dsimp only [fccVacationShortfallCreditDays, fccVacationShortfallThresholdDays]
  exact z_mul_le_mul_left 2 (z_sub_le_sub_left 30 h)

def fccLeaveCapsText : StatutoryText :=
  { act := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025 (P.O. 3 of 2025)"
    citation := "Paragraph 5(1)–(3)"
    pdfFile := fccPdf
    pdfPage := 4
    verbatim := "5. Aggregate amount of leave.-(1) The aggregate amount of leave granted to a Judge during his whole period of service as such shall not exceed, in terms of leave on half salary, thirty-six months. | (2) The aggregate amount of leave on full salary granted to a Judge during his whole period of service as such shall not exceed one twenty-fourth of the period spent by him on actual service, but the leave credited to a Judge under sub-clause (b) of clause (i) of paragraph 4 shall not be subject to the limit herein specified. | (3) The period of leave granted at any one time shall not exceed, in the case of leave on full salary six months and, in the case of leave of any other kind specified in paragraph 3, sixteen months." }

def fccAggregateMaxHalfSalaryMonths : Nat := 36
def fccSingleGrantFullMaxMonths : Nat := 6
def fccSingleGrantOtherMaxMonths : Nat := 16

/-- Whole-service aggregate leave cap in terms of leave on half salary (para 5(1)):
`2 × fullMonths + halfMonths ≤ 36`. -/
def fccAggregateLeaveWithinCap (fullMonths halfMonths : Nat) : Bool :=
  decide (fccHalfSalaryEquiv fullMonths halfMonths ≤ fccAggregateMaxHalfSalaryMonths)

/-- Exact `1/24` aggregate full-salary leave cap (para 5(2)), tested via cross-multiplication
(`24 × ordinaryFullLeave ≤ actualService`) so vacation-shortfall leave is excluded and no
division rounding occurs. -/
def fccAggregateFullLeaveWithinCap (actualService ordinaryFullLeave : Nat) : Bool :=
  decide (24 * ordinaryFullLeave ≤ actualService)

def fccLeaveNotDueEncashmentExtraText : StatutoryText :=
  { act := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025 (P.O. 3 of 2025)"
    citation := "Paragraphs 6(b), 8, 9(1)–(3), 10"
    pdfFile := fccPdf
    pdfPage := 5
    verbatim := "(b) for a period not exceeding six months and not more than once during the whole period of his service as Judge, otherwise than on medical certificate. | 8. Encashment of leave.-A Judge who has, at the time of retirement, three hundred and sixty-five days leave on full salary to his credit, shall be paid with effect from the first day of July, 2012 twelve months salary in lieu of leave not availed of. | 9 Extraordinary leave.-(1) Leave in excess of any leave admissible under the foregoing provisions of this Order may be granted to a Judge for a period not exceeding six months and not more than once during the whole period of his service. | (2) No leave under sub-paragraph (1) shall be granted to a Judge so as to terminate with his retirement nor after he has tendered his resignation. | (3) No leave salary shall be payable to a Judge in respect of the period of leave granted under sub-paragraph (1). | 10. Combining leave with vacation.-A Judge may be permitted to combine vacation with leave of any kind if the leave is either at the commencement or at the end of vacation but not at both: Provided that no such permission shall be granted to a Judge if it becomes necessary thereby to appoint an acting Judge." }

def fccLeaveNotDueNonMedMaxMonths : Nat := 6
def fccLeaveNotDueNonMedMaxTimes : Nat := 1
def fccEncashmentMinFullLeaveDays : Nat := 365
def fccEncashmentSalaryMonths : Nat := 12
def fccExtraordinaryLeaveMaxMonths : Nat := 6
def fccExtraordinaryLeaveMaxTimes : Nat := 1

/-- Leave encashment payout in months of salary at retirement (para 8): 12 months if the
Judge has at least 365 days of full-salary leave to credit, else 0. Para 8 is silent about
a Judge with fewer than 365 days to credit; returning `0` (no pro-rata encashment) is a
modeling choice, not literal text. -/
def fccEncashmentMonthsPayable (fullLeaveCreditDays : Nat) : Nat :=
  if fccEncashmentMinFullLeaveDays ≤ fullLeaveCreditDays then fccEncashmentSalaryMonths else 0

/-- Lawfulness of a grant of extraordinary (unpaid) leave (para 9(1)–(2)). -/
def fccExtraordinaryLeavePermitted (months priorGrants : Nat)
    (terminatesWithRetirement afterResignation : Bool) : Bool :=
  decide (0 < months) &&
  decide (months ≤ fccExtraordinaryLeaveMaxMonths) &&
  decide (priorGrants < fccExtraordinaryLeaveMaxTimes) &&
  !terminatesWithRetirement && !afterResignation

/-- Combining leave with vacation (para 10 & proviso): strictly exclusive-or (at start OR
at end, NOT both), and never if it requires appointing an acting Judge. -/
def fccCombineLeaveWithVacationPermitted (atStart atEnd requiresActingJudge : Bool) : Bool :=
  (atStart != atEnd) && !requiresActingJudge

theorem fcc_leave_caps_and_encashment :
    fccAggregateLeaveWithinCap 18 0 = true ∧
    fccAggregateLeaveWithinCap 19 0 = false ∧
    fccAggregateLeaveWithinCap 10 16 = true ∧
    fccAggregateLeaveWithinCap 10 17 = false ∧
    fccAggregateFullLeaveWithinCap 240 10 = true ∧
    fccAggregateFullLeaveWithinCap 240 11 = false ∧
    fccEncashmentMonthsPayable 365 = 12 ∧
    fccEncashmentMonthsPayable 364 = 0 ∧
    fccExtraordinaryLeavePermitted 6 0 false false = true ∧
    fccExtraordinaryLeavePermitted 7 0 false false = false ∧
    fccExtraordinaryLeavePermitted 3 1 false false = false ∧
    fccExtraordinaryLeavePermitted 3 0 true false = false ∧
    fccExtraordinaryLeavePermitted 3 0 false true = false ∧
    fccCombineLeaveWithVacationPermitted true false false = true ∧
    fccCombineLeaveWithVacationPermitted false true false = true ∧
    fccCombineLeaveWithVacationPermitted true true false = false ∧
    fccCombineLeaveWithVacationPermitted true false true = false := by
  decide +kernel

def fccPensionEntitlementText : StatutoryText :=
  { act := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025 (P.O. 3 of 2025)"
    citation := "Paragraph 15"
    pdfFile := fccPdf
    pdfPage := 6
    verbatim := "15. Entitlement.-A Judge shall, on his retirement, resignation or removal, be paid a pension in accordance with the provisions of this Order if he has- | (a) attained the retiring age; or | (b) completed not less than ten years’ service as Judge or not less than seven years’ service for pension and before attaining the retiring age resigned or sought retirement; or | (c) completed not less than five years’ service as Judge or not less than three years’ service for pension and, before attaining the retiring age, resigned, his resignation having been medically certified to be necessitated by ill health or been removed for physical or mental incapacity or been allowed by the President for sufficient cause to retire." }

def fccVoluntaryMinJudgeYears : Nat := 10
def fccVoluntaryMinPensionYears : Nat := 7
def fccMedicalOrCauseMinJudgeYears : Nat := 5
def fccMedicalOrCauseMinPensionYears : Nat := 3

/-- Statutory pension eligibility across all three routes of para 15. -/
def fccPensionEntitled (attainedRetiringAge voluntaryResignOrRetire
    medicalIncapacityOrPresCause : Bool)
    (serviceAsJudgeYears serviceForPensionYears : Nat) : Bool :=
  attainedRetiringAge ||
  (voluntaryResignOrRetire &&
    (decide (fccVoluntaryMinJudgeYears ≤ serviceAsJudgeYears) ||
     decide (fccVoluntaryMinPensionYears ≤ serviceForPensionYears))) ||
  (medicalIncapacityOrPresCause &&
    (decide (fccMedicalOrCauseMinJudgeYears ≤ serviceAsJudgeYears) ||
     decide (fccMedicalOrCauseMinPensionYears ≤ serviceForPensionYears)))

theorem fccPensionEntitled_boundaries :
    fccPensionEntitled true false false 0 0 = true ∧
    fccPensionEntitled false true false 10 0 = true ∧
    fccPensionEntitled false true false 0 7 = true ∧
    fccPensionEntitled false true false 9 6 = false ∧
    fccPensionEntitled false false true 5 0 = true ∧
    fccPensionEntitled false false true 0 3 = true ∧
    fccPensionEntitled false false true 4 2 = false := by
  decide +kernel

def fccPayablePensionText : StatutoryText :=
  { act := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025 (P.O. 3 of 2025)"
    citation := "Paragraphs 16(1)–(2), 16A(1)"
    pdfFile := fccPdf
    pdfPage := 6
    verbatim := "16. Payable pension.-(1) Subject to sub-paragraph (2), the Chief Justice and a Judge on his retirement or resignation as provided in paragraph 15 shall be entitled to the minimum amount of pension equal to seventy-five per cent of the salary determined by the President from time to time payable to the Chief Justice, or as the case may be, a Judge plus five per cent of the said salary for each completed year of service either as the Chief Justice or as the Judge not exceeding the maximum amount of pension equal to ninety per cent of the said salary. | Explanation:-The expression “salary” means the salary referred to in paragraph 1 of Fifth Schedule to the Constitution of the Islamic Republic of Pakistan or such higher salary as the President may determine from time to time and shall include Superior Judicial Allowance but shall not include any other allowance or amount representing any privilege or facility. | 16A. Pension on re-employment etc.-(1) Where a Judge in receipt of a pension is appointed to a post in connection with affairs of the Federation or a Province or a body owned or controlled by any such Government or is holding any such post he shall draw the pay sanctioned for the post minus his gross pension." }

def fccMinPensionPercent : Nat := 75
def fccPensionIncrementPerYearPercent : Nat := 5
def fccMaxPensionPercent : Nat := 90

/-- Exact payable pension percentage under para 16(1): `min(90, 75 + 5 × completedYears)`. -/
def fccPensionPercent (completedYears : Nat) : Nat :=
  min fccMaxPensionPercent (fccMinPensionPercent + fccPensionIncrementPerYearPercent * completedYears)

/-- Exact pension numerator over 100 (no rupee truncation loss). -/
def fccPensionNumerator (salaryRs completedYears : Nat) : Nat :=
  salaryRs * fccPensionPercent completedYears

/-- Optimal pension under para 16(2) when a former High Court Chief Justice / Judge elects
between FCC pension and the High Court pension payable on the day of FCC appointment. -/
def fccElectedPension (fccPension hcPension : Nat) : Nat :=
  max fccPension hcPension

/-- Net post pay on government re-employment under para 16A(1): sanctioned pay minus gross
pension (truncated at 0 in `Nat` if gross pension exceeds sanctioned pay). -/
def fccReemploymentNetPay (sanctionedPay grossPension : Nat) : Nat :=
  sanctionedPay - grossPension

/-- **Universal pension range (para 16(1)):** for every `y`, the pension rate lies in
`[75%, 90%]`. -/
theorem fccPensionPercent_bounds (y : Nat) :
    75 ≤ fccPensionPercent y ∧ fccPensionPercent y ≤ 90 := by
  dsimp only [fccPensionPercent, fccMinPensionPercent, fccPensionIncrementPerYearPercent,
              fccMaxPensionPercent]
  refine ⟨?_, Statutes.z_min_le_left 90 (75 + 5 * y)⟩
  rw [Nat.min_def]
  by_cases h : 90 ≤ 75 + 5 * y
  · rw [if_pos h]; exact by decide +kernel
  · rw [if_neg h]; exact z_le_add_right 75 (5 * y)

/-- **Exact step table & 3-year saturation (para 16(1)):**
0 yrs → 75%, 1 yr → 80%, 2 yrs → 85%, and every `y ≥ 3` saturates identically at 90%! -/
theorem fccPensionPercent_step_table :
    fccPensionPercent 0 = 75 ∧
    fccPensionPercent 1 = 80 ∧
    fccPensionPercent 2 = 85 ∧
    fccPensionPercent 3 = 90 := by
  decide +kernel

theorem fccPensionPercent_saturates_at_3 {y : Nat} (hy : 3 ≤ y) :
    fccPensionPercent y = 90 := by
  dsimp only [fccPensionPercent, fccMinPensionPercent, fccPensionIncrementPerYearPercent,
              fccMaxPensionPercent]
  have hmul : 5 * 3 ≤ 5 * y := z_mul_le_mul_left 5 hy
  have h90 : 90 ≤ 75 + 5 * y := z_add_le_add_left hmul 75
  rw [Nat.min_def, if_pos h90]

/-- **Monotonicity of pension percentage in completed years.** -/
theorem fccPensionPercent_mono {y₁ y₂ : Nat} (h : y₁ ≤ y₂) :
    fccPensionPercent y₁ ≤ fccPensionPercent y₂ := by
  dsimp only [fccPensionPercent, fccMinPensionPercent, fccPensionIncrementPerYearPercent,
              fccMaxPensionPercent]
  have hsum : 75 + 5 * y₁ ≤ 75 + 5 * y₂ := z_add_le_add_left (z_mul_le_mul_left 5 h) 75
  rw [Nat.min_def, Nat.min_def]
  by_cases h1 : 90 ≤ 75 + 5 * y₁
  · have h2 : 90 ≤ 75 + 5 * y₂ := Nat.le_trans h1 hsum
    rw [if_pos h1, if_pos h2]; exact Nat.le_refl 90
  · rw [if_neg h1]
    by_cases h2 : 90 ≤ 75 + 5 * y₂
    · rw [if_pos h2]; exact Nat.le_of_lt (Nat.lt_of_not_ge h1)
    · rw [if_neg h2]; exact hsum

/-- **High Court pension election floor & re-employment no-double-dipping law (paras 16(2),
16A(1)):** the elected pension is never less than either option, and when `grossPension ≤
sanctionedPay`, net re-employment pay plus gross pension equals `sanctionedPay`. -/
theorem fcc_election_and_reemployment_offset (fccP hcP sanctionedPay grossPension : Nat)
    (hle : grossPension ≤ sanctionedPay) :
    fccP ≤ fccElectedPension fccP hcP ∧
    hcP ≤ fccElectedPension fccP hcP ∧
    fccReemploymentNetPay sanctionedPay grossPension + grossPension = sanctionedPay :=
  ⟨Statutes.z_le_max_left fccP hcP,
   Statutes.z_le_max_right fccP hcP,
   Statutes.z_sub_add_cancel hle⟩

def fccMedicalAndResidenceText : StatutoryText :=
  { act := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025 (P.O. 3 of 2025)"
    citation := "Paragraphs 19 proviso, 20(1)–(2)"
    pdfFile := fccPdf
    pdfPage := 7
    verbatim := "Provided that a Judge shall be entitled to be paid monthly, a Medical Allowance amounting to one hundred and fifty thousand rupees: | 20. Official residence.-(1) A Judge shall be entitled, without payment of rent, to the use of a residence throughout his term of office and for a period of one hundred and eighty days thereafter and no charge shall fall on him personally in respect of its maintenance. | (2) Where a Judge chooses to reside in a house not provided by Government he shall be entitled to be paid a monthly allowance of three hundred fifty thousand rupees and his residence shall also be, maintained at Government expense." }

def fccCarSjaTaxAndRetiredApsText : StatutoryText :=
  { act := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025 (P.O. 3 of 2025)"
    citation := "Paragraphs 21(1), 22, 24, 25(1)(a)"
    pdfFile := fccPdf
    pdfPage := 8
    verbatim := "21. Official car.-(1) A Judge shall be entitled to the use of official car(s), to be determined by the Chief Justice, maintained at Government expense, but shall have to bear the cost of petrol used in the car(s) during a month in excess of eight hundred litres. | 22. Superior judicial allowance.-A Judge shall be entitled to be paid monthly, a Superior Judicial Office Allowance amounting to one million and five hundred thousand rupees. | 24. Exemption from income-tax.-No income-tax shall be payable in respect of the allowance admissible to a Judge under paragraph 20 or paragraph 22 or the other benefits and perquisites to which a Judge is entitled under the said paragraph 20 or paragraph 21 or medical allowance admissible under paragraph 19. | Provided that the Chief Justice shall also be entitled to the services of an Assistant Private Secretary (BS-16): Provided further that his widow, shall not be entitled to the facility of Assistant Private Secretary;" }

def fccRetiredFacilitiesText : StatutoryText :=
  { act := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025 (P.O. 3 of 2025)"
    citation := "Paragraph 25(1)(b)–(e)"
    pdfFile := fccPdf
    pdfPage := 9
    verbatim := "(b) 3000 (three thousand) free local telephone calls per month; | (c) 2000 units of electricity as well as 25hm³ of Gas per month and free supply of water; and | (d) 400 liters of petrol per month. | (e) At the residence of retired Judge during his lifetime deployment of one security guard by concerned police round the clock so that after every eight hours a new security guard replaces the former guard: Provided that widow of the retired Judge shall not be entitled to such security facility under this clause." }

def fccMedicalAllowanceMonthlyRs : Nat := 150000
def fccOfficialResidencePostTermDays : Nat := 180
def fccPrivateResidenceAllowanceMonthlyRs : Nat := 350000
def fccServingPetrolFreeLitresMonthly : Nat := 800
def fccSuperiorJudicialAllowanceMonthlyRs : Nat := 1500000
def fccRetiredFreeLocalCallsMonthly : Nat := 3000
def fccRetiredFreeElectricityUnitsMonthly : Nat := 2000
def fccRetiredFreeGasHm3Monthly : Nat := 25
def fccRetiredFreePetrolLitresMonthly : Nat := 400
def fccRetiredGuardShiftHours : Nat := 8
def fccRetiredCjApsBps : Nat := 16

/-- Petrol litres per month whose cost a serving Judge must bear personally (para 21(1)). -/
def fccServingExcessPetrolLitres (usedLitres : Nat) : Nat :=
  usedLitres - fccServingPetrolFreeLitresMonthly

/-- Monthly tax-exempt cash allowances payable to a serving Judge (paras 19, 20(2), 22, 24). -/
def fccServingTaxFreeCashAllowancesMonthlyRs (residesInPrivateHouse : Bool) : Nat :=
  fccMedicalAllowanceMonthlyRs +
  fccSuperiorJudicialAllowanceMonthlyRs +
  (if residesInPrivateHouse then fccPrivateResidenceAllowanceMonthlyRs else 0)

/-- Widow exclusion checks under para 25(1)(a) 2nd proviso and para 25(1)(e) proviso. -/
def fccWidowEntitledToAps : Bool := false
def fccWidowEntitledToSecurityGuard : Bool := false

/-- **Serving vs retired allowance & privilege identities (paras 19–25):**
* Private-house tax-exempt monthly allowances total exactly Rs. 2,000,000 (official-house:
  Rs. 1,650,000).
* Retired Judge petrol (400 L) is exact half of serving Judge free petrol (800 L).
* 8-hour guard rotations require exactly 3 shifts per 24-hour day. -/
theorem fcc_privileges_identities :
    fccServingTaxFreeCashAllowancesMonthlyRs true = 2000000 ∧
    fccServingTaxFreeCashAllowancesMonthlyRs false = 1650000 ∧
    2 * fccRetiredFreePetrolLitresMonthly = fccServingPetrolFreeLitresMonthly ∧
    3 * fccRetiredGuardShiftHours = 24 ∧
    fccServingExcessPetrolLitres 800 = 0 ∧
    fccServingExcessPetrolLitres 950 = 150 ∧
    fccWidowEntitledToAps = false ∧
    fccWidowEntitledToSecurityGuard = false := by
  decide +kernel

def fccScheduleText : StatutoryText :=
  { act := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025 (P.O. 3 of 2025)"
    citation := "The Schedule (see paragraph 18)"
    pdfFile := fccPdf
    pdfPage := 9
    verbatim := "THE SCHEDULE (See paragraph 18) INJURY GRATUITIES AND PENSIONS | The Chief Justice or a Judge of the Federal Constitutional Court Rs. 37,500 Rs. 7,700 Rs. 5,000 | FAMILY GRATUITIES AND PENSIONS A-WIDOWS | The Chief Justice or a Judge of the Federal Constitutional Court. Rs. 20,600 Rs.8,000 | B-CHILDREN If child is motherless : Rs. 1,300 If child is not motherless : Rs. 600" }

def fccInjuryGratuityRs : Nat := 37500
def fccInjuryHigherAnnualPensionRs : Nat := 7700
def fccInjuryLowerAnnualPensionRs : Nat := 5000
def fccWidowGratuityRs : Nat := 20600
def fccWidowAnnualPensionRs : Nat := 8000

/-- Extraordinary annual child pension under the Schedule (B-Children). -/
def fccChildAnnualPensionRs (motherless : Bool) : Nat :=
  if motherless then 1300 else 600

/-- **Schedule ordering:** lower injury pension (Rs. 5,000) < higher injury pension
(Rs. 7,700) < widow annual pension (Rs. 8,000); motherless child rate (Rs. 1,300) is
strictly more than double the non-motherless child rate (Rs. 600). -/
theorem fcc_schedule_ordering :
    fccInjuryLowerAnnualPensionRs < fccInjuryHigherAnnualPensionRs ∧
    fccInjuryHigherAnnualPensionRs < fccWidowAnnualPensionRs ∧
    2 * fccChildAnnualPensionRs false < fccChildAnnualPensionRs true := by
  decide +kernel

/-! ## 6. Transgender Persons (Protection of Rights) Act, 2018 (Act No. XIII of 2018)

Verified against the official PDF (`18th May, 2018`; cover heading prints `"Protection and
Rights"` while s. 1(1) short title enacts `"Protection of Rights"`). Note that while s. 5
prohibits harassment, s. 17 prescribes a specific criminal penalty only for employing,
compelling, or using a transgender person for begging; other denials of rights are enforced
through s. 18 (Federal Ombudsman, NCSW, NCHR, PPC, CrPC, CPC).

**Status of the text.** This section formalizes the enacted 2018 text as printed in the
official Pakistan Code PDF. In May 2023 the Federal Shariat Court held several provisions of
the Act (including provisions on self-perceived gender identity and inheritance modelled
here) repugnant to the Injunctions of Islam; appeals against that judgment are pending
before the Shariat Appellate Bench of the Supreme Court. Nothing here asserts the current
operative status of any provision.

Inheritance has two layers: s. 7(2) fixes the share `"as per the gender declared on CNIC"`,
and s. 7(3) then lists the specific share rules modelled by `tpInheritanceShareDouble`. -/

def tpRegistrationAgeText : StatutoryText :=
  { act := "Transgender Persons (Protection of Rights) Act, 2018 (XIII of 2018)"
    citation := "Section 3(3)"
    pdfFile := tpPdf
    pdfPage := 4
    verbatim := "(3) Every transgender person, being the citizen of Pakistan, who has attained the age of eighteen years shall have the right to get himself or herself registered according to self-perceived gender identity with NADRA on the CNIC, CRC, driving licence and passport in accordance with the provisions of the NADRA Ordinance, 2000 (Vlll of 2000) or any other relevant laws." }

def tpSelfPerceivedRegistrationMinAge : Nat := 18

/-- Right to register self-perceived gender identity with NADRA (s. 3(3)): citizen of
Pakistan who has attained age 18. -/
def tpCanRegisterSelfPerceived (isCitizen : Bool) (age : Nat) : Bool :=
  isCitizen && decide (tpSelfPerceivedRegistrationMinAge ≤ age)

theorem tpRegistration_boundaries :
    tpCanRegisterSelfPerceived true 18 = true ∧
    tpCanRegisterSelfPerceived true 17 = false ∧
    tpCanRegisterSelfPerceived false 18 = false := by
  decide +kernel

def tpInheritanceText : StatutoryText :=
  { act := "Transgender Persons (Protection of Rights) Act, 2018 (XIII of 2018)"
    citation := "Section 7(2)–(3)"
    pdfFile := tpPdf
    pdfPage := 6
    verbatim := "(2) The share of transgender persons shall be determined as per the gender declared on CNIC in accordance with the law of inheritance in Pakistan. | (3) The share of inheritance for transgender persons will be as follows:- | (i) for transgender male, the share of inheritance will be that of man; | (ii) for transgender female, the share of inheritance will be that of woman; | (iii) for person who has both male and female or ambiguous characteristics, such as their state is difficult to determine upon birth, following shall apply:- | (a) upon reaching the age of eighteen years, if the person's self-perceived gender identity is transgender male the share of inheritance will be that of man; | (b) upon reaching the age of eighteen years, if the person's self-perceived gender identity is transgender female, the share of inheritance will be that of woman; | (c) upon reaching the age of eighteen years, if the person's self-perceived gender identity is neither transgender man nor transgender woman, the share of inheritance will be an average of two separate distributions for a man and a woman; and | (d) below the age of eighteen years, the gender as determined by medical officer on the basis of predominant male or female features." }

/-- Self-perceived gender identity option for an adult with ambiguous characteristics
(s. 7(3)(iii)(a)–(c)). -/
inductive TpSelfIdentity where
  | transMale
  | transFemale
  | neither
  deriving DecidableEq, Repr

/-- Inheritance classification under s. 7(3). -/
inductive TpInheritanceProfile where
  | transMale
  | transFemale
  | ambiguous (age : Nat) (selfId : TpSelfIdentity) (medicalPredominantMale : Bool)
  deriving DecidableEq, Repr

/-- **Exact inheritance share doubled** (exact numerator over denominator 2, avoiding
integer division truncation on odd `manShare + womanShare`) under s. 7(3). -/
def tpInheritanceShareDouble (p : TpInheritanceProfile) (manShare womanShare : Nat) : Nat :=
  match p with
  | .transMale => 2 * manShare
  | .transFemale => 2 * womanShare
  | .ambiguous age selfId medMale =>
      if tpSelfPerceivedRegistrationMinAge ≤ age then
        match selfId with
        | .transMale => 2 * manShare
        | .transFemale => 2 * womanShare
        | .neither => manShare + womanShare
      else
        if medMale then 2 * manShare else 2 * womanShare

/-- **Adult ambiguous-neither average lies between woman's and man's shares (s. 7(3)(iii)(c)):**
for any `womanShare ≤ manShare` and `18 ≤ age`, the doubled share lies in
`[2 * womanShare, 2 * manShare]`. -/
theorem tpInheritance_average_between {age manShare womanShare : Nat} (med : Bool)
    (hage : 18 ≤ age) (hwm : womanShare ≤ manShare) :
    2 * womanShare ≤
      tpInheritanceShareDouble (.ambiguous age .neither med) manShare womanShare ∧
    tpInheritanceShareDouble (.ambiguous age .neither med) manShare womanShare ≤
      2 * manShare := by
  dsimp only [tpInheritanceShareDouble, tpSelfPerceivedRegistrationMinAge]
  rw [if_pos hage, z_two_mul womanShare, z_two_mul manShare]
  exact ⟨Nat.add_le_add_right hwm womanShare, z_add_le_add_left hwm manShare⟩

/-- **Standard 2:1 ratio exact average:** when `manShare = 2 * womanShare` and `18 ≤ age`,
an adult ambiguous-neither heir takes exactly `3/2` of the woman's share (doubled share =
`3 * womanShare`). -/
theorem tpInheritance_two_to_one_exact {age womanShare : Nat} (med : Bool) (hage : 18 ≤ age) :
    tpInheritanceShareDouble (.ambiguous age .neither med) (2 * womanShare) womanShare =
      3 * womanShare := by
  dsimp only [tpInheritanceShareDouble, tpSelfPerceivedRegistrationMinAge]
  rw [if_pos hage, Nat.succ_mul 2 womanShare]

/-- **Under-18 ambiguous heirs depend strictly on medical-officer determination** and not
on `selfId` (s. 7(3)(iii)(d)). -/
theorem tpInheritance_minor_independent_of_self {age manShare womanShare : Nat}
    (s₁ s₂ : TpSelfIdentity) (med : Bool) (hlt : age < 18) :
    tpInheritanceShareDouble (.ambiguous age s₁ med) manShare womanShare =
    tpInheritanceShareDouble (.ambiguous age s₂ med) manShare womanShare := by
  dsimp only [tpInheritanceShareDouble, tpSelfPerceivedRegistrationMinAge]
  rw [if_neg (Nat.not_le_of_gt hlt), if_neg (Nat.not_le_of_gt hlt)]

def tpBeggingAndSunsetText : StatutoryText :=
  { act := "Transgender Persons (Protection of Rights) Act, 2018 (XIII of 2018)"
    citation := "Sections 17(1), 21 proviso"
    pdfFile := tpPdf
    pdfPage := 9
    verbatim := "17. Offences and penalties. ⸻ (1) Whoever employs, compels or uses any transgender person for begging shall be punishable with imprisonment which may extend to six months or with fine which may extend to fifty thousand rupees or with both. | Provided that no such order shall be made after the expiry of the period of two years from the date of commencement of this Act." }

def tpForcedBeggingMaxMonths : Nat := 6
def tpForcedBeggingMaxFineRs : Nat := 50000
def tpRemovalOfDifficultiesYears : Nat := 2

def tpForcedBeggingBand : SentenceBand :=
  { minMonths := 0
    maxMonths := some tpForcedBeggingMaxMonths
    minFineRs := 0
    maxFineRs := some tpForcedBeggingMaxFineRs
    mode      := .eitherOrBoth }

theorem tpForcedBegging_boundaries :
    sentenceLawful tpForcedBeggingBand 6 0 = true ∧
    sentenceLawful tpForcedBeggingBand 7 0 = false ∧
    sentenceLawful tpForcedBeggingBand 0 50000 = true ∧
    sentenceLawful tpForcedBeggingBand 0 50001 = false ∧
    sentenceLawful tpForcedBeggingBand 6 50000 = true ∧
    sentenceLawful tpForcedBeggingBand 0 0 = false := by
  decide +kernel

/-! ## 7. Hajj and Umrah (Regulation) Act, 2024 (Act No. XVII of 2024)

Verified against the official PDF (`29th August, 2024`). Licensing validity durations and
security-deposit figures are delegated to rules/policy (ss. 5, 7, 10, 12); the Act itself
fixes the Policy Committee, Complaint Disposal Committee, Appellate Committee compositions
and BPS floors, the `< 5%` minor-penalty quota threshold, and the two-tier 30/60/30-day
appeal clocks. -/

def huPolicyCommitteeText : StatutoryText :=
  { act := "Hajj and Umrah (Regulation) Act, 2024 (XVII of 2024)"
    citation := "Section 3(2)"
    pdfFile := huPdf
    pdfPage := 5
    verbatim := "(2) The Hajj policy and plan under sub-section (1) shall be prepared by a policy committee headed by the secretary of the division concerned and shall consist of nine members to be appointed by the Federal Government for a term of three years, in the prescribed manner." }

def huPolicyCommitteeMembers : Nat := 9
def huPolicyCommitteeTermYears : Nat := 3

def huCommitteesText : StatutoryText :=
  { act := "Hajj and Umrah (Regulation) Act, 2024 (XVII of 2024)"
    citation := "Sections 14(1), 15"
    pdfFile := huPdf
    pdfPage := 6
    verbatim := "14. Composition and powers of complaint disposal committees.-(1) There shall be a four-members CDC chaired by an officer not below the rank of BPS-20 or equivalent for disposal of all complaints pertaining to violation of agreements during performance of Hajj or Umrah resulting in hardship to the pilgrims. | 15. Appellate committees.-There shall be three-members appellate committees chaired by an officer not below the rank of BPS-21 or equivalent to hear and dispose of appeals against decision of CDCs." }

def huCdcMembers : Nat := 4
def huCdcChairMinBps : Nat := 20
def huAppellateMembers : Nat := 3
def huAppellateChairMinBps : Nat := 21

/-- **Institutional hierarchy:** the Appellate Committee is smaller than the CDC (3 < 4)
but chaired by a strictly higher rank (BPS-21 > BPS-20). -/
theorem hu_committee_hierarchy :
    huAppellateMembers < huCdcMembers ∧ huCdcChairMinBps < huAppellateChairMinBps := by
  decide +kernel

def huPenaltyText : StatutoryText :=
  { act := "Hajj and Umrah (Regulation) Act, 2024 (XVII of 2024)"
    citation := "Section 16(2)–(4)"
    pdfFile := huPdf
    pdfPage := 7
    verbatim := "(2) The major penalty shall include permanent or temporary blacklisting of HGO or UGOs, suspension, cancelation or rescinding of licence for specific period, reduction of Hajj quota for a period decided by CDC, in case of HGOs or forfeiture of performance guarantee. | (3) The minor penalty shall include reduction of less than five percent quota in case of HGO for a period as may be decided by CDC, fine proportionate to violation or warning on account of violation of clauses of agreement. | (4) The CDC shall have authority to pass order for the compensation to the aggrieved pilgrims or intending pilgrim to the extent of the claims that happens to be proved." }

/-- Threshold in basis points (5% = 500 bps) for minor-penalty Hajj quota reduction
(s. 16(3): strictly `"less than five percent"`). -/
def huMinorQuotaReductionStrictCapBps : Nat := 500

def huIsMinorQuotaReduction (reductionBps : Nat) : Bool :=
  decide (0 < reductionBps) && decide (reductionBps < huMinorQuotaReductionStrictCapBps)

/-- CDC compensation order authority (s. 16(4)): limited to the extent of proved claims. -/
def huCompensationWithinProvedClaim (orderedCompensationRs provedClaimRs : Nat) : Bool :=
  decide (orderedCompensationRs ≤ provedClaimRs)

def huAppealText : StatutoryText :=
  { act := "Hajj and Umrah (Regulation) Act, 2024 (XVII of 2024)"
    citation := "Section 17(1)–(2)"
    pdfFile := huPdf
    pdfPage := 7
    verbatim := "17. Appeal.-(1) Any person or party aggrieved by any order or decision of the CDCs, may within thirty days of the receipt of such decision or order, prefer an appeal to the appellate committee. The appellate committee shall, after hearing all concerned, decide the appeal within thirty days from the date of its filing, extendable for not more than thirty days, with prior approval of competent authority. | (2) Any person aggrieved by an order or decision of the appellate committee, may within thirty days of the receipt of such decision or order, prefer appeal to the court of district judge of appropriate jurisdiction." }

def huCdcAppealFilingDays : Nat := 30
def huAppellateDecisionBaseDays : Nat := 30
def huAppellateDecisionMaxExtDays : Nat := 30
def huAppellateDecisionMaxTotalDays : Nat :=
  huAppellateDecisionBaseDays + huAppellateDecisionMaxExtDays
def huDistrictJudgeAppealFilingDays : Nat := 30

def huCdcAppealTimely (cdcReceiptDay filingDay : Nat) : Bool :=
  withinWindow cdcReceiptDay filingDay huCdcAppealFilingDays

/-- Appellate Committee decision timeliness (s. 17(1)): 30 days from filing, extendable by
at most 30 more days (= 60 days total) only with prior approval of the competent authority. -/
def huAppellateDecisionTimely (filingDay decisionDay : Nat)
    (priorApprovalGranted : Bool) : Bool :=
  withinWindow filingDay decisionDay
    (if priorApprovalGranted then huAppellateDecisionMaxTotalDays
     else huAppellateDecisionBaseDays)

def huDistrictJudgeAppealTimely (acReceiptDay djFilingDay : Nat) : Bool :=
  withinWindow acReceiptDay djFilingDay huDistrictJudgeAppealFilingDays

/-- **Hajj & Umrah quota boundary & appeal clocks (ss. 16–17):** 4.99% (499 bps) is a minor
penalty, 5.00% (500 bps) is not; Appellate Committee decision caps at 30 days without prior
approval and 60 days with prior approval. -/
theorem hu_quota_and_appeal_rules (d : Nat) :
    huIsMinorQuotaReduction 499 = true ∧
    huIsMinorQuotaReduction 500 = false ∧
    huCdcAppealTimely d (d + 30) = true ∧
    huCdcAppealTimely d (d + 31) = false ∧
    huAppellateDecisionTimely d (d + 30) false = true ∧
    huAppellateDecisionTimely d (d + 31) false = false ∧
    huAppellateDecisionTimely d (d + 60) true = true ∧
    huAppellateDecisionTimely d (d + 61) true = false ∧
    huDistrictJudgeAppealTimely d (d + 30) = true ∧
    huDistrictJudgeAppealTimely d (d + 31) = false :=
  ⟨by decide +kernel, by decide +kernel,
   (withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2,
   (withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2,
   (withinWindow_boundary d 60).1, (withinWindow_boundary d 60).2,
   (withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2⟩

/-- **Combined maximum two-tier appeal chain (s. 17(1)–(2)):** when each stage's receipt
coincides with the prior decision, the full statutory path from CDC order receipt to
District Judge appeal filing takes at most `30 + 60 + 30 = 120` days. -/
theorem hu_full_appeal_chain_bound {cdcDay acFileDay acDecideDay djFileDay : Nat}
    (ext : Bool)
    (h1 : huCdcAppealTimely cdcDay acFileDay = true)
    (h2 : huAppellateDecisionTimely acFileDay acDecideDay ext = true)
    (h3 : huDistrictJudgeAppealTimely acDecideDay djFileDay = true) :
    withinWindow cdcDay djFileDay 120 = true := by
  have h1l : cdcDay ≤ acFileDay := of_decide_eq_true (z_and_left h1)
  have h1u : acFileDay ≤ cdcDay + 30 := of_decide_eq_true (z_and_right h1)
  have h2l : acFileDay ≤ acDecideDay := of_decide_eq_true (z_and_left h2)
  have h2u : acDecideDay ≤ acFileDay + 60 := by
    have hraw := of_decide_eq_true (z_and_right h2)
    cases ext
    · exact Nat.le_trans hraw (z_add_le_add_left (by decide +kernel : 30 ≤ 60) acFileDay)
    · exact hraw
  have h3l : acDecideDay ≤ djFileDay := of_decide_eq_true (z_and_left h3)
  have h3u : djFileDay ≤ acDecideDay + 30 := of_decide_eq_true (z_and_right h3)
  have hlow : cdcDay ≤ djFileDay := Nat.le_trans h1l (Nat.le_trans h2l h3l)
  have hhigh : djFileDay ≤ cdcDay + 120 :=
    Nat.le_trans h3u
      (Nat.add_le_add_right
        (Nat.le_trans h2u (Nat.add_le_add_right h1u 60)) 30)
  exact z_and_intro (decide_eq_true hlow) (decide_eq_true hhigh)

/-! ## 8. Apostille Act, 2024 (Act No. XXI of 2024)

Verified against the official PDF (`6th September, 2024`). The Act gives the 1961 Hague
Apostille Convention force of law in Pakistan (s. 3(1), Schedule No. I) and creates no
criminal penalties or domestic verification turnaround clocks; the statutory rules and clocks
govern Convention-State reciprocity, certification scope, public-document eligibility,
domestic non-recognition, register verification fields, and Hague Convention entry/renewal
deadlines. -/

def apoConventionStateText : StatutoryText :=
  { act := "Apostille Act, 2024 (XXI of 2024)"
    citation := "Section 2(1)(a), (d)"
    pdfFile := apoPdf
    pdfPage := 2
    verbatim := "(a) “certification” means certification that authenticates the origin of the documents and not the contents; | (d) ”Convention State” means a state party to the Convention other than Pakistan, but does not include.- | (i) any state party that objected to Pakistan's accession to the Convention; and | (ii) any state party whose accession to the Convention Pakistan objected to; and" }

/-- Origin-only certification rule (s. 2(1)(a) & Schedule I Art. 5(2) & Schedule II). -/
def apoCertifiesOrigin : Bool := true
def apoCertifiesContent : Bool := false

/-- Bilateral non-objection `"Convention State"` predicate (s. 2(1)(d)). -/
def apoIsConventionState (isParty isPakistan stateObjectedToPk pkObjectedToState : Bool) : Bool :=
  isParty && !isPakistan && !stateObjectedToPk && !pkObjectedToState

theorem apoConventionState_bilateral_veto :
    apoIsConventionState true false false false = true ∧
    apoIsConventionState true true false false = false ∧
    apoIsConventionState true false true false = false ∧
    apoIsConventionState true false false true = false ∧
    apoCertifiesOrigin = true ∧
    apoCertifiesContent = false := by
  decide +kernel

def apoNonRecognitionText : StatutoryText :=
  { act := "Apostille Act, 2024 (XXI of 2024)"
    citation := "Section 5"
    pdfFile := apoPdf
    pdfPage := 3
    verbatim := "5. Power not to recognize certain documents in Pakistan.-The application of those foreign documents shall be in-effective, which fall within the ambit of Apostille Convention but are against the glory of Islam and national interests, sovereignty and integrity of Pakistan." }

def apoDocumentScopeText : StatutoryText :=
  { act := "Apostille Act, 2024 (XXI of 2024)"
    citation := "Schedule No. I, Article 1(2)–(3)"
    pdfFile := apoPdf
    pdfPage := 4
    verbatim := "2. For the purposes of the present Convention, the following are deemed to be public documents: | (a) documents emanating from an authority or an official connected with the courts or tribunals of the State, including those emanating from a public prosecutor, a clerk of a court or a process-server(“huissier de justice”); | (b) administrative documents; | (c) notarial acts; | (d) official certificates which are placed on documents signed by persons in their private capacity | 3. However, the present Convention shall not apply: | (a) to documents executed by diplomatic or consular agents; | (b) to administrative documents dealing directly with commercial or customs operations." }

inductive ApoDocumentKind where
  | courtOrTribunal
  | administrativeGeneral
  | notarialAct
  | officialCertificateOnPrivate
  | diplomaticOrConsular
  | administrativeCommercialOrCustoms
  deriving DecidableEq, Repr

/-- Whether a document falls within Article 1 of the Hague Apostille Convention. -/
def apoConventionApplies : ApoDocumentKind → Bool
  | .courtOrTribunal
  | .administrativeGeneral
  | .notarialAct
  | .officialCertificateOnPrivate => true
  | .diplomaticOrConsular
  | .administrativeCommercialOrCustoms => false

/-- Whether a document is both within the Hague Apostille Convention (Schedule I, Art. 1)
and not barred by the s. 5 domestic override, i.e. whether the Act's apostille regime
covers it and gives it effect. A `false` result for diplomatic/consular or commercial/
customs documents means only that Art. 1(3) puts them **outside the Convention** (so the
Act's apostille route does not apply); it does NOT mean such documents are ineffective in
Pakistan generally — they remain subject to ordinary legalisation and other law. Only the
s. 5 bar makes in-scope documents `"in-effective"`. -/
def apoCoveredAndEffectiveUnderAct (kind : ApoDocumentKind)
    (againstIslamOrNationalInterest : Bool) : Bool :=
  apoConventionApplies kind && !againstIslamOrNationalInterest

theorem apoDocumentScope_rules (k : ApoDocumentKind) :
    apoCoveredAndEffectiveUnderAct .notarialAct false = true ∧
    apoCoveredAndEffectiveUnderAct .diplomaticOrConsular false = false ∧
    apoCoveredAndEffectiveUnderAct .administrativeCommercialOrCustoms false = false ∧
    apoCoveredAndEffectiveUnderAct k true = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  dsimp only [apoCoveredAndEffectiveUnderAct]
  exact z_and_false_right _

def apoRegisterText : StatutoryText :=
  { act := "Apostille Act, 2024 (XXI of 2024)"
    citation := "Schedule No. I, Articles 5(3), 7(1)–(2)"
    pdfFile := apoPdf
    pdfPage := 5
    verbatim := "3. The signature, seal and stamp on, the certificate are exempt from all certification. | 1. Each of the authorities designated in accordance with Article 6 shall keep a register or card index in which it shall record the certificates issued, specifying: | (a) The number and date of the certificate, | (b) the name of the person signing the public document and the capacity in which he has acted, or in the case of un-signed documents, the name of the authority which has affixed the seal or stamp. | 2. At the request of any interested person, the authority which has issued the certificate shall verify whether the particulars in the certificate correspond with those in the register or card index." }

/-- No chain-legalisation rule (Schedule I Art. 5(3)): signature, seal, and stamp on the
apostille certificate itself are exempt from all further certification. -/
def apoCertificateRequiresFurtherCertification : Bool := false

/-- Mandatory register particulars required by Schedule I Art. 7(1) (signed vs unsigned
public document branches). -/
def apoRegisterEntryComplete (hasNumber hasDate isSigned
    hasSignatoryName hasSignatoryCapacity hasSealingAuthority : Bool) : Bool :=
  hasNumber && hasDate &&
  (if isSigned then hasSignatoryName && hasSignatoryCapacity else hasSealingAuthority)

theorem apoRegisterEntry_branches :
    apoRegisterEntryComplete true true true true true false = true ∧
    apoRegisterEntryComplete true true true true false true = false ∧
    apoRegisterEntryComplete true true false false false true = true ∧
    apoRegisterEntryComplete true true false true true false = false := by
  decide +kernel

def apoEntryAndAccessionClocksText : StatutoryText :=
  { act := "Apostille Act, 2024 (XXI of 2024)"
    citation := "Schedule No. I, Articles 11–12"
    pdfFile := apoPdf
    pdfPage := 6
    verbatim := "1. The present Convention shall enter into force on the sixtieth day after the deposit of the third instrument of ratification referred to in the second paragraph of Article 10. | 2. The Convention shall enter into force for each signatory State which ratifies subsequently on the sixtieth day after the deposit of its instrument of ratification. | 2. Such accession shall have effect only as regards the relations between the acceding State and those Contracting States which have not raised an objection to its accession in the six months after the receipt of the notification referred to in sub-paragraph (d) of Article 15. | 3. The Convention shall enter into force as between the acceding State have raised no objection period to its accession on the sixtieth day after the expiry of the period of six months mentioned in the preceding paragraph." }

def apoRenewalDenunciationText : StatutoryText :=
  { act := "Apostille Act, 2024 (XXI of 2024)"
    citation := "Schedule No. I, Article 14(1)–(3)"
    pdfFile := apoPdf
    pdfPage := 7
    verbatim := "1. The present Convention shall remain in force for five years from the date of its entry into force in accordance with the first paragraph of Article-11 even for States which have ratified it or acceded to it subsequently. | 2. If there has been no denunciation, the Convention shall be renewed tacitly every five years. | 3. Any denunciation shall be notified to the Ministry of Foreign Affairs of the Netherlands at least six months before the end of the five year period." }

def apoMinRatifications : Nat := 3
def apoEntryIntoForceDays : Nat := 60
def apoAccessionObjectionMonths : Nat := 6
def apoRenewalPeriodYears : Nat := 5
def apoRenewalPeriodMonths : Nat := apoRenewalPeriodYears * 12
def apoDenunciationMinNoticeMonths : Nat := 6

/-- Timely denunciation notice under Art. 14(3): at least 6 months before the end of the
current 5-year (60-month) cycle. -/
def apoDenunciationTimely (noticeMonth cycleEndMonth : Nat) : Bool :=
  beforeDeadline noticeMonth cycleEndMonth apoDenunciationMinNoticeMonths

theorem apo_treaty_clocks :
    apoMinRatifications = 3 ∧
    apoEntryIntoForceDays = 60 ∧
    apoAccessionObjectionMonths = 6 ∧
    apoRenewalPeriodMonths = 60 ∧
    apoDenunciationTimely 54 apoRenewalPeriodMonths = true ∧
    apoDenunciationTimely 55 apoRenewalPeriodMonths = false := by
  decide +kernel

/-! ## 9. Lawyers Welfare and Protection Act, 2023 (Act No. XII of 2023)

Verified against the official PDF (`31st March, 2023`). Note the crucial statutory carve-out
in s. 3(1) excluding s. 2(1)(a)(ii) (harm, injury, hurt, or danger to life — governed by
general penal law rather than capped at 3 years), and the deeming rule in s. 9(b) bringing
unlawful arrest/detention/investigation of an advocate for privileged material inside s. 2. -/

def lwViolenceDefinitionText : StatutoryText :=
  { act := "Lawyers Welfare and Protection Act, 2023 (XII of 2023)"
    citation := "Section 2(1)(a)(i)–(vi)"
    pdfFile := lwPdf
    pdfPage := 3
    verbatim := "(a) “act of violence” means any act committed by any person against an advocate with the intent to prejudice, affect or derail the process of impartial, fair and fearless conduct of cases before any court, tribunal or authority by which such advocate is engaged and shall include the following:⸻ | (i) harassment, coercion, assault, criminal force or threat impacting the living or working conditions of such advocate and preventing him from discharging his duties; | (ii) harm, injury, hurt either grievous or simple, or danger to the life of such advocate, either within the premises of the courts or otherwise; | (iii) coercion by whatsoever means, by any person or authority to reveal or part with privileged communication or material which an advocate is bound to hold in confidence under the law; | (iv) coercion by whatsoever means of an advocate not to represent or to withdraw his Vakalatnama or appearance to act, plead or appear on behalf of a client before any court, tribunal or authority; | (v) loss or damage to any property or documents or material which such advocate is bound to hold under the law; or | (vi) usage of derogatory language during the course of the judicial and quasi-judicial proceedings." }

def lwOffenceBandsText : StatutoryText :=
  { act := "Lawyers Welfare and Protection Act, 2023 (XII of 2023)"
    citation := "Section 3(1)–(3)"
    pdfFile := lwPdf
    pdfPage := 4
    verbatim := "3. Offences and Punishments.__ (1) Whoever commits or abets the commission of act of violence, except any act of violence covered by sub-clause (ii) of clause (a) of sub-section (1) of section 2, against an advocate shall be punishable with imprisonment for a term which may extend to three years or fine which may extend to hundred thousand rupees or with both. | (2) Whoever, having already been convicted of an offence under this Act is convicted for the second time for any subsequent offence under this Act, shall be punished with imprisonment for a term which shall not be less than one year but which may extend to five years or fine which may extend to two hundred thousand rupees or with both. | (3) Notwithstanding anything contained in the Code or any other law for the time being in force, every offence committed under this Act shall be non-bailable, compoundable with permission of the Court and deemed to be a cognizable offence" }

def lwPrivilegedDeemingText : StatutoryText :=
  { act := "Lawyers Welfare and Protection Act, 2023 (XII of 2023)"
    citation := "Section 9(a)–(b)"
    pdfFile := lwPdf
    pdfPage := 5
    verbatim := "(a) no person, public servant or any authority shall have the power to arrest, detain, investigate any advocate under any law for the time being in force to obtain any document, material or any information from such advocate pertaining to his professional duties; and | (b) the violation of the clause (a) shall be deemed as act of violence within the meaning of section 2." }

/-- Acts of violence listed in s. 2(1)(a)(i)–(vi) plus s. 9(b) deemed act of violence. -/
inductive LwViolenceAct where
  | harassmentCoercionAssaultThreat   -- s. 2(1)(a)(i)
  | harmInjuryHurtOrDangerToLife      -- s. 2(1)(a)(ii) — CARVED OUT of s. 3(1)!
  | coercionForPrivilegedMaterial     -- s. 2(1)(a)(iii)
  | coercionToWithdrawVakalatnama     -- s. 2(1)(a)(iv)
  | propertyOrDocumentDamage          -- s. 2(1)(a)(v)
  | derogatoryLanguageInProceedings   -- s. 2(1)(a)(vi)
  | arrestOrInvestigationForPrivilege -- s. 9(a)–(b) deemed act of violence
  deriving DecidableEq, Repr

/-- Whether s. 3(1) applies to `act`: true for all acts EXCEPT s. 2(1)(a)(ii). -/
def lwSection3Sub1Applies : LwViolenceAct → Bool
  | .harmInjuryHurtOrDangerToLife => false
  | _ => true

/-- Whether conduct is an `"act of violence"`. The s. 2(1)(a) heads (i)–(vi) qualify only
when committed `"with the intent to prejudice, affect or derail the process of impartial,
fair and fearless conduct of cases"` (`intentToPrejudiceConduct`); a s. 9(a) violation is
deemed an act of violence by s. 9(b) without that intent element. -/
def lwIsActOfViolence (act : LwViolenceAct) (intentToPrejudiceConduct : Bool) : Bool :=
  match act with
  | .arrestOrInvestigationForPrivilege => true
  | _ => intentToPrejudiceConduct

/-- **Intent element (s. 2(1)(a)) vs s. 9(b) deeming.** -/
theorem lw_act_of_violence_intent :
    lwIsActOfViolence .harassmentCoercionAssaultThreat false = false ∧
    lwIsActOfViolence .harassmentCoercionAssaultThreat true = true ∧
    lwIsActOfViolence .derogatoryLanguageInProceedings false = false ∧
    lwIsActOfViolence .arrestOrInvestigationForPrivilege false = true := by
  decide +kernel

def lwFirstOffenceMaxMonths : Nat := 36
def lwFirstOffenceMaxFineRs : Nat := 100000
def lwSubsequentMinMonths : Nat := 12
def lwSubsequentMaxMonths : Nat := 60
def lwSubsequentMaxFineRs : Nat := 200000

def lwFirstOffenceBand : SentenceBand :=
  { minMonths := 0
    maxMonths := some lwFirstOffenceMaxMonths
    minFineRs := 0
    maxFineRs := some lwFirstOffenceMaxFineRs
    mode      := .eitherOrBoth }

/-- Second/subsequent conviction band (s. 3(2)): imprisonment 1–5 years (12–60 months) OR
fine up to Rs. 200,000 OR both. Because s. 3(2) uses `"or fine ... or with both"`, a
fine-only sentence remains admissible, whereas any imprisonment term must be ≥ 12 months. -/
def lwSubsequentOffenceBand : SentenceBand :=
  { minMonths := lwSubsequentMinMonths
    maxMonths := some lwSubsequentMaxMonths
    minFineRs := 0
    maxFineRs := some lwSubsequentMaxFineRs
    mode      := .eitherOrBoth }

def lwIsNonBailable : Bool := true
def lwIsCompoundableWithCourtPermission : Bool := true
def lwIsCognizable : Bool := true

/-- **Lawyers Welfare sentencing & carve-out theorems (ss. 3, 9):**
* s. 2(1)(a)(ii) is carved out of s. 3(1); s. 9(a) privilege violation is deemed in.
* Subsequent fine ceiling doubles the first-offence ceiling (`200,000 = 2 × 100,000`).
* A 6-month prison sentence is lawful on a first offence (s. 3(1)) but illegal on a second
  offence (s. 3(2)) due to the 1-year minimum imprisonment floor. -/
theorem lw_sentencing_rules :
    lwSection3Sub1Applies .harmInjuryHurtOrDangerToLife = false ∧
    lwSection3Sub1Applies .arrestOrInvestigationForPrivilege = true ∧
    lwSubsequentMaxFineRs = 2 * lwFirstOffenceMaxFineRs ∧
    sentenceLawful lwFirstOffenceBand 6 0 = true ∧
    sentenceLawful lwSubsequentOffenceBand 6 0 = false ∧
    sentenceLawful lwSubsequentOffenceBand 12 0 = true ∧
    sentenceLawful lwSubsequentOffenceBand 60 200000 = true ∧
    sentenceLawful lwSubsequentOffenceBand 61 0 = false ∧
    sentenceLawful lwSubsequentOffenceBand 0 200000 = true ∧
    sentenceLawful lwSubsequentOffenceBand 0 200001 = false := by
  decide +kernel

def lwInvestigationRankText : StatutoryText :=
  { act := "Lawyers Welfare and Protection Act, 2023 (XII of 2023)"
    citation := "Section 4(a)"
    pdfFile := lwPdf
    pdfPage := 4
    verbatim := "(a) any offence committed under this Act shall be investigated by the police officer not below the rank of an Inspector; and" }

def lwInvestigationAndTrialText : StatutoryText :=
  { act := "Lawyers Welfare and Protection Act, 2023 (XII of 2023)"
    citation := "Sections 4(b), 7"
    pdfFile := lwPdf
    pdfPage := 5
    verbatim := "(b) the investigation of the case registered under this Act shall be completed within a period of fourteen days from the day of registration of the case. | 7. Trial.__ The Court upon taking cognizance of a case under this Act, shall decide the case expeditiously, preferable within six months and any adjournment in the case shall be followed by reasons: Provided that where the trial is not concluded within the stipulated period of six months, the Court shall record reasons for the same." }

def lwInvestigationDays : Nat := 14
def lwTrialTargetMonths : Nat := 6

def lwInvestigationTimely (regDay completeDay : Nat) : Bool :=
  withinWindow regDay completeDay lwInvestigationDays

/-- Trial compliance under s. 7 and its proviso: timely within 6 months, or beyond 6 months
only if the Court records reasons. Month-granular: abstract calendar-month indices. -/
def lwTrialCompliant (cognizanceMonth conclusionMonth : Nat) (reasonsRecorded : Bool) : Bool :=
  decide (cognizanceMonth ≤ conclusionMonth) &&
  (decide (conclusionMonth ≤ cognizanceMonth + lwTrialTargetMonths) || reasonsRecorded)

theorem lw_investigation_and_trial (d m : Nat) :
    lwInvestigationTimely d (d + 14) = true ∧
    lwInvestigationTimely d (d + 15) = false ∧
    lwTrialCompliant m (m + 6) false = true ∧
    lwTrialCompliant m (m + 7) false = false ∧
    lwTrialCompliant m (m + 7) true = true := by
  have h7not : ¬ (m + 7 ≤ m + 6) := Nat.not_le_of_gt (Nat.lt_succ_self (m + 6))
  refine ⟨(withinWindow_boundary d 14).1, (withinWindow_boundary d 14).2, ?_, ?_, ?_⟩
  · dsimp only [lwTrialCompliant, lwTrialTargetMonths]
    rw [decide_eq_true (z_le_add_right m 6), decide_eq_true (Nat.le_refl (m + 6))]; rfl
  · dsimp only [lwTrialCompliant, lwTrialTargetMonths]
    rw [decide_eq_true (z_le_add_right m 7), decide_eq_false h7not]; rfl
  · dsimp only [lwTrialCompliant, lwTrialTargetMonths]
    rw [decide_eq_true (z_le_add_right m 7)]
    cases decide (m + 7 ≤ m + 6) <;> rfl

def lwRetainerText : StatutoryText :=
  { act := "Lawyers Welfare and Protection Act, 2023 (XII of 2023)"
    citation := "Section 10"
    pdfFile := lwPdf
    pdfPage := 5
    verbatim := "10. Legal advisory.__ Every incorporated company having more than twenty million paid up capital, autonomous body, corporation or statutory authority shall have to engage at least one practicing advocate as legal advisor on retainer-ship basis, whereas no advocate shall serve more than three such entities as legal advisor simultaneously." }

def lwShuhadaText : StatutoryText :=
  { act := "Lawyers Welfare and Protection Act, 2023 (XII of 2023)"
    citation := "Section 13"
    pdfFile := lwPdf
    pdfPage := 6
    verbatim := "13. Shuhada Package.__ An advocate who is the victim of any act of terrorism or other aggression while performing his professional duty, whose assailants are unknown, his family shall be entitled to the Shuhada package as is admissible to gazetted officers in BPS-18 of the Government." }

def lwCompanyRetainerStrictFloorRs : Nat := 20000000
def lwAdvocateMaxSimultaneousEntities : Nat := 3
def lwShuhadaPackageBps : Nat := 18

/-- Strictly `"more than twenty million"` paid-up capital triggers mandatory retainership
for an incorporated company (s. 10). -/
def lwCompanyMustEngageAdvisor (paidUpCapitalRs : Nat) : Bool :=
  decide (lwCompanyRetainerStrictFloorRs < paidUpCapitalRs)

/-- An advocate may serve at most 3 such entities simultaneously (s. 10). -/
def lwAdvocateEntityLoadLawful (entitiesServed : Nat) : Bool :=
  decide (entitiesServed ≤ lwAdvocateMaxSimultaneousEntities)

theorem lw_retainer_and_shuhada :
    lwCompanyMustEngageAdvisor 20000000 = false ∧
    lwCompanyMustEngageAdvisor 20000001 = true ∧
    lwAdvocateEntityLoadLawful 3 = true ∧
    lwAdvocateEntityLoadLawful 4 = false ∧
    lwShuhadaPackageBps = 18 := by
  decide +kernel

/-! ## 10. Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023
(Act No. XX of 2023)

Verified against the official PDF (`3rd May, 2023`).
Important verification finding: contrary to the older 14-day before/after session rule in
other parliamentary privilege regimes, s. 8 of Act XX of 2023 establishes a **one-week
(7-day) pre-session** arrest/detention exemption specifically for sessions involving a vote
for PM/CM election, confidence/no-confidence, or a money bill (Annual Budget); s. 3 bars
preventive detention once a session is summoned; and the Act contains no privilege-breach
criminal penalty section. Note also s. 8(a)'s drafting quirk referring to `"or the Chief
Minister"` although s. 2(c) defines `"member"` solely as a Senator or MNA. -/

def parlPreventiveDetentionText : StatutoryText :=
  { act := "Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023 (XX of 2023)"
    citation := "Section 3"
    pdfFile := parlPdf
    pdfPage := 2
    verbatim := "3. Arrest under preventive detention laws.- No member shall be detained under any law pertaining to preventive detention once the session is summoned by the President or the Chairman or Speaker, as the case may be." }

/-- Preventive detention of a Member is barred once the session is summoned (s. 3). -/
def parlPreventiveDetentionPermitted (sessionSummoned : Bool) : Bool :=
  !sessionSummoned

def parlFirIntimationText : StatutoryText :=
  { act := "Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023 (XX of 2023)"
    citation := "Section 4"
    pdfFile := parlPdf
    pdfPage := 2
    verbatim := "4. Registration of cases.- When a first information report (FIR) is registered or reference is filed, against a member, the Chairman or Speaker, as the case may be, shall be informed and copy of the FIR or reference, as the case may be, shall be provided within twenty-four hours of such registration or filing." }

def parlFirIntimationHours : Nat := 24

/-- FIR or reference copy must be provided to the Chairman or Speaker within 24 hours of
registration or filing (s. 4). -/
def parlFirIntimationTimely (regHour providedHour : Nat) : Bool :=
  withinWindow regHour providedHour parlFirIntimationHours

theorem parl_preventive_and_fir (h : Nat) :
    parlPreventiveDetentionPermitted true = false ∧
    parlPreventiveDetentionPermitted false = true ∧
    parlFirIntimationTimely h (h + 24) = true ∧
    parlFirIntimationTimely h (h + 25) = false :=
  ⟨rfl, rfl, (withinWindow_boundary h 24).1, (withinWindow_boundary h 24).2⟩

def parlPreSessionExemptionText : StatutoryText :=
  { act := "Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023 (XX of 2023)"
    citation := "Section 8"
    pdfFile := parlPdf
    pdfPage := 3
    verbatim := "8. Exemption from arrest.- No member shall be detained or arrested one week before the commencement of a session in which he is required to__ | (a) a vote for election of the Prime Minister or the Chief Minister; or | (b) for a vote of confidence or a vote of no confidence; or | (c) for a money bill (Annual Budget)." }

def parlPreSessionArrestExemptionDays : Nat := 7

inductive ParlSessionVoteKind where
  | pmOrCmElection
  | confidenceOrNoConfidence
  | annualBudgetMoneyBill
  | ordinaryBusiness
  deriving DecidableEq, Repr

def parlQualifiesForPreSessionImmunity : ParlSessionVoteKind → Bool
  | .ordinaryBusiness => false
  | _ => true

/-- Whether an arrest/detention on `actionDay` before `sessionStartDay` falls inside the
one-week (7-day) pre-session immunity window of s. 8 (`actionDay < sessionStartDay` and
`sessionStartDay ≤ actionDay + 7`) for a qualifying vote session. -/
def parlPreSessionArrestBarred (actionDay sessionStartDay : Nat)
    (voteKind : ParlSessionVoteKind) : Bool :=
  parlQualifiesForPreSessionImmunity voteKind &&
  decide (actionDay < sessionStartDay) &&
  decide (sessionStartDay ≤ actionDay + parlPreSessionArrestExemptionDays)

def parlPrecinctArrestText : StatutoryText :=
  { act := "Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023 (XX of 2023)"
    citation := "Section 9"
    pdfFile := parlPdf
    pdfPage := 3
    verbatim := "9. Arrest within the precincts of Majlis-e-Shoora (Parliament).- No member shall be arrested within the precincts of Majlise-Shoora (Parliament) without the permission of the Chairman or Speaker, as the case may be." }

/-- Arrest within Parliament precincts requires Chairman/Speaker permission (s. 9). -/
def parlPrecinctArrestPermitted (withinPrecincts chairOrSpeakerPermission : Bool) : Bool :=
  !withinPrecincts || chairOrSpeakerPermission

def parlPrecinctProcessText : StatutoryText :=
  { act := "Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023 (XX of 2023)"
    citation := "Section 10"
    pdfFile := parlPdf
    pdfPage := 3
    verbatim := "10. Service of legal process.- A legal process issued by any court, tribunal or other authority shall not be served on a member within the precincts of Majlis-e-Shoora (Parliament)." }

/-- Service of legal process on a Member within Parliament precincts is unconditionally
prohibited — no permission carve-out exists in s. 10, unlike s. 9. -/
def parlPrecinctProcessServicePermitted (withinPrecincts : Bool) : Bool :=
  !withinPrecincts

/-- **Section 8 seven-day window & s. 9 vs s. 10 asymmetry:**
* 7 days before a qualifying vote session is immune; 8 days before is not; ordinary
  business sessions trigger no s. 8 bar.
* Inside Parliament precincts with Chair/Speaker permission, arrest is lawful under s. 9
  yet service of legal process remains barred under s. 10. -/
theorem parl_immunity_and_precincts :
    parlPreSessionArrestBarred 10 17 .annualBudgetMoneyBill = true ∧
    parlPreSessionArrestBarred 9 17 .annualBudgetMoneyBill = false ∧
    parlPreSessionArrestBarred 17 17 .annualBudgetMoneyBill = false ∧
    parlPreSessionArrestBarred 10 17 .ordinaryBusiness = false ∧
    parlPrecinctArrestPermitted true true = true ∧
    parlPrecinctArrestPermitted true false = false ∧
    parlPrecinctProcessServicePermitted true = false ∧
    parlPrecinctProcessServicePermitted false = true := by
  decide +kernel

/-- **Universal 7-day pre-session immunity boundary (s. 8):** for any starting day `d`,
acting on day `d` before a qualifying vote session starting on `d + 7` is barred, whereas
acting on day `d` before a session starting on `d + 8` is outside the 1-week window. -/
theorem parlPreSessionArrest_parametric (d : Nat) :
    parlPreSessionArrestBarred d (d + 7) .confidenceOrNoConfidence = true ∧
    parlPreSessionArrestBarred d (d + 8) .confidenceOrNoConfidence = false := by
  dsimp only [parlPreSessionArrestBarred, parlQualifiesForPreSessionImmunity,
              parlPreSessionArrestExemptionDays]
  have hlt7 : d < d + 7 := Nat.lt_of_lt_of_le (Nat.lt_succ_self d)
    (z_add_le_add_left (by decide +kernel : 1 ≤ 7) d)
  have hlt8 : d < d + 8 := Nat.lt_of_lt_of_le (Nat.lt_succ_self d)
    (z_add_le_add_left (by decide +kernel : 1 ≤ 8) d)
  have hnot8 : ¬ (d + 8 ≤ d + 7) := Nat.not_le_of_gt (Nat.lt_succ_self (d + 7))
  refine ⟨?_, ?_⟩
  · rw [decide_eq_true hlt7, decide_eq_true (Nat.le_refl (d + 7))]; rfl
  · rw [decide_eq_true hlt8, decide_eq_false hnot8]; rfl

/-! ## 11. International Court of Justice (Review and Re-consideration) Act, 2021
(Act No. XXIV of 2021)

Verified against the official PDF (`1st December, 2021`). The Act fixes no special High
Court bench size or further appeal clock; it establishes eligibility, standing, the exact
60-day review filing clock (with pre- vs post-commencement trigger), the s. 2(1) proviso
treating petitions already filed or pending as filed under s. 2, and the Art. 36 VCCR
prejudice standard. Note that s. 3 is numbered `3.(1)` without a sub-section `(2)`. -/

def icjEligibilityAndClockText : StatutoryText :=
  { act := "International Court of Justice (Review and Re-consideration) Act, 2021 (XXIV of 2021)"
    citation := "Section 2(1) & proviso, 2(2)"
    pdfFile := icjPdf
    pdfPage := 2
    verbatim := "2. High Court’s power to review and reconsider. | (a) the International Court of Justice in relation to a foreign national passes an order in respect of rights under Article 36 of the Vienna Convention of Consular Relations of 24 April, 1963; or | (b) a foreign national is aggrieved in respect of the rights available under Article 36 of the Vienna Convention of Consular Relations of 24 April, 1963, | such foreign national, either himself or through his authorized representative, or through a consular officer of a mission of his country, or in default whereof, the Secretary, Ministry of Law and Justice in an appropriate case, may file a petition before a High Court for review and re-consideration, in terms of section 3, with regard to an order of conviction or sentence of a military court operating under the Pakistan Army Act, 1952 (XXXIX of 1952): Provided that any petition already filed or pending shall be treated as a petition having been filed under this section. | (2) The petition for review and re-consideration may be filed within sixty days of" }

def icjClockTriggersAndStandardText : StatutoryText :=
  { act := "International Court of Justice (Review and Re-consideration) Act, 2021 (XXIV of 2021)"
    citation := "Sections 2(2)(a)–(b), 3(1)"
    pdfFile := icjPdf
    pdfPage := 3
    verbatim := "(a) the commencement of this Act against the order of the military court specified in sub-section (1) existing prior to the commencement of this Act; or | (b) the order of the military court specified in sub-section (1), if such order has been delivered after the commencement of this Act. | 3. Disposal of petitions for review and re-consideration. | (1) In deciding a petition filed under section 2, the Court shall examine whether any prejudice has been caused to the foreign national in respect of his right of defence, right to evidence and principles of fair trial, due to denial of consular access according to the Vienna Convention on Consular Relations of 24 April, 1963." }

def icjReviewFilingDays : Nat := 60

inductive IcjPetitionerRole where
  | foreignNationalSelf
  | authorizedRepresentative
  | consularOfficer
  | secretaryLawAndJustice
  deriving DecidableEq, Repr

/-- Subject-matter eligibility under s. 2(1). -/
def icjReviewEligible (isForeignNational isMilitaryCourtArmyAct1952
    hasIcjOrderOrAggrievedArt36 : Bool) : Bool :=
  isForeignNational && isMilitaryCourtArmyAct1952 && hasIcjOrderOrAggrievedArt36

/-- Petitioner standing under s. 2(1): the Secretary, Ministry of Law and Justice may file
only `"in default whereof"` (when none of the primary actors files) in an appropriate case. -/
def icjStandingPermitted (role : IcjPetitionerRole)
    (primaryDefaultedAndAppropriate : Bool) : Bool :=
  match role with
  | .secretaryLawAndJustice => primaryDefaultedAndAppropriate
  | _ => true

/-- Statutory start date of the 60-day filing clock (s. 2(2)(a)–(b)): commencement day if
the military court order existed prior to commencement, otherwise the order day itself. -/
def icjReviewTriggerDay (commencementDay orderDay : Nat) : Nat :=
  if orderDay < commencementDay then commencementDay else orderDay

/-- Timeliness of an ICJ review petition: either
* the s. 2(1) proviso — a petition `"already filed or pending"` at commencement (so
  `filingDay ≤ commencementDay`) `"shall be treated as a petition having been filed under
  this section"` and is not subject to the 60-day clock; or
* the s. 2(2) clock — filed within 60 days of `max(commencement, order)`. -/
def icjReviewPetitionTimely (commencementDay orderDay filingDay : Nat)
    (pendingAtCommencement : Bool) : Bool :=
  (pendingAtCommencement && decide (filingDay ≤ commencementDay)) ||
  withinWindow (icjReviewTriggerDay commencementDay orderDay) filingDay icjReviewFilingDays

/-- Statutory prejudice inquiry under s. 3(1): whether denial of VCCR Art. 36 consular
access caused prejudice to the foreign national's right of defence, right to evidence, or
principles of fair trial. -/
def icjPrejudiceEstablished (consularAccessDenied
    prejudiceDefence prejudiceEvidence prejudiceFairTrial : Bool) : Bool :=
  consularAccessDenied && (prejudiceDefence || prejudiceEvidence || prejudiceFairTrial)

/-- **Trigger equivalence:** the s. 2(2)(a)–(b) bifurcation equals `max commencementDay orderDay`. -/
theorem icjReviewTriggerDay_eq_max (c o : Nat) :
    icjReviewTriggerDay c o = max c o := by
  dsimp only [icjReviewTriggerDay]
  rw [Nat.max_def]
  by_cases hlt : o < c
  · rw [if_pos hlt, if_neg (Nat.not_le_of_gt hlt)]
  · rw [if_neg hlt, if_pos (Nat.le_of_not_lt hlt)]

/-- **Pre- and post-commencement 60-day boundaries (s. 2(2)), the s. 2(1) proviso for
petitions already filed or pending at commencement, & Secretary Law default gate.** -/
theorem icj_review_rules (c : Nat) :
    icjReviewPetitionTimely (c + 10) c (c + 10 + 60) false = true ∧
    icjReviewPetitionTimely (c + 10) c (c + 10 + 61) false = false ∧
    icjReviewPetitionTimely c (c + 10) (c + 10 + 60) false = true ∧
    icjReviewPetitionTimely c (c + 10) (c + 10 + 61) false = false ∧
    icjReviewPetitionTimely (c + 10) c c true = true ∧
    icjReviewPetitionTimely (c + 10) c (c + 10 + 61) true = false ∧
    icjStandingPermitted .secretaryLawAndJustice false = false ∧
    icjStandingPermitted .secretaryLawAndJustice true = true ∧
    icjStandingPermitted .consularOfficer false = true := by
  have hpre : icjReviewTriggerDay (c + 10) c = c + 10 := by
    dsimp only [icjReviewTriggerDay]
    have hlt : c < c + 10 := Nat.lt_of_lt_of_le (Nat.lt_succ_self c)
      (z_add_le_add_left (by decide +kernel : 1 ≤ 10) c)
    rw [if_pos hlt]
  have hpost : icjReviewTriggerDay c (c + 10) = c + 10 := by
    dsimp only [icjReviewTriggerDay]
    have hnot : ¬ (c + 10 < c) := Nat.not_lt_of_ge (z_le_add_right c 10)
    rw [if_neg hnot]
  have hlate : ¬ (c + 10 + 61 ≤ c + 10) := by
    rw [Nat.add_assoc]
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (c + 10))
      (z_add_le_add_left (by decide +kernel : 1 ≤ 61) (c + 10)))
  dsimp only [icjReviewPetitionTimely, icjReviewFilingDays]
  rw [hpre, hpost, decide_eq_true (z_le_add_right c 10), decide_eq_false hlate]
  exact ⟨(withinWindow_boundary (c + 10) 60).1, (withinWindow_boundary (c + 10) 60).2,
         (withinWindow_boundary (c + 10) 60).1, (withinWindow_boundary (c + 10) 60).2,
         rfl, (withinWindow_boundary (c + 10) 60).2, rfl, rfl, rfl⟩

/-! ## 12. Supreme Court (Review of Judgments and Orders) Act, 2023 (Act No. XXIII of 2023)

Formalizes the enacted statutory text as printed in the official Pakistan Code PDF (`26th
May, 2023`). (Historical note: this Act was later declared ultra vires by the Supreme Court
of Pakistan in August 2023, while remaining in the Pakistan Code PDF corpus.)
Drafting notes verified in PDF:
* Section 1's marginal heading says `"Short title, commencement and extent"`, yet s. 1 has
  only sub-sections `(1)` short title and `(2)` commencement (no extent clause).
* Section 2 enlarges review for original jurisdiction under `"Article 184"`, whereas s. 5
  grants retrospective review only for prior orders made under `"clause (3) of Article 184"`. -/

def scReviewScopeText : StatutoryText :=
  { act := "Supreme Court (Review of Judgments and Orders) Act, 2023 (XXIII of 2023)"
    citation := "Section 2"
    pdfFile := scRevPdf
    pdfPage := 2
    verbatim := "2. Enlargement of jurisdiction of the Supreme Court.- In case of judgments and orders of the Supreme Court in exercise of its original jurisdiction under Article 184 of the Constitution, the scope of review on both facts and law, shall be the same as an appeal under Article 185 of the Constitution." }

/-- Enlarged review scope (facts and law equivalent to an Art. 185 appeal) applies to
Supreme Court orders under Art. 184 original jurisdiction (s. 2). -/
def scReviewScopeEqualsAppeal (isArt184OriginalOrder : Bool) : Bool :=
  isArt184OriginalOrder

def scLargerBenchText : StatutoryText :=
  { act := "Supreme Court (Review of Judgments and Orders) Act, 2023 (XXIII of 2023)"
    citation := "Section 3"
    pdfFile := scRevPdf
    pdfPage := 2
    verbatim := "3. Larger Bench.- A review petition shall be heard by a Bench larger than the Bench which passed the original judgment or order." }

/-- Strictly larger review bench mandate (s. 3), guarded by positive original bench size. -/
def scReviewBenchValid (originalBenchSize reviewBenchSize : Nat) : Bool :=
  decide (0 < originalBenchSize) && decide (originalBenchSize < reviewBenchSize)

def scRightToCounselText : StatutoryText :=
  { act := "Supreme Court (Review of Judgments and Orders) Act, 2023 (XXIII of 2023)"
    citation := "Section 4"
    pdfFile := scRevPdf
    pdfPage := 2
    verbatim := "4. Right to appoint counsel.__ The review petitioner shall have the right to appoint any advocate of the Supreme Court of his choice for the review petition." }

/-- Counsel selection right (s. 4): any Advocate of the Supreme Court of the petitioner's
choice, irrespective of whether they appeared in the original proceedings. -/
def scReviewCounselPermitted (isSupremeCourtAdvocate _wasOriginalCounsel : Bool) : Bool :=
  isSupremeCourtAdvocate

def scLimitationText : StatutoryText :=
  { act := "Supreme Court (Review of Judgments and Orders) Act, 2023 (XXIII of 2023)"
    citation := "Section 6"
    pdfFile := scRevPdf
    pdfPage := 2
    verbatim := "6. Limitation.__ A review petition may be filed within sixty days of the passing of the original order." }

def scReviewLimitationDays : Nat := 60

/-- General 60-day review limitation from passing of the original order (s. 6). -/
def scGeneralReviewTimely (orderDay filingDay : Nat) : Bool :=
  withinWindow orderDay filingDay scReviewLimitationDays

def scPriorOrdersText : StatutoryText :=
  { act := "Supreme Court (Review of Judgments and Orders) Act, 2023 (XXIII of 2023)"
    citation := "Section 5 & proviso"
    pdfFile := scRevPdf
    pdfPage := 2
    verbatim := "5. Judgments and orders made prior to commencement of this Act.- The right to file a review petition shall also be available to an aggrieved person against whom an order has been made under-clause (3) of Article 184 of the Constitution, prior to the commencement of this Act: Provided that the review petition under this section shall be filed within sixty days of the commencement of this Act." }

/-- Retrospective review right for prior Art. 184(3) orders: within 60 days of Act
commencement (s. 5 & proviso). -/
def scPriorArt184Clause3ReviewTimely (commencementDay orderDay filingDay : Nat)
    (isArt184Clause3 : Bool) : Bool :=
  isArt184Clause3 &&
  decide (orderDay < commencementDay) &&
  withinWindow commencementDay filingDay scReviewLimitationDays

/-- **Larger-bench structural theorems (s. 3):**
1. A bench of the exact same size is always invalid.
2. `n + 1` is the minimum valid review bench for any `n > 0`.
3. **Full-Court impossibility:** if the original judgment was passed by the Full Court
   (`originalBenchSize = totalStrength`), NO bench of size `≤ totalStrength` can satisfy s. 3. -/
theorem scReviewBench_same_size_invalid (n : Nat) :
    scReviewBenchValid n n = false := by
  dsimp only [scReviewBenchValid]
  rw [decide_eq_false (Nat.lt_irrefl n), z_and_false_right]

theorem scReviewBench_min_valid {n : Nat} (hn : 0 < n) :
    scReviewBenchValid n (n + 1) = true :=
  z_and_intro (decide_eq_true hn) (decide_eq_true (Nat.lt_succ_self n))

theorem scReviewBench_full_court_impossible {totalStrength reviewSize : Nat}
    (hle : reviewSize ≤ totalStrength) :
    scReviewBenchValid totalStrength reviewSize = false := by
  dsimp only [scReviewBenchValid]
  rw [decide_eq_false (Nat.not_lt_of_ge hle), z_and_false_right]

/-- **Counsel freedom & 60-day limitation boundaries (ss. 4–6):**
counsel eligibility is independent of original appearance; s. 5 covers prior Art. 184(3)
orders within 60 days of commencement while excluding non-Art. 184(3) orders. -/
theorem scReview_counsel_and_clocks (c o : Nat) :
    scReviewCounselPermitted true false = true ∧
    scReviewCounselPermitted false true = false ∧
    scGeneralReviewTimely o (o + 60) = true ∧
    scGeneralReviewTimely o (o + 61) = false ∧
    scPriorArt184Clause3ReviewTimely (c + 1) c (c + 1 + 60) true = true ∧
    scPriorArt184Clause3ReviewTimely (c + 1) c (c + 1 + 61) true = false ∧
    scPriorArt184Clause3ReviewTimely (c + 1) c (c + 1 + 30) false = false := by
  refine ⟨rfl, rfl, (withinWindow_boundary o 60).1, (withinWindow_boundary o 60).2,
          ?_, ?_, rfl⟩
  · dsimp only [scPriorArt184Clause3ReviewTimely, scReviewLimitationDays]
    rw [decide_eq_true (Nat.lt_succ_self c)]
    exact (withinWindow_boundary (c + 1) 60).1
  · dsimp only [scPriorArt184Clause3ReviewTimely, scReviewLimitationDays]
    rw [decide_eq_true (Nat.lt_succ_self c)]
    exact (withinWindow_boundary (c + 1) 60).2

/-- **Section 2 vs. Section 5 scope asymmetry:** s. 2 enlarges review scope for any order
under Article 184 (original jurisdiction), whereas s. 5 extends retrospective 60-day review
strictly to prior orders under clause (3) of Article 184 (excluding Art. 184(1)
inter-governmental disputes). -/
theorem scReview_s2_vs_s5_scope_asymmetry (c : Nat) :
    scReviewScopeEqualsAppeal true = true ∧
    scPriorArt184Clause3ReviewTimely (c + 1) c (c + 1 + 10) false = false ∧
    scPriorArt184Clause3ReviewTimely (c + 1) c (c + 1 + 10) true = true := by
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [scPriorArt184Clause3ReviewTimely, scReviewLimitationDays]
  rw [decide_eq_true (Nat.lt_succ_self c)]
  exact withinWindow_earlier (z_le_add_right (c + 1) 10)
    (z_add_le_add_left (by decide +kernel : 10 ≤ 60) (c + 1))
    (withinWindow_boundary (c + 1) 60).1

/-! ## 13. Cross-Act structural comparisons -/

/-- **Uniform 60-day review & treaty clocks:** ICJ Review s. 2(2), SC Review ss. 5–6,
Hajj Appellate max extended decision s. 17(1), and Hague Apostille entry into force
(Schedule I Arts. 11–12) all share an exact 60-day clock. -/
theorem cross_act_sixty_day_alignment :
    icjReviewFilingDays = 60 ∧
    scReviewLimitationDays = 60 ∧
    huAppellateDecisionMaxTotalDays = 60 ∧
    apoEntryIntoForceDays = 60 := by
  decide +kernel

/-- **Uniform 30-day appeal/objection/convening clocks:** Digital Nation requisition
convening, MLA confiscation objection, Public Interest Disclosures penalty appeal, and
all three base clocks in Hajj & Umrah s. 17 are uniformly 30 days. -/
theorem cross_act_thirty_day_alignment :
    dnCommissionRequisitionConveneDays = 30 ∧
    mlaConfiscationObjectionDays = 30 ∧
    pidPenaltyAppealDays = 30 ∧
    huCdcAppealFilingDays = 30 ∧
    huAppellateDecisionBaseDays = 30 ∧
    huDistrictJudgeAppealFilingDays = 30 := by
  decide +kernel

/-- **14-day short procedural clocks:** MLA facsimile lapse (s. 13(6)), MLA electronic-data
objection/freeze (s. 20(4)), and Lawyers Welfare investigation (s. 4(b)) all count 14
days, strictly above Parliament's 7-day pre-session arrest immunity (s. 8). The 14 days do
not end on the same day, however: s. 13(6) runs `"commencing on the date of
registration"`, so that day is day 1 and the facsimile registration has lapsed on day
`d + 14`, whereas the s. 20(4) objection (`"within fourteen days of notice"`, trigger day
excluded) is still timely on `d + 14`. -/
theorem cross_act_short_clock_ladder (d : Nat) :
    parlPreSessionArrestExemptionDays < mlaFacsimileDays ∧
    mlaFacsimileDays = mlaDataObjectionDays ∧
    mlaDataObjectionDays = lwInvestigationDays ∧
    mlaFacsimileRegistrationEffective d (d + 14) false = false ∧
    mlaDataObjectionTimely d (d + 14) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   (mla_asset_and_fine_clocks d 0).2.2.1, (withinWindow_boundary d 14).1⟩

/-- **Urgent hour clocks:** Parliament FIR intimation (24 hours) is exact half of the MLA
evidence-gathering arrest custody cap (48 hours). -/
theorem cross_act_hour_clocks :
    2 * parlFirIntimationHours = mlaArrestDetentionMaxHours := by
  decide +kernel

/-- **BPS grade-number ladder across five modern Acts.** This compares the statutory BPS
grade *numbers* attached to distinct roles — it is not a single chain of command: a fixed
grade (FCC retired Chief Justice's APS at BS-16, Lawyers Welfare Shuhada package at
BPS-18) is set against officer-rank floors (PID designated officer ≥ BPS-17, Hajj CDC Chair
≥ BPS-20, Hajj Appellate Chair ≥ BPS-21, Digital Nation SIFC representative ≥ BPS-21):
BS-16 < BPS-17 < BPS-18 < BPS-20 < BPS-21 = BPS-21. -/
theorem cross_act_bps_rank_ladder :
    fccRetiredCjApsBps < pidReceivingOfficerMinBps ∧
    pidReceivingOfficerMinBps < lwShuhadaPackageBps ∧
    lwShuhadaPackageBps < huCdcChairMinBps ∧
    huCdcChairMinBps < huAppellateChairMinBps ∧
    huAppellateChairMinBps = dnCommitteeSifcMinBps := by
  decide +kernel

/-- **Non-extendable statutory terms & fine-ceiling ladder:**
Federal Prosecutor General's single non-extendable term (3 yrs) < PDA Chairperson/Member
single non-extendable term (5 yrs); fine ceilings step cleanly from Rs. 50,000 (Transgender
forced begging) → Rs. 100,000 (PID false disclosure / misleading report & Lawyers first
offence) → Rs. 200,000 (Lawyers subsequent offence) → Rs. 500,000 (MLA confidentiality
breach & PID anti-victimization non-compliance). -/
theorem cross_act_terms_and_fines_ladder :
    fpsFpgExtendable = false ∧
    dnAuthorityTermExtendable = false ∧
    fpsFpgTermYears < dnAuthorityTermYears ∧
    tpForcedBeggingMaxFineRs < pidFalseDisclosureMaxFineRs ∧
    pidFalseDisclosureMaxFineRs = pidMisleadingReportMaxRs ∧
    pidMisleadingReportMaxRs = lwFirstOffenceMaxFineRs ∧
    lwFirstOffenceMaxFineRs < lwSubsequentMaxFineRs ∧
    lwSubsequentMaxFineRs < mlaConfidentialityMaxFineRs ∧
    mlaConfidentialityMaxFineRs = pidVictimizationMaxPenaltyRs := by
  decide +kernel

/-- **Removal-of-difficulties sunset ladder:** Digital Nation (6 months) < Transgender
Persons (2 years = 24 months) < Public Interest Disclosures (3 years = 36 months). -/
theorem cross_act_removal_of_difficulties_ladder :
    dnRemovalOfDifficultiesMonths < tpRemovalOfDifficultiesYears * 12 ∧
    tpRemovalOfDifficultiesYears * 12 < pidRemovalOfDifficultyYears * 12 := by
  decide +kernel

end Statutes.JusticeAndModernRights
