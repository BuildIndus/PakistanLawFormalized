import Statutes.Source

/-! # Statutory Boards, Part D — federal statutory authorities, commissions, councils and corporations

The final batch of the polymorphic, zero-axiom governance registry: the governing organs of
twenty-five federal statutory bodies, one per Act or Ordinance. Every figure is read from the cited
page of the official primary-source PDF in `src-data/` and is anchored by a `StatutoryText` placed
directly above the entry that relies on it.

**Types.** `QuorumRule` (fixed count, fraction of the membership, strict majority, or not fixed by
the Act), `TenureRule` (term, whether it is a ceiling, cap on terms and whether that cap is for life,
age limit and whether that age may itself still be held) and `StatutoryBoard` (one governing organ,
with the seat bounds its Act fixes).

**Conventions (read these before relying on a number).**
* A field is `none` or `.delegatedToRules` whenever the Act does not itself fix the figure. Nothing
  is filled in from rules, regulations, notifications, the State-Owned Enterprises (Governance and
  Operations) Act, 2023 ("SOE Act") or practice.
* **SOE Act overlay.** Two enabling instruments incorporate the SOE Act by their own words: the
  Postal Services Management Board Ordinance, s. 3A (the SOE Act, "including sections 12, 15 and 22
  thereof", applies and prevails over the Ordinance) and the Pakistan National Shipping Corporation
  Ordinance, ss. 14(1), 14(4) and 23 (the quorum is "Subject to the provisions of the SOE Act,
  including section 22 thereof"). Every registry field of those two Boards — `tenure`,
  `hasCastingVote`, `meetingsPerYearMin` in particular — is the **enabling Ordinance's own text**;
  what the SOE Act adds or overrides (s. 22(1)(a) meetings, s. 22(3) casting vote, s. 12(4) limit on
  an independent member's service) is quoted and recorded separately in §4.26 (`soeOverlayActs`,
  `soe_overlay_on_postal_and_pnsc`). The census theorems of §5 count the registry fields only.
* `minSeats` / `maxSeats` are the least and greatest number of seats the Act itself lists. They are
  `none` when the Act states no such bound: in particular when the Government may change the
  membership by notification without a stated limit, or when the count turns on a number the Act
  does not state ("each Province", "each University", "members of the Central Board"). Co-opted
  persons are not counted. Where a notification power makes the bounds `none`, the membership the
  Act lists (as printed, before any notification) is kept as a side constant (`pnscEnactedSeats`,
  `suparcoEnactedSeats`, ...). Two entries list a seat that may be filled by the holder of another
  listed seat, so the number of persons can be one fewer than the seats recorded: the Postal Board
  (12 seats, 11 persons if the Chairman is one of the six independent members —
  `postalPersonsIfChairmanAmongSix`) and the PNCA Board (31 seats, 30 when there is no Minister of
  State and the Vice-Chairman is nominated from the Board — `pncaSeatsWithoutMinisterOfState`).
* `tenure` describes the appointed (non ex-officio) members of the organ; `none` where the Act fixes
  no term for them (members at pleasure, all ex officio, or the term left to the Government or to
  the SOE Act). The entry says whose term it is where the Act gives different office-holders
  different terms (WAPDA, RRA, NGRA: other terms are side constants). `maxTerms` caps the number of
  terms and is `some` only where the Act words a cap: a bare "eligible for re-appointment",
  "for another term" or "for a similar term" is recorded as **no cap** (WAPDA s. 4(3), Port Qasim
  s. 6(3), NGRA s. 3(6)(i)); the RRA has the same "similar term" wording but adds an express cap
  (s. 3(12)). The one interpretive cap is TDAP's "eligible for another term of three years"
  (s. 12(5)), recorded as a two-term consecutive cap and flagged as a reading at the entry.
  `isLifetimeCap` is `true` only when the Act words the cap absolutely ("shall not serve for more
  than two terms", "a maximum of two terms", "only one additional term") rather than as a limit on
  consecutive terms or a single renewal. `isCeiling` is `true` when the recorded term is stated as
  "not exceeding N years".
* `retirementAge` is the Act's age figure. By default office ends "on attaining" that age (PPIB, RRA,
  NGRA: nobody of that age is a member); `ageInclusive := true` marks a *maximum age* that may
  itself still be held (Nursing and Midwifery Council: "the maximum age for a member of the Council
  shall be sixty-six years" — a member aged sixty-six is within it and ceases on turning
  sixty-seven). `ageCeiling` is the first age at which office can no longer be held.
* **Fractional quorums always round up** (`roundUp := true`): "one half", "one third" or "fifty per
  cent" of a body of `n` members needs the least whole number of members not less than that share
  of `n`, because fewer members are not that fraction of the body. Only the Madrasah Education Board
  Ordinance says so in terms ("a fraction being counted as one"); for the Nursing and Midwifery
  Council, the Postal Services Management Board, the PPIB and the Privatisation Commission the
  ceiling is the plain reading of the Act, and each entry says which.
* `chairPresent` in `QuorumRule.metBy` means "the Chairman limb of this Act's quorum is satisfied",
  and who satisfies it differs by Act: the Chairman **in person** on the literal text of SUPARCO
  s. 10(3) and TDAP s. 13(2) (both Acts elsewhere contemplate a meeting chaired by someone else, and
  TDAP s. 12(7) lets an official member send an authorised officer — see the entries); the Chairman
  **or a member he authorises** for WAPDA (s. 7(2)) and the 1982 Civil Aviation Authority (s. 7(6));
  the Chairman **or the Vice-Chairman acting as Chairman** for the RRA (ss. 3(13), 4(1)); the
  Chairman **or a member appointed by the Federal Government to act as Chairman** for the NGRA
  (s. 3(7)).
* `QuorumRule.metBy` is the head-count and presiding-officer gate only. Where an Act adds a condition
  on who makes up the count (independent, ex-officio, private-sector or Finance Division members) it
  has its own predicate beside the entry (`pnscQuorumMet`, `postalQuorumMet`, `p3aQuorumMet`,
  `smedaQuorumMet`, `tdapQuorumMet`, `ngraQuorumMet`, `rraQuorumMet`).
* `meetingsPerYearMin` is the least number of meetings in a year the **enabling Act's own text**
  requires; "at least once in three months", "once every three months" and "once during a quarter"
  are recorded as 4. It does not include SOE Act s. 22(1)(a) ("at least once in every two months"),
  which the Postal Ordinance (s. 3A) and the PNSC Ordinance (s. 23) incorporate: see §4.26.
* `hasCastingVote` is `true` only where the **enabling Act's own text** gives the person presiding a
  casting (or "second", or "additional") vote. The PNSC Ordinance has none of its own, but its s. 23
  is subject to SOE Act s. 22, whose sub-section (3) gives the Chairman one: see §4.26.
* Three of the twenty-five instruments no longer govern: the Pakistan Medical Commission Act, 2020
  (repealed by the Pakistan Medical and Dental Council Act, 2022, s. 51), the Pakistan Civil Aviation
  Authority Ordinance, 1982 (repealed by the Pakistan Civil Aviation Act, 2023, s. 152, and the
  Pakistan Airports Authority Act, 2023, s. 72) and the Natural Gas Regulatory Authority Ordinance,
  2000 (repealed by the Oil and Gas Regulatory Authority Ordinance, 2002, s. 44). They are recorded as
  printed in the Pakistan Code PDF (as last amended prior to repeal), for the historical record, and
  listed in `supersededActs`.

**Registry** (seats · quorum rule · least quorum · term × cap · casting vote · meetings a year):

| #  | Body | Seats | Quorum rule | Least | Tenure | Cast | Meet |
|----|------|-------|-------------|-------|--------|------|------|
| 1  | Madrasah Education Board | 21 | 1/2, fraction counted as one | 11 | at pleasure | yes | 1 (≤ 6 months apart) |
| 2  | PMC — Medical and Dental Council (repealed) | 9 | 6 (s. 7(2)); 7 (s. 4(2)) | 6 | 3 y × 2 life | no | 4 |
| 3  | PNAC — Board of Governors | by notification | 5 | 5 | ex officio | no | 1 |
| 4  | PNCA — Board of Governors | 31 (30 without a Minister of State) | not fixed | — | 3 y | no | — |
| 5  | PNSC — Board | by notification | 6 incl. 3 independent, 1 ex officio | 6 | 3 y | no (SOE Act: yes) | — (SOE Act) |
| 6  | Nursing and Midwifery Council | 19 | 1/3 of total | 7 | 3 y × 2 consec., max age 66 (inclusive) | yes | 4 |
| 7  | Ordnance Factories Board | 6 | 3 | 3 | 4 y | yes | — |
| 8  | Postal Services Management Board | 12 (11 persons if Chairman is one of the six) | ≥ 50%, 3 independent, 1 ex officio | 6 | SOE Act | yes | 4 (SOE Act: see §4.26) |
| 9  | Pakistan Science Foundation — Board of Trustees | 19 | 9 | 9 | ≤ 3 y | no | 2 |
| 10 | SUPARCO — Commission | by notification | 3 incl. Chairman | 3 | — | yes | 1 |
| 11 | PSQCA — Board | 9 | regulations | — | ex officio | no | — |
| 12 | Pakistan Tobacco Board | ≥ 16 | not fixed | — | 2 y | no | — |
| 13 | Veterinary Medical Council | each Province/University | regulations | — | 4 y | no | — |
| 14 | WAPDA — the Authority | ≤ 4 | Chairman + 1 | 2 | 3 y (Chairman 5 y) | no | — |
| 15 | Port Qasim Authority — Board | 3–7 | regulations | — | 3 y | no | — |
| 16 | Press Council of Pakistan | 19 | 9 | 9 | 3 y | yes | — |
| 17 | PPIB — Board | by notification | ≥ 50% of total | — | 3 y, age 65 | yes | — |
| 18 | Privatisation Commission — Board | ≥ 8 | ≥ 1/3 (decision meetings) | — | set by Government | yes | — |
| 19 | PPP Authority — Board | 11 | 5 incl. 2 private, Finance | 5 | 3 y | yes | 4 |
| 20 | Railway Regulatory Authority | 4 | Chairman (or Vice-Chairman acting) + 2 | 3 | 5 y × 2 life, age 65 | yes | — |
| 21 | SMEDA — Board | 12 | 6 incl. 2 ex officio | 6 | 3 y × 2 life | yes | 2 |
| 22 | SBP Banking Services Corporation — Board | Central Board + MD | 5 until regulations | 5 | ex officio | yes | — |
| 23 | TDAP — Board | by notification | 4 official incl. Chairman + 3 private | 7 | 3 y × 2 consec. (reading of "another term") | yes | 4 |
| 24 | Civil Aviation Authority — Board (repealed) | by notification | Chairman + 3 | 4 | set by Government | no | — |
| 25 | NGRA — the Authority (repealed) | 3 | Chairman (or appointed acting Chairman) + 1 | 2 | 4 y, re-appointable (no cap stated), age 65 | no | — |

The Seats, Tenure, Cast and Meet columns are the enabling Act's own text; the two "SOE Act" notes
mark the overlay of §4.26. All theorems are kernel-checked with zero axioms. -/

namespace Statutes.StatutoryBoardsD

private def madrasahPdf : String :=
  "pdfs/administrator6e52f905186798fc3b84a947447d222e-5f646320eb55.pdf"

private def pmcPdf : String :=
  "pdfs/administratorb20b09d72ad9bda045188b8398c85392-549fc226bcdc.pdf"

private def pmdcPdf : String :=
  "pdfs/administrator2a75a77b815ebaf2408f390aeae8602d-cec2076b31c1.pdf"

private def pnacPdf : String :=
  "pdfs/administrator3df97510f28484a4a8ff7f0028082f7f-1d4ce52222dd.pdf"

private def pncaPdf : String :=
  "pdfs/administrator0df06063881cf52f2af13170458519ee-4a07af578c3a.pdf"

private def pnscPdf : String :=
  "pdfs/administrator12103765555e985348a36eb2e78ed376-7cc84f89d18c.pdf"

private def pnmcPdf : String :=
  "pdfs/administratorc34499734e341d954c81c514907a52ed-a4bfa1787f4e.pdf"

private def pofPdf : String :=
  "pdfs/administrator0ca4f7716ee6eb67143b762d90fc78f2-f66a657488d5.pdf"

private def postalPdf : String :=
  "pdfs/administrator87aa7577f4d3eafe6447e4b3a3f89d1b-bfd264220e8b.pdf"

private def psfPdf : String :=
  "pdfs/administrator73b8488fc2d15e4c017ef6c69f87d329-e644998f0fbb.pdf"

private def suparcoPdf : String :=
  "pdfs/administrator63430c901951b78ab8ad5e968464fb05-c9828dc7e202.pdf"

private def psqcaPdf : String :=
  "pdfs/administratorbf3c739041f23d1715243047f9bab24c-dddcea787dd5.pdf"

private def tobaccoPdf : String :=
  "pdfs/administratore583ea1b36dbe2d3d2161083f905eb92-3aff64240d4f.pdf"

private def pvmcPdf : String :=
  "pdfs/administratorac84fec38cbdff67dd3898bd38c30673-dfd01f0cf72f.pdf"

private def wapdaPdf : String :=
  "pdfs/administrator6331a7e82691a655201b513ee53b5ac7-06a4f8e90182.pdf"

private def pqaPdf : String :=
  "pdfs/administrator25f8872773a009ddfefb71c90ada01dc-cae266e20a48.pdf"

private def pressPdf : String :=
  "pdfs/administrator6a72cf45883268deed1ff67a8dfec065-1cdbb64350ef.pdf"

private def ppibPdf : String :=
  "pdfs/administratora4ba7ea9b7bf1cfa6442546adcdb2adc-f7b6471450f3.pdf"

private def privatisationPdf : String :=
  "pdfs/administrator00532129aba2e10fe634ab8fbd94c50b-64e47bd024ca.pdf"

private def p3aPdf : String :=
  "pdfs/administrator23c1e02ecf2fc31ef82de21c87e486d2-80e9da6760f5.pdf"

private def rraPdf : String :=
  "pdfs/administratora9f957376fb2db0f82ba21ea9182cee0-308ce493a89f.pdf"

private def smedaPdf : String :=
  "pdfs/administrator545b215767b98a0f4dd989395762d4aa-feebffced1b3.pdf"

private def sbpBscPdf : String :=
  "pdfs/administratorcddfa3dc8074240b4c6f30da93574353-0684919a3cbd.pdf"

private def tdapPdf : String :=
  "pdfs/administratore6778a0bd751235590be43139424bcd7-73d48bdc1f9e.pdf"

private def pcaaPdf : String :=
  "pdfs/administratorb22dc23f6d59ddbc5546f72fc5606b85-e09b000467c3.pdf"

private def civilAviation2023Pdf : String :=
  "pdfs/administrator6fa779b323edea8004e21ad2bdf6edce-e99401bd7986.pdf"

private def airports2023Pdf : String :=
  "pdfs/administrator064916083ef86b3f0532df449713808a-a9274080faaa.pdf"

private def ngraPdf : String :=
  "pdfs/administratorc9b9f12fa9fc47ed8a619098cab2cabe-a2b24c638bc7.pdf"

private def ograPdf : String :=
  "pdfs/administrator34cd31814840fd2c6ae4ebe36e42c55b-3b3ccbe40745.pdf"

private def soePdf : String :=
  "pdfs/administrator7d647915d9ac2e727b54f495d7933648-e3b9291b7379.pdf"

/-! ## 0. Zero-axiom `Bool` helpers -/

private theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

private theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem band_false_left {a : Bool} (b : Bool) (h : a = false) : (a && b) = false := by
  rw [h]; rfl

private theorem chair_clause_true (rc : Bool) : (!rc || true) = true := by
  cases rc <;> rfl

private theorem not_true_eq_false' {a : Bool} (h : a = true → False) : a = false := by
  cases a
  · rfl
  · exact False.elim (h rfl)

/-! ## 1. The governance types -/

/-- How an Act fixes the quorum of a body. `requiresChair` records that the Act makes the presence
of the person chairing (or of the member authorised or appointed to act for him) a condition of the
quorum; who exactly satisfies that condition differs by Act and is set out under
`QuorumRule.metBy`. -/
inductive QuorumRule where
  /-- A stated number of members. -/
  | fixedCount (minMembers : Nat) (requiresChair : Bool)
  /-- `num/den` of the total membership; `roundUp` takes the least whole number of members that is
  not less than the fraction (ceiling), otherwise the fraction is rounded down. -/
  | fraction (num den : Nat) (roundUp : Bool) (requiresChair : Bool)
  /-- More than half of the total membership. -/
  | strictMajority (requiresChair : Bool)
  /-- The Act fixes no quorum: it is left to rules, regulations or the body's own procedure, or
  simply not addressed. -/
  | delegatedToRules
  deriving Repr, DecidableEq

/-- Tenure of an appointed member, as recorded from the enabling Act. `termYears` is the term of the
office-holder the entry names; `isCeiling` marks a term stated as "not exceeding" `termYears`;
`maxTerms := some k` caps the number of terms and is recorded only where the Act words a cap
(`none`: no cap in the Act, including a bare "eligible for re-appointment"); `isLifetimeCap` marks
a cap worded as an absolute limit rather than a limit on consecutive terms or a single renewal.

`retirementAge` is the Act's age figure, and `ageInclusive` says how the Act words it:
* `ageInclusive := false` (the default) — office ends "on attaining the age of" `retirementAge`
  (PPIB, RRA, NGRA): nobody of that age is a member;
* `ageInclusive := true` — `retirementAge` is a *maximum age* ("the maximum age for a member of the
  Council shall be sixty-six years", Nursing and Midwifery Council): a person of exactly that age
  may still be a member and ceases only on passing it.

Ages are whole years (age last birthday); `ageCeiling` turns the pair into one number. -/
structure TenureRule where
  termYears : Nat
  isCeiling : Bool
  maxTerms : Option Nat
  isLifetimeCap : Bool
  retirementAge : Option Nat
  ageInclusive : Bool := false
  deriving Repr, DecidableEq

/-- One governing organ of a federal statutory body, as constituted by its Act. `name` is the
institution, `bodyName` the organ inside it. See the module conventions for `none`. -/
structure StatutoryBoard where
  name : String
  act : String
  bodyName : String
  minSeats : Option Nat
  maxSeats : Option Nat
  quorum : QuorumRule
  tenure : Option TenureRule
  hasCastingVote : Bool
  meetingsPerYearMin : Option Nat
  deriving Repr, DecidableEq

/-! ## 2. Quorum arithmetic -/

/-- Whether the rule makes the presence of the chair a condition of the quorum. -/
def QuorumRule.requiresChair : QuorumRule → Bool
  | .fixedCount _ rc => rc
  | .fraction _ _ _ rc => rc
  | .strictMajority rc => rc
  | .delegatedToRules => false

/-- Least number of members that makes a quorum of a body of `seats` members: the stated count, the
ceiling (or floor) of the fraction, or one more than half. `none` when the Act fixes no quorum or
the fraction has a zero denominator. -/
def QuorumRule.countAt : QuorumRule → Nat → Option Nat
  | .fixedCount m _, _ => some m
  | .fraction num den roundUp _, seats =>
    if den = 0 then none
    else
      match roundUp with
      | true => some ((seats * num + (den - 1)) / den)
      | false => some (seats * num / den)
  | .strictMajority _, seats => some (seats / 2 + 1)
  | .delegatedToRules, _ => none

/-- The exact statutory membership, where the Act fixes one (`minSeats = maxSeats`). -/
def exactSeats (b : StatutoryBoard) : Option Nat :=
  match b.minSeats, b.maxSeats with
  | some lo, some hi => if lo = hi then some lo else none
  | _, _ => none

/-- Least quorum of a registered organ, computable only from the Act: a fixed count needs no seat
number; a fraction or majority needs the Act to fix the membership exactly. -/
def minQuorum (b : StatutoryBoard) : Option Nat :=
  match b.quorum with
  | .fixedCount m _ => some m
  | .delegatedToRules => none
  | q =>
    match exactSeats b with
    | some n => q.countAt n
    | none => none

/-- Division-free statement of the quorum rule itself: do `present` members out of `seats`, with or
without the chair, satisfy the Act? Attendance above the membership (`seats < present`) and a
fraction with a zero denominator are rejected outright, and a quorum the Act does not fix is never
certified from the Act alone.

`chairPresent` means "the Chairman limb of this Act's quorum is satisfied"; it is ignored unless the
rule has `requiresChair = true`. Who satisfies it is fixed by each Act, not by this function:

| Body | Provision | `chairPresent` is true when ... |
|------|-----------|---------------------------------|
| SUPARCO | s. 10(3) | the Chairman is present in person (s. 10(4) lets an authorised or elected member *preside* in his absence, but the quorum clause names only the Chairman) |
| WAPDA | s. 7(2) | the Chairman, "or in his absence a Member authorised by him", is present |
| RRA | ss. 4(1), 3(13) | the Chairman, or the Vice-Chairman acting as Chairman, is present and not interested (`rraQuorumMet`) |
| TDAP | s. 13(2) | the Chairman is present in person, on the literal reading (`tdapChairLimb` for the s. 12(7) reading) |
| Civil Aviation Authority (1982) | s. 7(6) | the Chairman, "or, in his absence, a member authorised by him in this behalf", is present |
| NGRA | s. 3(7) | the Chairman, or the member appointed by the Federal Government to act as Chairman, is present (`ngraQuorumMet`) |

The person satisfying the limb is counted in `present`. -/
def QuorumRule.metBy (q : QuorumRule) (seats present : Nat) (chairPresent : Bool) : Bool :=
  decide (present ≤ seats) &&
    match q with
    | .fixedCount m rc => decide (m ≤ present) && (!rc || chairPresent)
    | .fraction num den true rc =>
      decide (0 < den) && decide (seats * num ≤ present * den) && (!rc || chairPresent)
    | .fraction num den false rc =>
      decide (0 < den) && decide (seats * num < (present + 1) * den) && (!rc || chairPresent)
    | .strictMajority rc => decide (seats < 2 * present) && (!rc || chairPresent)
    | .delegatedToRules => false

/-- A rule that can be met by a body of `seats` members: a fixed count within the membership, a
fraction not above one with a positive denominator, or a majority of a non-empty body. -/
def QuorumRule.wellFormedAt (q : QuorumRule) (seats : Nat) : Prop :=
  match q with
  | .fixedCount m _ => m ≤ seats
  | .fraction num den _ _ => 0 < den ∧ num ≤ den
  | .strictMajority _ => 0 < seats
  | .delegatedToRules => False

/-- **Guard.** No quorum is ever certified with more members present than the body has seats. -/
theorem metBy_within_seats (q : QuorumRule) (seats p : Nat) (chair : Bool)
    (h : q.metBy seats p chair = true) : p ≤ seats :=
  of_decide_eq_true (band_left h)

/-- **Guard.** Attendance above the membership is rejected, whatever the rule. -/
theorem metBy_rejects_overfull (q : QuorumRule) (seats p : Nat) (chair : Bool)
    (h : seats < p) : q.metBy seats p chair = false := by
  unfold QuorumRule.metBy
  exact band_false_left _ (decide_eq_false (Nat.not_le_of_gt h))

/-- **Guard.** A fraction with a zero denominator is malformed and is never met. -/
theorem metBy_rejects_zero_den (num : Nat) (ru rc : Bool) (seats p : Nat) (chair : Bool) :
    (QuorumRule.fraction num 0 ru rc).metBy seats p chair = false := by
  apply not_true_eq_false'
  intro h
  have hm := band_right h
  cases ru with
  | true =>
    have h' : (decide (0 < 0) && decide (seats * num ≤ p * 0) && (!rc || chair)) = true := hm
    exact Nat.lt_irrefl 0 (of_decide_eq_true (band_left (band_left h')))
  | false =>
    have h' : (decide (0 < 0) && decide (seats * num < (p + 1) * 0) && (!rc || chair)) = true := hm
    exact Nat.lt_irrefl 0 (of_decide_eq_true (band_left (band_left h')))

/-- A delegated quorum is never certified from the Act alone. -/
theorem metBy_delegated_never (seats p : Nat) (chair : Bool) :
    QuorumRule.delegatedToRules.metBy seats p chair = false := by
  unfold QuorumRule.metBy
  cases decide (p ≤ seats) <;> rfl

/-- Where the Act names the chair as part of the quorum, no attendance without the chair is a
quorum, however large. -/
theorem metBy_needs_chair (q : QuorumRule) (seats p : Nat) (hq : q.requiresChair = true) :
    q.metBy seats p false = false := by
  apply not_true_eq_false'
  intro h
  have hm := band_right h
  cases q with
  | fixedCount m rc =>
    have hrc : rc = true := hq
    have h' : (decide (m ≤ p) && (!rc || false)) = true := hm
    have h2 := band_right h'
    rw [hrc] at h2
    exact Bool.noConfusion h2
  | fraction num den ru rc =>
    have hrc : rc = true := hq
    cases ru with
    | true =>
      have h' : (decide (0 < den) && decide (seats * num ≤ p * den) && (!rc || false)) = true := hm
      have h2 := band_right h'
      rw [hrc] at h2
      exact Bool.noConfusion h2
    | false =>
      have h' : (decide (0 < den) && decide (seats * num < (p + 1) * den) &&
          (!rc || false)) = true := hm
      have h2 := band_right h'
      rw [hrc] at h2
      exact Bool.noConfusion h2
  | strictMajority rc =>
    have hrc : rc = true := hq
    have h' : (decide (seats < 2 * p) && (!rc || false)) = true := hm
    have h2 := band_right h'
    rw [hrc] at h2
    exact Bool.noConfusion h2
  | delegatedToRules => exact Bool.noConfusion hq

/-- **Monotonicity.** More members present (up to the full membership) never loses a quorum. -/
theorem metBy_mono (q : QuorumRule) (seats p p' : Nat) (chair : Bool) (hp : p ≤ p')
    (hs : p' ≤ seats) (h : q.metBy seats p chair = true) : q.metBy seats p' chair = true := by
  have hm := band_right h
  apply band_intro (decide_eq_true hs)
  cases q with
  | fixedCount m rc =>
    have h' : (decide (m ≤ p) && (!rc || chair)) = true := hm
    exact band_intro
      (decide_eq_true (Nat.le_trans (of_decide_eq_true (band_left h')) hp)) (band_right h')
  | fraction num den ru rc =>
    cases ru with
    | true =>
      have h' : (decide (0 < den) && decide (seats * num ≤ p * den) && (!rc || chair)) = true := hm
      exact band_intro (band_intro (band_left (band_left h'))
        (decide_eq_true (Nat.le_trans (of_decide_eq_true (band_right (band_left h')))
          (Nat.mul_le_mul_right den hp)))) (band_right h')
    | false =>
      have h' : (decide (0 < den) && decide (seats * num < (p + 1) * den) &&
          (!rc || chair)) = true := hm
      exact band_intro (band_intro (band_left (band_left h'))
        (decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true (band_right (band_left h')))
          (Nat.mul_le_mul_right den (Nat.succ_le_succ hp))))) (band_right h')
  | strictMajority rc =>
    have h' : (decide (seats < 2 * p) && (!rc || chair)) = true := hm
    exact band_intro
      (decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true (band_left h'))
        (Nat.mul_le_mul_left 2 hp))) (band_right h')
  | delegatedToRules => exact hm

/-- Every well-formed rule is met when the whole body attends with its chair: no such quorum is
impossible to form. -/
theorem full_attendance_meets_quorum (q : QuorumRule) (seats : Nat)
    (h : q.wellFormedAt seats) : q.metBy seats seats true = true := by
  apply band_intro (decide_eq_true (Nat.le_refl seats))
  cases q with
  | fixedCount m rc =>
    have h' : m ≤ seats := h
    exact band_intro (decide_eq_true h') (chair_clause_true rc)
  | fraction num den ru rc =>
    have h' : 0 < den ∧ num ≤ den := h
    have hle : seats * num ≤ seats * den := Nat.mul_le_mul_left seats h'.2
    cases ru with
    | true =>
      exact band_intro (band_intro (decide_eq_true h'.1) (decide_eq_true hle))
        (chair_clause_true rc)
    | false =>
      have hlt : seats * den < (seats + 1) * den := by
        rw [z_add_mul, Nat.one_mul]
        exact Nat.lt_add_of_pos_right h'.1
      exact band_intro (band_intro (decide_eq_true h'.1)
        (decide_eq_true (Nat.lt_of_le_of_lt hle hlt))) (chair_clause_true rc)
  | strictMajority rc =>
    have h' : 0 < seats := h
    have hlt : seats < 2 * seats := by
      rw [Nat.two_mul]
      exact Nat.lt_add_of_pos_right h'
    exact band_intro (decide_eq_true hlt) (chair_clause_true rc)
  | delegatedToRules => exact False.elim h

/-- A rounded-up fraction is never weaker than the rounded-down one: whatever attendance meets the
ceiling reading also meets the floor reading. -/
theorem roundUp_implies_roundDown (num den : Nat) (rc : Bool) (seats p : Nat) (chair : Bool)
    (h : (QuorumRule.fraction num den true rc).metBy seats p chair = true) :
    (QuorumRule.fraction num den false rc).metBy seats p chair = true := by
  have hm := band_right h
  have h' : (decide (0 < den) && decide (seats * num ≤ p * den) && (!rc || chair)) = true := hm
  have hden : 0 < den := of_decide_eq_true (band_left (band_left h'))
  have hle : seats * num ≤ p * den := of_decide_eq_true (band_right (band_left h'))
  have hlt : p * den < (p + 1) * den := by
    rw [z_add_mul, Nat.one_mul]
    exact Nat.lt_add_of_pos_right hden
  exact band_intro (band_left h)
    (band_intro (band_intro (decide_eq_true hden)
      (decide_eq_true (Nat.lt_of_le_of_lt hle hlt))) (band_right h'))

/-! ## 3. Tenure arithmetic -/

/-- Longest service the cap on terms allows, in years: `termYears × maxTerms`; `none` when the Act
puts no cap on the number of terms. For a consecutive-terms cap this is the longest unbroken run
(the Act does not bar a return after a break); for a lifetime cap it is the longest service ever. -/
def maxServiceYears (t : TenureRule) : Option Nat :=
  match t.maxTerms with
  | some k => some (t.termYears * k)
  | none => none

/-- Longest service in a lifetime, where the Act words its cap as absolute; `none` otherwise. -/
def lifetimeServiceYears (t : TenureRule) : Option Nat :=
  if t.isLifetimeCap then maxServiceYears t else none

/-- First whole age at which a person can no longer hold office under the Act's age limit:
`retirementAge` itself where office ends "on attaining" it, one more where it is a maximum age that
may itself still be held (`ageInclusive`). `none` when the Act has no general age limit. -/
def ageCeiling (t : TenureRule) : Option Nat :=
  match t.retirementAge with
  | some r => some (cond t.ageInclusive (r + 1) r)
  | none => none

/-- **Maximum continuous (single-run) service before the age limit**, in whole years, for a person
first appointed at whole age `startAge` (age last birthday): the run the cap on terms allows
(`maxServiceYears`), cut short at the age ceiling (`ageCeiling`) where the Act has an age limit.

How to read the result:
* It is an upper bound on one unbroken run, assuming every re-appointment the Act permits is made.
* Where the cap is on *consecutive* terms (`isLifetimeCap = false`) it does **not** bar a return
  after a break, so the figure is not a lifetime total; only `lifetimeServiceYears` is.
* `some 0` means the person has already reached the age ceiling (`ageCeiling ≤ startAge`):
  ineligible, or the office has already ended — not "a term of zero years"
  (`effective_zero_at_age_ceiling`).
* `none` means the Act has neither a cap on terms nor an age limit: service is unbounded on the
  Act's own text. -/
def effectiveServiceYears (t : TenureRule) (startAge : Nat) : Option Nat :=
  match maxServiceYears t, ageCeiling t with
  | some m, some c => some (min m (c - startAge))
  | some m, none => some m
  | none, some c => some (c - startAge)
  | none, none => none

/-- An age limit can only shorten service, never extend it beyond the term cap. -/
theorem effective_le_max (t : TenureRule) (startAge m e : Nat)
    (hm : maxServiceYears t = some m) (he : effectiveServiceYears t startAge = some e) :
    e ≤ m := by
  unfold effectiveServiceYears at he
  rw [hm] at he
  cases hc : ageCeiling t with
  | none =>
    rw [hc] at he
    have e1 : m = e := Option.some.inj he
    exact Nat.le_of_eq e1.symm
  | some c =>
    rw [hc] at he
    have e1 : min m (c - startAge) = e := Option.some.inj he
    rw [← e1]
    exact z_min_le_left m (c - startAge)

/-- Nobody appointed below the age ceiling serves past it. -/
theorem effective_within_age_ceiling (t : TenureRule) (startAge c e : Nat)
    (hc : ageCeiling t = some c) (ha : startAge ≤ c)
    (he : effectiveServiceYears t startAge = some e) : startAge + e ≤ c := by
  have hsum : startAge + (c - startAge) = c := by
    rw [Nat.add_comm]
    exact z_sub_add_cancel ha
  unfold effectiveServiceYears at he
  rw [hc] at he
  cases hm : maxServiceYears t with
  | none =>
    rw [hm] at he
    have e1 : c - startAge = e := Option.some.inj he
    rw [← e1]
    exact Nat.le_of_eq hsum
  | some m =>
    rw [hm] at he
    have e1 : min m (c - startAge) = e := Option.some.inj he
    rw [← e1]
    exact Nat.le_trans
      (Nat.add_le_add_left (z_min_le_right m (c - startAge)) startAge) (Nat.le_of_eq hsum)

private theorem sub_eq_zero_of_le' {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction b generalizing a with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_sub (b + 1)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

/-- A person who has already reached the age ceiling has no service left: `some 0`, meaning
ineligible or expired. -/
theorem effective_zero_at_age_ceiling (t : TenureRule) (startAge c : Nat)
    (hc : ageCeiling t = some c) (ha : c ≤ startAge) :
    effectiveServiceYears t startAge = some 0 := by
  have hz : c - startAge = 0 := sub_eq_zero_of_le' ha
  unfold effectiveServiceYears
  rw [hc]
  cases hm : maxServiceYears t with
  | none => exact congrArg some hz
  | some m =>
    have h0 : min m (c - startAge) ≤ 0 :=
      Nat.le_trans (z_min_le_right m (c - startAge)) (Nat.le_of_eq hz)
    exact congrArg some (Nat.eq_zero_of_le_zero h0)

/-- The two ways an Act words an age limit: "on attaining" age `r` the ceiling is `r`; a maximum age
`r` that may still be held gives the ceiling `r + 1`. -/
theorem ageCeiling_by_wording (termYears : Nat) (c : Bool) (k : Option Nat) (l : Bool) (r : Nat) :
    ageCeiling { termYears := termYears, isCeiling := c, maxTerms := k, isLifetimeCap := l,
                 retirementAge := some r } = some r ∧
    ageCeiling { termYears := termYears, isCeiling := c, maxTerms := k, isLifetimeCap := l,
                 retirementAge := some r, ageInclusive := true } = some (r + 1) :=
  ⟨rfl, rfl⟩

/-- A lifetime cap is the term cap itself: it never allows more than `termYears × maxTerms`. -/
theorem lifetime_le_max (t : TenureRule) (l : Nat) (h : lifetimeServiceYears t = some l) :
    maxServiceYears t = some l := by
  unfold lifetimeServiceYears at h
  cases hl : t.isLifetimeCap with
  | false => rw [hl] at h; exact Option.noConfusion h
  | true => rw [hl] at h; exact h

/-! ## 4. The registry -/

/-! ### 4.1 Pakistan Madrasah Education (Establishment and Affiliation of Model Dini Madaris) Board
Ordinance, 2001 -/

def madrasahCompositionText : StatutoryText :=
  { act := "Pakistan Madrasah Education Board Ordinance, 2001"
    citation := "Section 4(1)-(2)"
    pdfFile := madrasahPdf
    pdfPage := 5
    verbatim := "4. Composition of the Board.—(1) The Board shall consist of the following members, to be appointed by the Federal Government, namely:— | Provincial Education Secretaries of all the four Provinces. | two representatives of the Ministry of Science and Technology | (2) A member, other than an ex officio member, unless earlier removed shall hold office during the pleasure of the Federal Government" }

def madrasahMeetingsText : StatutoryText :=
  { act := "Pakistan Madrasah Education Board Ordinance, 2001"
    citation := "Section 7(1) proviso, 7(3)-(4)"
    pdfFile := madrasahPdf
    pdfPage := 8
    verbatim := "Provided that not more than six months shall intervene between the two meetings of the Board | (3) One half of the total members of the Board shall constitute a quorum for the meeting of the Board, a fraction being counted as one. (4) The decision of the Board shall be taken by the majority of its members present and voting, and in case of a tie, the Chairman shall have a casting vote." }

/-- The Pakistan Madrasah Education Board: twenty-one members appointed by the Federal Government
(s. 4(1): clauses (i)–(vii) one each, (viii) two Ulema, (ix)–(x) one each, (xi) the Education
Secretaries "of all the four Provinces", (xii)–(xv) one each, (xvi) two representatives of the
Ministry of Science and Technology). Members other than ex officio hold office at the pleasure of the
Federal Government (s. 4(2)), so no term is fixed. Quorum: one half of the total members, **"a
fraction being counted as one"** (s. 7(3)) — the only quorum in this batch whose Act states the
ceiling in terms: 21 members give 10½, counted as 11. Chairman's casting vote (s. 7(4)).

Meetings: the Act states no count, but "not more than six months shall intervene between the two
meetings" (s. 7(1) proviso). That guarantees at least one meeting in every calendar year (a single
meeting in mid-year, flanked by meetings on the last day of the previous year and in the first days
of the next, satisfies the proviso), so `meetingsPerYearMin` is the guaranteed `1`; the gap itself is
`madrasahMaxMonthsBetweenMeetings`. -/
def madrasahBoard : StatutoryBoard :=
  { name := "Pakistan Madrasah Education Board"
    act := "Pakistan Madrasah Education Board Ordinance, 2001"
    bodyName := "Board"
    minSeats := some 21
    maxSeats := some 21
    quorum := .fraction 1 2 true false
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := some 1 }

/-- Longest permitted interval between two meetings of the Madrasah Board (s. 7(1) proviso). -/
def madrasahMaxMonthsBetweenMeetings : Nat := 6

/-! ### 4.2 Pakistan Medical Commission Act, 2020 (repealed) -/

def pmcCompositionText : StatutoryText :=
  { act := "Pakistan Medical Commission Act, 2020"
    citation := "Section 4(1)-(2)"
    pdfFile := pmcPdf
    pdfPage := 4
    verbatim := "4. Composition of the Council.—(1) The Council shall comprise the following members to be notified after approval by the Prime Minister of Pakistan in the official Gazette, namely: | three members of civil society who shall be nominated by the Prime Minister of Pakistan | three members being licensed medical practitioners with at least fifteen years experience of outstanding merit | one member being a licensed dentist with at least fifteen years experience of outstanding merit | one member being the Surgeon General of the armed forces medical service or his nominee; and | the Secretary of the Division. | (2) After the notification of the members of the Council, the Division shall forthwith and not later than fifteen days of the issuance of notification, call the first meeting of the newly constituted Council. A minimum of seven members of the Council shall constitute a quorum for the purposes of the meeting of the Council." }

def pmcTermText : StatutoryText :=
  { act := "Pakistan Medical Commission Act, 2020"
    citation := "Sections 4(5), 6(1)"
    pdfFile := pmcPdf
    pdfPage := 5
    verbatim := "(5) The Council shall be deemed to be not properly constituted if its membership falls below six members. | 6. Terms of office.—(1) The term of a member nominated to the Council shall be three years unless earlier withdrawn by the nominating or appointing authority. No member of the Council shall serve for more than two terms." }

def pmcMeetingText : StatutoryText :=
  { act := "Pakistan Medical Commission Act, 2020"
    citation := "Section 7(1)-(2)"
    pdfFile := pmcPdf
    pdfPage := 6
    verbatim := "7. Meeting of the Council.—(1) The Council shall meet at least once in three months | (2) A minimum of six members of the Council shall form a quorum, except an elective meeting and all of the acts of the Council shall be decided by a majority of the members present and voting." }

def pmcRepealText : StatutoryText :=
  { act := "Pakistan Medical and Dental Council Act, 2022"
    citation := "Section 51(1)"
    pdfFile := pmdcPdf
    pdfPage := 25
    verbatim := "51. Repeals and Savings.—(1) Subject to section 6 of the General Clauses Act, 1897 (X of 1897), the Pakistan Medical Commission Act, 2020 (XXXIII of 2020) hereinafter referred to as the repealed Act, shall stand repealed." }

/-- The Medical and Dental Council of the Pakistan Medical Commission. **Repealed:** the Pakistan
Medical Commission Act, 2020 "shall stand repealed" under s. 51(1) of the Pakistan Medical and Dental
Council Act, 2022 (`pmcRepealText`); the entry records the 2020 Act as printed in the Pakistan Code
PDF, which is the Gazette print of 24 September 2020.

Nine members (s. 4(1): three from civil society, three medical practitioners, one dentist, the
Surgeon General or his nominee, and the Secretary of the Division). Three-year term, and "No member
of the Council shall serve for more than two terms" (s. 6(1)) — an absolute, lifetime cap. At least
once in three months (s. 7(1)). No casting vote.

**Anomaly — two quorum figures.** The Act states two figures and does not reconcile them.
* Section 4(2): "... call the first meeting of the newly constituted Council. A minimum of seven
  members of the Council shall constitute a quorum for the purposes of the meeting of the Council."
  The sentence follows the one about the first meeting and may be confined to it, but its own words
  are general ("the meeting of the Council").
* Section 7(2), under the heading "Meeting of the Council": "A minimum of six members of the Council
  shall form a quorum, except an elective meeting". It is general but excepts "an elective
  meeting", for which neither section states a figure.

The `quorum` field records the six of s. 7(2), the section on meetings; the seven of s. 4(2) is kept
beside it as `pmcSection4Quorum`, and `pmc_two_quorums` shows that a meeting of six satisfies the
one figure and not the other. Nothing here decides which governs a given meeting. Separately, the
Council is "not properly constituted" below six members (s. 4(5), `pmcConstitutionFloor`), so the
s. 7(2) quorum equals the constitution floor. -/
def pmcCouncil : StatutoryBoard :=
  { name := "Pakistan Medical Commission"
    act := "Pakistan Medical Commission Act, 2020"
    bodyName := "Medical and Dental Council"
    minSeats := some 9
    maxSeats := some 9
    quorum := .fixedCount 6 false
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := true,
        retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 4 }

/-- The quorum figure stated in s. 4(2), in the sub-section that provides for the first meeting of
the newly constituted Council. Whether it is confined to that meeting is not settled by the text. -/
def pmcSection4Quorum : Nat := 7

/-- Membership below which the Council "shall be deemed to be not properly constituted" (s. 4(5)). -/
def pmcConstitutionFloor : Nat := 6

/-! ### 4.3 Pakistan National Accreditation Council Act, 2017 -/

def pnacCompositionText : StatutoryText :=
  { act := "Pakistan National Accreditation Council Act, 2017"
    citation := "Section 7(1)(a)-(f)"
    pdfFile := pnacPdf
    pdfPage := 4
    verbatim := "7. Composition of the Board of Governors.__ (1) The Board of Governors shall consist of following:— | Minister for Science and Technology. | Secretary Science and Technology Division." }

def pnacProcedureText : StatutoryText :=
  { act := "Pakistan National Accreditation Council Act, 2017"
    citation := "Sections 7(1)(g)-(i), 9(1), 9(3), 10(2)-(3)"
    pdfFile := pnacPdf
    pdfPage := 5
    verbatim := "Presidents Provincial Chamber of Commerce and Industry or their nominees. | 9. Terms of office of members.— (1) Save as hereinafter provided, a person, who becomes or is nominated to be, a member by virtue of his holding an office or appointment, shall cease to be a member as and when he ceases to hold that office or appointment. | (3) The Federal Government may, by notification in the Official Gazette increase or decrease the number of members of the Board. | provided that at least one meeting shall be held in a calendar year. (3) At least five members shall constitute quorum for a meeting of the Board." }

/-- The Board of Governors of the Pakistan National Accreditation Council. The Act lists the
Minister for Science and Technology (Chairman), Secretaries and nominees, the President of the FPCCI,
"Presidents Provincial Chamber of Commerce and Industry or their nominees" (a number it does not
state) and the Director-General (s. 7(1)), and the Federal Government may increase or decrease the
number by notification (s. 9(3)): no seat bound. Every member sits by virtue of an office (s. 9(1)),
so no term. At least five members are a quorum (s. 10(3)); at least one meeting in a calendar year
(s. 10(2)). No casting vote. -/
def pnacBoard : StatutoryBoard :=
  { name := "Pakistan National Accreditation Council"
    act := "Pakistan National Accreditation Council Act, 2017"
    bodyName := "Board of Governors"
    minSeats := none
    maxSeats := none
    quorum := .fixedCount 5 false
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := some 1 }

/-! ### 4.4 Pakistan National Council of the Arts Act, 1973 -/

def pncaBoardText : StatutoryText :=
  { act := "Pakistan National Council of the Arts Act, 1973"
    citation := "Section 4(1)-(3)"
    pdfFile := pncaPdf
    pdfPage := 3
    verbatim := "4. Board of Governors.— (1) The management, overall control and supervision of the affairs of the council shall vest in a Board of Governor consisting of the following members, namely:— | the Minister of State for Culture, who shall also be the Vice-Chairman: Provided that, if there is no such Minister of State; the Federal Government may nominate any member of the Board to be the Vice-Chairman; | twenty persons, including five women, eminent in the fields or art and culture, to be nominated by the Chairman; and | a member-secretary to be appointed by the Chairman | (2) The Board of Governors shall have power to co-opt. members from amongst persons who are specialists in their respective field | (3) The members of the Board, excepting the ex-officio members, shall hold office for a term of three years and shall be eligible for re-election or re-nomination, as the case may be." }

/-- The Board of Governors of the Pakistan National Council of the Arts: thirty-one seats (s. 4(1):
ten office-holders in clauses (a)–(j), "twenty persons, including five women" in clause (k), and a
member-secretary in clause (l)); co-opted specialists are not counted (s. 4(2)). Three-year terms,
renewable without limit (s. 4(3)). The Act fixes no quorum, no casting vote and no meeting
frequency; the Council's regulations (s. 11) may.

**Seat count — 31 or 30.** Clause (b) is "the Minister of State for Culture, who shall also be the
Vice-Chairman", with the proviso that "if there is no such Minister of State; the Federal Government
may nominate any member of the Board to be the Vice-Chairman". When there is no Minister of State,
clause (b) adds nobody and the Board has thirty members (`pncaSeatsWithoutMinisterOfState`). The
entry records the thirty-one seats the section lists. -/
def pncaBoard : StatutoryBoard :=
  { name := "Pakistan National Council of the Arts"
    act := "Pakistan National Council of the Arts Act, 1973"
    bodyName := "Board of Governors"
    minSeats := some 31
    maxSeats := some 31
    quorum := .delegatedToRules
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Members of the PNCA Board when there is no Minister of State for Culture: clause (b) of s. 4(1)
then adds no member, the Vice-Chairman being nominated from the other thirty. -/
def pncaSeatsWithoutMinisterOfState : Nat := 30

/-! ### 4.5 Pakistan National Shipping Corporation Ordinance, 1979 -/

def pnscBoardText : StatutoryText :=
  { act := "Pakistan National Shipping Corporation Ordinance, 1979"
    citation := "Sections 14(1), 14(4), 15(1)"
    pdfFile := pnscPdf
    pdfPage := 8
    verbatim := "14. Board.—(1) The Board shall consist of— | Chief executive officer of the Corporation | Two directors to be elected by the minority shareholders in the prescribed manner | Four independent directors of known integrity and eminence to be appointed by the Federal Government in accordance with the SOE Act | (4) Subject to section 12 of the SOE Act, the Federal Government may, by notification in the official Gazette, increase or decrease the number of directors of the Board subject to having the independent members in majority and that the quorum shall be adjusted accordingly. | 15. Term of office of Directors, etc.⸺(1) Every appointed Director shall hold office for a term of three years from the date of his appointment, and shall be eligible for re-appointment" }

def pnscElectedTermText : StatutoryText :=
  { act := "Pakistan National Shipping Corporation Ordinance, 1979"
    citation := "Section 15(2)"
    pdfFile := pnscPdf
    pdfPage := 9
    verbatim := "(2) An elected Director shall hold office for a period of three years from the date of his election, and shall be eligible for re-election" }

def pnscQuorumText : StatutoryText :=
  { act := "Pakistan National Shipping Corporation Ordinance, 1979"
    citation := "Section 23"
    pdfFile := pnscPdf
    pdfPage := 11
    verbatim := "23. Meetings of the Board.⸺Subject to the provisions of the SOE Act, including section 22 thereof, the quorum of a Board’s meeting shall not be less than six members, including not less than three independent directors and one ex-officio director, present personally or through video-link." }

/-- The Board of the Pakistan National Shipping Corporation. Section 14(1) (as substituted by Act VII
of 2024) lists ten directors: an independent Chairperson, two ex-officio Additional Secretaries, the
chief executive officer, two directors elected by minority shareholders and four independent
directors (`pnscEnactedSeats`). The Federal Government may by notification increase or decrease the
number "subject to having the independent members in majority and that the quorum shall be adjusted
accordingly" (s. 14(4)): no seat bound. Appointed and elected directors serve three years and are
eligible again — **without limit on the Ordinance's own text** (s. 15); for independent directors
SOE Act s. 12(4) then caps service (§4.26). Quorum: not less than six members, including not less
than three independent directors and one ex-officio director (s. 23) — the composition limb is
`pnscQuorumMet`.

**Quorum after a change in the number of directors.** The six, three and one of s. 23 are stated for
the Board as s. 14(1) constitutes it. Section 14(4) requires that on any increase or decrease "the
quorum shall be adjusted accordingly", but the Ordinance does not say to what; s. 23 itself only
sets a floor ("shall not be less than"). The entry therefore records the s. 23 figures and
`pnscQuorumMet` takes the current number of directors as a parameter without rescaling them.

**SOE Act overlay.** Section 23 opens "Subject to the provisions of the SOE Act, including section
22 thereof". The Ordinance itself gives no casting vote and no meeting frequency, and that is what
`hasCastingVote := false` and `meetingsPerYearMin := none` record; SOE Act s. 22(3) gives the
Chairman a casting vote and s. 22(1)(a) requires the Board of a company to meet at least once in
every two months (§4.26, `soe_overlay_on_postal_and_pnsc`). -/
def pnscBoard : StatutoryBoard :=
  { name := "Pakistan National Shipping Corporation"
    act := "Pakistan National Shipping Corporation Ordinance, 1979"
    bodyName := "Board of Directors"
    minSeats := none
    maxSeats := none
    quorum := .fixedCount 6 false
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Directors of the PNSC Board as listed in s. 14(1) (as substituted by Act VII of 2024), before any
notification under s. 14(4): 1 + 2 + 1 + 2 + 4. -/
def pnscEnactedSeats : Nat := 10

/-- The full s. 23 quorum of a Board of `seats` directors: at least six directors present and not
more than the Board has, of whom at least three are independent and at least one is ex officio
(the two groups are disjoint and counted within `present`). `seats` is the number of directors for
the time being — `pnscEnactedSeats` unless changed under s. 14(4), in which case the s. 23 figures
are themselves to be "adjusted accordingly" in a way the Ordinance does not state. -/
def pnscQuorumMet (seats present independentPresent exOfficioPresent : Nat) : Bool :=
  pnscBoard.quorum.metBy seats present true && decide (3 ≤ independentPresent) &&
    decide (1 ≤ exOfficioPresent) && decide (independentPresent + exOfficioPresent ≤ present)

/-! ### 4.6 Pakistan Nursing and Midwifery Council Act, 2026 -/

def pnmcEstablishmentText : StatutoryText :=
  { act := "Pakistan Nursing and Midwifery Council Act, 2026"
    citation := "Section 4(1)"
    pdfFile := pnmcPdf
    pdfPage := 7
    verbatim := "4. Establishment of the Council.— (1) Upon the commencement of this Act, the Pakistan Nursing and Midwifery Council shall stand established. The Council shall consist of following nineteen members appointed by the Prime Minister upon recommendations of the Division concerned, namely:—" }

def pnmcCompositionText : StatutoryText :=
  { act := "Pakistan Nursing and Midwifery Council Act, 2026"
    citation := "Section 4(1)(a)-(g)"
    pdfFile := pnmcPdf
    pdfPage := 8
    verbatim := "Nominee of the Secretary of the Division concerned, not below the rank of BS-20; | Chief Nursing Administrator, by whatever name called, of the Armed Forces Nursing Service; | Director General Health, MNHSRC; | Director General of Nursing of each province; | One senior nurse from the faculty of the academic institute imparting nursing education from the public or private sector to be nominated by each provincial Health Department and Department of Health, Gilgit-Baltistan and two senior nurses from Islamabad Capital Territory (ICT) to be nominated by the Division concerned. | One senior midwife or LHV to be nominated by | Three members appointed by the Prime Minister on the recommendation of the Division concerned" }

def pnmcEligibilityText : StatutoryText :=
  { act := "Pakistan Nursing and Midwifery Council Act, 2026"
    citation := "Section 4(1) proviso, 4(3), 4(4) proviso"
    pdfFile := pnmcPdf
    pdfPage := 9
    verbatim := "Provided that at least thirty-three percent representation of the Council shall be women. | (3) No member mentioned at S. No. (f) to (h) in sub-section (1) shall be appointed | Provided that the maximum age for a member of the Council shall be sixty-six years." }

def pnmcTermText : StatutoryText :=
  { act := "Pakistan Nursing and Midwifery Council Act, 2026"
    citation := "Section 7(1) and proviso, 7(4)"
    pdfFile := pnmcPdf
    pdfPage := 13
    verbatim := "7. Term of office of members.—(1) A member of the Council, other than an ex officio member, shall hold the office for a term of three years from the date of his notification by the Division concerned: Provided that the term of a member shall not exceed the term of the Council. | (4) A nominated member shall be eligible for re-nomination but not for more than two consecutive terms." }

def pnmcMeetingsText : StatutoryText :=
  { act := "Pakistan Nursing and Midwifery Council Act, 2026"
    citation := "Section 10(1), 10(4)-(5)"
    pdfFile := pnmcPdf
    pdfPage := 14
    verbatim := "10. Meetings of the Council.— (1) The Council shall, for the purpose of transacting its business, meet at least once every three months | (4) One third of the total members shall form a quorum for the meeting of the Council. | (5) The decision of the Council shall be taken by the majority of its members present and voting, and in case of a tie, the Chair of such meeting shall have a casting vote." }

/-- The Pakistan Nursing and Midwifery Council: "nineteen members" (s. 4(1)). Three-year term
(s. 7(1)), which "shall not exceed the term of the Council" (s. 7(1) proviso — a limit not recorded
in `tenure`); re-nomination "but not for more than two consecutive terms" (s. 7(4)) — a
consecutive, not a lifetime, cap. Quorum: one third of the total members (s. 10(4)); the Act is
silent on rounding and the ceiling is the plain reading: 19/3 = 6⅓, so 7. Meets at least once every
three months (s. 10(1)); the chair of the meeting has a casting vote (s. 10(5)).

**Age limit — a maximum age, not a retirement age.** The proviso to s. 4(4) reads "the maximum age
for a member of the Council shall be sixty-six years". Unlike "on attaining the age of sixty-five
years" (PPIB s. 7(6), RRA s. 3(9), NGRA s. 3(8)), this does not end office *at* the stated age: a
member aged sixty-six is at the maximum, not over it. It is recorded as `retirementAge := some 66`
with `ageInclusive := true`, so that `ageCeiling` is 67: a member may serve while aged sixty-six
and ceases on turning sixty-seven (`pnmc_service_by_age`). The proviso sits in the sub-section on
eligibility for membership and speaks of "a member of the Council" without distinguishing nominated
from ex-officio members.

**Anomaly — nineteen stated, eighteen enumerated.** The clauses of s. 4(1) give: (a)–(c) one each;
(d) the Director General of Nursing "of each province" (four); (e) one senior nurse per provincial
Health Department and Gilgit-Baltistan (five) and two from Islamabad (two); (f) one midwife or LHV;
(g) three Prime Minister's appointees — eighteen, counting four Provinces
(`pnmcEnumeratedSeats`). Section 4(3) also refers to "S. No. (f) to (h)", but the table has no clause
(h). The entry records the Act's own figure, nineteen. -/
def pnmcCouncil : StatutoryBoard :=
  { name := "Pakistan Nursing and Midwifery Council"
    act := "Pakistan Nursing and Midwifery Council Act, 2026"
    bodyName := "Council"
    minSeats := some 19
    maxSeats := some 19
    quorum := .fraction 1 3 true false
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
        retirementAge := some 66, ageInclusive := true }
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-- Seats obtained by adding up the clauses of s. 4(1), reading "each province" as the four
Provinces: 3 + 4 + (5 + 2) + 1 + 3. -/
def pnmcEnumeratedSeats : Nat := 3 + 4 + (5 + 2) + 1 + 3

/-! ### 4.7 Pakistan Ordnance Factories Board Ordinance, 1961 -/

def pofConstitutionText : StatutoryText :=
  { act := "Pakistan Ordnance Factories Board Ordinance, 1961"
    citation := "Section 3(1)"
    pdfFile := pofPdf
    pdfPage := 2
    verbatim := "3. Constitution of the Board.—(1) As soon as may be after the commencement of this Ordinance, the Federal Government shall, by notification in the official Gazette, constitute, for carrying out the purposes of this Ordinance, a Pakistan Ordnance Factories Board consisting of six members appointed by it." }

def pofProcedureText : StatutoryText :=
  { act := "Pakistan Ordnance Factories Board Ordinance, 1961"
    citation := "Sections 4(1), 5(1), 5(3)"
    pdfFile := pofPdf
    pdfPage := 3
    verbatim := "4. Terms of office of the members.— (1) A member shall hold office for a term of four years unless sooner required to vacate by the Federal Government and shall be eligible for re-appointment | 5. Meetings.— (1) No business of the Board shall be transacted except at a meeting at which a quorum of three members is present. | the Chairman or the member presiding shall have a second or casting vote." }

/-- The Pakistan Ordnance Factories Board: six members (s. 3(1), as raised from four by Ordinance
LVIII of 2001). Four-year term, re-appointment without limit (s. 4(1)). No business except at a
meeting with a quorum of three (s. 5(1), raised from two in 1983); second or casting vote of the
Chairman or member presiding (s. 5(3)). No meeting frequency. -/
def pofBoard : StatutoryBoard :=
  { name := "Pakistan Ordnance Factories Board"
    act := "Pakistan Ordnance Factories Board Ordinance, 1961"
    bodyName := "Board"
    minSeats := some 6
    maxSeats := some 6
    quorum := .fixedCount 3 false
    tenure := some
      { termYears := 4, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := none }

/-! ### 4.8 Pakistan Postal Services Management Board Ordinance, 2002 -/

def postalCompositionText : StatutoryText :=
  { act := "Pakistan Postal Services Management Board Ordinance, 2002"
    citation := "Sections 3(3), 4(1)"
    pdfFile := postalPdf
    pdfPage := 4
    verbatim := "(3) The Board shall consist of following members, namely:― | a suitable person to be appointed by the Federal Government from among the independent members | two senior technical officers of Postal Group not below the BPS-21 or equivalent | six suitable persons of eminence and known integrity to be appointed by the Federal Government | 4. Chairman.―(1) Subject to the provisions of this Ordinance, the rules and regulations made thereunder, the Chairman shall be appointed by the Federal Government from amongst the independent members of the Board." }

def postalSoeApplicationText : StatutoryText :=
  { act := "Pakistan Postal Services Management Board Ordinance, 2002"
    citation := "Sections 2(1)(j), 3A"
    pdfFile := postalPdf
    pdfPage := 4
    verbatim := "(j) “SOE Act” means the State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023). | 3A. Application of SOE Act.—Notwithstanding anything contained in this Ordinance, the SOE Act, including sections 12, 15 and 22 thereof, shall apply to the provisions of this Ordinance and in case of any inconsistency between the provisions of this Ordinance and the SOE Act, the provisions of the SOE Act shall prevail." }

def postalMeetingsText : StatutoryText :=
  { act := "Pakistan Postal Services Management Board Ordinance, 2002"
    citation := "Sections 5(1), 10(1), 10(3), 10(5)"
    pdfFile := postalPdf
    pdfPage := 5
    verbatim := "5. Appointment and term of office of members.―(1) A member other than an ex-officio member shall be appointed by the Federal Government in accordance with the provisions of the SOE Act | 10. Meetings of the Board.―(1) The Board shall meet at least once during a quarter. | (3) Not less than fifty percent of total membership of the Board including not less than three independent and one ex-officio members shall constitute quorum for a meeting of the Board. | (5) Each member shall have one vote and, in the event of an equality of votes, the Chairman shall have a casting vote." }

/-- The Pakistan Postal Services Management Board: twelve seats (s. 3(3), as substituted by Act VIII
of 2024: an independent Chairman, the Director General, two Joint Secretaries, two senior technical
officers, six independent members). Appointment, removal and term of the non-ex-officio members are
left to the SOE Act (s. 5), so the Ordinance fixes no term. Quorum: not less than fifty per cent of
the total membership, including not less than three independent and one ex-officio member
(s. 10(3)); the ceiling of one half is the plain reading (“not less than”), giving 6 of 12; the
composition limb is `postalQuorumMet`. Meets at least once during a quarter (s. 10(1)); Chairman's
casting vote (s. 10(5)).

**Seat count — 12 or 11.** Clause (a) is "a suitable person to be appointed by the Federal
Government from among the independent members" and s. 4(1) repeats that the Chairman is appointed
"from amongst the independent members of the Board". If the Chairman is one of the six independent
members of clause (f), the Board has eleven persons (`postalPersonsIfChairmanAmongSix`); if clause
(a) is a seat of its own, twelve. The entry records the twelve seats the table lists; the least
quorum is six on either count (`postal_quorum_same_on_either_seat_count`).

**SOE Act overlay.** Section 3A (`postalSoeApplicationText`) applies the SOE Act, "including
sections 12, 15 and 22 thereof", "Notwithstanding anything contained in this Ordinance", and makes
the SOE Act prevail on any inconsistency. `meetingsPerYearMin := some 4` and `hasCastingVote :=
true` are the Ordinance's own s. 10(1) and s. 10(5). SOE Act s. 22(3) gives the same casting vote;
s. 22(1)(a) requires "The Board of a company" to meet at least once in every two months — six
meetings a year, more than the Ordinance's four — though the SOE Act defines "company" as a
company incorporated under the Companies Act, 2017, which this Board is not; and s. 12(4) limits an
independent member's service (§4.26, `soe_overlay_on_postal_and_pnsc`). -/
def postalBoard : StatutoryBoard :=
  { name := "Pakistan Postal Services Management Board"
    act := "Pakistan Postal Services Management Board Ordinance, 2002"
    bodyName := "Board"
    minSeats := some 12
    maxSeats := some 12
    quorum := .fraction 1 2 true false
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-- Persons on the Postal Board if the Chairman of clause (a) is one of the six independent members
of clause (f): five ex-officio members and six independent members. -/
def postalPersonsIfChairmanAmongSix : Nat := 5 + 6

/-- Independent seats on the Postal Board at most: the Chairman (clause (a)) and the six of clause
(f). -/
def postalIndependentSeats : Nat := 1 + 6

/-- Ex-officio seats on the Postal Board (s. 3(3)(b)–(e)): 1 + 1 + 1 + 2. -/
def postalExOfficioSeats : Nat := 1 + 1 + 1 + 2

/-- The full s. 10(3) quorum of the Postal Board: the fifty-per-cent head count with at least three
independent and one ex-officio member among those present. Neither group can exceed its seats
(seven independent counting the Chairman, five ex officio), and the two are disjoint and counted
within `present`. -/
def postalQuorumMet (present independentPresent exOfficioPresent : Nat) : Bool :=
  postalBoard.quorum.metBy 12 present true && decide (3 ≤ independentPresent) &&
    decide (1 ≤ exOfficioPresent) && decide (independentPresent + exOfficioPresent ≤ present) &&
    decide (independentPresent ≤ postalIndependentSeats) &&
    decide (exOfficioPresent ≤ postalExOfficioSeats)

/-! ### 4.9 Pakistan Science Foundation Act, 1973 -/

def psfBoardText : StatutoryText :=
  { act := "Pakistan Science Foundation Act, 1973"
    citation := "Sections 5(1), 6(2), 7(1)"
    pdfFile := psfPdf
    pdfPage := 4
    verbatim := "5. Board of Trustees. The general direction, conduct and management of the affairs of the Foundation, including administration of its funds, shall vest in a Board of Trustees consisting of the following members namely:— | the Chairman; | one eminent scientist; | the Director of Finance; | the Chairman of the National Science Council; | four scientists to be nominated by the National Science Council; and | eleven eminent scientists to be nominated by the President. | (2) The Chairman shall, subject to sub-section (3), hold office for a term not exceeding three years and shall be eligible for re-appointment | 7. Members of the Board.—(1) The members of the Board, other than the ex-officio member shall, subject to sub-section (3), hold office for a term not exceeding three years and shall be eligible for re-appointment or re-nomination, as the case may be." }

def psfMeetingsText : StatutoryText :=
  { act := "Pakistan Science Foundation Act, 1973"
    citation := "Sections 8(1), 9"
    pdfFile := psfPdf
    pdfPage := 5
    verbatim := "8. Meetings of the Board.—(1) The meetings of the Board shall be held at least twice a year | 9. Quorum at the meeting of the Board. To constitute a quorum at a meeting of the Board not less than nine members shall be present." }

/-- The Board of Trustees of the Pakistan Science Foundation: nineteen members (s. 5(1): three
whole-time — Chairman, an eminent scientist, the Director of Finance — and sixteen part-time — the
Chairman of the National Science Council, four scientists it nominates, eleven nominated by the
President). Terms "not exceeding three years", renewable without limit (ss. 6(2), 7(1)): the only
term recorded as a ceiling in a `tenure` field of this batch. At least twice a year (s. 8(1)); quorum
nine (s. 9). No casting vote. -/
def psfBoard : StatutoryBoard :=
  { name := "Pakistan Science Foundation"
    act := "Pakistan Science Foundation Act, 1973"
    bodyName := "Board of Trustees"
    minSeats := some 19
    maxSeats := some 19
    quorum := .fixedCount 9 false
    tenure := some
      { termYears := 3, isCeiling := true, maxTerms := none, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 2 }

/-! ### 4.10 Pakistan Space and Upper Atmosphere Research Commission Ordinance, 1981 -/

def suparcoCompositionText : StatutoryText :=
  { act := "Pakistan Space and Upper Atmosphere Research Commission Ordinance, 1981"
    citation := "Section 8(1), 8(3)"
    pdfFile := suparcoPdf
    pdfPage := 4
    verbatim := "8. Composition of the Commission.―(1) The Commission shall consist of the following members, namely:― | Member, Finance. | (3) The President may, on recommendation of the CJCSC, increase or decrease the number of members of the Commission." }

def suparcoMeetingsText : StatutoryText :=
  { act := "Pakistan Space and Upper Atmosphere Research Commission Ordinance, 1981"
    citation := "Section 10(1)-(5)"
    pdfFile := suparcoPdf
    pdfPage := 5
    verbatim := "10. Meetings of the Commission.―(1) Save as hereinafter provided, the Commission shall regulate its own procedure for its meetings. (2) The annual report and the accounts of the Commission for each financial year shall be submitted by the Secretary at a meeting of the Commission to be held within six months of the close of that year for adoption. (3) To constitute a quorum at a meeting of the Commission, not less than three members, including the Chairman, shall be present. (4) All meetings of the Commission shall be presided over by the Chairman and, in the absence of the Chairman, by a member of the Commission authorised in writing by the Chairman and, in the absence of such authorization or of the member so authorised, by a member elected for the purpose by the members present. (5) All questions at a meeting of the Commission shall be decided by a majority vote and in case of equality of votes the person presiding shall have a second or casting vote" }

/-- The Space and Upper Atmosphere Research Commission: six members are listed (s. 8(1): Chairman
and five Members — `suparcoEnactedSeats`), but the President may on the CJCSC's recommendation
increase or decrease the number (s. 8(3)): no seat bound. No term in the Ordinance. Quorum: not less
than three members including the Chairman (s. 10(3)); second or casting vote of the person presiding
(s. 10(5)). The Commission otherwise regulates its own procedure (s. 10(1)); the one meeting a year
recorded is the one s. 10(2) requires, within six months of the close of each financial year, to
adopt the annual report and accounts.

**The Chairman limb.** Section 10(3) names "the Chairman" and no substitute, so `requiresChair :=
true` is read as the Chairman in person. Section 10(4) nevertheless provides for a member authorised
in writing, or elected by those present, to preside "in the absence of the Chairman"; the Ordinance
does not say how such a meeting meets the quorum of sub-section (3). -/
def suparcoCommission : StatutoryBoard :=
  { name := "Pakistan Space and Upper Atmosphere Research Commission"
    act := "Pakistan Space and Upper Atmosphere Research Commission Ordinance, 1981"
    bodyName := "Commission"
    minSeats := none
    maxSeats := none
    quorum := .fixedCount 3 true
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := some 1 }

/-- Members of the Commission as listed in s. 8(1), before any change under s. 8(3). -/
def suparcoEnactedSeats : Nat := 6

/-! ### 4.11 Pakistan Standards and Quality Control Authority Act, 1996 -/

def psqcaBoardText : StatutoryText :=
  { act := "Pakistan Standards and Quality Control Authority Act, 1996"
    citation := "Section 5(1)"
    pdfFile := psqcaPdf
    pdfPage := 5
    verbatim := "5. Constitution of the Board.—(1) The Board shall consist of the following members, namely:— | (i) Minister for Science and Technology, Government of Pakistan | (viii) A representative of the Federation of Pakistan Chambers of Commerce and Industry | (ix) Secretary of the Authority" }

def psqcaRegulationsText : StatutoryText :=
  { act := "Pakistan Standards and Quality Control Authority Act, 1996"
    citation := "Section 27"
    pdfFile := psqcaPdf
    pdfPage := 11
    verbatim := "27. Power to make regulations.—The Authority may, with the previous approval of the Federal Government, by notification in the official Gazette, make regulations not inconsistent with this Act or the rules to carry out the purposes of this Act, including procedure for holding meetings of the Authority." }

/-- The Board of the Pakistan Standards and Quality Control Authority: nine members (s. 5(1): the
Minister, the Director General, four Deputy Directors General, a Ministry of Commerce representative,
an FPCCI representative and the Secretary of the Authority). The Act fixes no term, quorum, casting
vote or meeting frequency; meeting procedure is left to regulations (s. 27). -/
def psqcaBoard : StatutoryBoard :=
  { name := "Pakistan Standards and Quality Control Authority"
    act := "Pakistan Standards and Quality Control Authority Act, 1996"
    bodyName := "Board"
    minSeats := some 9
    maxSeats := some 9
    quorum := .delegatedToRules
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := none }

/-! ### 4.12 Pakistan Tobacco Board Ordinance, 1968 -/

def tobaccoCompositionText : StatutoryText :=
  { act := "Pakistan Tobacco Board Ordinance, 1968"
    citation := "Section 3(1)"
    pdfFile := tobaccoPdf
    pdfPage := 4
    verbatim := "3. Constitution of the Pakistan Tobacco Board.—(1) As soon as may be after the commencement of this Ordinance, the Federal Government shall constitute a Board to be called the Pakistan Tobacco Board consisting of the following members, namely:___ | one member from the North-West Frontier Province or the Punjab to be elected by the Cigarette Manufacturers Association of Pakistan | one members to be nominated by the Federal Government on the recommendation of the Federation of Pakistan Chambers of Commerce and Industry | two members to be nominated by the Federal Government | six members, three each from the North-West Frontier Province and the Punjab, to be nominated by the Provincial Government concerned from amongst the tobacco growers | four members, one to be nominated by each Provincial Government | such other members as the Federal Government may nominate." }

def tobaccoTermText : StatutoryText :=
  { act := "Pakistan Tobacco Board Ordinance, 1968"
    citation := "Sections 3(3), 4(1)"
    pdfFile := tobaccoPdf
    pdfPage := 5
    verbatim := "(3) The Federal Government shall appoint one of the members nominated by it under clause (f) of sub-section (1) to be the Chairman of the Board. | 4. Terms of members, etc.___(1) A member of the Board shall, subject to the provisions of this section, hold office for two years and shall be eligible for re‑election or re‑nomination." }

/-- The Pakistan Tobacco Board: at least sixteen members (s. 3(1): one elected by the Cigarette
Manufacturers Association, six growers, one FPCCI nominee, four provincial nominees, one officer of
the Ministry of Industries, two Federal nominees, one officer of the Food and Agriculture Division)
plus "such other members as the Federal Government may nominate" (clause (h)), so no upper bound.
Two-year term, renewable without limit (s. 4(1)): the shortest term recorded in a `tenure` field of
this batch. The Ordinance fixes no quorum, casting vote or meeting frequency. -/
def tobaccoBoard : StatutoryBoard :=
  { name := "Pakistan Tobacco Board"
    act := "Pakistan Tobacco Board Ordinance, 1968"
    bodyName := "Board"
    minSeats := some 16
    maxSeats := none
    quorum := .delegatedToRules
    tenure := some
      { termYears := 2, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-! ### 4.13 Pakistan Veterinary Medical Council Act, 1996 -/

def pvmcCompositionText : StatutoryText :=
  { act := "Pakistan Veterinary Medical Council Act, 1996"
    citation := "Section 3(3)(a)-(b)"
    pdfFile := pvmcPdf
    pdfPage := 3
    verbatim := "(3) The Council shall consist of:— | one member from each Province to be nominated by the Provincial Government; | one member each to be nominated by the Vice Chancellor of each University" }

def pvmcTermText : StatutoryText :=
  { act := "Pakistan Veterinary Medical Council Act, 1996"
    citation := "Sections 3(3)(c)-(e), 4(1), 4(5)"
    pdfFile := pvmcPdf
    pdfPage := 4
    verbatim := "four members to be elected from among themselves by the Central Executive Committee of Pakistan Veterinary Medical Association | four members to be nominated by the Federal Government | one member each to be nominated by the Head of each Veterinary Institution in Pakistan | 4. Terms of office of member of Council:—(1) A member shall hold office for a term of four years, but shall be eligible to be re-elected or re-nominated. | (5) A member elected or nominated to fill a casual vacancy shall hold office the full term of four years." }

def pvmcRegulationsText : StatutoryText :=
  { act := "Pakistan Veterinary Medical Council Act, 1996"
    citation := "Section 23(b)"
    pdfFile := pvmcPdf
    pdfPage := 9
    verbatim := "the summoning and holding of the meetings of the Council, the time and places where such meeting are to be held, the conduct of the business there at and the number of members necessary to constitute a quorum;" }

/-- The Pakistan Veterinary Medical Council: one member from each Province, one per University
veterinary faculty, four elected by the Pakistan Veterinary Medical Association, four Federal
nominees, one per veterinary institution, and the Animal Husbandry Commissioner (s. 3(3)). The count
turns on numbers the Act does not state: no seat bound. Four-year term, renewable without limit
(s. 4(1)); unusually, a member filling a casual vacancy serves "the full term of four years"
(s. 4(5)) rather than the remainder. The quorum is left to regulations (s. 23(b)); no casting vote
or meeting frequency. -/
def pvmcCouncil : StatutoryBoard :=
  { name := "Pakistan Veterinary Medical Council"
    act := "Pakistan Veterinary Medical Council Act, 1996"
    bodyName := "Council"
    minSeats := none
    maxSeats := none
    quorum := .delegatedToRules
    tenure := some
      { termYears := 4, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-! ### 4.14 Pakistan Water and Power Development Authority Act, 1958 -/

def wapdaCompositionText : StatutoryText :=
  { act := "Pakistan Water and Power Development Authority Act, 1958"
    citation := "Section 4(1)-(3)"
    pdfFile := wapdaPdf
    pdfPage := 4
    verbatim := "4. Appointment and term of office of Chairman and Members. (1) The Authority shall consist of a Chairman and not more than three members, to be appointed by Government. (2) The term of office of the Chairman shall be five years and that of a Member three years. (3) Any person ceasing to be the Chairman or Member by reason of the expiry of the term of his office shall be eligible for re-appointment for another term or for such shorter term as the Government may decide." }

def wapdaMeetingsText : StatutoryText :=
  { act := "Pakistan Water and Power Development Authority Act, 1958"
    citation := "Section 7(1)-(2)"
    pdfFile := wapdaPdf
    pdfPage := 5
    verbatim := "7. Meetings of the Authority. (1) The Authority shall meet at such time and place and in such manner, as may be prescribed by Regulations: | (2) The Chairman, or in his absence a Member authorised by him, and one other Member shall be present to constitute a quorum at a meeting of the Authority." }

/-- The Water and Power Development Authority: a Chairman and "not more than three members"
(s. 4(1)), so at most four; the Act states no lower bound on the members. Chairman five years,
Member three years (s. 4(2)), each eligible again without limit (s. 4(3)); `tenure` is a Member's,
the Chairman's is `wapdaChairmanTermYears`. Quorum: the Chairman (or a Member he authorises) and one
other Member (s. 7(2)). Meetings as prescribed by regulations (s. 7(1)); no casting vote. -/
def wapdaAuthority : StatutoryBoard :=
  { name := "Pakistan Water and Power Development Authority"
    act := "Pakistan Water and Power Development Authority Act, 1958"
    bodyName := "Authority"
    minSeats := none
    maxSeats := some 4
    quorum := .fixedCount 2 true
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- The WAPDA Chairman's term (s. 4(2)). -/
def wapdaChairmanTermYears : Nat := 5

/-! ### 4.15 Port Qasim Authority Act, 1973 -/

def pqaBoardText : StatutoryText :=
  { act := "Port Qasim Authority Act, 1973"
    citation := "Section 6(1)-(3)"
    pdfFile := pqaPdf
    pdfPage := 6
    verbatim := "6. Constitution of the Board.⸺(1) The Board shall consist of not less than three and not more than seven members, including the Chairman, to be appointed by the Prime Minister. | hold office for a period of three years. (3) Any person ceasing to be Chairman or a member of the Board by reason of the expiry of the term of his office shall be eligible for reappointment for another term of five years or for such shorter term as the Prime Minister may decide." }

def pqaMeetingsText : StatutoryText :=
  { act := "Port Qasim Authority Act, 1973"
    citation := "Section 9(2)"
    pdfFile := pqaPdf
    pdfPage := 7
    verbatim := "(2) The meetings of the Board shall be held at such times and places and in such manner as the regulations may provide:" }

/-- The Board of the Port Qasim Authority: three to seven members including the Chairman (s. 6(1)).
Term three years "unless the Prime Minister otherwise determines" (s. 6(2), "three" substituted by
Ordinance 43 of 2002); eligible again without limit.

**Anomaly — reappointment longer than the first term.** Section 6(3) still makes a member whose term
expires eligible "for reappointment for another term of five years": after the 2002 amendment cut the
initial term to three years, a reappointment may be longer than the first appointment
(`pqa_reappointment_longer_than_first_term`). Meetings, and so the quorum, are left to regulations
(s. 9(2)); no casting vote. -/
def pqaBoard : StatutoryBoard :=
  { name := "Port Qasim Authority"
    act := "Port Qasim Authority Act, 1973"
    bodyName := "Board"
    minSeats := some 3
    maxSeats := some 7
    quorum := .delegatedToRules
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- The term of a reappointment under s. 6(3) of the Port Qasim Authority Act. -/
def pqaReappointmentTermYears : Nat := 5

/-! ### 4.16 Press Council of Pakistan Ordinance, 2002 -/

def pressCompositionText : StatutoryText :=
  { act := "Press Council of Pakistan Ordinance, 2002"
    citation := "Sections 3(5), 6(1)(a)-(c)"
    pdfFile := pressPdf
    pdfPage := 5
    verbatim := "(5) The Council shall make decisions through a majority vote. In case of a tie, the Chairman shall have a casting vote. | 6. Composition of the Council.___(1) The Council shall consist of nineteen members including a Chairman. | Four members by the All Pakistan Newspapers Society. | Four members by the Council of Pakistan Newspaper Editors. | Four members by the professional bodies of journalists:" }

def pressTermText : StatutoryText :=
  { act := "Press Council of Pakistan Ordinance, 2002"
    citation := "Sections 6(1)(i), 7(3)-(4)"
    pdfFile := pressPdf
    pdfPage := 6
    verbatim := "One woman member to be nominated by the National Commission on the Status of Women in Pakistan. | (3) The Chairman shall hold office for a period of three years. No person shall hold office as Chairman for more than two consecutive terms. (4) Subject to sub-sections (5), (6) and (7) a member shall hold office for a term three years." }

def pressQuorumText : StatutoryText :=
  { act := "Press Council of Pakistan Ordinance, 2002"
    citation := "Section 17(1)-(2)"
    pdfFile := pressPdf
    pdfPage := 11
    verbatim := "17. Meeting of the Council and committees.____(1) The Council or any committee thereof' shall meet at such times and places and shall observe such procedure in regard to the transaction of business at its meetings as may be provided by regulations made under this Ordinance. (2) The quorum for a meeting of the Council shall be nine members." }

/-- The Press Council of Pakistan: nineteen members including the Chairman (s. 6(1): a Chairman,
four each from the APNS, the CPNE and journalists' bodies, and six others). Members serve three years
(s. 7(4)) without a cap; the Chairman serves three years and not "more than two consecutive terms"
(s. 7(3), `pressChairmanMaxConsecutiveTerms`). Quorum nine (s. 17(2)); Chairman's casting vote
(s. 3(5)); meeting times left to regulations (s. 17(1)). -/
def pressCouncil : StatutoryBoard :=
  { name := "Press Council of Pakistan"
    act := "Press Council of Pakistan Ordinance, 2002"
    bodyName := "Council"
    minSeats := some 19
    maxSeats := some 19
    quorum := .fixedCount 9 false
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := none }

/-- Consecutive terms open to the Chairman of the Press Council (s. 7(3)). -/
def pressChairmanMaxConsecutiveTerms : Nat := 2

/-! ### 4.17 Private Power and Infrastructure Board Act, 2012 -/

def ppibCompositionText : StatutoryText :=
  { act := "Private Power and Infrastructure Board Act, 2012"
    citation := "Section 6(1)(a)-(j)"
    pdfFile := ppibPdf
    pdfPage := 8
    verbatim := "Composition of the PPIB.__ (1) The general management and administration of affairs of the PPIB shall vest in the Board, which shall consist of the following, namely:__ | Chief Secretaries of Provinces and AJ and K or their nominees not below the rank of Additional Secretary or equivalent__ Member;" }

def ppibTermText : StatutoryText :=
  { act := "Private Power and Infrastructure Board Act, 2012"
    citation := "Sections 6(1)(k), 6(3), 7(6)"
    pdfFile := ppibPdf
    pdfPage := 9
    verbatim := "One representative from private sector from each Province to be nominated by the respective Provincial Government. | The Federal Government may increase or decrease the number of members of the Board from time to time as it may consider appropriate | The members of the Board other than the ex-officio members shall, unless they resign or are removed from office earlier by the Federal Government, hold office for three years or for such period as may be extended by the Federal Government or on attaining the age of sixty-five years, whichever is earlier." }

def ppibMeetingsText : StatutoryText :=
  { act := "Private Power and Infrastructure Board Act, 2012"
    citation := "Section 8(2), 8(4)"
    pdfFile := ppibPdf
    pdfPage := 10
    verbatim := "At least fifty per cent of the total membership of the Board shall constitute a quorum for meetings of the Board. | Decisions of the Board shall be taken by the majority of its members present and in case of a tie the Chairman or the member presiding over the meeting shall, as the case may be, have a casting vote." }

/-- The Board of the Private Power and Infrastructure Board: Federal Secretaries, the FBR and WAPDA
Chairmen, the Managing Director, the Chief Secretaries "of Provinces and AJ and K", a Gilgit-Baltistan
representative and a private-sector representative "from each Province" (s. 6(1)), and the Federal
Government may increase or decrease the number (s. 6(3)): no seat bound. Non-ex-officio members hold
office for three years (extendable by the Federal Government) or until sixty-five, whichever is
earlier (s. 7(6)). Quorum: at least fifty per cent of the total membership (s. 8(2)); ceiling by
plain reading ("at least"). Casting vote of the Chairman or member presiding (s. 8(4)); meetings at
such times as the Chairman or a majority decide (s. 8(3)), so no frequency. -/
def ppibBoard : StatutoryBoard :=
  { name := "Private Power and Infrastructure Board"
    act := "Private Power and Infrastructure Board Act, 2012"
    bodyName := "Board"
    minSeats := none
    maxSeats := none
    quorum := .fraction 1 2 true false
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := some 65 }
    hasCastingVote := true
    meetingsPerYearMin := none }

/-! ### 4.18 Privatisation Commission Ordinance, 2000 -/

def privatisationBoardText : StatutoryText :=
  { act := "Privatisation Commission Ordinance, 2000"
    citation := "Sections 6(1), 7(5)"
    pdfFile := privatisationPdf
    pdfPage := 8
    verbatim := "6. Board of the Commission.—(1) The general management and administration of the affairs of the Commission shall vest in the Board. The Board shall consist of the Chairman, the Secretary and six other members, or such other higher number as may be determined by the Prime Minister of Pakistan. | The Chairman, Secretary and other members shall, unless they resign or are removed from office earlier by the Federal Government, hold office for such period as may be determined by the Federal Government." }

def privatisationMeetingsText : StatutoryText :=
  { act := "Privatisation Commission Ordinance, 2000"
    citation := "Section 8(3), 8(5)"
    pdfFile := privatisationPdf
    pdfPage := 9
    verbatim := "(3) At least one third of the members shall constitute a quorum for meetings of the Board requiring a decision by the Board. | (5) Decisions of the Board shall be taken by the majority of its members present, and in case of a tie, the person presiding the meeting shall have a casting vote." }

/-- The Board of the Privatisation Commission: the Chairman, the Secretary and six other members,
"or such other higher number as may be determined by the Prime Minister" (s. 6(1)): at least eight,
no upper bound. Office "for such period as may be determined by the Federal Government" (s. 7(5)):
no statutory term. Quorum: at least one third of the members, stated for meetings "requiring a
decision by the Board" (s. 8(3)); ceiling by plain reading ("at least"), 3 of 8 at the minimum
membership. Casting vote of the person presiding (s. 8(5)). -/
def privatisationBoard : StatutoryBoard :=
  { name := "Privatisation Commission"
    act := "Privatisation Commission Ordinance, 2000"
    bodyName := "Board"
    minSeats := some 8
    maxSeats := none
    quorum := .fraction 1 3 true false
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := none }

/-! ### 4.19 Public Private Partnership Authority Act, 2017 -/

def p3aBoardText : StatutoryText :=
  { act := "Public Private Partnership Authority Act, 2017"
    citation := "Section 6(1), 6(3)-(4)"
    pdfFile := p3aPdf
    pdfPage := 10
    verbatim := "6. Board of the Authority.—(1) There shall be a Board of Directors of the Authority comprising the following, namely: — | Five members from private sector to be nominated by the Federal Government | Chief Executive Officer of the Authority | (3) The members from the private sector shall be appointed by the Federal Government for a period of three years subject to such terms and conditions as may be prescribed. | (4)The Board shall meet at least once in a-quarter in a meeting convened by the Chairperson" }

def p3aQuorumText : StatutoryText :=
  { act := "Public Private Partnership Authority Act, 2017"
    citation := "Section 6(6)-(7)"
    pdfFile := p3aPdf
    pdfPage := 11
    verbatim := "(6) The quorum for a meeting of the Board shall be five members with at least two members from the private sector and the member from the Finance Division and the decisions of the Board shall be made with the majority of members of the Board present. In case of a tie, the Chairperson or Vice-Chairperson, as the case may be, shall have a casting vote. | (7) The Board may co-opt such members, as it deems appropriate, for rendering advice on case-to-case basis." }

/-- The Board of Directors of the Public Private Partnership Authority: eleven members (s. 6(1): the
Minister as Chairperson, the Deputy Chairman of the Planning Commission as Vice-Chairperson, the
Finance and administrative Secretaries or nominees, the Member Private Sector Development, five
private-sector members, and the Chief Executive Officer); co-opted advisers are not counted (s. 6(7)).
Private-sector members serve three years (s. 6(3)), no cap. At least once in a quarter (s. 6(4)).
Quorum: five members with at least two from the private sector and the Finance Division member
(s. 6(6)) — the composition limb is `p3aQuorumMet`; casting vote of the person chairing. -/
def p3aBoard : StatutoryBoard :=
  { name := "Public Private Partnership Authority"
    act := "Public Private Partnership Authority Act, 2017"
    bodyName := "Board of Directors"
    minSeats := some 11
    maxSeats := some 11
    quorum := .fixedCount 5 false
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-- Private-sector seats on the P3A Board (s. 6(1), item 6). -/
def p3aPrivateSeats : Nat := 5

/-- Seats on the P3A Board other than the private-sector ones (s. 6(1), items 1–5 and 7), the
Finance Division member among them. -/
def p3aOtherSeats : Nat := 6

/-- The full s. 6(6) quorum of the P3A Board: five members, at least two of them from the private
sector, and the Finance Division member (the Secretary, Finance Division or his nominee) among
them. `privatePresent` cannot exceed the five private-sector seats, nor the rest of those present
the six other seats; the Finance member is counted in `present` outside `privatePresent`. -/
def p3aQuorumMet (present privatePresent : Nat) (financePresent : Bool) : Bool :=
  p3aBoard.quorum.metBy 11 present true && decide (2 ≤ privatePresent) && financePresent &&
    decide (privatePresent + 1 ≤ present) && decide (privatePresent ≤ p3aPrivateSeats) &&
    decide (present ≤ privatePresent + p3aOtherSeats)

/-! ### 4.20 Railway Regulatory Authority Ordinance, 2002 -/

def rraCompositionText : StatutoryText :=
  { act := "Railway Regulatory Authority Ordinance, 2002"
    citation := "Section 3(3), 3(8)(a)"
    pdfFile := rraPdf
    pdfPage := 7
    verbatim := "(3) The Authority shall consist of a Chairman and three Members, out of whom one shall be designated as Member Technical, one as Member Licensing and one as Member Finance. | the Chairman shall be appointed, by the Federal Government for an initial term of five years and shall be eligible for reappointment for a similar term;" }

def rraTermText : StatutoryText :=
  { act := "Railway Regulatory Authority Ordinance, 2002"
    citation := "Sections 3(8)(b)-(d), 3(9), 3(12)-(13), 4(1)-(2)"
    pdfFile := rraPdf
    pdfPage := 8
    verbatim := "the Member Licensing shall be appointed by the Federal Government for an initial term of four years and shall be eligible for reappointment for a term of five years; | the Member Technical shall be appointed by the Federal Government for an initial term of three years and shall be eligible for reappointment for a term of five years; and | the Member Finance shall be appointed by the Federal Government for an initial term of two years and shall be eligible for reappointment for a similar term. | (9) The Chairman and other Members shall retire on attaining the age of sixty-five years. | (12) Any Member may serve a maximum of two terms. | (13) The Federal Government shall designate one of the Members as Vice-Chairman, who shall act as Chairman at any time during which the Chairman for any reason is incapable of exercising the Chairman's powers or performing the Chairman's duties and when so acting, the Vice-Chairman shall exercise the powers and perform the duties imposed on the Chairman by this Ordinance. | 4. Meetings of the Authority.__ (1) The Chairman and two other Members shall constitute a quorum for a meeting of the Authority requiring a decision by the Authority. (2) The decisions of the Authority shall be taken by the majority of its Members and in case of a tie, the Member presiding shall have an additional vote." }

def rraConflictText : StatutoryText :=
  { act := "Railway Regulatory Authority Ordinance, 2002"
    citation := "Section 5(3)"
    pdfFile := rraPdf
    pdfPage := 9
    verbatim := "(3) No Member shall take part in any decision, if such Member is in any way, whether directly or indirectly, concerned or interested in the decision, nor shall such Member's presence count for the purpose of forming a quorum at the time of any such decision." }

/-- The Railway Regulatory Authority: a Chairman and three Members (s. 3(3)). `tenure` is the
Chairman's: an initial term of five years, reappointment "for a similar term" (s. 3(8)(a)), "a maximum
of two terms" (s. 3(12), an absolute cap), retirement at sixty-five (s. 3(9)). The three Members have
staggered initial terms of four, three and two years (s. 3(8)(b)–(d)), the first two reappointable
for five years and the Member Finance "for a similar term" of two (`rraMemberInitialTerms`). The
Member presiding has "an additional vote" in a tie (s. 4(2)), recorded as a casting vote.

**Quorum — who is "the Chairman".** "The Chairman and two other Members" are a quorum for a meeting
requiring a decision (s. 4(1)), and an interested Member's presence does not count (s. 5(3)). The
Chairman limb is not personal to the Chairman: under s. 3(13) the Member designated Vice-Chairman
"shall act as Chairman at any time during which the Chairman for any reason is incapable of
exercising the Chairman's powers or performing the Chairman's duties and when so acting ... shall
exercise the powers and perform the duties imposed on the Chairman by this Ordinance". So
`requiresChair := true` means the Chairman or the Vice-Chairman so acting, and `rraQuorumMet`
distinguishes the two cases. -/
def rraAuthority : StatutoryBoard :=
  { name := "Railway Regulatory Authority"
    act := "Railway Regulatory Authority Ordinance, 2002"
    bodyName := "Authority"
    minSeats := some 4
    maxSeats := some 4
    quorum := .fixedCount 3 true
    tenure := some
      { termYears := 5, isCeiling := false, maxTerms := some 2, isLifetimeCap := true,
        retirementAge := some 65 }
    hasCastingVote := true
    meetingsPerYearMin := none }

/-- Initial terms of the three RRA Members (s. 3(8)(b)–(d)): Licensing, Technical, Finance. -/
def rraMemberInitialTerms : List Nat := [4, 3, 2]

/-- Quorum of the RRA for one decision, with ss. 3(13) and 5(3) applied.

* `present` counts every member present, the Chairman included; `interestedPresent` those of them
  who are "concerned or interested in the decision", whose presence does not count (s. 5(3)).
* `chairPresent` / `chairInterested` describe the Chairman himself. An absent Chairman leaves at most
  the three Members, and an interested Chairman who is present is one of `interestedPresent`.
* `viceChairActing` is true when the Vice-Chairman is present, is not himself interested, and is
  acting as Chairman under s. 3(13) because the Chairman is "for any reason ... incapable of
  exercising the Chairman's powers". He is one of the Members counted in `present`.

The Chairman limb of s. 4(1) is met by a Chairman who is present and not interested, or by the
Vice-Chairman so acting; either way three uninterested members must be present. The predicate does
not decide *when* s. 3(13) is triggered: that a Chairman who is absent is "incapable" is plain, but
whether a Chairman who is present and merely barred by s. 5(3) from one decision is "incapable" for
that decision is not settled by the text, and the caller answers it through `viceChairActing`. -/
def rraQuorumMet (present interestedPresent : Nat)
    (chairPresent chairInterested viceChairActing : Bool) : Bool :=
  decide (interestedPresent ≤ present) &&
    decide (present ≤ cond chairPresent 4 3) &&
    (!(chairPresent && chairInterested) || decide (1 ≤ interestedPresent)) &&
    rraAuthority.quorum.metBy 4 (present - interestedPresent)
      ((chairPresent && !chairInterested) || viceChairActing)

/-! ### 4.21 Small and Medium Enterprises Development Authority Ordinance, 2002 -/

def smedaCompositionText : StatutoryText :=
  { act := "Small and Medium Enterprises Development Authority Ordinance, 2002"
    citation := "Section 6(1)(a)-(c)"
    pdfFile := smedaPdf
    pdfPage := 7
    verbatim := "6. Composition of the Board.—(1) The Board shall consist of the following members, namely:— | the Chairman; | the Secretary, Industries and Production Division, Government of Pakistan;" }

def smedaTermText : StatutoryText :=
  { act := "Small and Medium Enterprises Development Authority Ordinance, 2002"
    citation := "Section 6(1)(g), 6(2), 6(4)"
    pdfFile := smedaPdf
    pdfPage := 8
    verbatim := "six persons from the private sector and, as far as possible, amongst them at least one from each Province of Pakistan | (2) The Members mentioned in clauses (b) to (e) of sub-section (1) shall be ex officio Members. | (4) A Member, other than an ex officio member, shall be appointed by the Federal Government in consultation with the Chairman, and shall hold office for a term of three years and may be eligible for re-appointment for only one additional term not exceeding three years." }

def smedaMeetingsText : StatutoryText :=
  { act := "Small and Medium Enterprises Development Authority Ordinance, 2002"
    citation := "Sections 8(1), 8(3)-(4), 10"
    pdfFile := smedaPdf
    pdfPage := 11
    verbatim := "8. Meetings of the Board.—(1) The Board shall meet not less than twice in a calendar year. | (3) Six Members including at least two ex-officio Members shall constitute a quorum for a meeting of the Board. | In case of a tie, the Chairman or, in his absence, the person chairing the meeting, shall have a casting vote. | 10. The Chairman of the Board. The Federal Minister for Industries and Production, Government of Pakistan, shall be the ex-officio Chairman of the Board." }

/-- The Board of the Small and Medium Enterprises Development Authority: twelve members (s. 6(1): the
Chairman, four Federal ex-officio members, the Chief Executive Officer and six private-sector
members). Non-ex-officio members serve three years and are eligible "for only one additional term not
exceeding three years" (s. 6(4)) — recorded as a lifetime cap of two terms. `isCeiling := false`
describes the first term ("a term of three years"); the additional term is itself a ceiling ("not
exceeding three years"), which the single `termYears` field does not record. At least twice a
calendar year (s. 8(1)); quorum six including at least two ex-officio Members (s. 8(3),
`smedaQuorumMet`); casting vote (s. 8(4)).

Note: s. 10 makes the Federal Minister for Industries and Production the "ex-officio Chairman", yet
s. 6(2) names only clauses (b)–(e) as ex officio Members; whether the Chairman counts towards the
two ex-officio Members of the quorum is not settled by the text. `smedaQuorumMet` counts only
members the caller treats as ex officio, and bounds them by the wider reading
(`smedaExOfficioSeatsAtMost`). -/
def smedaBoard : StatutoryBoard :=
  { name := "Small and Medium Enterprises Development Authority"
    act := "Small and Medium Enterprises Development Authority Ordinance, 2002"
    bodyName := "Board"
    minSeats := some 12
    maxSeats := some 12
    quorum := .fixedCount 6 false
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := true,
        retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 2 }

/-- Most SMEDA Board members that can be ex officio on any reading: the four of s. 6(2) (clauses
(b)–(e)) and, if he is counted, the "ex-officio Chairman" of s. 10. -/
def smedaExOfficioSeatsAtMost : Nat := 4 + 1

/-- Most SMEDA Board members that are not ex officio on any reading: the Chairman (if s. 6(2) is
read as exhaustive), the Chief Executive Officer and the six private-sector members. -/
def smedaOtherSeatsAtMost : Nat := 1 + 1 + 6

/-- The full s. 8(3) quorum of the SMEDA Board: six Members, at least two of them ex officio.
`exOfficioPresent` is counted within `present` and cannot exceed the ex-officio seats on the widest
reading; nor can the remaining members present exceed the other seats. -/
def smedaQuorumMet (present exOfficioPresent : Nat) : Bool :=
  smedaBoard.quorum.metBy 12 present true && decide (2 ≤ exOfficioPresent) &&
    decide (exOfficioPresent ≤ present) && decide (exOfficioPresent ≤ smedaExOfficioSeatsAtMost) &&
    decide (present ≤ exOfficioPresent + smedaOtherSeatsAtMost)

/-! ### 4.22 SBP Banking Services Corporation Ordinance, 2001 -/

def sbpBscCompositionText : StatutoryText :=
  { act := "SBP Banking Services Corporation Ordinance, 2001"
    citation := "Section 7(3)"
    pdfFile := sbpBscPdf
    pdfPage := 6
    verbatim := "(3) The Board shall consist of⸺ | members of the Central Board of the State Bank; and | the Managing Director." }

def sbpBscProcedureText : StatutoryText :=
  { act := "SBP Banking Services Corporation Ordinance, 2001"
    citation := "Sections 7(4), 7(6)-(7), 9(1)-(2)"
    pdfFile := sbpBscPdf
    pdfPage := 7
    verbatim := "(4) The meetings of the Board shall be held at such times and places as may be prescribed by regulations or, until so prescribed by regulations, as and when convened by the Chairman. | (6) The quorum of meetings of the Board, shall be as may be prescribed by regulations or, until so prescribed by regulation, shall be five Directors. (7) All decisions of the Board shall be taken by majority of the Directors present and voting at a meeting duly convened and held, and in the event of an equality of votes, the Chairman may exercise a casting vote. | 9. Managing Director.⸺(1) The Managing Director shall be appointed by the State Bank. (2) The Managing Director shall hold office during the pleasure of the State Bank." }

/-- The Board of Directors of the SBP Banking Services Corporation: the members of the Central Board
of the State Bank and the Managing Director (s. 7(3)); the size turns on the State Bank of Pakistan
Act, so no seat bound here. Every Director sits ex officio, and the Managing Director at the
pleasure of the State Bank (s. 9(2)): no term. Quorum: as prescribed by regulations "or, until so
prescribed by regulation, shall be five Directors" (s. 7(6)) — the Act's own figure, recorded as
five; regulations may replace it. Chairman's casting vote (s. 7(7)); meetings by regulations or when
convened (s. 7(4)). -/
def sbpBscBoard : StatutoryBoard :=
  { name := "SBP Banking Services Corporation"
    act := "SBP Banking Services Corporation Ordinance, 2001"
    bodyName := "Board of Directors"
    minSeats := none
    maxSeats := none
    quorum := .fixedCount 5 false
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := none }

/-! ### 4.23 Trade Development Authority of Pakistan Act, 2013 -/

def tdapCompositionText : StatutoryText :=
  { act := "Trade Development Authority of Pakistan Act, 2013"
    citation := "Section 12(2)-(3)"
    pdfFile := tdapPdf
    pdfPage := 9
    verbatim := "(2) The Federal Government shall establish a Board consisting of the following members, namely:— | Federal Minister of Commerce | One member each, to be appointed by the Federal Government in consultation with the Board, from the following private sectors, namely:— | One member each from the members of Standing Committees of the National Assembly and the Senate on Commerce. | (3) The Federal Government may, by notification in the official Gazette, increase or decrease the number of members of the Board" }

def tdapProcedureText : StatutoryText :=
  { act := "Trade Development Authority of Pakistan Act, 2013"
    citation := "Sections 12(5), 12(7), 13(1)-(3)"
    pdfFile := tdapPdf
    pdfPage := 10
    verbatim := "(5) A Member, not being an ex-officio member, shall hold office for a term of three years and shall be eligible for another term of three years, provided that a member who is a retired public servant shall cease to hold office on attaining the age of sixty-five years. | (7) If an official ex-officio member is absent from Pakistan or is unable to attend a meeting of the Board he may authorize an officer not below the rank of Additional Secretary or equivalent to attend the meeting and take decisions on behalf of the member. A non-official ex-officio member may authorize his vice chairman or equivalent for the purpose in a similar situation. | 13. Meetings of the Board.—(1) The Chairman shall call the meetings of the Board, which shall meet as often as may be necessary for the performance of its functions, but not less than once every three months. (2) The quorum for a meeting of the Board shall be the presence of at least four official exofficio members including the Chairman and three members from private sector. If the quorum is not present at a meeting, the Chairman shall postpone the meeting and convene a new meeting within two weeks and give notice of the date, time and place of the meeting and in such meeting the Chairman may take decisions oven if the quorum is not complete. | In case of a tie, the Chairman or, in his absence, the person chairing the meeting shall have a casting vole." }

/-- The Board of the Trade Development Authority of Pakistan: sixteen members are listed (s. 12(2):
the Minister as Chairman, the Chief Executive, six Secretaries, the FPCCI President, five
private-sector members and one member each from the Commerce Committees of the National Assembly and
the Senate — `tdapEnactedSeats`), but the number may be changed by notification (s. 12(3)): no seat
bound. The age limit of sixty-five binds only "a member who is a retired public servant", so it is
not a general `retirementAge` (`tdapRetiredPublicServantAge`). At least once every three months
(s. 13(1)). Quorum: at least four official ex-officio members including the Chairman and three
private-sector members (s. 13(2), `tdapQuorumMet`) — seven, with the Chairman.

**Term cap — an explicit reading.** Non-ex-officio members "shall hold office for a term of three
years and shall be eligible for another term of three years" (s. 12(5)). The Act has no clause in
the form "not more than two terms". The entry reads "another term" (singular, of a stated length)
as eligibility for one further term and records `maxTerms := some 2`, not a lifetime cap. This is a
reading, not the Act's words: on the looser reading (eligibility renewed at each expiry, as recorded
for WAPDA s. 4(3), Port Qasim s. 6(3) and NGRA s. 3(6)(i)) there would be no cap at all.

**The Chairman limb and s. 12(7).** Section 13(2) requires "at least four official ex-officio members
including the Chairman"; read literally, that is the Chairman (the Federal Minister of Commerce) in
person, and `requiresChair := true` records it. Two other provisions cut against the literal
reading without resolving it. Section 12(7): "If an official ex-officio member is absent from
Pakistan or is unable to attend a meeting of the Board he may authorize an officer not below the
rank of Additional Secretary or equivalent to attend the meeting and take decisions on behalf of
the member" — the Act does not define "official ex-officio member", but the Chairman (a Federal
Minister sitting by office) and the Secretaries who make up the four appear to be such members.
Section 13(3) gives the casting vote to "the Chairman or, in his absence, the
person chairing the meeting", which presupposes meetings held without him. Whether an officer
authorised under s. 12(7) satisfies "including the Chairman", or counts as one of the four, is not
settled by the text; `tdapChairLimb` makes the choice explicit.

**Notable — quorum override.** If the quorum is not present, the Chairman postpones the meeting and
reconvenes within two weeks, "and in such meeting the Chairman may take decisions oven [even] if the
quorum is not complete" (s. 13(2)). The casting vote is printed "casting vole" (s. 13(3)). -/
def tdapBoard : StatutoryBoard :=
  { name := "Trade Development Authority of Pakistan"
    act := "Trade Development Authority of Pakistan Act, 2013"
    bodyName := "Board"
    minSeats := none
    maxSeats := none
    quorum := .fixedCount 7 true
    tenure := some
      { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
        retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-- Members of the TDAP Board as listed in s. 12(2): 1 + 1 + 6 + 1 + 5 + 2. -/
def tdapEnactedSeats : Nat := 1 + 1 + 6 + 1 + 5 + 2

/-- Age at which a TDAP Board member who is a retired public servant ceases to hold office
(s. 12(5)). -/
def tdapRetiredPublicServantAge : Nat := 65

/-- Whether the "including the Chairman" limb of s. 13(2) is satisfied.

* `chairInPerson` — the Chairman himself is present.
* `delegatePresent` — an officer authorised by the Chairman under s. 12(7) is present.
* `delegateCounts` — the reading adopted: `false` is the literal reading of s. 13(2) (only the
  Chairman in person); `true` treats the s. 12(7) officer, who attends and takes "decisions on
  behalf of the member", as standing for the Chairman.

The Act does not choose between the readings. -/
def tdapChairLimb (chairInPerson delegatePresent delegateCounts : Bool) : Bool :=
  chairInPerson || (delegatePresent && delegateCounts)

/-- The full s. 13(2) quorum: at least four official ex-officio members including the Chairman, and
at least three private-sector members. At a reconvened meeting (`reconvened := true`) the Chairman
may take decisions even without that quorum, so only the Chairman limb is required.

`chairPresent` is the Chairman limb: the Chairman in person on the literal reading of s. 13(2), or
`tdapChairLimb …` to state the s. 12(7) reading explicitly. The Chairman is one of the
`officialPresent`. The numbers of official and private-sector seats are not bounded here because
the membership may be changed by notification (s. 12(3)). -/
def tdapQuorumMet (officialPresent privatePresent : Nat) (chairPresent reconvened : Bool) : Bool :=
  if reconvened then chairPresent
  else decide (4 ≤ officialPresent) && chairPresent && decide (3 ≤ privatePresent)

/-! ### 4.24 Pakistan Civil Aviation Authority Ordinance, 1982 (repealed) -/

def pcaaBoardText : StatutoryText :=
  { act := "Pakistan Civil Aviation Authority Ordinance, 1982"
    citation := "Section 7(1)-(2)"
    pdfFile := pcaaPdf
    pdfPage := 6
    verbatim := "Management.― (1) The general direction and administration of the Authority and its affairs shall vest in a Board | (2) The Board shall consist of the following members, namely:― | Managing Director, Pakistan International Airlines Corporation." }

def pcaaProcedureText : StatutoryText :=
  { act := "Pakistan Civil Aviation Authority Ordinance, 1982"
    citation := "Section 7(3)-(4), 7(6)"
    pdfFile := pcaaPdf
    pdfPage := 7
    verbatim := "(3) The Federal Government may, by notification in the official Gazette, amend sub-section (2) so as to add any clause thereto, or modify or omit any clause thereof. | (4) The Federal Government may appoint not more than three additional members on such termsand conditions and for such period as it may determine. | (6) The Chairman or, in his absence, a member authorised by him in this behalf and threemembers shall constitute a quorum for a meeting of the Board." }

def pcaaRepealText : StatutoryText :=
  { act := "Pakistan Civil Aviation Act, 2023"
    citation := "Section 152"
    pdfFile := civilAviation2023Pdf
    pdfPage := 83
    verbatim := "152. Repeal of Ordinance XXXII of 1960 and Ordinance XXX of 1982.—On the coming into force of this Act and the Pakistan Airports Authority Act, 2023, the Civil Aviation Ordinance, 1960 (XXXII of 1960) and the Pakistan Civil Aviation Ordinance, 1982 (XXX of 1982) shall be repealed." }

def pcaaAirportsRepealText : StatutoryText :=
  { act := "Pakistan Airports Authority Act, 2023"
    citation := "Section 72(1)"
    pdfFile := airports2023Pdf
    pdfPage := 36
    verbatim := "72. Repeal and savings.___ (1) On the commencement of this Act and the Pakistan Civil Aviation Act, 2023, the Civil Aviation Ordinance, 1960 (XXXII of 1960) and the Pakistan Civil Aviation Authority Ordinance, 1982 (XXX of 1982) shall be repealed." }

/-- The Board of the Pakistan Civil Aviation Authority. **Repealed:** the 1982 Ordinance is repealed
on the coming into force of both the Pakistan Civil Aviation Act, 2023 (s. 152, which calls it the
"Pakistan Civil Aviation Ordinance, 1982") and the Pakistan Airports Authority Act, 2023 (s. 72(1));
the entry records the Ordinance as printed in the Pakistan Code PDF, as last amended before repeal.

Seven members are listed (s. 7(2): the Secretary of the Division as Chairman, the Vice-Chief of Air
Staff, three Secretaries, the PIA Managing Director and the Director-General — `pcaaListedSeats`),
up to three additional members may be appointed (s. 7(4)), and the Federal Government may by
notification add, modify or omit any clause of the list (s. 7(3)): no seat bound. Additional members
serve "for such period as it may determine" and the rest sit by office: no term. Quorum: the Chairman
(or a member he authorises) and three members (s. 7(6)) — four. No casting vote; meetings by
regulations (s. 7(5)). -/
def pcaaBoard : StatutoryBoard :=
  { name := "Pakistan Civil Aviation Authority"
    act := "Pakistan Civil Aviation Authority Ordinance, 1982"
    bodyName := "Board"
    minSeats := none
    maxSeats := none
    quorum := .fixedCount 4 true
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Members listed in s. 7(2) of the 1982 Ordinance, and the most additional members s. 7(4) allows. -/
def pcaaListedSeats : Nat := 7
def pcaaMaxAdditionalMembers : Nat := 3

/-! ### 4.25 Natural Gas Regulatory Authority Ordinance, 2000 (repealed) -/

def ngraCompositionText : StatutoryText :=
  { act := "Natural Gas Regulatory Authority Ordinance, 2000"
    citation := "Section 3(2), 3(6)(i), 3(7)"
    pdfFile := ngraPdf
    pdfPage := 4
    verbatim := "(2) The Authority shall consist of a Chairman and two Members, one of whom shall be designated as the Member Technical and other as the Member Finance. | the Chairman shall be appointed by the Federal Government for a term of four years and shall be eligible for reappointment for a similar term; | The quorum for a meeting shall be the Chairman and one member. If the Chairman is absent from Pakistan or his unable to perform the function of his office for any other reason, the quorum for meeting of the Authority shall be two members one of whom shall be appointed by the Federal Government to act as Chairman." }

def ngraRetirementText : StatutoryText :=
  { act := "Natural Gas Regulatory Authority Ordinance, 2000"
    citation := "Section 3(8)"
    pdfFile := ngraPdf
    pdfPage := 5
    verbatim := "(8) The decisions of the Authority shall be made if the meeting is attended by | The Chairman and a member shall retire on attaining the age of sixty-five years." }

def ngraRepealText : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 44(1)"
    pdfFile := ograPdf
    pdfPage := 25
    verbatim := "44. Repeal and savings.__ (1) The Natural Gas Regulatory Authority Ordinance, 2000 (I of 2000) is hereby repealed." }

def ograTermCapText : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 3(12)"
    pdfFile := ograPdf
    pdfPage := 9
    verbatim := "(12) Any Member may serve a maximum of two terms." }

/-- The Natural Gas Regulatory Authority. **Repealed and superseded:** "The Natural Gas Regulatory
Authority Ordinance, 2000 (I of 2000) is hereby repealed" by s. 44(1) of the Oil and Gas Regulatory
Authority Ordinance, 2002; the entry records the 2000 Ordinance as printed in the Pakistan Code PDF
(which shows no amendment before repeal).

A Chairman and two Members (s. 3(2)). `tenure` is the Chairman's: four years, and he "shall be
eligible for reappointment for a similar term" (s. 3(6)(i)); the first Members had staggered initial
terms of three and two years. Retirement at sixty-five (s. 3(8)). No casting vote: the Ordinance
instead prescribes which attendance needs which concurrence (s. 3(8)).

**No cap on terms.** The Ordinance says only that the Chairman is "eligible for reappointment for a
similar term"; none of its sub-sections limits the number of terms. That is recorded as `maxTerms :=
none`, as for WAPDA (s. 4(3)) and Port Qasim (s. 6(3)). The contrast is with the instruments that
use the same reappointment wording *and* add an express cap: the Railway Regulatory Authority
Ordinance, s. 3(12), and the NGRA's own successor, the OGRA Ordinance, s. 3(12) (`ograTermCapText`)
— each "Any Member may serve a maximum of two terms". The only limit on an NGRA Chairman's service
in the Ordinance is therefore the retirement age (`ngra_no_term_cap`). Reading "a similar term" as a
single renewal would give two terms and eight years; the Ordinance does not say so.

**Quorum.** "The quorum for a meeting shall be the Chairman and one member. If the Chairman is absent
from Pakistan or [is] unable to perform the function of his office for any other reason, the quorum
... shall be two members one of whom shall be appointed by the Federal Government to act as
Chairman" (s. 3(7)). `requiresChair := true` therefore means the Chairman or the member so appointed
(`ngraQuorumMet`). -/
def ngraAuthority : StatutoryBoard :=
  { name := "Natural Gas Regulatory Authority"
    act := "Natural Gas Regulatory Authority Ordinance, 2000"
    bodyName := "Authority"
    minSeats := some 3
    maxSeats := some 3
    quorum := .fixedCount 2 true
    tenure := some
      { termYears := 4, isCeiling := false, maxTerms := none, isLifetimeCap := false,
        retirementAge := some 65 }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- The full s. 3(7) quorum of the NGRA.

* Ordinary limb — the Chairman (`chairPresent`: present and able to act) and one member.
* Alternative limb — only when the Chairman "is absent from Pakistan or [is] unable to perform the
  function of his office for any other reason" (`chairUnavailable`): both members, **and** one of
  them "shall be appointed by the Federal Government to act as Chairman" (`actingChairAppointed`).
  Two members without that appointment are not a quorum.

`membersPresent` counts the two Members other than the Chairman. -/
def ngraQuorumMet (chairPresent chairUnavailable actingChairAppointed : Bool)
    (membersPresent : Nat) : Bool :=
  decide (membersPresent ≤ 2) &&
    (if chairPresent then decide (1 ≤ membersPresent)
     else chairUnavailable && actingChairAppointed && decide (2 ≤ membersPresent))

/-! ### 4.26 The SOE Act overlay on the Postal Board and the PNSC Board

The registry records each enabling Act's own text. Two of those Acts make their Board provisions
subject to the State-Owned Enterprises (Governance and Operations) Act, 2023: the Postal Ordinance
by s. 3A (`postalSoeApplicationText`: the SOE Act, "including sections 12, 15 and 22 thereof",
applies "Notwithstanding anything contained in this Ordinance" and prevails on inconsistency) and the
PNSC Ordinance by ss. 14(1), 14(4) and 23 (`pnscBoardText`, `pnscQuorumText`: "Subject to the
provisions of the SOE Act, including section 22 thereof"). The SOE Act provisions so incorporated
are quoted here and kept out of the registry fields. The SOE Act as a whole is formalised in
`Statutes.GovernanceAndOmbudsmen`. -/

def soeCompanyDefinitionText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023"
    citation := "Section 2(f)"
    pdfFile := soePdf
    pdfPage := 5
    verbatim := "(f) “company” means a company incorporated under the Companies Act, 2017 (XIX of 2017) which is a state-owned enterprise;" }

def soeIndependentServiceText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023"
    citation := "Section 12(4)"
    pdfFile := soePdf
    pdfPage := 14
    verbatim := "(4) An independent member shall not serve for more than nine years on a Board, and shall not be appointed to the same Board after two consecutive terms unless a period of three years has lapsed." }

def soeBoardMeetingsText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023"
    citation := "Section 22(1)(a), 22(3)"
    pdfFile := soePdf
    pdfPage := 17
    verbatim := "(1)The Board of a company shall meet–– (a) at least once in every two months; and | (3) The Chairman of the Board shall in case of equal number of votes, have a casting vote." }

/-- The enabling Acts in the registry that incorporate another Act into their Board provisions, each
paired with the Act incorporated: the PNSC Ordinance (ss. 14, 23) and the Postal Ordinance (s. 3A)
with the SOE Act. -/
def soeOverlayActs : List (String × String) :=
  [("Pakistan National Shipping Corporation Ordinance, 1979",
    "State-Owned Enterprises (Governance and Operations) Act, 2023"),
   ("Pakistan Postal Services Management Board Ordinance, 2002",
    "State-Owned Enterprises (Governance and Operations) Act, 2023")]

/-- Least meetings a year under SOE Act s. 22(1)(a): "at least once in every two months".

The sub-section is addressed to "The Board of a company", and s. 2(f) defines "company" as a company
incorporated under the Companies Act, 2017 (`soeCompanyDefinitionText`). The Postal Board and the
PNSC are created by Ordinance, not incorporated under that Act, so whether the two-month rule
reaches them is not settled by the SOE Act's text, even though both Ordinances name s. 22. The
figure is recorded here and not in either Board's `meetingsPerYearMin`. -/
def soeCompanyBoardMeetingsPerYearMin : Nat := 12 / 2

/-- SOE Act s. 22(3): "The Chairman of the Board shall in case of equal number of votes, have a
casting vote." Unlike sub-section (1), this sentence is not worded for "a company". -/
def soeChairmanHasCastingVote : Bool := true

/-- SOE Act s. 12(4): most years an independent member may serve on a Board, in total. Section 12 is
headed "Composition of the Board of a company"; the Postal Ordinance (s. 3A) and the PNSC Ordinance
(s. 14(4)) each name s. 12 expressly. -/
def soeIndependentMaxYears : Nat := 9

/-- SOE Act s. 12(4): consecutive terms after which an independent member may not be appointed to
the same Board again until `soeIndependentCoolingOffYears` have lapsed. -/
def soeIndependentMaxConsecutiveTerms : Nat := 2

/-- SOE Act s. 12(4): the gap required before re-appointment after two consecutive terms. -/
def soeIndependentCoolingOffYears : Nat := 3

/-! ## 5. The registry and its universal theorems -/

/-- The twenty-five governing organs of Part D, in the order of the brief. -/
def boardsD : List StatutoryBoard :=
  [madrasahBoard, pmcCouncil, pnacBoard, pncaBoard, pnscBoard, pnmcCouncil, pofBoard,
   postalBoard, psfBoard, suparcoCommission, psqcaBoard, tobaccoBoard, pvmcCouncil,
   wapdaAuthority, pqaBoard, pressCouncil, ppibBoard, privatisationBoard, p3aBoard,
   rraAuthority, smedaBoard, sbpBscBoard, tdapBoard, pcaaBoard, ngraAuthority]

/-- The instruments in the registry that have since been repealed, each paired with an instrument
that repealed it: the PMC Act by s. 51 of the PMDC Act, 2022; the 1982 aviation Ordinance by s. 152
of the Pakistan Civil Aviation Act, 2023 and s. 72 of the Pakistan Airports Authority Act, 2023; the
NGRA Ordinance by s. 44 of the OGRA Ordinance, 2002. -/
def supersededActs : List (String × String) :=
  [("Pakistan Medical Commission Act, 2020", "Pakistan Medical and Dental Council Act, 2022"),
   ("Pakistan Civil Aviation Authority Ordinance, 1982", "Pakistan Civil Aviation Act, 2023"),
   ("Pakistan Civil Aviation Authority Ordinance, 1982", "Pakistan Airports Authority Act, 2023"),
   ("Natural Gas Regulatory Authority Ordinance, 2000",
    "Oil and Gas Regulatory Authority Ordinance, 2002")]

/-- Every verbatim provision in this module: the entries, the supersession notices, and the SOE Act
provisions the Postal and PNSC Ordinances incorporate. -/
def sourcesD : List StatutoryText :=
  [madrasahCompositionText, madrasahMeetingsText, pmcCompositionText, pmcTermText, pmcMeetingText,
   pmcRepealText, pnacCompositionText, pnacProcedureText, pncaBoardText, pnscBoardText,
   pnscElectedTermText, pnscQuorumText, pnmcEstablishmentText, pnmcCompositionText,
   pnmcEligibilityText, pnmcTermText, pnmcMeetingsText, pofConstitutionText, pofProcedureText,
   postalCompositionText, postalSoeApplicationText, postalMeetingsText, psfBoardText,
   psfMeetingsText,
   suparcoCompositionText, suparcoMeetingsText, psqcaBoardText, psqcaRegulationsText,
   tobaccoCompositionText, tobaccoTermText, pvmcCompositionText, pvmcTermText,
   pvmcRegulationsText, wapdaCompositionText, wapdaMeetingsText, pqaBoardText, pqaMeetingsText,
   pressCompositionText, pressTermText, pressQuorumText, ppibCompositionText, ppibTermText,
   ppibMeetingsText, privatisationBoardText, privatisationMeetingsText, p3aBoardText,
   p3aQuorumText, rraCompositionText, rraTermText, rraConflictText, smedaCompositionText,
   smedaTermText, smedaMeetingsText, sbpBscCompositionText, sbpBscProcedureText,
   tdapCompositionText, tdapProcedureText, pcaaBoardText, pcaaProcedureText, pcaaRepealText,
   pcaaAirportsRepealText, ngraCompositionText, ngraRetirementText, ngraRepealText,
   ograTermCapText, soeCompanyDefinitionText, soeIndependentServiceText, soeBoardMeetingsText]

/-! ### 5.1 Bookkeeping helpers -/

/-- Whether a quorum is left to rules, regulations or the body's own procedure. -/
def QuorumRule.isDelegated : QuorumRule → Bool
  | .delegatedToRules => true
  | _ => false

/-- Whether a quorum is stated as a fraction of the membership. -/
def QuorumRule.isFraction : QuorumRule → Bool
  | .fraction _ _ _ _ => true
  | _ => false

private theorem bor_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

private def tenureCheck (f : TenureRule → Bool) (b : StatutoryBoard) : Bool :=
  match b.tenure with
  | some t => f t
  | none => true

private theorem tenure_elim {f : TenureRule → Bool} {b : StatutoryBoard} {t : TenureRule}
    (h : tenureCheck f b = true) (ht : b.tenure = some t) : f t = true := by
  unfold tenureCheck at h
  rw [ht] at h
  exact h

private def seatsQuorumCheck (f : Nat → Nat → Bool) (b : StatutoryBoard) : Bool :=
  match exactSeats b, minQuorum b with
  | some n, some q => f n q
  | _, _ => true

private theorem seatsQuorum_elim {f : Nat → Nat → Bool} {b : StatutoryBoard} {n q : Nat}
    (h : seatsQuorumCheck f b = true) (hn : exactSeats b = some n) (hq : minQuorum b = some q) :
    f n q = true := by
  unfold seatsQuorumCheck at h
  rw [hn, hq] at h
  exact h

/-! ### 5.2 Census of the registry -/

/-- **Size.** Part D registers twenty-five governing organs. -/
theorem boardsD_count : boardsD.length = 25 := by decide

/-- One organ per instrument: the twenty-five entries come from twenty-five distinct Acts and
Ordinances. -/
theorem boardsD_distinct_acts : (boardsD.map (·.act)).eraseDups.length = 25 := by decide

/-- Sixty-eight verbatim provisions anchor the registry. -/
theorem sourcesD_count : sourcesD.length = 68 := by decide

/-- **Traceability.** Every registered organ has at least one verbatim provision of its own Act in
`sourcesD`, and every provision in `sourcesD` comes from a registered Act, from an instrument that
repealed one, or from the SOE Act that two registered Ordinances incorporate. -/
theorem all_boards_sourced_and_sources_traceable :
    (∀ b ∈ boardsD, sourcesD.any (fun s => s.act == b.act) = true) ∧
    (∀ s ∈ sourcesD,
      (boardsD.any (fun b => b.act == s.act) || supersededActs.any (fun p => p.2 == s.act) ||
        soeOverlayActs.any (fun p => p.2 == s.act)) = true) := by
  decide

/-- **Supersession.** Three registered instruments have been repealed, four repealing provisions
are quoted (the 1982 aviation Ordinance falls under two 2023 Acts), and each repealed instrument is
in the registry. -/
theorem superseded_boards :
    boardsD.filter (fun b => supersededActs.any (fun p => p.1 == b.act)) =
      [pmcCouncil, pcaaBoard, ngraAuthority] ∧
    supersededActs.length = 4 := by
  decide

/-! ### 5.3 Universal theorems -/

private theorem quorums_positive_check :
    ∀ b ∈ boardsD, (match minQuorum b with | some q => decide (0 < q) | none => true) = true := by
  decide

/-- **Positivity.** Every quorum the Acts fix needs at least one member. -/
theorem all_quorums_positive :
    ∀ b ∈ boardsD, ∀ q : Nat, minQuorum b = some q → 0 < q := by
  intro b hb q hq
  have h := quorums_positive_check b hb
  rw [hq] at h
  exact of_decide_eq_true h

private def fractionCheck (b : StatutoryBoard) : Bool :=
  match b.quorum with
  | .fraction num den ru _ => ru && decide (0 < num) && decide (num ≤ den) && decide (0 < den)
  | _ => true

private theorem fraction_check_all : ∀ b ∈ boardsD, fractionCheck b = true := by decide

/-- **Ceiling rounding.** Every fractional quorum in Part D rounds up, and is a genuine fraction:
positive, not above one, with a positive denominator. -/
theorem all_fraction_quorums_round_up :
    ∀ b ∈ boardsD, ∀ (num den : Nat) (ru rc : Bool), b.quorum = .fraction num den ru rc →
      ru = true ∧ 0 < num ∧ num ≤ den ∧ 0 < den := by
  intro b hb num den ru rc hq
  have h := fraction_check_all b hb
  unfold fractionCheck at h
  rw [hq] at h
  have h' : (ru && decide (0 < num) && decide (num ≤ den) && decide (0 < den)) = true := h
  exact ⟨band_left (band_left (band_left h')),
    of_decide_eq_true (band_right (band_left (band_left h'))),
    of_decide_eq_true (band_right (band_left h')), of_decide_eq_true (band_right h')⟩

private theorem tenures_positive_check :
    ∀ b ∈ boardsD, tenureCheck (fun t => decide (0 < t.termYears)) b = true := by
  decide

/-- **Positive terms.** Every term an Act fixes is at least a year long. -/
theorem all_tenures_positive :
    ∀ b ∈ boardsD, ∀ t : TenureRule, b.tenure = some t → 0 < t.termYears := by
  intro b hb t ht
  exact of_decide_eq_true (tenure_elim (tenures_positive_check b hb) ht)

private def seatCheck (b : StatutoryBoard) : Bool :=
  (match b.minSeats with | some lo => decide (0 < lo) | none => true) &&
  (match b.maxSeats with | some hi => decide (0 < hi) | none => true) &&
  (match b.minSeats, b.maxSeats with
    | some lo, some hi => decide (lo ≤ hi)
    | _, _ => true)

private theorem seat_check_all : ∀ b ∈ boardsD, seatCheck b = true := by decide

/-- **Coherent seat bounds.** Every stated bound is positive, and a lower bound never exceeds the
upper bound. -/
theorem all_seat_bounds_coherent :
    ∀ b ∈ boardsD,
      (∀ lo : Nat, b.minSeats = some lo → 0 < lo) ∧
      (∀ hi : Nat, b.maxSeats = some hi → 0 < hi) ∧
      (∀ lo hi : Nat, b.minSeats = some lo → b.maxSeats = some hi → lo ≤ hi) := by
  intro b hb
  have h := seat_check_all b hb
  unfold seatCheck at h
  refine ⟨?_, ?_, ?_⟩
  · intro lo hlo
    rw [hlo] at h
    exact of_decide_eq_true (band_left (band_left h))
  · intro hi hhi
    rw [hhi] at h
    exact of_decide_eq_true (band_right (band_left h))
  · intro lo hi hlo hhi
    rw [hlo, hhi] at h
    exact of_decide_eq_true (band_right h)

private theorem quorum_within_min_check :
    ∀ b ∈ boardsD,
      (match b.minSeats, minQuorum b with
        | some n, some q => decide (q ≤ n)
        | _, _ => true) = true := by
  decide

/-- **Feasibility.** No quorum the Acts fix exceeds the least membership the Act allows. -/
theorem all_quorums_within_min_seats :
    ∀ b ∈ boardsD, ∀ n q : Nat, b.minSeats = some n → minQuorum b = some q → q ≤ n := by
  intro b hb n q hn hq
  have h := quorum_within_min_check b hb
  rw [hn, hq] at h
  exact of_decide_eq_true h

private theorem exact_check_all :
    ∀ b ∈ boardsD,
      seatsQuorumCheck (fun n q => b.quorum.metBy n q true && !b.quorum.metBy n (q - 1) true) b =
        true := by
  decide

/-- **Exactness of the computed quorum.** Wherever the Act fixes the membership exactly, the
computed quorum is the least attendance that passes `metBy`: `q` members with the chair pass and
`q - 1` do not. For the fractional quorums this is the ceiling reading at work. -/
theorem all_quorum_counts_exact :
    ∀ b ∈ boardsD, ∀ n q : Nat, exactSeats b = some n → minQuorum b = some q →
      b.quorum.metBy n q true = true ∧ b.quorum.metBy n (q - 1) true = false := by
  intro b hb n q hn hq
  have h := seatsQuorum_elim (exact_check_all b hb) hn hq
  have h' : (b.quorum.metBy n q true && !b.quorum.metBy n (q - 1) true) = true := h
  refine ⟨band_left h', ?_⟩
  have h2 : (!b.quorum.metBy n (q - 1) true) = true := band_right h'
  cases hm : b.quorum.metBy n (q - 1) true with
  | false => rfl
  | true => rw [hm] at h2; exact Bool.noConfusion h2

private def attainableCheck (b : StatutoryBoard) : Bool :=
  match exactSeats b with
  | some n => b.quorum.isDelegated || b.quorum.metBy n n true
  | none => true

private theorem attainable_check_all : ∀ b ∈ boardsD, attainableCheck b = true := by decide

/-- **Attainability.** Wherever the membership is exact, a full meeting with the chair is a quorum,
unless the Act leaves the quorum to subordinate rules. -/
theorem all_exact_quorums_attainable :
    ∀ b ∈ boardsD, ∀ n : Nat, exactSeats b = some n →
      b.quorum.isDelegated = true ∨ b.quorum.metBy n n true = true := by
  intro b hb n hn
  have h := attainable_check_all b hb
  unfold attainableCheck at h
  rw [hn] at h
  exact bor_cases h

private theorem share_check_all :
    ∀ b ∈ boardsD,
      seatsQuorumCheck (fun n q => decide (n ≤ 3 * q) && decide (4 * q ≤ 3 * n)) b = true := by
  decide

/-- **Quorum band.** Wherever both the membership and the quorum are fixed, the quorum lies between
one third and three quarters of the membership. -/
theorem all_quorum_shares_between_one_third_and_three_quarters :
    ∀ b ∈ boardsD, ∀ n q : Nat, exactSeats b = some n → minQuorum b = some q →
      n ≤ 3 * q ∧ 4 * q ≤ 3 * n := by
  intro b hb n q hn hq
  have h := seatsQuorum_elim (share_check_all b hb) hn hq
  have h' : (decide (n ≤ 3 * q) && decide (4 * q ≤ 3 * n)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-- Both ends of the band are reached: the Railway Regulatory Authority's quorum is exactly three
quarters (3 of 4), and the Nursing and Midwifery Council's is the smallest share, 7 of 19. -/
theorem quorum_band_extremes :
    exactSeats rraAuthority = some 4 ∧ minQuorum rraAuthority = some 3 ∧
    exactSeats pnmcCouncil = some 19 ∧ minQuorum pnmcCouncil = some 7 := by
  decide

private theorem exact_seats_check :
    ∀ b ∈ boardsD,
      (match exactSeats b with
        | some n => decide (3 ≤ n) && decide (n ≤ 31)
        | none => true) = true := by
  decide

/-- **Size band.** Every exactly-fixed seat count lies between three (NGRA) and thirty-one (the seats
s. 4(1) of the PNCA Act lists; thirty persons when there is no Minister of State). -/
theorem all_exact_memberships_between_three_and_thirty_one :
    ∀ b ∈ boardsD, ∀ n : Nat, exactSeats b = some n → 3 ≤ n ∧ n ≤ 31 := by
  intro b hb n hn
  have h := exact_seats_check b hb
  rw [hn] at h
  have h' : (decide (3 ≤ n) && decide (n ≤ 31)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

private theorem term_band_check :
    ∀ b ∈ boardsD,
      tenureCheck (fun t => decide (2 ≤ t.termYears) && decide (t.termYears ≤ 5)) b = true := by
  decide

/-- **Term band.** Every term recorded in a `tenure` field of Part D is between two and five years.
The side constants for other office-holders (`wapdaChairmanTermYears`, `pqaReappointmentTermYears`,
`rraMemberInitialTerms`) fall in the same band. -/
theorem all_terms_between_two_and_five_years :
    ∀ b ∈ boardsD, ∀ t : TenureRule, b.tenure = some t → 2 ≤ t.termYears ∧ t.termYears ≤ 5 := by
  intro b hb t ht
  have h := tenure_elim (term_band_check b hb) ht
  have h' : (decide (2 ≤ t.termYears) && decide (t.termYears ≤ 5)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

private theorem capped_service_check :
    ∀ b ∈ boardsD,
      tenureCheck (fun t =>
        match maxServiceYears t with
        | some m => decide (6 ≤ m) && decide (m ≤ 10)
        | none => true) b = true := by
  decide

/-- **Service band.** Wherever a `tenure` field records a cap on the number of terms, the longest
service it allows is between six and ten years. -/
theorem all_capped_service_between_six_and_ten_years :
    ∀ b ∈ boardsD, ∀ (t : TenureRule) (m : Nat),
      b.tenure = some t → maxServiceYears t = some m → 6 ≤ m ∧ m ≤ 10 := by
  intro b hb t m ht hm
  have h := tenure_elim (capped_service_check b hb) ht
  rw [hm] at h
  have h' : (decide (6 ≤ m) && decide (m ≤ 10)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

private theorem retirement_check :
    ∀ b ∈ boardsD,
      tenureCheck (fun t =>
        match t.retirementAge with
        | some r => decide (65 ≤ r) && decide (r ≤ 66)
        | none => true) b = true := by
  decide

/-- **Age limits.** Every general age limit in Part D is sixty-five or sixty-six. -/
theorem all_retirement_ages_sixty_five_or_sixty_six :
    ∀ b ∈ boardsD, ∀ (t : TenureRule) (r : Nat),
      b.tenure = some t → t.retirementAge = some r → 65 ≤ r ∧ r ≤ 66 := by
  intro b hb t r ht hr
  have h := tenure_elim (retirement_check b hb) ht
  rw [hr] at h
  have h' : (decide (65 ≤ r) && decide (r ≤ 66)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-- **Age limits — wording.** Four entries carry a general age limit. Three end office "on
attaining" sixty-five (PPIB, RRA, NGRA); only the Nursing and Midwifery Council states a maximum age
that may itself still be held (sixty-six), so its age ceiling is sixty-seven. -/
theorem age_limit_census :
    boardsD.filter (fun b => tenureCheck (fun t => t.retirementAge.isSome) b && b.tenure.isSome) =
      [pnmcCouncil, ppibBoard, rraAuthority, ngraAuthority] ∧
    boardsD.filter (fun b => tenureCheck (fun t => t.ageInclusive) b && b.tenure.isSome) =
      [pnmcCouncil] ∧
    pnmcCouncil.tenure.bind ageCeiling = some 67 ∧
    ppibBoard.tenure.bind ageCeiling = some 65 ∧
    rraAuthority.tenure.bind ageCeiling = some 65 ∧
    ngraAuthority.tenure.bind ageCeiling = some 65 := by
  decide

private theorem meetings_check :
    ∀ b ∈ boardsD,
      (match b.meetingsPerYearMin with
        | some k => decide (1 ≤ k) && decide (k ≤ 4)
        | none => true) = true := by
  decide

/-- **Meeting band.** Every minimum recorded from an enabling Act's own text is between one and four
meetings a year. (SOE Act s. 22(1)(a), incorporated by the Postal and PNSC Ordinances, would give
six: §4.26.) -/
theorem all_meeting_minimums_between_one_and_four :
    ∀ b ∈ boardsD, ∀ k : Nat, b.meetingsPerYearMin = some k → 1 ≤ k ∧ k ≤ 4 := by
  intro b hb k hk
  have h := meetings_check b hb
  rw [hk] at h
  have h' : (decide (1 ≤ k) && decide (k ≤ 4)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-! ### 5.4 Comparative theorems -/

/-- Five Acts leave the quorum to rules, regulations or nothing at all. -/
theorem delegated_quorum_boards :
    boardsD.filter (·.quorum.isDelegated) =
      [pncaBoard, psqcaBoard, tobaccoBoard, pvmcCouncil, pqaBoard] := by
  decide

/-- Five Acts state the quorum as a fraction of the membership. -/
theorem fraction_quorum_boards :
    boardsD.filter (·.quorum.isFraction) =
      [madrasahBoard, pnmcCouncil, postalBoard, ppibBoard, privatisationBoard] := by
  decide

/-- Six Acts make the Chairman part of the quorum: in person on the literal text (SUPARCO, TDAP), or
the Chairman or a member authorised, designated or appointed to act for him (WAPDA, RRA, the 1982
Civil Aviation Authority, NGRA). See the table under `QuorumRule.metBy`. -/
theorem chair_required_boards :
    boardsD.filter (·.quorum.requiresChair) =
      [suparcoCommission, wapdaAuthority, rraAuthority, tdapBoard, pcaaBoard, ngraAuthority] := by
  decide

/-- **Casting votes — each enabling Act's own text.** Thirteen of the twenty-five enabling Acts give
the person presiding a casting vote in their own words; twelve do not.

This is a census of the `hasCastingVote` field, not of the law as overlaid. The PNSC Board is among
the twelve because the PNSC Ordinance has no casting-vote clause, but its s. 23 is "Subject to the
provisions of the SOE Act, including section 22 thereof", and SOE Act s. 22(3) gives the Chairman a
casting vote (`soe_overlay_on_postal_and_pnsc`). The Postal Board is among the thirteen on its own
s. 10(5), which SOE Act s. 22(3) repeats. -/
theorem casting_vote_census :
    (boardsD.filter (·.hasCastingVote)).length = 13 ∧
    boardsD.filter (fun b => !b.hasCastingVote) =
      [pmcCouncil, pnacBoard, pncaBoard, pnscBoard, psfBoard, psqcaBoard, tobaccoBoard,
       pvmcCouncil, wapdaAuthority, pqaBoard, pcaaBoard, ngraAuthority] := by
  decide

/-- **Meeting frequency — each enabling Act's own text.** Five organs must meet in every quarter
(recorded as four meetings a year); the Science Foundation and SMEDA twice a year; the Madrasah
Board, PNAC and SUPARCO at least once; fifteen Acts state no frequency.

This is a census of the `meetingsPerYearMin` field. Two entries are also subject to SOE Act
s. 22(1)(a) ("The Board of a company shall meet ... at least once in every two months") through
their own enabling Ordinance: the Postal Board (recorded as four, s. 10(1); s. 3A) and the PNSC
Board (recorded as `none`; s. 23). See §4.26 for the figure and for the doubt whether "company"
reaches a body created by Ordinance. -/
theorem meeting_frequency_census :
    boardsD.filter (·.meetingsPerYearMin == some 4) =
      [pmcCouncil, pnmcCouncil, postalBoard, p3aBoard, tdapBoard] ∧
    boardsD.filter (·.meetingsPerYearMin == some 2) = [psfBoard, smedaBoard] ∧
    boardsD.filter (·.meetingsPerYearMin == some 1) =
      [madrasahBoard, pnacBoard, suparcoCommission] ∧
    (boardsD.filter (·.meetingsPerYearMin.isNone)).length = 15 := by
  decide

/-- Eight organs have no term for their members in the enabling Act's own text (for the Postal
Board the term is left to the SOE Act: s. 5). -/
theorem untermed_boards :
    boardsD.filter (·.tenure.isNone) =
      [madrasahBoard, pnacBoard, postalBoard, suparcoCommission, psqcaBoard, privatisationBoard,
       sbpBscBoard, pcaaBoard] := by
  decide

/-- Term caps recorded in `tenure`: three Acts word the cap absolutely (PMC, RRA, SMEDA); two entries
carry a consecutive-terms cap — the Nursing and Midwifery Council in terms ("not for more than two
consecutive terms", s. 7(4)) and TDAP on the reading of "eligible for another term of three years"
(s. 12(5)) explained at its entry. The NGRA is in neither list: its Ordinance says only "eligible
for reappointment for a similar term" and states no cap. -/
theorem lifetime_and_consecutive_caps :
    boardsD.filter (fun b => tenureCheck (fun t => t.isLifetimeCap) b && b.tenure.isSome) =
      [pmcCouncil, rraAuthority, smedaBoard] ∧
    boardsD.filter (fun b =>
        tenureCheck (fun t => t.maxTerms.isSome && !t.isLifetimeCap) b && b.tenure.isSome) =
      [pnmcCouncil, tdapBoard] ∧
    ngraAuthority.tenure.bind (·.maxTerms) = none := by
  decide

/-- **Shortest, longest and ceiling terms — among the recorded `tenure` fields only.** Of the
seventeen `tenure` entries, the Tobacco Board's is the only two-year term, the RRA Chairman's the only
five-year term, and the Science Foundation's the only one recorded as a ceiling ("not exceeding
three years").

The statement is about the one term each entry records, not about every term in the twenty-five
Acts. Outside the `tenure` fields the Acts also have: a two-year initial term for the RRA Member
Finance (s. 3(8)(d), `rraMemberInitialTerms`); a five-year term for the WAPDA Chairman (s. 4(2),
`wapdaChairmanTermYears`) and for a Port Qasim reappointment (s. 6(3),
`pqaReappointmentTermYears`); a ceiling on SMEDA's additional term ("one additional term not
exceeding three years", s. 6(4)); and a ceiling on every Nursing and Midwifery Council term ("the
term of a member shall not exceed the term of the Council", s. 7(1) proviso). -/
theorem shortest_longest_and_ceiling_terms :
    boardsD.filter (fun b => tenureCheck (fun t => t.termYears == 2) b && b.tenure.isSome) =
      [tobaccoBoard] ∧
    boardsD.filter (fun b => tenureCheck (fun t => t.termYears == 5) b && b.tenure.isSome) =
      [rraAuthority] ∧
    boardsD.filter (fun b => tenureCheck (fun t => t.isCeiling) b && b.tenure.isSome) =
      [psfBoard] ∧
    (boardsD.filter (·.tenure.isSome)).length = 17 ∧
    rraMemberInitialTerms = [4, 3, 2] ∧ wapdaChairmanTermYears = 5 ∧
    pqaReappointmentTermYears = 5 := by
  decide

/-- Longest service under each recorded cap: six years on the PMC Council, the Nursing and Midwifery
Council, SMEDA and TDAP (the last on the reading of s. 12(5) explained at its entry), and ten for the
RRA Chairman. The NGRA Chairman has no cap on terms: `maxServiceYears` is `none`. -/
theorem capped_service_years :
    pmcCouncil.tenure.bind maxServiceYears = some 6 ∧
    pnmcCouncil.tenure.bind maxServiceYears = some 6 ∧
    smedaBoard.tenure.bind maxServiceYears = some 6 ∧
    tdapBoard.tenure.bind maxServiceYears = some 6 ∧
    rraAuthority.tenure.bind maxServiceYears = some 10 ∧
    ngraAuthority.tenure.bind maxServiceYears = none ∧
    boardsD.filter (fun b => tenureCheck (fun t => t.maxTerms.isSome) b && b.tenure.isSome) =
      [pmcCouncil, pnmcCouncil, rraAuthority, smedaBoard, tdapBoard] := by
  decide

/-! ### 5.5 Per-authority theorems -/

/-- **Madrasah Board — "a fraction being counted as one".** Half of twenty-one is ten and a half,
counted as eleven: eleven members are a quorum and ten are not, although ten would satisfy the
rounded-down reading. -/
theorem madrasah_fraction_counted_as_one :
    madrasahBoard.quorum.metBy 21 11 true = true ∧
    madrasahBoard.quorum.metBy 21 10 true = false ∧
    (QuorumRule.fraction 1 2 false false).metBy 21 10 true = true ∧
    minQuorum madrasahBoard = some 11 := by
  decide

/-- **PMC — two quorum figures.** Section 7(2) says six, which equals the s. 4(5) constitution
floor; s. 4(2) says seven. A meeting of six meets the first figure and not the second; a meeting of
seven meets both. The theorem states the gap and does not say which figure governs. -/
theorem pmc_two_quorums :
    minQuorum pmcCouncil = some 6 ∧ pmcConstitutionFloor = 6 ∧ pmcSection4Quorum = 7 ∧
    pmcCouncil.quorum.metBy 9 6 true = true ∧
    (QuorumRule.fixedCount pmcSection4Quorum false).metBy 9 6 true = false ∧
    pmcCouncil.quorum.metBy 9 7 true = true ∧
    (QuorumRule.fixedCount pmcSection4Quorum false).metBy 9 7 true = true := by
  decide

/-- **PMC — lifetime cap.** No member serves more than two three-year terms in all. -/
theorem pmc_lifetime_service : pmcCouncil.tenure.bind lifetimeServiceYears = some 6 := by
  decide

/-- **Nursing and Midwifery Council — the seat-count anomaly.** The clauses of s. 4(1) add up to
eighteen, not the nineteen the section states; at eighteen the one-third quorum would be six rather
than seven. -/
theorem pnmc_seat_count_anomaly :
    pnmcEnumeratedSeats = 18 ∧ pnmcCouncil.minSeats = some 19 ∧
    pnmcCouncil.quorum.countAt 18 = some 6 ∧ pnmcCouncil.quorum.countAt 19 = some 7 := by
  decide

/-- **Nursing and Midwifery Council — one third, rounded up.** Seven of nineteen are a quorum, six
are not. -/
theorem pnmc_one_third_rounds_up :
    pnmcCouncil.quorum.metBy 19 7 true = true ∧ pnmcCouncil.quorum.metBy 19 6 true = false := by
  decide

/-- **Nursing and Midwifery Council — the maximum age.** Two consecutive three-year terms give a run
of six years, and "the maximum age for a member of the Council shall be sixty-six years": a member
may serve while aged sixty-six and ceases on turning sixty-seven. So a person appointed at fifty
has the full six years; at sixty-two, five (aged 62 to 66); at sixty-six, one; at sixty-seven,
none (over the maximum age: ineligible).

The last conjunct shows what the stricter wording would give: had the Act said "on attaining the
age of sixty-six" (`ageInclusive := false`), an appointee of sixty-two would have four years, not
five. -/
theorem pnmc_service_by_age :
    pnmcCouncil.tenure.bind ageCeiling = some 67 ∧
    pnmcCouncil.tenure.bind (effectiveServiceYears · 50) = some 6 ∧
    pnmcCouncil.tenure.bind (effectiveServiceYears · 62) = some 5 ∧
    pnmcCouncil.tenure.bind (effectiveServiceYears · 66) = some 1 ∧
    pnmcCouncil.tenure.bind (effectiveServiceYears · 67) = some 0 ∧
    (pnmcCouncil.tenure.map (fun t => { t with ageInclusive := false })).bind
      (effectiveServiceYears · 62) = some 4 := by
  decide

/-- **PNCA — 31 seats, 30 without a Minister of State.** The entry records the thirty-one seats
s. 4(1) lists; under the clause (b) proviso the Board has one member fewer when there is no Minister
of State for Culture. -/
theorem pnca_seat_count :
    exactSeats pncaBoard = some 31 ∧ pncaSeatsWithoutMinisterOfState + 1 = 31 ∧
    pncaBoard.quorum.isDelegated = true := by
  decide

/-- **PNSC — what the s. 23 quorum requires.** At least six directors, and not more than the Board
has, three of them independent and one ex officio. -/
theorem pnsc_quorum_requires (s p i e : Nat) (h : pnscQuorumMet s p i e = true) :
    p ≤ s ∧ 6 ≤ p ∧ 3 ≤ i ∧ 1 ≤ e ∧ i + e ≤ p := by
  have h' : (pnscBoard.quorum.metBy s p true && decide (3 ≤ i) && decide (1 ≤ e) &&
      decide (i + e ≤ p)) = true := h
  have hm : pnscBoard.quorum.metBy s p true = true := band_left (band_left (band_left h'))
  have hm' : (decide (p ≤ s) && (decide (6 ≤ p) && (!false || true))) = true := hm
  exact ⟨of_decide_eq_true (band_left hm'), of_decide_eq_true (band_left (band_right hm')),
    of_decide_eq_true (band_right (band_left (band_left h'))),
    of_decide_eq_true (band_right (band_left h')), of_decide_eq_true (band_right h')⟩

/-- PNSC examples, on the ten-director Board of s. 14(1): six with three independents and one
ex-officio director is a quorum; six with two independents, or with no ex-officio director, is not;
nor is five, nor any count above the ten directors. -/
theorem pnsc_quorum_examples :
    pnscEnactedSeats = 10 ∧
    pnscQuorumMet pnscEnactedSeats 6 3 1 = true ∧ pnscQuorumMet pnscEnactedSeats 6 2 1 = false ∧
    pnscQuorumMet pnscEnactedSeats 6 3 0 = false ∧ pnscQuorumMet pnscEnactedSeats 5 3 1 = false ∧
    pnscQuorumMet pnscEnactedSeats 11 5 2 = false ∧ pnscQuorumMet pnscEnactedSeats 10 5 2 = true := by
  decide

/-- **Postal Board.** Six of twelve with three independents and one ex-officio member is a quorum;
five, or six with only two independents, is not; nor is any count above the membership, nor a count
that claims more independent members than the seven independent seats or more ex-officio members
than the five ex-officio seats. -/
theorem postal_quorum_examples :
    postalQuorumMet 6 3 1 = true ∧ postalQuorumMet 5 3 1 = false ∧
    postalQuorumMet 6 2 1 = false ∧ postalQuorumMet 13 3 1 = false ∧
    postalQuorumMet 12 7 5 = true ∧ postalQuorumMet 12 8 4 = false ∧
    postalQuorumMet 12 6 6 = false := by
  decide

/-- **Postal Board — the quorum does not turn on the seat count.** Whether the Chairman is a twelfth
member or one of the six independent members (eleven persons), not less than fifty per cent is six;
and the twelve seats are the seven independent and five ex-officio seats. -/
theorem postal_quorum_same_on_either_seat_count :
    postalPersonsIfChairmanAmongSix = 11 ∧
    postalBoard.quorum.countAt 12 = some 6 ∧
    postalBoard.quorum.countAt postalPersonsIfChairmanAmongSix = some 6 ∧
    postalBoard.quorum.metBy postalPersonsIfChairmanAmongSix 5 true = false ∧
    postalIndependentSeats + postalExOfficioSeats = 12 := by
  decide

/-- **P3A Board.** Without the Finance Division member there is never a quorum, however many attend. -/
theorem p3a_quorum_needs_finance_member (p k : Nat) : p3aQuorumMet p k false = false := by
  apply not_true_eq_false'
  intro h
  have h' : (p3aBoard.quorum.metBy 11 p true && decide (2 ≤ k) && false &&
      decide (k + 1 ≤ p) && decide (k ≤ p3aPrivateSeats) &&
      decide (p ≤ k + p3aOtherSeats)) = true := h
  exact Bool.noConfusion (band_right (band_left (band_left (band_left h'))))

/-- P3A examples: five with two private-sector members and the Finance member is a quorum; five
with one private-sector member is not; nor is a count that claims six private-sector members (there
are five such seats) or more than six others. -/
theorem p3a_quorum_examples :
    p3aQuorumMet 5 2 true = true ∧ p3aQuorumMet 5 1 true = false ∧
    p3aQuorumMet 4 2 true = false ∧ p3aQuorumMet 11 5 true = true ∧
    p3aQuorumMet 8 6 true = false ∧ p3aQuorumMet 9 2 true = false := by
  decide

/-- **SMEDA.** Six including two ex-officio Members is a quorum; six with one is not, nor is a count
that claims more ex-officio Members, or more other Members, than the Board can have on any reading.
The lifetime cap is two three-year terms. -/
theorem smeda_quorum_and_service :
    smedaQuorumMet 6 2 = true ∧ smedaQuorumMet 6 1 = false ∧ smedaQuorumMet 5 2 = false ∧
    smedaQuorumMet 12 6 = false ∧ smedaQuorumMet 12 4 = true ∧ smedaQuorumMet 6 6 = false ∧
    smedaQuorumMet 11 2 = false ∧
    smedaBoard.tenure.bind lifetimeServiceYears = some 6 := by
  decide

/-- **TDAP — no quorum without the Chairman limb.** If the "including the Chairman" limb of
s. 13(2) is not satisfied, no meeting of the TDAP Board, ordinary or reconvened, can decide. Who
satisfies the limb is a separate question (`tdap_chairman_limb_readings`). -/
theorem tdap_quorum_needs_chairman (o p : Nat) (r : Bool) : tdapQuorumMet o p false r = false := by
  cases r with
  | true => rfl
  | false =>
    apply not_true_eq_false'
    intro h
    have h' : (decide (4 ≤ o) && false && decide (3 ≤ p)) = true := h
    exact Bool.noConfusion (band_right (band_left h'))

/-- **TDAP — the Chairman is indispensable on the literal reading of s. 13(2), without an s. 12(7)
delegate.** Reading "including the Chairman" as the Chairman in person (`delegateCounts := false`),
an absent Chairman means no quorum, whoever else attends and whether or not he has authorised an
officer under s. 12(7). The theorem is confined to that reading: it does not hold if the authorised
officer is taken to stand for the Chairman. -/
theorem tdap_literal_reading_needs_chairman_in_person (o p : Nat) (delegatePresent r : Bool) :
    tdapQuorumMet o p (tdapChairLimb false delegatePresent false) r = false := by
  have hl : tdapChairLimb false delegatePresent false = false := by
    cases delegatePresent <;> rfl
  rw [hl]
  exact tdap_quorum_needs_chairman o p r

/-- **TDAP — the two readings of the Chairman limb.** With four official members (the Chairman's
s. 12(7) officer among them) and three private-sector members but no Chairman in person, there is no
quorum on the literal reading and there is one if the authorised officer stands for the Chairman.
The Chairman in person satisfies the limb on either reading. -/
theorem tdap_chairman_limb_readings :
    tdapQuorumMet 4 3 (tdapChairLimb false true false) false = false ∧
    tdapQuorumMet 4 3 (tdapChairLimb false true true) false = true ∧
    tdapQuorumMet 4 3 (tdapChairLimb true false false) false = true ∧
    tdapQuorumMet 4 3 (tdapChairLimb true false true) false = true ∧
    tdapQuorumMet 4 3 (tdapChairLimb false false true) false = false := by
  decide

/-- **TDAP — the quorum override.** The ordinary quorum is four official members (with the
Chairman) and three private-sector members, seven in all; at a meeting reconvened after a failed
quorum the Chairman alone may decide. -/
theorem tdap_quorum_override :
    tdapQuorumMet 4 3 true false = true ∧ tdapQuorumMet 3 3 true false = false ∧
    tdapQuorumMet 4 2 true false = false ∧ tdapQuorumMet 0 0 true true = true ∧
    minQuorum tdapBoard = some (4 + 3) ∧ tdapEnactedSeats = 16 := by
  decide

/-- **NGRA — the alternative quorum.** The Chairman and one member suffice. Without the Chairman
both members are needed, only when the Chairman is absent from Pakistan or unable to act, and only
if the Federal Government has appointed one of them to act as Chairman. -/
theorem ngra_alternative_quorum :
    ngraQuorumMet true false false 1 = true ∧ ngraQuorumMet false false true 2 = false ∧
    ngraQuorumMet false true true 2 = true ∧ ngraQuorumMet false true true 1 = false ∧
    ngraQuorumMet false true false 2 = false ∧ ngraQuorumMet true false false 3 = false := by
  decide

/-- **NGRA — no acting Chairman, no chairless quorum.** Without the Chairman, two members are a
quorum only if one of them has been appointed by the Federal Government to act as Chairman
(s. 3(7)). -/
theorem ngra_chairless_quorum_needs_acting_chairman (u : Bool) (m : Nat) :
    ngraQuorumMet false u false m = false := by
  apply not_true_eq_false'
  intro h
  have h' : (decide (m ≤ 2) && (u && false && decide (2 ≤ m))) = true := h
  exact Bool.noConfusion (band_right (band_left (band_right h')))

/-- **NGRA — no cap on terms.** The Ordinance makes the Chairman "eligible for reappointment for a
similar term" and states no maximum number of terms, so the only limit on his continuous service is
retirement at sixty-five: fifteen years for an appointee of fifty, five for one of sixty. -/
theorem ngra_no_term_cap :
    ngraAuthority.tenure.bind (·.maxTerms) = none ∧
    ngraAuthority.tenure.bind maxServiceYears = none ∧
    ngraAuthority.tenure.bind (effectiveServiceYears · 50) = some 15 ∧
    ngraAuthority.tenure.bind (effectiveServiceYears · 60) = some 5 ∧
    ngraAuthority.tenure.bind (effectiveServiceYears · 65) = some 0 := by
  decide

/-- **RRA — (a) no Chairman and no Vice-Chairman acting: no quorum.** If the Chairman is absent, or
is present but interested in the decision (s. 5(3)), and the Vice-Chairman is not acting as Chairman
under s. 3(13), the Chairman limb of s. 4(1) fails, however many Members attend. -/
theorem rra_no_chairman_no_acting_vice_chairman_blocks_quorum (p i : Nat) (c ci : Bool)
    (hc : (c && !ci) = false) : rraQuorumMet p i c ci false = false := by
  apply not_true_eq_false'
  intro h
  have h' : (decide (i ≤ p) && decide (p ≤ cond c 4 3) && (!(c && ci) || decide (1 ≤ i)) &&
      rraAuthority.quorum.metBy 4 (p - i) ((c && !ci) || false)) = true := h
  have h2 := band_right h'
  have hl : ((c && !ci) || false) = false := by rw [hc]; rfl
  rw [hl, metBy_needs_chair rraAuthority.quorum 4 (p - i) rfl] at h2
  exact Bool.noConfusion h2

/-- **RRA — an interested Chairman blocks the decision unless the Vice-Chairman acts.** Under
s. 5(3) an interested Chairman's presence does not count; with no Vice-Chairman acting under
s. 3(13) there is then no quorum for that decision. -/
theorem rra_interested_chairman_blocks_quorum (p i : Nat) (c : Bool) :
    rraQuorumMet p i c true false = false :=
  rra_no_chairman_no_acting_vice_chairman_blocks_quorum p i c true (by cases c <;> rfl)

/-- **RRA — (b) the Vice-Chairman acting under s. 3(13).** When the Chairman is absent and the
Vice-Chairman acts as Chairman, a quorum needs him and "two other Members": all three Members,
none of them interested. -/
theorem rra_vice_chairman_acting_needs_all_three_members (p i : Nat) (ci : Bool)
    (h : rraQuorumMet p i false ci true = true) : p = 3 ∧ i = 0 := by
  have h' : (decide (i ≤ p) && decide (p ≤ 3) && (!(false && ci) || decide (1 ≤ i)) &&
      rraAuthority.quorum.metBy 4 (p - i) ((false && !ci) || true)) = true := h
  have hp3 : p ≤ 3 := of_decide_eq_true (band_right (band_left (band_left h')))
  have hq := band_right h'
  have hq' : (decide (p - i ≤ 4) &&
      (decide (3 ≤ p - i) && (!true || ((false && !ci) || true)))) = true := hq
  have h3 : 3 ≤ p - i := of_decide_eq_true (band_left (band_right hq'))
  have hp : p = 3 := Nat.le_antisymm hp3 (Nat.le_trans h3 (Nat.sub_le p i))
  refine ⟨hp, ?_⟩
  cases i with
  | zero => rfl
  | succ k =>
    rw [hp] at h3
    exact absurd h3 (Nat.not_le_of_gt (Nat.sub_lt (Nat.succ_pos 2) (Nat.succ_pos k)))

/-- RRA examples. With the Chairman: he and two Members are a quorum; with one of three present
interested it is not, but the full Authority with one interested Member still is. With the
Vice-Chairman acting under s. 3(13): the three Members with the Chairman absent are a quorum, but not
if one of them is interested, and two Members are not; if the Chairman is present but interested
and the Vice-Chairman is taken to act for that decision, the three Members are a quorum, and without
the Vice-Chairman acting they are not. -/
theorem rra_quorum_examples :
    rraQuorumMet 3 0 true false false = true ∧ rraQuorumMet 3 1 true false false = false ∧
    rraQuorumMet 4 1 true false false = true ∧
    rraQuorumMet 3 0 false false true = true ∧ rraQuorumMet 3 1 false false true = false ∧
    rraQuorumMet 2 0 false false true = false ∧ rraQuorumMet 3 0 false false false = false ∧
    rraQuorumMet 4 1 true true true = true ∧ rraQuorumMet 4 1 true true false = false ∧
    rraQuorumMet 4 2 true true true = false ∧ rraQuorumMet 4 0 false false true = false := by
  decide

/-- **RRA — Chairman's service.** Two five-year terms at most, ended at sixty-five; the three
Members' initial terms are staggered at four, three and two years. -/
theorem rra_chairman_service :
    rraAuthority.tenure.bind (effectiveServiceYears · 50) = some 10 ∧
    rraAuthority.tenure.bind (effectiveServiceYears · 60) = some 5 ∧
    rraMemberInitialTerms = [4, 3, 2] := by
  decide

/-- **Port Qasim — reappointment longer than the first term.** The initial term is three years
but a reappointment may be for five. -/
theorem pqa_reappointment_longer_than_first_term :
    pqaBoard.tenure.map (·.termYears) = some 3 ∧ 3 < pqaReappointmentTermYears := by
  decide

/-- **WAPDA.** The Chairman's five-year term exceeds a Member's three; the quorum of two needs the
Chairman or the Member he authorises (s. 7(2)): the three Members without the Chairman and without
an authorised Member among them are not a quorum. -/
theorem wapda_terms_and_quorum :
    wapdaAuthority.tenure.map (·.termYears) = some 3 ∧ wapdaChairmanTermYears = 5 ∧
    wapdaAuthority.quorum.metBy 4 2 true = true ∧ wapdaAuthority.quorum.metBy 4 3 false = false ∧
    wapdaAuthority.maxSeats = some 4 := by
  decide

/-- **Civil Aviation Authority Board (1982).** Seven listed members and up to three additional ones;
a quorum of the Chairman and three members. -/
theorem pcaa_board_size_and_quorum :
    pcaaListedSeats + pcaaMaxAdditionalMembers = 10 ∧ minQuorum pcaaBoard = some 4 := by
  decide

/-- **Press Council.** Its quorum of nine is less than half of its nineteen members; the Chairman
may serve at most two consecutive three-year terms. -/
theorem press_quorum_below_half :
    minQuorum pressCouncil = some 9 ∧ 2 * 9 < 19 ∧ pressChairmanMaxConsecutiveTerms = 2 := by
  decide

/-- **Privatisation Commission.** At the minimum membership of eight the one-third quorum is three;
it rises with a larger Board. -/
theorem privatisation_quorum_by_size :
    privatisationBoard.quorum.countAt 8 = some 3 ∧ privatisationBoard.quorum.countAt 9 = some 3 ∧
    privatisationBoard.quorum.countAt 10 = some 4 := by
  decide

/-- **PPIB.** A non-ex-officio member appointed at sixty-three has two years before the age limit. -/
theorem ppib_service_by_age :
    ppibBoard.tenure.bind (effectiveServiceYears · 63) = some 2 ∧
    ppibBoard.quorum.countAt 15 = some 8 := by
  decide

/-- **Science Foundation.** A quorum of nine out of nineteen trustees; terms are ceilings. -/
theorem psf_quorum_and_ceiling :
    minQuorum psfBoard = some 9 ∧ exactSeats psfBoard = some 19 ∧
    psfBoard.tenure.map (·.isCeiling) = some true := by
  decide

/-- **SUPARCO.** Three members including the Chairman; the Commission as listed in s. 8(1) has six. -/
theorem suparco_quorum :
    minQuorum suparcoCommission = some 3 ∧ suparcoEnactedSeats = 6 ∧
    suparcoCommission.quorum.requiresChair = true := by
  decide

/-- **SBP Banking Services Corporation.** Five Directors until regulations prescribe otherwise. -/
theorem sbp_bsc_interim_quorum : minQuorum sbpBscBoard = some 5 := by decide

/-- **Madrasah Board meetings.** At most six months between meetings. -/
theorem madrasah_meeting_gap : madrasahMaxMonthsBetweenMeetings = 6 ∧
    madrasahBoard.meetingsPerYearMin = some 1 := by
  decide

/-! ### 5.6 The SOE Act overlay -/

/-- **SOE Act overlay on the PNSC and Postal Boards.** Both enabling Ordinances are in the registry
and incorporate the SOE Act; the registry fields are the Ordinances' own text and differ from the
overlay as follows.

* *Casting vote.* The PNSC Ordinance has none (`hasCastingVote = false`); SOE Act s. 22(3) gives the
  Chairman one. The Postal Ordinance has its own (s. 10(5)), which s. 22(3) repeats.
* *Meetings.* The PNSC Ordinance states no frequency and the Postal Ordinance four a year; SOE Act
  s. 22(1)(a), worded for "The Board of a company", would require six.
* *Independent members.* The PNSC Ordinance's three-year terms are renewable without limit on its
  own text and the Postal Ordinance fixes no term; SOE Act s. 12(4) limits an independent member to
  nine years on a Board — exactly three PNSC terms — and bars a third consecutive term without a
  three-year gap, so two consecutive PNSC terms (six years) are the longest unbroken run. -/
theorem soe_overlay_on_postal_and_pnsc :
    boardsD.filter (fun b => soeOverlayActs.any (fun p => p.1 == b.act)) =
      [pnscBoard, postalBoard] ∧
    pnscBoard.hasCastingVote = false ∧ postalBoard.hasCastingVote = true ∧
    soeChairmanHasCastingVote = true ∧
    pnscBoard.meetingsPerYearMin = none ∧ postalBoard.meetingsPerYearMin = some 4 ∧
    soeCompanyBoardMeetingsPerYearMin = 6 ∧ 4 < soeCompanyBoardMeetingsPerYearMin ∧
    pnscBoard.tenure.bind maxServiceYears = none ∧ postalBoard.tenure = none ∧
    pnscBoard.tenure.map (·.termYears * 3) = some soeIndependentMaxYears ∧
    pnscBoard.tenure.map (·.termYears * soeIndependentMaxConsecutiveTerms) = some 6 ∧
    soeIndependentCoolingOffYears = 3 := by
  decide

end Statutes.StatutoryBoardsD
