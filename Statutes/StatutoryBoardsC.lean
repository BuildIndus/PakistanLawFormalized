import Statutes.Source

/-! # Statutory Boards, Part C — federal statutory authorities, commissions, councils and corporations

A polymorphic, zero-axiom governance registry of the governing organs of twenty-four federal
statutory bodies, one per Act or Ordinance. Every figure is read from the cited page of the official
primary-source PDF and is anchored by a `StatutoryText` placed directly above the entry that relies
on it.

**Types.** `QuorumRule` (fixed count, fraction of the membership, strict majority, or not fixed by
the Act), `TenureRule` (term, whether it is a ceiling, cap on terms and whether that cap is for life,
retirement age), `StatutoryBoard` (one governing organ, with the seat bounds its Act fixes) and
`PresidingRule` (who must take the chair, kept apart from the quorum).

**Conventions (read these before relying on a number).**
* A field is `none` or `.delegatedToRules` whenever the Act does not itself fix the figure. Nothing
  is filled in from rules, regulations, notifications or practice.
* `minSeats` / `maxSeats` are the least and greatest membership the Act itself allows. A floor is
  recorded where the seats the Act names guarantee it and the rest turn on bodies that may not exist
  or appointments the Act leaves open (NCRC: fifteen named seats plus the chairs of whatever
  provincial commissions exist; NTC: "upto seven", at least the Chairman; NLC and PIDAMA: named seats
  plus notified members). No bound is recorded when the Government may change the membership by
  notification or order without limit, or when the count turns on a number the Act does not state
  ("each Province", "Chief Ministers of the Provinces"). Co-opted persons are not counted, though a
  person co-opted "as a member" can change the denominator of a fractional quorum for the item
  concerned (NAVTTC ss. 4(5), 5(3); Halal Authority s. 5(3)).
* **`QuorumRule` is the numeric head-count gate only** (with, where `requiresChair` is set, the
  office-holders whose presence the quorum provision itself names). It is necessary, not always
  sufficient: an Act may add a composition requirement (NCRC s. 12(4): half the ex-officio members;
  NHA s. 5(4): three independent and one ex-officio member; PBC s. 7(2): four independent and one
  ex-officio member), a mandatory presider (section 4.25), or a rule on which members may decide
  (NCMR s. 16(5) proviso). Each is modelled by its own predicate in section 6.
* `present` counts **eligible, non-conflicted members**: where an Act disregards a member with a
  disclosed interest "for the purpose of constitution of a quorum" (NTC s. 24(6)(b), PIDAMA
  s. 29(3)(b)) or requires him to absent himself (NCHR s. 16(2)), he is not counted.
* `countAt` is a numeric threshold; it does not say the threshold is attainable. Where the body has
  fewer seats than the threshold (a one-member NTC against a quorum of two) no attendance reaches it.
* `tenure` describes the appointed (non ex-officio) members of the organ; `none` where the Act fixes
  no term for them (members at pleasure, all ex officio, or the term left to the Government). It is
  the **enabling Act's own text**: where an Act incorporates the State-Owned Enterprises (Governance
  and Operations) Act, 2023 with priority (NHA, PBC), the SOE overlay of section 4.26 applies on top.
  `termYears` is the **nominal ordinary full term**; holdovers until a successor is appointed (NCHR
  Chairperson, NCMR, NEF) and remainder-only appointments to casual vacancies (NCMR, NCRC, NCSW, NEF,
  PARC) are documented, not modelled. `maxTerms` caps the number of terms; `isLifetimeCap` is `true`
  only when the Act words that cap as an absolute limit ("shall not hold office for more than two
  terms", "a second, and final, term") rather than as a limit on consecutive or renewed terms.
  `isCeiling` is `true` when the term is stated as "not exceeding N years".
* **Fractional quorums always round up** (`roundUp := true`): "one-half" or "fifty per cent" of a
  body of `n` members needs the least whole number of members not less than `n/2`, because fewer
  members are not that fraction of the body. Only the National Logistics Corporation Act says so in
  terms ("the fraction being counted as one"); for every other fractional quorum below the ceiling is
  the plain reading of the Act, and each entry says which.
* `meetingsPerYearMin` is the least number of meetings a year the Act requires; "once in every
  quarter" is recorded as 4, and so is the PAEC's "not less than four meetings ... every year",
  which is not a quarterly cadence (see `quarterlyCadenceBoards`). An annual-report duty is not a
  meeting cadence: PAC, NCHR, PBFSC and RLA must report annually but have no express annual meeting.
* `hasCastingVote` is a **body-level existence flag**: `true` where the Act gives a casting vote to
  someone at the organ's meetings. Who holds it differs: the person presiding (NCHR, NCMR, NCSW,
  NAVTTC, PAC, PAEC, and the NCRC in the Chairperson's absence) or the Chairperson by title (NEF,
  NLC, PIDAMA), which an acting presider does not obviously inherit: see `castingVoteByTitle`.

**Registry** (seats · quorum rule · least quorum · term × cap · casting vote · meetings a year):

| #  | Body | Seats | Quorum rule (head-count) | Least | Tenure | Cast | Meet |
|----|------|-------|--------------------------|-------|--------|------|------|
| 1  | NCHD — Commission | 6 | as prescribed | — | at pleasure | no | — |
| 2  | NCHR — Commission | each Province | ≥ 1/2 of total | — | 4 y, extendable once | yes | — |
| 3  | NCMR — Commission | each Province | 1/2 of total (+ s. 16(5) proviso) | — | 4 y | yes | 4 |
| 4  | NCRC — Commission | ≥ 15 | ≥ 50% of total (+ 50% ex officio) | — | 3 y, 2 terms for life | yes | 4 |
| 5  | NCSW — Commission | each Province | ≥ 1/2 of total | — | 3 y | yes | 4 |
| 6  | NACTA — Board of Governors | 28 | 50% of total | 14 | ex officio | no | 1 |
| 7  | NEF — Board of Governors | 13 | simple majority | 7 | 3 y | yes | 2 |
| 8  | NHA — National Highway Council | 9 by default, by notification | ≥ 50% of total (+ 3 indep., 1 ex officio) | — | — (SOE: 9 y) | no (SOE: yes) | — |
| 9  | NLC — National Logistics Board | ≥ 8 | 1/2, OIC and DG present | — | not fixed | yes | 2 |
| 10 | Rahmatul-lil-Aalameen Authority | 9 | as prescribed | — | 3 y | no | — |
| 11 | National Security Council | Chief Ministers | not fixed | — | ex officio | no | — |
| 12 | NTC — Commission | 1–7 | 2 incl. Chairman | 2 | 5 y | no | — |
| 13 | NAVTTC — Board | ≤ 20 | 1/2 of total | — | 3 y, retire 65 | yes | 4 |
| 14 | PAC Kamra — Board | 6 | 3 | 3 | 4 y | yes | — |
| 15 | PARC — Board of Governors | ≥ 2 | 1/3 of total unless prescribed; none if adjourned | — | 3 y | no | 2 |
| 16 | PAEC — Commission | 9 by default, Government may change | 4 incl. Chairman | 4 | 3 y | yes | 4 (not quarterly) |
| 17 | Banking and Finance Services Commission | 1–5 | not fixed | — | set by Government | no | — |
| 18 | PBC — Board | 16 | ≥ 50% of total (+ 4 indep., 1 ex officio) | 8 | 3 y × 2 consecutive (SOE: 9 y) | no (SOE: yes) | 4 |
| 19 | PCST — Board of Governors | by notification | 10 | 10 | 3 y × 2 | no | 2 |
| 20 | PCATP — Executive Committee (steady state) | 16 | bye-laws | — | 2 y × 2 consecutive | no | — |
| 21 | PCRWR — Board of Governors | 17 by default, Government may change | 8 | 8 | 3 y | no | 2 |
| 22 | PCSIR — Council | 21 | 10 | 10 | 3 y | no | 2 |
| 23 | Pakistan Halal Authority — Board of Governors | Provinces | as prescribed | — | 3 y, 2 terms for life | no | — |
| 24 | PIDAMA — the Authority | ≥ 8 | not fixed | — | 3 y × 2 consecutive | yes | 4 |

All theorems are kernel-checked with zero axioms. -/

namespace Statutes.StatutoryBoardsC

private def nchdPdf : String :=
  "pdfs/administrator47c9f207b96177e21ada8ef85bed1e8f-47dd9f7e0ff1.pdf"

private def nchrPdf : String :=
  "pdfs/administratorf9cbd16a4c92eb98d33c52dea80d5aca-a8838dd92c84.pdf"

private def ncmrPdf : String :=
  "pdfs/administratore4325bc295486048c9fe04f2e101056f-5c951bc7cf08.pdf"

private def ncrcPdf : String :=
  "pdfs/administrator318670be8bab15de3271087ccc7c9b82-ecb37c18a3ec.pdf"

private def ncswPdf : String :=
  "pdfs/administrator456e98499a1ff5b77c5265534b8c3856-0eed8d477355.pdf"

private def nactaPdf : String :=
  "pdfs/administrator3057c240184b028627727957e4caf5cc-906ac01888c6.pdf"

private def nefPdf : String :=
  "pdfs/administratorcbd1f429c38e2f5aafbdb40e6c6b8491-764fe78c2358.pdf"

private def nhaPdf : String :=
  "pdfs/administrator1cbd99cb7f8f339e9c392ec37738953f-e3c1322294e2.pdf"

private def nlcPdf : String :=
  "pdfs/administrator119b5e22479a27172fa12c9797c45940-e2363be1be98.pdf"

private def rlaPdf : String :=
  "pdfs/administrator5b1721b5ac90c58b596d027298533e75-4903f573659e.pdf"

private def nscPdf : String :=
  "pdfs/administrator91784afca8bf52d3bcad5e1a0446f336-3833d1bfc242.pdf"

private def ntcPdf : String :=
  "pdfs/administratorc497ae1825e3a92bb86ced7327f0209b-17f7576539e8.pdf"

private def navttcPdf : String :=
  "pdfs/administrator9eb32b0bb1aba94fc376186c27a8fdeb-80c42dd69c6a.pdf"

private def pacPdf : String :=
  "pdfs/administratoraed14d36f9b9cb1259757b1af838ca51-3e57f763ad89.pdf"

private def parcPdf : String :=
  "pdfs/administrator8b3d323c0cf37678679497c5aafbab40-61b5a0004e97.pdf"

private def paecPdf : String :=
  "pdfs/administrator3d7efadcb67ac48dd8fd78c78cd1c1fb-5166c03aa76b.pdf"

private def pbfscPdf : String :=
  "pdfs/administrator7ac8536ae0f83f2fe330a76c8d376d62-22d13bc9c819.pdf"

private def pbcPdf : String :=
  "pdfs/administrator79c76a6cda926cc288d9f9b6a5d5b264-e9ba948cec40.pdf"

private def pcstPdf : String :=
  "pdfs/administrator0a85c951c94661ccab1cda17572988a5-a3b959295b7f.pdf"

private def pcatpPdf : String :=
  "pdfs/administrator34876031ae7438385933aa2c76f22c2e-31f6a523d454.pdf"

private def pcrwrPdf : String :=
  "pdfs/administratord6369a6d16474d51e20eac4a31ae883e-755abd468092.pdf"

private def pcsirPdf : String :=
  "pdfs/administrator8fe52ef9364bae85d4b0f2153b3a0525-d84b25d3aa7a.pdf"

private def phaPdf : String :=
  "pdfs/administrator1d376dbb967abb1d9ed2dcb3ae978dbc-bc21fcbe3b2d.pdf"

private def pidamaPdf : String :=
  "pdfs/administrator3bf1e8a3888cfe726c05dcc016953b38-edbc6117fe2c.pdf"

/-- State-Owned Enterprises (Governance and Operations) Act, 2023, incorporated by the NHA and PBC
Acts (section 4.26). -/
private def soePdf : String :=
  "pdfs/administrator7d647915d9ac2e727b54f495d7933648-e3b9291b7379.pdf"

/-- Pakistan Army Act, 1952, for s. 8G (abolition of the CJCSC, a member of the National Security
Council on the face of its Act). -/
private def armyPdf : String :=
  "pdfs/administrator5a436c410d7fc88fc27dae7b864c6f63-bdd63e47b8c5.pdf"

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

private theorem band_false_right {a b : Bool} (h : b = false) : (a && b) = false := by
  rw [h]; cases a <;> rfl

private theorem chair_clause_true (rc : Bool) : (!rc || true) = true := by
  cases rc <;> rfl

private theorem not_true_eq_false' {a : Bool} (h : a = true → False) : a = false := by
  cases a
  · rfl
  · exact False.elim (h rfl)

/-! ## 1. The governance types -/

/-- How an Act fixes the **numeric head-count** of a quorum. `requiresChair` records that the
quorum provision itself names office-holders whose presence is a condition of every quorum (the
Chairman of the NTC or PAEC; the OIC and Director General of the NLC). Composition requirements
(so many independent or ex-officio members), presiding rules and conflict exclusions are not part of
this type: see the module conventions. -/
inductive QuorumRule where
  /-- A stated number of members. -/
  | fixedCount (minMembers : Nat) (requiresChair : Bool)
  /-- `num/den` of the total membership; `roundUp` takes the least whole number of members that is
  not less than the fraction (ceiling), otherwise the fraction is rounded down. -/
  | fraction (num den : Nat) (roundUp : Bool) (requiresChair : Bool)
  /-- More than half of the total membership. -/
  | strictMajority (requiresChair : Bool)
  /-- The Act fixes no quorum: it is left to rules, regulations, bye-laws or the body's own
  procedure, or simply not addressed. -/
  | delegatedToRules
  deriving Repr, DecidableEq

/-- Tenure of an appointed member. `termYears` is the nominal ordinary full term: it ignores a
holdover until a successor is appointed and the shorter remainder of a predecessor's term served by
someone filling a casual vacancy. `isCeiling` marks a term stated as "not exceeding" `termYears`;
`maxTerms := some k` caps the number of terms (`none`: no cap in the Act); `isLifetimeCap` marks a
cap worded as an absolute limit rather than a limit on consecutive or renewed terms;
`retirementAge` is the age at which a member ceases to hold office. -/
structure TenureRule where
  termYears : Nat
  isCeiling : Bool
  maxTerms : Option Nat
  isLifetimeCap : Bool
  retirementAge : Option Nat
  deriving Repr, DecidableEq

/-- Who must take the chair at a meeting of an organ, and the substitute the Act names. A presiding
rule is not a quorum rule: it says who presides, not how many members attend, and a meeting that
meets the head-count but has neither the presider nor the substitute in the chair is not properly
constituted (`meetingProperlyConstituted`). `substitute` is the Act's own words for the person
who presides in the presider's absence. -/
structure PresidingRule where
  body : String
  citation : String
  presider : String
  substitute : String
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

/-- Whether the rule makes the presence of the chair (or other named office-holders) a condition of
the quorum. -/
def QuorumRule.requiresChair : QuorumRule → Bool
  | .fixedCount _ rc => rc
  | .fraction _ _ _ rc => rc
  | .strictMajority rc => rc
  | .delegatedToRules => false

/-- The numeric threshold of the rule for a body of `seats` members: the stated count, the ceiling
(or floor) of the fraction, or one more than half. `none` when the Act fixes no quorum or the
fraction has a zero denominator. It is a threshold, not a promise that it can be reached: where
`seats` is below it (a one-member NTC against a quorum of two) no attendance attains it, and
`metBy` is then never `true`. -/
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

/-- Least quorum of a registered organ, computable only from the Act: a fixed count needs no seat
number; a fraction or majority needs the Act to fix the membership exactly
(`minSeats = maxSeats`). -/
def minQuorum (b : StatutoryBoard) : Option Nat :=
  match b.quorum with
  | .fixedCount m _ => some m
  | .delegatedToRules => none
  | q =>
    match b.minSeats, b.maxSeats with
    | some lo, some hi => if lo = hi then q.countAt lo else none
    | _, _ => none

/-- **The numeric head-count (and named office-holder) gate.** Do `present` members out of
`seats`, with or without the office-holders the quorum provision names, satisfy the Act's numeric
quorum? `present` counts eligible, non-conflicted members only. This gate is necessary, not always
sufficient: composition requirements (NCRC, NHA, PBC), presiding rules and decision rules are
separate predicates (section 6.5). An empty body (`seats = 0`), attendance above the membership
(`seats < present`) and a fraction with a zero denominator are rejected outright, and a quorum the
Act does not fix is never certified from the Act alone. -/
def QuorumRule.metBy (q : QuorumRule) (seats present : Nat) (chairPresent : Bool) : Bool :=
  (decide (0 < seats) && decide (present ≤ seats)) &&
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

/-- A rule that no empty meeting can satisfy: a positive count, a positive rounded-up fraction with
a positive denominator, a majority, or a quorum the Act does not fix. (A rounded-down fraction can
be zero for a small body, so it is not positively shaped.) -/
def QuorumRule.positiveShape : QuorumRule → Bool
  | .fixedCount m _ => decide (0 < m)
  | .fraction num den ru _ => decide (0 < num) && decide (0 < den) && ru
  | .strictMajority _ => true
  | .delegatedToRules => true

/-- **Guard.** No quorum is ever certified with more members present than the body has seats. -/
theorem metBy_within_seats (q : QuorumRule) (seats p : Nat) (chair : Bool)
    (h : q.metBy seats p chair = true) : p ≤ seats :=
  of_decide_eq_true (band_right (band_left h))

/-- **Guard.** A body with no seats never has a quorum: `metBy 0 0 false = false`. -/
theorem metBy_rejects_empty_body (q : QuorumRule) (p : Nat) (chair : Bool) :
    q.metBy 0 p chair = false := by
  unfold QuorumRule.metBy
  exact band_false_left _ (band_false_left _ (decide_eq_false (Nat.lt_irrefl 0)))

/-- **Guard.** Attendance above the membership is rejected, whatever the rule. -/
theorem metBy_rejects_overfull (q : QuorumRule) (seats p : Nat) (chair : Bool)
    (h : seats < p) : q.metBy seats p chair = false := by
  unfold QuorumRule.metBy
  exact band_false_left _ (band_false_right (decide_eq_false (Nat.not_le_of_gt h)))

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

/-- Where the Act names the chair (or other office-holders) as part of the quorum, no attendance
without them is a quorum, however large. -/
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

/-- More members present (up to the full membership) never loses a quorum. -/
theorem metBy_mono (q : QuorumRule) (seats p p' : Nat) (chair : Bool) (hp : p ≤ p')
    (hs : p' ≤ seats) (h : q.metBy seats p chair = true) : q.metBy seats p' chair = true := by
  have hm := band_right h
  apply band_intro (band_intro (band_left (band_left h)) (decide_eq_true hs))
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

/-- Every well-formed rule is met when the whole of a non-empty body attends with its chair: no such
quorum is impossible to form. -/
theorem full_attendance_meets_quorum (q : QuorumRule) (seats : Nat) (hs : 0 < seats)
    (h : q.wellFormedAt seats) : q.metBy seats seats true = true := by
  apply band_intro (band_intro (decide_eq_true hs) (decide_eq_true (Nat.le_refl seats)))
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

/-- An empty meeting of a non-empty body is never a quorum under a positively shaped rule. -/
theorem empty_meeting_never_quorum (q : QuorumRule) (seats : Nat) (chair : Bool)
    (hq : q.positiveShape = true) (hs : 0 < seats) : q.metBy seats 0 chair = false := by
  apply not_true_eq_false'
  intro h
  have hm := band_right h
  cases q with
  | fixedCount m rc =>
    have hpos : 0 < m := of_decide_eq_true hq
    have h' : (decide (m ≤ 0) && (!rc || chair)) = true := hm
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hpos (of_decide_eq_true (band_left h')))
  | fraction num den ru rc =>
    cases ru with
    | true =>
      have hq' : (decide (0 < num) && decide (0 < den) && true) = true := hq
      have hnum : 0 < num := of_decide_eq_true (band_left (band_left hq'))
      have hpos : 0 < seats * num := Nat.mul_pos hs hnum
      have h' : (decide (0 < den) && decide (seats * num ≤ 0 * den) && (!rc || chair)) = true := hm
      have hle : seats * num ≤ 0 * den := of_decide_eq_true (band_right (band_left h'))
      rw [Nat.zero_mul] at hle
      exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hpos hle)
    | false =>
      have hq' : (decide (0 < num) && decide (0 < den) && false) = true := hq
      exact Bool.noConfusion (band_right hq')
  | strictMajority rc =>
    have h' : (decide (seats < 2 * 0) && (!rc || chair)) = true := hm
    have hlt : seats < 2 * 0 := of_decide_eq_true (band_left h')
    exact Nat.not_lt_zero seats hlt
  | delegatedToRules => exact Bool.noConfusion hm

/-- A majority of the total membership is always at least half of it: any attendance meeting a
`strictMajority` quorum also meets a rounded-up one-half quorum. -/
theorem strictMajority_meets_half (rc : Bool) (seats p : Nat) (chair : Bool)
    (h : (QuorumRule.strictMajority rc).metBy seats p chair = true) :
    (QuorumRule.fraction 1 2 true rc).metBy seats p chair = true := by
  have hm := band_right h
  have h' : (decide (seats < 2 * p) && (!rc || chair)) = true := hm
  have hlt : seats < 2 * p := of_decide_eq_true (band_left h')
  have hle : seats * 1 ≤ p * 2 := by
    rw [Nat.mul_one, Nat.mul_comm p 2]
    exact Nat.le_of_lt hlt
  exact band_intro (band_left h)
    (band_intro (band_intro (decide_eq_true (Nat.zero_lt_succ 1)) (decide_eq_true hle))
      (band_right h'))

/-! ## 3. Tenure arithmetic -/

/-- Longest service the cap on terms allows, in years: `termYears × maxTerms`, counting each term
as a nominal ordinary full term (no holdover, no extension of unstated length, no remainder term);
`none` when the Act puts no cap on the number of terms. For a consecutive-terms cap this is the
longest unbroken service; for a lifetime cap it is the longest service ever. -/
def maxServiceYears (t : TenureRule) : Option Nat :=
  match t.maxTerms with
  | some k => some (t.termYears * k)
  | none => none

/-- Longest service in a lifetime, where the Act words its cap as absolute; `none` otherwise. -/
def lifetimeServiceYears (t : TenureRule) : Option Nat :=
  if t.isLifetimeCap then maxServiceYears t else none

/-- Service available to a person first appointed at `startAge`: the term cap, cut short by the
retirement age where the Act has one. `none` when neither limit exists. It is a whole-year upper
bound that assumes the person is re-appointed every time the Act allows (NAVTTC re-appointment is
for "such term or terms as the Federal Government may determine"), not a promise of service. -/
def effectiveServiceYears (t : TenureRule) (startAge : Nat) : Option Nat :=
  match maxServiceYears t, t.retirementAge with
  | some m, some r => some (min m (r - startAge))
  | some m, none => some m
  | none, some r => some (r - startAge)
  | none, none => none

private theorem z_sub_eq_zero_of_le : ∀ (b a : Nat), a ≤ b → a - b = 0
  | 0, a, h => by
    have h0 : a = 0 := Nat.eq_zero_of_le_zero h
    rw [h0]
  | b + 1, 0, _ => by
    rw [Nat.sub_succ, z_sub_eq_zero_of_le b 0 (Nat.zero_le b)]; rfl
  | b + 1, a + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact z_sub_eq_zero_of_le b a (Nat.le_of_succ_le_succ h)

/-- A retirement age can only shorten service, never extend it beyond the term cap. -/
theorem effective_le_max (t : TenureRule) (startAge m e : Nat)
    (hm : maxServiceYears t = some m) (he : effectiveServiceYears t startAge = some e) :
    e ≤ m := by
  unfold effectiveServiceYears at he
  rw [hm] at he
  cases hr : t.retirementAge with
  | none =>
    rw [hr] at he
    have e1 : m = e := Option.some.inj he
    exact Nat.le_of_eq e1.symm
  | some r =>
    rw [hr] at he
    have e1 : min m (r - startAge) = e := Option.some.inj he
    rw [← e1]
    exact z_min_le_left m (r - startAge)

/-- Nobody appointed at or below the retirement age serves past it. -/
theorem effective_within_retirement (t : TenureRule) (startAge r e : Nat)
    (hr : t.retirementAge = some r) (ha : startAge ≤ r)
    (he : effectiveServiceYears t startAge = some e) : startAge + e ≤ r := by
  have hsum : startAge + (r - startAge) = r := by
    rw [Nat.add_comm]
    exact z_sub_add_cancel ha
  unfold effectiveServiceYears at he
  rw [hr] at he
  cases hm : maxServiceYears t with
  | none =>
    rw [hm] at he
    have e1 : r - startAge = e := Option.some.inj he
    rw [← e1]
    exact Nat.le_of_eq hsum
  | some m =>
    rw [hm] at he
    have e1 : min m (r - startAge) = e := Option.some.inj he
    rw [← e1]
    exact Nat.le_trans
      (Nat.add_le_add_left (z_min_le_right m (r - startAge)) startAge) (Nat.le_of_eq hsum)

/-- A person already at or past the retirement age has no service left. -/
theorem effective_zero_at_retirement (t : TenureRule) (startAge r e : Nat)
    (hr : t.retirementAge = some r) (ha : r ≤ startAge)
    (he : effectiveServiceYears t startAge = some e) : e = 0 := by
  have hz : r - startAge = 0 := z_sub_eq_zero_of_le startAge r ha
  unfold effectiveServiceYears at he
  rw [hr] at he
  cases hm : maxServiceYears t with
  | none =>
    rw [hm] at he
    have e1 : r - startAge = e := Option.some.inj he
    rw [← e1]
    exact hz
  | some m =>
    rw [hm] at he
    have e1 : min m (r - startAge) = e := Option.some.inj he
    rw [← e1, hz]
    exact Nat.eq_zero_of_le_zero (z_min_le_right m 0)

/-- A lifetime cap is the term cap itself: it never allows more than `termYears × maxTerms`. -/
theorem lifetime_le_max (t : TenureRule) (l : Nat) (h : lifetimeServiceYears t = some l) :
    maxServiceYears t = some l := by
  unfold lifetimeServiceYears at h
  cases hl : t.isLifetimeCap with
  | false => rw [hl] at h; exact Option.noConfusion h
  | true => rw [hl] at h; exact h

/-! ## 4. The registry -/

/-! ### 4.1 National Commission for Human Development Ordinance, 2002 — the Commission -/

def nchdCommissionText : StatutoryText :=
  { act := "National Commission For Human Development Ordinance, 2002"
    citation := "Sections 3(4), 4(2), 5(2), 5(4)"
    pdfFile := nchdPdf
    pdfPage := 4
    verbatim := "(4) The Commission shall comprise the Chairman, to be appointed by the President, and five Members, including a representative of Ministry of Finance, to he appointed by the President on the recommendation of the Chairman: | (2) The Chairman shall hold office for a period of five years. | (2) A Member shall hold office during the pleasure of the President. | (4) The business of the Commission shall be conducted as prescribed." }

/-- The Commission: the Chairman and five Members, six in all (s. 3(4)); its business is conducted
"as prescribed", so the Act fixes no quorum (s. 5(4)). Members hold office during the pleasure of
the President (s. 5(2)), so no member term is recorded; only the Chairman has a fixed term, five
years (s. 4(2)): see `nchdChairmanTermYears`. No casting vote or meeting frequency is fixed (the
quarterly meetings in s. 9(3) are those of the Advisory Council, a different organ). -/
def nchdCommission : StatutoryBoard :=
  { name := "National Commission for Human Development"
    act := "National Commission For Human Development Ordinance, 2002"
    bodyName := "Commission"
    minSeats := some 6
    maxSeats := some 6
    quorum := .delegatedToRules
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Term of the Chairman of the NCHD (s. 4(2)). -/
def nchdChairmanTermYears : Nat := 5

/-! ### 4.2 National Commission for Human Rights Act, 2012 — the Commission -/

def nchrCompositionText : StatutoryText :=
  { act := "National Commission for Human Rights Act, 2012"
    citation := "Section 3(2)-(3)"
    pdfFile := nchrPdf
    pdfPage := 4
    verbatim := "(2) The Commission shall consist of | (a) a Chairperson, who has been, or is qualified to be, a judge of the Supreme Court | (b) one member from each Province | and Islamabad Capital Territory having demonstrable knowledge of, or practical experience in, matters relating to human rights; | (c) Chairperson of the National Commission on Status of Women; | (d) one member from minority communities; and | (e) a Secretary, who shall be appointed by the Commission: | (3) A member shall not be less than forty years of age and shall have knowledge and experience relating to human rights." }

def nchrTermText : StatutoryText :=
  { act := "National Commission for Human Rights Act, 2012"
    citation := "Section 5(1)"
    pdfFile := nchrPdf
    pdfPage := 6
    verbatim := "5. Term of office of Chairperson and of members.—(1) A person appointed as Chairperson or a member shall hold office for a term of four years from the date on which he enters upon his office, however, upon the expiry of the term, the Chairperson shall continue to hold office till the appointment of a new Chairperson: Provided that the term of office may be extended once in the manner provided in section 4." }

def nchrProcedureText : StatutoryText :=
  { act := "National Commission for Human Rights Act, 2012"
    citation := "Section 10(3)-(4)"
    pdfFile := nchrPdf
    pdfPage := 8
    verbatim := "(3) The quorum for a meeting of the Commission shall not be less than one-half of the total membership of the Commission. (4) The decision of the Commission shall be taken by the majority of its members present and, in case of a tie, the member presiding the meeting shall have a casting vote." }

def nchrConflictText : StatutoryText :=
  { act := "National Commission for Human Rights Act, 2012"
    citation := "Section 16(2)-(3)"
    pdfFile := nchrPdf
    pdfPage := 11
    verbatim := "(2) If at any stage during the course of proceedings at any meeting of the Commission, it appears that a member has or may have a financial or personal interest which may cause a substantial conflict of interests in the performance of his functions as such, the member shall forthwith and fully disclose the nature of his interest and absent himself from that meeting so as to enable the remaining members to decide whether the member should be precluded from participating in the meeting by reason of that interest. | (3) If a member fails to disclose any conflict of interest as required under sub-section (2) and is present at a meeting of the Commission or in any manner participates in the proceedings, such proceedings in relation to the relevant matter shall, as soon as such non-disclosure is discovered, be reviewed and be varied or set aside by the Commission without the participation of the member concerned" }

def nchrAnnualReportText : StatutoryText :=
  { act := "National Commission for Human Rights Act, 2012"
    citation := "Section 28(1)"
    pdfFile := nchrPdf
    pdfPage := 15
    verbatim := "28. Annual and special reports of the Commission.—(1) The Commission shall prepare an annual report at the end of the financial year" }

/-- The Commission: a Chairperson, one member from each Province and the Islamabad Capital
Territory, the Chairperson of the NCSW, one minorities member and a Secretary (s. 3(2)); every
member at least forty years old (s. 3(3)): see `nchrMinimumMemberAge`. The Act does not state the
number of Provinces, so no seat total is recorded (with four Provinces the Commission has nine
members: see `nchr_quorum_if_nine`). Quorum "not less than one-half of the total membership": the
Act says nothing about rounding, and the ceiling is the plain reading of "not less than" (s. 10(3));
the member presiding has a casting vote (s. 10(4)). A member with a conflict of interest must
disclose it and "absent himself from that meeting", and undisclosed participation is reviewed
without him (s. 16(2)-(3)): he is not among the `present` members counted for the quorum. A
four-year nominal term that "may be extended once" (s. 5(1)): at most two terms, worded as a limit
on extension, not a lifetime cap; the Act does not state the length of the extension, so the eight
years of `maxServiceYears` assume a full second term. On expiry the Chairperson (not a member)
"shall continue to hold office till the appointment of a new Chairperson" (s. 5(1)), a holdover
the nominal term ignores. The Commission must prepare an annual report (s. 28(1)), but the Act
fixes no meeting cadence. -/
def nchrCommission : StatutoryBoard :=
  { name := "National Commission for Human Rights"
    act := "National Commission for Human Rights Act, 2012"
    bodyName := "Commission"
    minSeats := none
    maxSeats := none
    quorum := .fraction 1 2 true false
    tenure := some { termYears := 4, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := none }

/-- Least age of a member of the NCHR: "not be less than forty years of age" (s. 3(3)); an age of
entry, not a retirement age. -/
def nchrMinimumMemberAge : Nat := 40

/-! ### 4.3 National Commission for Minorities Rights Act, 2025 — the Commission -/

def ncmrCompositionText : StatutoryText :=
  { act := "National Commission for Minorities Rights Act, 2025"
    citation := "Section 3(2)(a)-(c)"
    pdfFile := ncmrPdf
    pdfPage := 4
    verbatim := "(2) The Commission shall consist of— (a) Chairperson who shall be a citizen of Pakistan not below the age of thirty-five years | (b) two minority members from each Province shall be nominated by the respective Provincial Governments | (c) one minority member from Islamabad Capital Territory shall be nominated by the Chief Commissioner Islamabad Capital Territory" }

def ncmrExOfficioText : StatutoryText :=
  { act := "National Commission for Minorities Rights Act, 2025"
    citation := "Section 3(2)(d)-(j)"
    pdfFile := ncmrPdf
    pdfPage := 5
    verbatim := "(d) a member of the National Commission for Human Rights as nominated by the Chairperson of the National Commission for Human Rights; (e) a member of the National Commission on the Status of Women as nominated by the Chairperson of the National Commission on the Status of Women; (f) a member of the National Commission on the Rights of the Child as nominated by the Chairperson of the National Commission on the Rights of the Child; (g) a representative not below the rank of an officer in BPS-21 or equivalent of the Ministry of Human Rights as an ex-officio member; | Ministry of Interior as an ex-officio member." }

def ncmrHoldoverText : StatutoryText :=
  { act := "National Commission for Minorities Rights Act, 2025"
    citation := "Section 3(6) proviso"
    pdfFile := ncmrPdf
    pdfPage := 5
    verbatim := "Provided that a member shall continue to hold office until their successor is duly appointed and notified in accordance with the provisions of this Act." }

def ncmrTermText : StatutoryText :=
  { act := "National Commission for Minorities Rights Act, 2025"
    citation := "Section 5(1)"
    pdfFile := ncmrPdf
    pdfPage := 6
    verbatim := "5. Term of office of Chairperson and members.—(1) The Chairperson and every member, other than ex-officio members, shall hold office for a term of four years from the date on which he enters upon his office." }

def ncmrVacancyText : StatutoryText :=
  { act := "National Commission for Minorities Rights Act, 2025"
    citation := "Section 8 (continued)"
    pdfFile := ncmrPdf
    pdfPage := 7
    verbatim := "the person so appointed on the initial appointment shall hold the office for the residual of the term of office of the Chairperson or member of whom the vacancy has arisen." }

def ncmrMeetingText : StatutoryText :=
  { act := "National Commission for Minorities Rights Act, 2025"
    citation := "Section 16(2), (4)-(6)"
    pdfFile := ncmrPdf
    pdfPage := 10
    verbatim := "(2) The Commission shall meet at least on quarterly basis or whenever a need so arises. | (4) The quorum for meetings shall be one-half of the Commission’s total existing strength, including any members joining through modern techniques like video link conferencing. (5) No decision of the Commission shall be valid unless taken by a majority of the total members present and voting: Provided that where an issue or matter pertains to a particular minority, no decision of the Commission shall be valid unless the members belonging to that minority community are part of the session of the Commission in which such a decision is taken. (6) In the event of a tie, the person chairing the meeting shall have a casting vote." }

/-- The Commission: a Chairperson at least thirty-five years old, two members from each Province,
one from the Islamabad Capital Territory, three members nominated by the sister commissions (NCHR,
NCSW, NCRC) and four ex-officio ministry representatives (s. 3(2)); with four Provinces that is
seventeen, but the Act does not state the number. Quorum "one-half of the Commission's total
existing strength", counting members on video link; silent on rounding, so the ceiling is the plain
reading (s. 16(4)). The head-count is not the whole rule: under the s. 16(5) proviso no decision on
a matter that "pertains to a particular minority" is valid unless the members of that community are
part of the session (`ncmrDecisionValid`). Quarterly meetings (s. 16(2)) and a casting vote for the
person chairing (s. 16(6)). Four-year nominal term, no cap (s. 5(1)); a member holds over "until
their successor is duly appointed and notified" (s. 3(6) proviso), and a person filling a vacancy
serves only "the residual of the term" (s. 8). -/
def ncmrCommission : StatutoryBoard :=
  { name := "National Commission for Minorities Rights"
    act := "National Commission for Minorities Rights Act, 2025"
    bodyName := "Commission"
    minSeats := none
    maxSeats := none
    quorum := .fraction 1 2 true false
    tenure := some { termYears := 4, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-- Least age of the NCMR Chairperson: "not below the age of thirty-five years" (s. 3(2)(a)). -/
def ncmrChairMinimumAge : Nat := 35

/-! ### 4.4 National Commission on the Rights of Child Act, 2017 — the Commission -/

def ncrcChildDefinitionText : StatutoryText :=
  { act := "National Commission on the Rights of Child Act, 2017"
    citation := "Section 2(b)"
    pdfFile := ncrcPdf
    pdfPage := 3
    verbatim := "(b) “child” means any person below the age of eighteen years;" }

def ncrcCompositionText : StatutoryText :=
  { act := "National Commission on the Rights of Child Act, 2017"
    citation := "Section 3(2)(a), (g)-(h)"
    pdfFile := ncrcPdf
    pdfPage := 4
    verbatim := "(2) The Commission shall consist of— | (a) a person being citizen of Pakistan of not | less than forty-five years of age, having | (g) Chairpersons of provincial commissions | on the rights of child, set up under provincial | (h) six members, one each from each Province," }

def ncrcChildMembersText : StatutoryText :=
  { act := "National Commission on the Rights of Child Act, 2017"
    citation := "Section 3(2)(i)-(j)"
    pdfFile := ncrcPdf
    pdfPage := 5
    verbatim := "(i) two children one boy and one girl not below the | age of 15 years; and | (j) Secretary of the Commission." }

def ncrcTermText : StatutoryText :=
  { act := "National Commission on the Rights of Child Act, 2017"
    citation := "Section 6(1)"
    pdfFile := ncrcPdf
    pdfPage := 5
    verbatim := "6. Term of office of Chairperson and members.—(1) The Chairperson and every member, other than ex-officio members, shall hold office for a term of three years, extendable for a further term of three years, provided that Chairperson or a member, other than ex-officio member, shall not hold office for more than two terms." }

def ncrcVacancyText : StatutoryText :=
  { act := "National Commission on the Rights of Child Act, 2017"
    citation := "Section 9"
    pdfFile := ncrcPdf
    pdfPage := 6
    verbatim := "the person so appointed shall hold office for the residual of the term of office of the Chairperson or member of whom the vacancy has arisen." }

def ncrcMeetingText : StatutoryText :=
  { act := "National Commission on the Rights of Child Act, 2017"
    citation := "Section 12(1)-(2)"
    pdfFile := ncrcPdf
    pdfPage := 6
    verbatim := "12. Procedure for transaction of business.—(1) The Commission shall meet regularly at such time as the Chairperson thinks fit, but at least once in every quarter. (2) All decisions at a meeting shall be taken by majority: Provided that in the case of equality of votes, the Chairperson or in his absence the person presiding shall have and can exercise a second or casting vote." }

def ncrcQuorumText : StatutoryText :=
  { act := "National Commission on the Rights of Child Act, 2017"
    citation := "Section 12(4)"
    pdfFile := ncrcPdf
    pdfPage := 7
    verbatim := "(4) Quorum of the meeting shall not be less than fifty percent of its total membership at the time of such meeting: Provided that fifty percent of ex-officio members are also present." }

/-- The Commission: a Chairperson at least forty-five years old (s. 3(2)(a)), five ex-officio
representatives (b)-(f), the Chairpersons of whatever provincial child-rights commissions have been
set up (g), six members (h), two children "not below the age of 15 years" (i), and the Secretary (j)
(s. 3(2)). The fifteen seats (a)-(f) and (h)-(j) are fixed by the Act, so the Commission has at
least fifteen members; the provincial chairs depend on provincial legislation, so no upper bound is
recorded. Of the fifteen named seats, six are ex officio ((b)-(f) and (j)), and every provincial
chair (g) is ex officio too. Quorum "not less than fifty percent of its total membership" (ceiling
by plain reading; the Act is silent on rounding), **and** "fifty percent of ex-officio members are
also present" (s. 12(4)): the head-count is necessary, not sufficient (`ncrcQuorumMet`). At least
quarterly meetings and a casting vote for the Chairperson or, in his absence, the person presiding
(s. 12(1)-(2)). Three-year nominal term extendable once, and no one may "hold office for more than
two terms" (s. 6(1)): a lifetime cap of six years; a person filling a vacancy serves only "the
residual of the term" (s. 9). -/
def ncrcCommission : StatutoryBoard :=
  { name := "National Commission on the Rights of Child"
    act := "National Commission on the Rights of Child Act, 2017"
    bodyName := "Commission"
    minSeats := some 15
    maxSeats := none
    quorum := .fraction 1 2 true false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := true,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-- Share of the ex-officio members who must also be present for an NCRC quorum (s. 12(4) proviso). -/
def ncrcExOfficioQuorumPercent : Nat := 50

/-- Seats the NCRC Act fixes itself: (a)-(f) and (h)-(j) of s. 3(2), 1 + 5 + 6 + 2 + 1. -/
def ncrcNamedSeats : Nat := 15

/-- Ex-officio seats among the named seats: (b)-(f) and the Secretary (j); each provincial chair
under (g) adds one more. -/
def ncrcNamedExOfficioSeats : Nat := 6

/-- Least age of the NCRC Chairperson (s. 3(2)(a)). -/
def ncrcChairMinimumAge : Nat := 45

/-- The child members are "not below the age of 15 years" (s. 3(2)(i)) and, being children, below
eighteen (s. 2(b)): `15 ≤ age < 18`. -/
def ncrcChildMemberAgeOk (age : Nat) : Bool := decide (15 ≤ age) && decide (age < 18)

/-! ### 4.5 National Commission on the Status of Women Act, 2012 — the Commission -/

def ncswChairDefinitionText : StatutoryText :=
  { act := "National Commission on the Status of Women Act, 2012"
    citation := "Section 2(a)"
    pdfFile := ncswPdf
    pdfPage := 3
    verbatim := "(a) “Chairperson” means the Chairperson of the Commission as appointed under section 4, and includes acting chairperson appointed under section 7;" }

def ncswCompositionText : StatutoryText :=
  { act := "National Commission on the Status of Women Act, 2012"
    citation := "Section 3(2)(b)-(e), 3(3)"
    pdfFile := ncswPdf
    pdfPage := 4
    verbatim := "(b) two members from each Province of whom at least one member shall be a woman, one woman member each from Federally Administered Tribal Areas, Azad Jammu and Kashmir, Gilgit-Baltistan, the Islamabad Capital Territory and from minorities; (c) five ex-officio members who shall be representatives of the Ministries of Law, Finance, Foreign Affairs and Interior and the Ministry concerned with the subject of women’s rights not below BPS-20, and who shall not have the right to vote; (d) Chairperson or a designated member of each Provincial Commission on the Women’s rights, set up under provincial laws; and (e) Secretary of the Commission, who shall not have the right to vote. | (3) A member appointed under Paragraph (b) of sub-section (2), shall not be less than thirty years of age" }

def ncswTermText : StatutoryText :=
  { act := "National Commission on the Status of Women Act, 2012"
    citation := "Section 6(1)-(2)"
    pdfFile := ncswPdf
    pdfPage := 5
    verbatim := "(1) A person appointed as the Chairperson and Member shall hold office for a term of three years from the date on which he or she enters upon his or her office | such vacancy shall be filled within thirty days for the unexpired term of the member." }

def ncswActingChairText : StatutoryText :=
  { act := "National Commission on the Status of Women Act, 2012"
    citation := "Section 8"
    pdfFile := ncswPdf
    pdfPage := 6
    verbatim := "8. Acting Chairperson.__ By reason of a vacancy in the office of Chairperson due to death, illness, resignation or otherwise, the Prime Minister shall appoint a woman from amongst the members of the Commission to act as Chairperson for a period of not exceeding thirty days" }

def ncswMeetingText : StatutoryText :=
  { act := "National Commission on the Status of Women Act, 2012"
    citation := "Section 12(1)-(2), (7)-(8)"
    pdfFile := ncswPdf
    pdfPage := 8
    verbatim := "(1) A meeting of the Commission shall be held in each quarter of the year at such times and at such place as the Chairperson may decide. | (2) All meetings shall be chaired by the Chairperson. | (7) The quorum for the meeting of the Commission shall not be less than one half of the total strength of the Commission. (8) The decisions of the Commission shall be taken by the majority of the members present. In case of a tie, the Chairperson of the meeting shall have the casting vote." }

/-- The Commission: two members from each Province and others (s. 3(2)), so no seat total is
recorded; six of its members (the five ex-officio ministry representatives and the Secretary) have
no vote but still count towards its "total strength". Members under s. 3(2)(b) must be at least
thirty (s. 3(3)). Quorum "not less than one half of the total strength" (ceiling by plain reading;
silent on rounding) and a casting vote (s. 12(7)-(8)); a meeting in each quarter (s. 12(1)). The
presider is separate from the quorum: "All meetings shall be chaired by the Chairperson"
(s. 12(2)), which by s. 2(a) includes an acting Chairperson (appointed under s. 8, though s. 2(a)
says s. 7), so a meeting with neither cannot be properly chaired (section 4.25). Three-year nominal
term; the words after "upon his or her office" were omitted by Act XIX of 2021, and the Act now
states no cap (s. 6(1)); a resignation vacancy is filled "for the unexpired term" (s. 6(2)). -/
def ncswCommission : StatutoryBoard :=
  { name := "National Commission on the Status of Women"
    act := "National Commission on the Status of Women Act, 2012"
    bodyName := "Commission"
    minSeats := none
    maxSeats := none
    quorum := .fraction 1 2 true false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-- Number of non-voting members of the NCSW: five ex-officio representatives and the Secretary
(s. 3(2)(c), (e)). -/
def ncswNonVotingMembers : Nat := 6

/-- Least age of an NCSW member appointed under s. 3(2)(b) (s. 3(3)). -/
def ncswMemberMinimumAge : Nat := 30

/-! ### 4.6 National Counter Terrorism Authority Act, 2013 — the Board of Governors -/

def nactaBoardText : StatutoryText :=
  { act := "National Counter Terrorism Authority Act, 2013"
    citation := "Section 5(1)(m)-(n), 6(3)"
    pdfFile := nactaPdf
    pdfPage := 5
    verbatim := "(m) Home Secretaries of the Provinces of Sindh, Punjab, Khyber Pakhtunkhwa, Balochistan, Gilgit-Baltistan and State of Azad Jammu and Kashmir and Chief Commissioner, Islamabad Capital Territory | (n) Inspector General of Police of Provinces of Sindh, Punjab, Khyber Pakhtunkhwa, Balochistan, Islamabad Capital Territory (ICT), Gilgit-Baltistan and State of Azad Jammu and Kashmir. | (3) The quorum to hold a meeting shall be fifty per cent of the total membership: | the presence of heads of various intelligence agencies who are members of the Board shall be mandatory in every meeting of the Board while taking decision on any policy matter." }

def nactaMeetingText : StatutoryText :=
  { act := "National Counter Terrorism Authority Act, 2013"
    citation := "Section 6(4)"
    pdfFile := nactaPdf
    pdfPage := 6
    verbatim := "(4) The Board may meet as and when required but it shall meet at least once in * * * a year." }

/-- The Board of Governors: the Interior Minister (Chairman), four federal Secretaries, two Senators,
two Members of the National Assembly, the heads of IB, FIA, ISI (CT) and a representative of MI, the
National Coordinator, seven Home Secretaries / Chief Commissioner and seven Inspectors General, 28 in
all, every one named in s. 5(1). Quorum "fifty per cent of the total membership" (s. 6(3)): fourteen
exactly, so rounding does not arise at full strength, and the ceiling is the plain reading for any
other strength. The heads of the intelligence agencies must be present for decisions on policy,
which is a condition on the decision, not on the quorum. At least one meeting a year (s. 6(4)).
All members sit ex officio or by nomination with no term; no casting vote. -/
def nactaBoard : StatutoryBoard :=
  { name := "National Counter Terrorism Authority"
    act := "National Counter Terrorism Authority Act, 2013"
    bodyName := "Board of Governors"
    minSeats := some 28
    maxSeats := some 28
    quorum := .fraction 1 2 true false
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := some 1 }

/-! ### 4.7 National Education Foundation Ordinance, 2002 — the Board of Governors -/

def nefCompositionText : StatutoryText :=
  { act := "National Education Foundation Ordinance, 2002"
    citation := "Section 7(I)(1)"
    pdfFile := nefPdf
    pdfPage := 7
    verbatim := "(1) The Board shall consist of thirteen members, including Chairperson, as under" }

def nefTermText : StatutoryText :=
  { act := "National Education Foundation Ordinance, 2002"
    citation := "Section 7(I)(5)-(6)"
    pdfFile := nefPdf
    pdfPage := 8
    verbatim := "(5) The Members of the Board other than ex-officio members shall hold office for a period of three years following the date from which they were appointed as members and shall be eligible for re-appointment on such terms and conditions as may be prescribed under the rules. The Retiring members of the Board shall continue to perform their functions until their successors are appointed. | (6) The Board shall meet at least twice a year." }

def nefQuorumText : StatutoryText :=
  { act := "National Education Foundation Ordinance, 2002"
    citation := "Section 7(I)(18)-(20)"
    pdfFile := nefPdf
    pdfPage := 9
    verbatim := "(18) The quorum necessary for the transaction of the business of the Board shall be observed as simple majority. | In the event of an equality of votes howsoever given the Chairperson shall have a second or casting vote. (20) The Chairperson of Board shall preside at every Board’s meeting. If at any meeting he is not present, the Vice-Chairperson of the Board shall preside over the meeting and, failing him, the members present may choose one of their member to be the Chairperson of the meeting." }

def nefVacancyText : StatutoryText :=
  { act := "National Education Foundation Ordinance, 2002"
    citation := "Section 8"
    pdfFile := nefPdf
    pdfPage := 12
    verbatim := "8. Filling in casual vacancy. Any casual vacancy caused due to the permanent absence of a member, other than ex-officio members, shall be filled by a person nominated by the Federal Government and the person so nominate shall hold office for the un-expired period of the term of his predecessor." }

/-- The Board of Governors: thirteen members including the Chairperson (s. 7(I)(1)); quorum a
"simple majority" (s. 7(I)(18)), read as a majority of the thirteen, so seven; at least two
meetings a year (s. 7(I)(6)). The casting vote is the Chairperson's by title (s. 7(I)(19)); the
Vice-Chairperson presides in the Chairperson's absence and, failing him, a member chosen "to be the
Chairperson of the meeting" (s. 7(I)(20)), which may or may not carry the casting vote:
see `castingVoteByTitle`. Three-year nominal term with re-appointment and no cap (s. 7(I)(5));
retiring members "continue to perform their functions until their successors are appointed"
(s. 7(I)(5)), and a casual vacancy is filled only "for the un-expired period of the term" (s. 8). -/
def nefBoard : StatutoryBoard :=
  { name := "National Education Foundation"
    act := "National Education Foundation Ordinance, 2002"
    bodyName := "Board of Governors"
    minSeats := some 13
    maxSeats := some 13
    quorum := .strictMajority false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 2 }

/-! ### 4.8 National Highway Authority Act, 1991 — the National Highway Council -/

def nhaSoeIncorporationText : StatutoryText :=
  { act := "National Highway Authority Act, 1991"
    citation := "Section 3(4)-(5)"
    pdfFile := nhaPdf
    pdfPage := 5
    verbatim := "(4) Notwithstanding anything contained in this Act, the SOE Act, including sections 12, 15 and 22 thereof, shall apply to the provisions of this Act and in case of any inconsistency between the provisions of this Act and the SOE Act, the provisions of the SOE Act shall prevail. (5) The Authority shall be governed by the Council which shall act as the Board as defined in sub-clause (ii) of clause (b) of section 2 of the SOE Act." }

def nhaCouncilCompositionText : StatutoryText :=
  { act := "National Highway Authority Act, 1991"
    citation := "Section 5(1)(a)-(f)"
    pdfFile := nhaPdf
    pdfPage := 5
    verbatim := "(a) One of the independent Members appointed by the | (b) Secretary of the Finance Division or his nominee not below the rank of Additional Secretary or equivalent | (e) Chief Executive Officer Member | (f) Five independent members to be appointed by the" }

def nhaCouncilQuorumText : StatutoryText :=
  { act := "National Highway Authority Act, 1991"
    citation := "Section 5(2), (4)-(7)"
    pdfFile := nhaPdf
    pdfPage := 6
    verbatim := "(2) Subject to the provisions of the SOE Act in this behalf, the Federal Government may, by notification in the official Gazette, increase or decrease the number of members of the Council subject to having the independent Members in majority and that the quorum rules are adjusted accordingly. | (4) Not less than fifty percent of total membership of the Council including not less than three independent and one ex-officio member shall constitute quorum for a meeting of the Council. (5) The meeting of the Council shall be presided by the Chairman and in case of his absence the meeting shall be presided by such a member as the Chairman may nominate. (6) Decisions of the Council shall be taken in accordance with sub-section (2) of section 22 of the SOE Act. | quorum for meeting of each such committee shall be fifty percent and a fraction shall be rounded as one member." }

def nhaExecutiveBoardQuorumText : StatutoryText :=
  { act := "National Highway Authority Act, 1991"
    citation := "Section 7(4)"
    pdfFile := nhaPdf
    pdfPage := 7
    verbatim := "(4) Fifty percent of its total membership shall constitute quorum for meetings of the Board, a fraction shall be rounded as one member." }

/-- The National Highway Council: six rows in s. 5(1): (a) the Chairman, who is "One of the
independent Members"; (b)-(d) three ex-officio Secretaries or their nominees; (e) the Chief
Executive Officer; (f) five independent members. The Chairman is one of the five independents, not
a sixth, so the Council has nine members by default (five independent and four others), not ten:
see `nhaDefaultSeats`. The total changes only by Federal Government notification under s. 5(2),
which must keep the independent members in a majority and adjust the quorum rules; as that power has
no stated limit, no seat bound is recorded. Quorum "not less than fifty percent of total
membership", **including** "not less than three independent and one ex-officio member" (s. 5(4)):
the head-count is necessary, not sufficient (`nhaQuorumMet`). The Act says "a fraction shall be
rounded as one member" for the Council's committees (s. 5(7)) and the Executive Board (s. 7(4)) but
not for the Council itself; the ceiling is the plain reading of "not less than". The Chairman
presides, or in his absence a member he nominates (s. 5(5)). The NHA Act itself fixes no tenure,
casting vote or meeting frequency; but it applies the SOE Act 2023, "including sections 12, 15 and
22", which prevails on any inconsistency (s. 3(4)), and the Council acts as the SOE Board (s. 3(5));
decisions follow SOE s. 22(2) (s. 5(6)). The registry fields record the NHA Act's own text; the SOE
overlay (a casting vote for the Chairman, a nine-year cap on independent members) is section 4.26. -/
def nhaCouncil : StatutoryBoard :=
  { name := "National Highway Authority"
    act := "National Highway Authority Act, 1991"
    bodyName := "National Highway Council"
    minSeats := none
    maxSeats := none
    quorum := .fraction 1 2 true false
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Independent and ex-officio members needed in every NHA Council quorum (s. 5(4)). -/
def nhaQuorumIndependents : Nat := 3
def nhaQuorumExOfficio : Nat := 1

/-- Default membership of the NHA Council under s. 5(1): five independent members (the Chairman
among them), three ex-officio Secretaries and the Chief Executive Officer. -/
def nhaDefaultSeats : Nat := 9
def nhaDefaultIndependentSeats : Nat := 5
def nhaDefaultExOfficioSeats : Nat := 3

/-! ### 4.9 National Logistics Corporation Act, 2023 — the National Logistics Board -/

def nlcCompositionText : StatutoryText :=
  { act := "National Logistics Corporation Act, 2023"
    citation := "Section 5(2)(a)-(f)"
    pdfFile := nlcPdf
    pdfPage := 5
    verbatim := "(2) The Board shall consist of the following Members, namely:— (a) Deputy Chairman Planning Commission, Pakistan, – Chairperson; (b) Secretary, Defence Division – Member; (c) OIC – Member; (d) Secretary, the concerned Division – Member; (e) Secretary, Ministry of Communication – Member; (f) Secretary, Revenue Division – Member;" }

def nlcCompositionText2 : StatutoryText :=
  { act := "National Logistics Corporation Act, 2023"
    citation := "Section 5(2)(g)-(i)"
    pdfFile := nlcPdf
    pdfPage := 6
    verbatim := "(g) An expert in the field of Logistics – Member, (h) Director General of the Corporation – Member-cum-Secretary; and (i) such other members as may be notified by the Government, on the recommendations of the OIC, from time to time." }

def nlcMeetingText : StatutoryText :=
  { act := "National Logistics Corporation Act, 2023"
    citation := "Section 7(1), (3), (6)-(7)"
    pdfFile := nlcPdf
    pdfPage := 7
    verbatim := "7. Meetings of the Board.—(1) The Board shall meet at least twice in each financial year. | (3) The Chairperson, and in his absence, the Secretary of the division concerned, shall preside at a meeting of the Board. | (6) The decision of the Board shall be taken through a majority vote of the attending Members, and in case of a tie, the Chairperson shall have a casting vote. (7) The quorum for a Board meeting shall be half of the total Members of the Board, the fraction being counted as one: Provided that no meeting of the Board can take place without the presence of the OIC and Director General." }

/-- The National Logistics Board: eight named members (a)-(h) plus "such other members as may be
notified" (s. 5(2)), so at least eight with no upper bound. Not every member sits ex officio: the
logistics expert (g) and the notified members (i) are appointees, but the Act fixes no term for them,
so `tenure` is `none`. Quorum half the total Members, "the fraction being counted as one": the only
Act in this registry that states the ceiling in terms (s. 7(7)). The proviso that "no meeting of the
Board can take place without the presence of the OIC and Director General" is what `requiresChair`
records here: for the NLC the `chairPresent` argument of `metBy` means the OIC and the Director
General are both present, not that the Chairperson is. The presider is a further, separate
requirement: the Chairperson or, in his absence, the Secretary of the division concerned (s. 7(3));
see `nlcMeetingQuorate`. The casting vote is the Chairperson's by title (s. 7(6)); at least two
meetings each financial year (s. 7(1)). -/
def nlcBoard : StatutoryBoard :=
  { name := "National Logistics Corporation"
    act := "National Logistics Corporation Act, 2023"
    bodyName := "National Logistics Board"
    minSeats := some 8
    maxSeats := none
    quorum := .fraction 1 2 true true
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := some 2 }

/-! ### 4.10 National Rahmatul-Lil-Aalameen Wa Khatamun Nabiyyin Authority Act, 2022 -/

def rlaCompositionText : StatutoryText :=
  { act := "National Rahmatul-Lil-Aalameen Wa Khatamun Nabiyyin Authority Act, 2022"
    citation := "Sections 3(3), 5(2)"
    pdfFile := rlaPdf
    pdfPage := 4
    verbatim := "(3) The Authority shall comprise a Chairperson and eight (08) other members, to be appointed by the Prime Minister | Provided that two Muslim Members of the National Assembly shall be nominated by the Speaker as Members of the Authority | (2) The Chairperson shall hold office for a period of three years, which may be extendable for such term or terms as may be determined by the Patron-in-Chief." }

def rlaMembersText : StatutoryText :=
  { act := "National Rahmatul-Lil-Aalameen Wa Khatamun Nabiyyin Authority Act, 2022"
    citation := "Section 6(2)-(3)"
    pdfFile := rlaPdf
    pdfPage := 5
    verbatim := "(2) A member shall hold office for a term of three years, which may be extendable for such term or terms as may be determined by the Patron-in-Chief. (3) The business of the Authority shall be conducted in such manner as may be prescribed." }

def rlaAnnualReportText : StatutoryText :=
  { act := "National Rahmatul-Lil-Aalameen Wa Khatamun Nabiyyin Authority Act, 2022"
    citation := "Section 17"
    pdfFile := rlaPdf
    pdfPage := 8
    verbatim := "17. Annual report.— The Authority shall prepare once every year, in such form and at such time as may be prescribed, an annual report giving a true and full account of its activities during the previous year" }

/-- The Authority: a Chairperson and eight other members, nine in all, two of them Members of the
National Assembly (s. 3(3)); three-year terms extendable for "such term or terms" as the
Patron-in-Chief determines, so no cap (ss. 5(2), 6(2)); business "as may be prescribed", so no
quorum in the Act (s. 6(3)). The quarterly meetings of s. 4(4) are those of the Advisory Board; the
annual report of s. 17 is a reporting duty, not a meeting cadence. -/
def rlaAuthority : StatutoryBoard :=
  { name := "National Rahmatul-Lil-Aalameen Wa Khatamun Nabiyyin Authority"
    act := "National Rahmatul-Lil-Aalameen Wa Khatamun Nabiyyin Authority Act, 2022"
    bodyName := "Authority"
    minSeats := some 9
    maxSeats := some 9
    quorum := .delegatedToRules
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-! ### 4.11 National Security Council Act, 2004 — the Council -/

def nscCompositionText : StatutoryText :=
  { act := "National Security Council Act, 2004"
    citation := "Section 4"
    pdfFile := nscPdf
    pdfPage := 2
    verbatim := "4. Composition. The President shall be the Chairman of the Council and its other members shall be the Prime Minister, the Chairman of the Senate, the Speaker of the National Assembly, the Leader of the Opposition in the National Assembly, the Chief Ministers of the Provinces, the Chairman Joint Chiefs of Staff Committee and the Chiefs of Staff of the Pakistan Army, Pakistan Navy and Pakistan Air Force." }

def nscMeetingText : StatutoryText :=
  { act := "National Security Council Act, 2004"
    citation := "Sections 6(1), 6(3), 8"
    pdfFile := nscPdf
    pdfPage := 3
    verbatim := "(1) The meetings of the Council may be convened by the President either in his discretion or on the advice of the Prime Minister. | (3) A meeting of the Council, once called, may not be postponed due to the absence of any one or more of its members. | Provided that till such time that the rules are made the Council may, with the approval of the Chairman, follow such procedure as it may deem fit." }

/-- The National Security Council: the President as Chairman and, ex officio, the Prime Minister,
the Chairman of the Senate, the Speaker, the Leader of the Opposition, "the Chief Ministers of the
Provinces", the CJCSC and the three Service Chiefs (s. 4). The Act does not count the Provinces, so
no seat total is recorded (thirteen with four). No quorum: a meeting once called "may not be
postponed due to the absence of any one or more of its members" (s. 6(3)), and procedure is left to
rules (s. 8). Every member sits ex officio; no casting vote or meeting frequency. The roster is read
on the face of the 2004 Act: the office of the Chairman, Joint Chiefs of Staff Committee, one of its
thirteen seats (with four Provinces), stands abolished from 27 November 2025 under s. 8G of the
Pakistan Army Act, 1952 (`nscArmyActCjcscAbolitionText`), so the facial roster may overstate the
sitting membership; the 2004 Act itself has not been amended in the source. -/
def nscCouncil : StatutoryBoard :=
  { name := "National Security Council"
    act := "National Security Council Act, 2004"
    bodyName := "Council"
    minSeats := none
    maxSeats := none
    quorum := .delegatedToRules
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := none }

def nscArmyActCjcscAbolitionText : StatutoryText :=
  { act := "Pakistan Army Act, 1952 (XXXIX of 1952)"
    citation := "Section 8G (ins. Act XXXIII of 2025)"
    pdfFile := armyPdf
    pdfPage := 18
    verbatim := "8G. Abolishment of the Office of the Chairman, Joint Chiefs of Staff Committee.__ Notwithstanding anything contained in this Act, the office of the Chairman, Joint Chiefs of Staff Committee shall stand abolished with effect from the twenty-seventh day of November two thousand and twenty-five." }

/-! ### 4.12 National Tariff Commission Act, 2015 — the Commission -/

def ntcCompositionText : StatutoryText :=
  { act := "National Tariff Commission Act, 2015"
    citation := "Section 4(1)"
    pdfFile := ntcPdf
    pdfPage := 3
    verbatim := "4. Constitution of the Commission.—(1) The Commission shall comprise upto seven members, appointed by the Federal Government in the prescribed manner. The Federal Government shall appoint one of the members to be Chairman of the Commission." }

def ntcTermText : StatutoryText :=
  { act := "National Tariff Commission Act, 2015"
    citation := "Section 7(1)"
    pdfFile := ntcPdf
    pdfPage := 4
    verbatim := "7. Term of office.—(1) The Chairman and members of the Commission shall hold office for a term of five years. That term shall be extendable by one year unless the Federal Government directs otherwise." }

def ntcQuorumText : StatutoryText :=
  { act := "National Tariff Commission Act, 2015"
    citation := "Section 15"
    pdfFile := ntcPdf
    pdfPage := 7
    verbatim := "15. Meeting procedure and quorum.—(1) Decisions and determinations of the Commission shall be taken by majority vote. (2) At least two members, one of whom shall be Chairman, shall constitute a quorum, provided that in case of quorum of two Members, the decision shall be taken by consensus." }

def ntcDisclosureText : StatutoryText :=
  { act := "National Tariff Commission Act, 2015"
    citation := "Section 24(1), (6)"
    pdfFile := ntcPdf
    pdfPage := 9
    verbatim := "24. Disclosure of interest.—(1) The following shall apply to all employees serving in any capacity whatsoever in the Commission. | (6) Where there is such disclosure of interest,—" }

def ntcQuorumExclusionText : StatutoryText :=
  { act := "National Tariff Commission Act, 2015"
    citation := "Section 24(6)(b)"
    pdfFile := ntcPdf
    pdfPage := 10
    verbatim := "(b) such person shall be disregarded for the purpose of constitution of a quorum or performance of a task, as the case may be." }

/-- The Commission: "upto seven" members since Act XII of 2026, one of them Chairman (s. 4(1)), so
at least one (the Chairman) and at most seven. Quorum two members, one of them the Chairman, and a
two-member quorum must decide by consensus (s. 15(2)); a one-member Commission, which the Act
allows, can never attain that quorum (`ntc_one_member_commission_never_quorate`). A person who has
disclosed an interest "shall be disregarded for the purpose of constitution of a quorum"
(s. 24(6)(b)), applied by s. 24(1) to everyone "serving in any capacity whatsoever in the
Commission": he is not among the `present` members counted. A five-year nominal term "extendable by
one year unless the Federal Government directs otherwise" (s. 7(1)); no re-appointment cap is
stated: see `ntcTermExtensionYears`. No casting vote; no meeting frequency. -/
def ntcCommission : StatutoryBoard :=
  { name := "National Tariff Commission"
    act := "National Tariff Commission Act, 2015"
    bodyName := "Commission"
    minSeats := some 1
    maxSeats := some 7
    quorum := .fixedCount 2 true
    tenure := some { termYears := 5, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- The one-year extension of an NTC member's term (s. 7(1)). -/
def ntcTermExtensionYears : Nat := 1

/-! ### 4.13 National Vocational and Technical Training Commission Act, 2011 — the Board -/

def navttcCompositionText : StatutoryText :=
  { act := "National Vocational and Technical Training Commission Act, 2011"
    citation := "Section 4(3)(f), (h), (5)-(6)"
    pdfFile := navttcPdf
    pdfPage := 4
    verbatim := "(f) Secretary of the concerned provincial | (h) Not less than six members from the private | (5) The Board may co-opt any person as a member of the Board for a specific purpose and for a specified period. (6) The Federal Government may, by notification in the official Gazette, increase or decrease the number of the members of the Board, from time to time, as it deems fit: Provided that the total number of members of the Board shall not exceed twenty." }

def navttcTermText : StatutoryText :=
  { act := "National Vocational and Technical Training Commission Act, 2011"
    citation := "Sections 4(11), 5(1), 5(3)-(4)"
    pdfFile := navttcPdf
    pdfPage := 5
    verbatim := "(11) A member, other than an ex officio member, shall, unless he resigns from office earlier, hold office for a period of three years and shall be eligible for re-appointment for such term or terms as the Federal Government may determine, provided that the member shall cease to hold office on attaining the age of sixty-five years or the expiry of the term, whichever is earlier. 5. Meeting of the Board.—(1) The meetings of the Board shall be held as and when required, but once at least in a quarter, | (3) Half of the total membership of the Board shall constitute the quorum for the meeting. (4) The decisions of the Board shall be taken by the majority of the members present and, in case of a tie, the person presiding over the meeting shall have a casting vote." }

/-- The Board: five federal office-holders, the Secretary of the concerned provincial department,
the Executive Director and "not less than six" private-sector members (s. 4(3)), thirteen at the
least listing; the Federal Government may change the number by notification, but the total "shall
not exceed twenty" (s. 4(6)), so only the upper bound is fixed. The Board "may co-opt any person as
a member of the Board for a specific purpose and for a specified period" (s. 4(5)): such a person is
not counted in the seat bounds, but while co-opted "as a member" he can enlarge the "total
membership" whose half is the quorum (s. 5(3)) for that item, e.g. fourteen plus one co-opted
member needs eight, not seven (`navttc_cooption_can_raise_quorum`). Quorum "half of the total
membership", silent on rounding, ceiling by plain reading (s. 5(3)); a casting vote for the person
presiding (s. 5(4)); at least quarterly meetings (s. 5(1)). Three-year nominal term, renewable for
"such term or terms as the Federal Government may determine", with no cap, ending at sixty-five
(s. 4(11)): the only retirement age in this registry. -/
def navttcBoard : StatutoryBoard :=
  { name := "National Vocational and Technical Training Commission"
    act := "National Vocational and Technical Training Commission Act, 2011"
    bodyName := "Board"
    minSeats := none
    maxSeats := some 20
    quorum := .fraction 1 2 true false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := some 65 }
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-! ### 4.14 Pakistan Aeronautical Complex Board Ordinance, 2000 — the Board -/

def pacEstablishmentText : StatutoryText :=
  { act := "Pakistan Aeronautical Complex Board Ordinance, 2000"
    citation := "Section 3(1)"
    pdfFile := pacPdf
    pdfPage := 2
    verbatim := "a Pakistan Aeronautical Complex Board consisting of a Chairman and five members appointed by it." }

def pacBoardText : StatutoryText :=
  { act := "Pakistan Aeronautical Complex Board Ordinance, 2000"
    citation := "Sections 4(1), 5(1)-(3)"
    pdfFile := pacPdf
    pdfPage := 3
    verbatim := "4. Terms of office of the members.—(l) The Chairman and members shall hold office during the pleasure of the Federal Government for a term of four years and, unless earlier removed, shall be eligible for re-appointment | 5. Meetings.—(1) No business of the Board shall be transacted except at a meeting at which a quorum of three Members is present. (2) The Chairman or, in his absence, senior most member shall preside at the meetings of the Board. (3) At the meetings of the Board each member shall have one vote and, in the event of equality of votes, the Chairman or the member presiding shall have a second or casting vote." }

def pacAnnualReportText : StatutoryText :=
  { act := "Pakistan Aeronautical Complex Board Ordinance, 2000"
    citation := "Section 10(1)"
    pdfFile := pacPdf
    pdfPage := 5
    verbatim := "10. Submission of annual report, returns, etc. —(1) The Board shall, as soon as possible after the end of every financial year but not later than the thirty-first day of December next following, submit to the Federal Government a report on the conduct of the affairs of the Board during the year." }

/-- The Board: a Chairman and five members, six in all (s. 3(1)); four-year nominal term during
pleasure, re-appointment uncapped (s. 4(1)); quorum of three (s. 5(1)); the Chairman presides or,
in his absence, the "senior most member" (s. 5(2)), a presiding rule separate from the quorum;
casting vote for the Chairman or the member presiding (s. 5(3)). The annual report of s. 10(1) is a
reporting duty; the Ordinance fixes no meeting cadence. -/
def pacBoard : StatutoryBoard :=
  { name := "Pakistan Aeronautical Complex Kamra"
    act := "Pakistan Aeronautical Complex Board Ordinance, 2000"
    bodyName := "Board"
    minSeats := some 6
    maxSeats := some 6
    quorum := .fixedCount 3 false
    tenure := some { termYears := 4, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := none }

/-! ### 4.15 Pakistan Agricultural Research Council Ordinance, 1981 — the Board of Governors -/

def parcCompositionText : StatutoryText :=
  { act := "Pakistan Agricultural Research Council Ordinance, 1981"
    citation := "Section 6(1)"
    pdfFile := parcPdf
    pdfPage := 5
    verbatim := "(1) The overall control, direction and superintendence of the affairs of the Council shall vest in a Board of Governors consisting of the following members, | (i) the President ; (ii) the Chairman ; (iii) not more than five whole-time members ; and (iv) such other members as the Federal Government may appoint on the recommendations of the Chairman from time to time." }

def parcChairmanText : StatutoryText :=
  { act := "Pakistan Agricultural Research Council Ordinance, 1981"
    citation := "Section 9(3)"
    pdfFile := parcPdf
    pdfPage := 5
    verbatim := "(3) The Chairman shall hold office during the pleasure of the President of Pakistan." }

def parcMeetingText : StatutoryText :=
  { act := "Pakistan Agricultural Research Council Ordinance, 1981"
    citation := "Sections 10, 11(1), 11(3), 12(1), 12(3)"
    pdfFile := parcPdf
    pdfPage := 6
    verbatim := "10. Whole-time members. The whole-time members shall be appointed by the President of Pakistan for a period of three years | (1) The members of the Board who are not officials of the Federal Government, hereinafter referred to as non-official members, shall, unless otherwise directed by the Federal Government, hold office for a term of three year and shall be eligible for re-appointment. | (3) A casual vacancy in the office of a non-official member shall be filled by the appointment of another member for the residue of the term of his predecessor. | (1) The meetings of the Board shall be held at least twice a year and shall be presided over by the President or, in his absence, by a member nominated by him for the purpose. | (3) Unless otherwise prescribed, one-third of the total members in the case of the Board and one-half of the total members in the case of the Executive Committee shall form a quorum at any meeting of the Board or the Executive Committee, as the case may be: Provided that no quorum shall be necessary for an adjourned meeting." }

/-- The Board of Governors: the President (the Minister for Agriculture), the Chairman, not more
than five whole-time members and such other members as the Government appoints (s. 6(1)): at least
two, no upper bound. Quorum one-third of the total members "Unless otherwise prescribed", silent on
rounding, ceiling by plain reading; "no quorum shall be necessary for an adjourned meeting"
(s. 12(3)). The registry's `quorum` is that default for an ordinary meeting only; `parcQuorumMet`
adds the adjourned-meeting proviso, under which two of seven members suffice. At least two meetings
a year, presided over by the President or, in his absence, "a member nominated by him" (s. 12(1)).
Whole-time members serve three years (s. 10); non-official members serve three years "unless
otherwise directed by the Federal Government", re-appointable without cap (s. 11(1)), and a casual
vacancy is filled only "for the residue of the term" (s. 11(3)); the Chairman holds office "during
the pleasure of the President" (s. 9(3)). The recorded three-year term is the nominal ordinary term
of whole-time and non-official members. No casting vote. -/
def parcBoard : StatutoryBoard :=
  { name := "Pakistan Agricultural Research Council"
    act := "Pakistan Agricultural Research Council Ordinance, 1981"
    bodyName := "Board of Governors"
    minSeats := some 2
    maxSeats := none
    quorum := .fraction 1 3 true false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 2 }

/-! ### 4.16 Pakistan Atomic Energy Commission Ordinance, 1965 — the Commission -/

def paecCompositionText : StatutoryText :=
  { act := "Pakistan Atomic Energy Commission Ordinance, 1965"
    citation := "Sections 4(1), 4(5), 5(1)"
    pdfFile := paecPdf
    pdfPage := 5
    verbatim := "(b) a Finance member, being representative of the Ministry of Finance, Government of Pakistan; and | (c) Seven technical members of whom one may be a Member for Administration | (5) Notwithstanding the composition of the Board prescribed in subsection (1), the Federal Government may increase or decrease the number of members of the Commission and prescribe the qualifications and mode of appointment in such manner as it may deem appropriate. | shall hold office for a period of three years from the date of his appointment and shall be eligible for re-appointment for such further period or periods, not exceeding three years at any one time, as the Federal Government may deem fit." }

def paecMeetingText : StatutoryText :=
  { act := "Pakistan Atomic Energy Commission Ordinance, 1965"
    citation := "Section 7(2)-(7)"
    pdfFile := paecPdf
    pdfPage := 7
    verbatim := "(i) not less than four meetings shall be held every year, | (3) The annual report and the accounts of the Commission for every financial year shall be submitted at a meeting of the Commission to be held within six months of the close of that year for adoption and record subject to such reservations as the Commission may make. (4) To constitute a quorum at a meeting of the Commission, not less than four members, including the Chairman, shall be present. (5) All meetings of the Commission shall be presided over by the Chairman, and, in the absence of the Chairman, | by a member of the Commission authorised in writing bythe Chairman ; and in the absence of such authorization or of the member so authorized, by a member elected for the purpose by the members present. (6) Subject to such rules as the Federal Government may make regarding matters having financial implications, all questions at a meeting of the Commission shall be decided by a majority of the members present and voting, and in case of equality of votes, the person presiding shall have and exercise a second or casting vote. (7) Any business which it may be necessary for the Commission to transact may be transacted by circulation among all its members, and any proposal so circulated and approved by a majority of the members shall be as effectual and binding as if such proposal had been passed at a regular meeting of the Commission." }

/-- The Commission: a Chairman, a Finance member and seven technical members, nine by default
(s. 4(1)), but "the Federal Government may increase or decrease the number of members" (s. 4(5),
which calls the Commission "the Board"; no notification is required by its words), so no seat bound
is recorded. Three-year nominal term, re-appointment for further periods "not exceeding three years
at any one time" with no cap (s. 5(1)). Quorum four members "including the Chairman" (s. 7(4)); yet
s. 7(5) provides for meetings presided over "in the absence of the Chairman" by an authorised or
elected member. Read strictly, s. 7(4) makes every such meeting inquorate
(`paec_meeting_without_chairman_never_quorate`); how a court would reconcile the two sub-sections is
left open. "Not less than four meetings shall be held every year" (s. 7(2)): four a year, not one
in each quarter; one of them must take the annual report and accounts within six months of the
close of the financial year (s. 7(3)). Decisions are by majority, subject to Government rules on
matters with financial implications, with a casting vote for the person presiding (s. 7(6));
business may also be done by circulation (s. 7(7)). -/
def paecCommission : StatutoryBoard :=
  { name := "Pakistan Atomic Energy Commission"
    act := "Pakistan Atomic Energy Commission Ordinance, 1965"
    bodyName := "Commission"
    minSeats := none
    maxSeats := none
    quorum := .fixedCount 4 true
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-- Default membership of the PAEC under s. 4(1): Chairman, Finance member, seven technical
members. -/
def paecDefaultSeats : Nat := 9

/-- Months after the close of a financial year within which the PAEC must hold the meeting that
adopts its annual report and accounts (s. 7(3)). -/
def paecAccountsMeetingMonths : Nat := 6

/-! ### 4.17 Pakistan Banking and Finance Services Commission Act, 1992 — the Commission -/

def pbfscText : StatutoryText :=
  { act := "Pakistan Banking and Finance Services Commission Act, 1992"
    citation := "Sections 3, 5"
    pdfFile := pbfscPdf
    pdfPage := 2
    verbatim := "3. Establishment of the Commission.— There shall be established for the purposes of this Act a Commission to be called the Pakistan Banking and Finance Services Commission and consisting of a Chairman and not more than four members appointed by the Federal Government. | 5. Term of office.—The Chairman and Members shall hold office for such term as may be determined by the Federal Government." }

/-- The Commission: a Chairman and "not more than four members", one to five in all (s. 3); term
left wholly to the Federal Government (s. 5). The Act says nothing at all about quorum, meetings or
voting; the annual report to the President (s. 11) is a reporting duty, not a meeting cadence. -/
def pbfscCommission : StatutoryBoard :=
  { name := "Pakistan Banking and Finance Services Commission"
    act := "Pakistan Banking and Finance Services Commission Act, 1992"
    bodyName := "Commission"
    minSeats := some 1
    maxSeats := some 5
    quorum := .delegatedToRules
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := none }

def pbfscReportText : StatutoryText :=
  { act := "Pakistan Banking and Finance Services Commission Act, 1992"
    citation := "Section 11"
    pdfFile := pbfscPdf
    pdfPage := 3
    verbatim := "11. Report of the Commission.—The Commission will submit to the President annually a report on the work done by the Commission." }

/-! ### 4.18 Pakistan Broadcasting Corporation Act, 1973 — the Board -/

def pbcSoeIncorporationText : StatutoryText :=
  { act := "Pakistan Broadcasting Corporation Act, 1973"
    citation := "Section 3A(1)-(2)"
    pdfFile := pbcPdf
    pdfPage := 4
    verbatim := "3A. Application of Act VII of 2023.—(1) The provisions of the State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023) shall apply to the Pakistan Broadcasting Corporation which shall be deemed to be a state-owned enterprises for the purposes of the said Act. (2) Where any inconsistency arises in a provision of the said Act and a provision of this Act for the purpose of governance of the corporation as a state-owned enterprise, the provisions of the said Act shall prevail." }

def pbcCompositionText : StatutoryText :=
  { act := "Pakistan Broadcasting Corporation Act, 1973"
    citation := "Section 4(1), items 1, 2, 7 and 9"
    pdfFile := pbcPdf
    pdfPage := 4
    verbatim := "A person to be appointed by the Federal Government from | amongst the independent members | 2. Secretary of the division concerned or in his absence his | 7. Director General | Nine eminent independent members to be appointed by the Federal | Government including not less than one from each province," }

def pbcBoardText : StatutoryText :=
  { act := "Pakistan Broadcasting Corporation Act, 1973"
    citation := "Sections 4(2), 7(1)-(3)"
    pdfFile := pbcPdf
    pdfPage := 5
    verbatim := "(2) The members, other than ex-officio members, shall hold office for a term of three years and shall be eligible for re-appointment but in no case for more than two consecutive terms | Provided that not less than one meeting of the Board shall be held at least once in a quarter. | (2) Not less than fifty percent of total membership of the Board including not less than four independent and one ex-officio members shall constitute quorum for a meeting of the Board. (3) The Chairman, or in his absence a member authorised by him, shall preside at the meetings of the Board." }

/-- The Board: item 1, the Chairman, is "A person to be appointed by the Federal Government from
amongst the independent members"; items 2-8 are seven ex-officio office-holders (the Secretary of
the division concerned, the Additional Foreign Secretary, the Additional Secretary Finance, the DG
ISPR, the MD of PTV, the Director General as Member-cum-Secretary and an Interior Division
representative); item 9 is "Nine eminent independent members" (s. 4(1)). The Chairman is one of
the nine, not a tenth independent, so the Board has sixteen seats (seven plus nine) and its
head-count quorum is eight. Quorum "not less than fifty percent of total membership" **including**
"not less than four independent and one ex-officio members" (s. 7(2)), silent on rounding, ceiling
by plain reading: the head-count is necessary, not sufficient (`pbcQuorumMet`). The Chairman
presides or, in his absence, a member he authorises (s. 7(3)). Meetings "at least once in a
quarter" (s. 7(1)). Three-year nominal term, "in no case for more than two consecutive terms"
(s. 4(2)). The PBC Act itself gives no casting vote; but it applies the SOE Act 2023, which prevails
on any inconsistency in governance (s. 3A): the SOE overlay (a casting vote for the Chairman, a
nine-year cap on independent members) is section 4.26. -/
def pbcBoard : StatutoryBoard :=
  { name := "Pakistan Broadcasting Corporation"
    act := "Pakistan Broadcasting Corporation Act, 1973"
    bodyName := "Board"
    minSeats := some 16
    maxSeats := some 16
    quorum := .fraction 1 2 true false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 4 }

/-- Independent and ex-officio members needed in every PBC Board quorum (s. 7(2)): at least four
independent **and** at least one ex-officio member. -/
def pbcQuorumIndependents : Nat := 4
def pbcQuorumExOfficio : Nat := 1

/-- Seats on the PBC Board by class (s. 4(1)): nine independent members (the Chairman among them)
and seven ex-officio office-holders. -/
def pbcIndependentSeats : Nat := 9
def pbcExOfficioSeats : Nat := 7

/-! ### 4.19 Pakistan Council for Science and Technology Act, 2017 — the Board of Governors -/

def pcstCompositionText : StatutoryText :=
  { act := "Pakistan Council for Science and Technology Act, 2017"
    citation := "Section 7(1)(k)-(l)"
    pdfFile := pcstPdf
    pdfPage := 5
    verbatim := "(k) Representatives of Provincial Governments not below the | (l) Five eminent Scientists from academia, one each from | four provinces and federal capital to be nominated by the" }

def pcstTermText : StatutoryText :=
  { act := "Pakistan Council for Science and Technology Act, 2017"
    citation := "Sections 7(3)-(4), 9(1)"
    pdfFile := pcstPdf
    pdfPage := 6
    verbatim := "(3) The Federal Government may, by notification in the official Gazette, increase or decrease the number of members of the Board. (4) The Board may co-opt any other professional or expert. | 9. Term of office of members.—(1) Save as hereinafter provided, a member, other than an ex officio member, shall hold office for a period of three years from the date of his nomination and shall be eligible for re-nomination for a further period not exceeding another term." }

def pcstMeetingText : StatutoryText :=
  { act := "Pakistan Council for Science and Technology Act, 2017"
    citation := "Section 10(2)-(3)"
    pdfFile := pcstPdf
    pdfPage := 7
    verbatim := "(2) Meetings of the Board shall be called and presided by its President or in his absence by the Vice-President on such date, time and place as deemed fit provided that at least two meetings shall be held in a year. (3) At least ten members shall constitute the quorum for a meeting of the Board." }

/-- The Board of Governors: seventeen rows in s. 7(1), one of them "Representatives of Provincial
Governments" in an unstated number, and the Federal Government may change the number by
notification (s. 7(3)); no seat bound is recorded. Quorum at least ten (s. 10(3)); at least two
meetings a year, "called and presided by its President or in his absence by the Vice-President"
(s. 10(2)), a presiding rule separate from the quorum. Three-year nominal term with re-nomination
"for a further period not exceeding another term" (s. 9(1)): two terms. No casting vote. -/
def pcstBoard : StatutoryBoard :=
  { name := "Pakistan Council for Science and Technology"
    act := "Pakistan Council for Science and Technology Act, 2017"
    bodyName := "Board of Governors"
    minSeats := none
    maxSeats := none
    quorum := .fixedCount 10 false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 2 }

/-! ### 4.20 Pakistan Council of Architects and Town Planners Ordinance, 1983 — the Executive
Committee -/

def pcatpChairText : StatutoryText :=
  { act := "Pakistan Council of Architects and Town Planners Ordinance, 1983"
    citation := "Section 4(1)"
    pdfFile := pcatpPdf
    pdfPage := 5
    verbatim := "4. Chairman and Vice Chairman. (1) The Council shall have a Chairman who shall be an architect of not less than fifteen years' experience and two Vice Chairmen," }

def pcatpTransitionalText : StatutoryText :=
  { act := "Pakistan Council of Architects and Town Planners Ordinance, 1983"
    citation := "Section 3(5)-(6)"
    pdfFile := pcatpPdf
    pdfPage := 5
    verbatim := "(5) Notwithstanding anything contained in sub-section (4), the Council shall, upon its first constitution, be composed of— | (6) The tenure of the members of the Council upon its first constitution shall be two years." }

def pcatpGeneralMeetingText : StatutoryText :=
  { act := "Pakistan Council of Architects and Town Planners Ordinance, 1983"
    citation := "Section 7(2) and proviso"
    pdfFile := pcatpPdf
    pdfPage := 6
    verbatim := "(2) To constitute a quorum at an annual or extraordinary general meeting of the Council, the presence of not less than fifty members shall be necessary: Provided that, in respect of the Council constituted under sub-section (5) of section 3 this sub-section shall have effect as if for the word “fifty” therein the word “five” were substituted." }

def pcatpExecutiveCompositionText : StatutoryText :=
  { act := "Pakistan Council of Architects and Town Planners Ordinance, 1983"
    citation := "Section 9(2)"
    pdfFile := pcatpPdf
    pdfPage := 7
    verbatim := "(2) The Executive Committee shall be composed of the following persons, namely: | (b) the Registrar; (c) ten members, six being architects and four being town planners elected respectively by architects and town planners; and (d) two members, one being an architect and the other a town planner, to be nominated by architectural and town planning institutions in Pakistan." }

def pcatpExecutiveTermText : StatutoryText :=
  { act := "Pakistan Council of Architects and Town Planners Ordinance, 1983"
    citation := "Section 9(3)-(4)"
    pdfFile := pcatpPdf
    pdfPage := 8
    verbatim := "(3) Notwithstanding anything contained in sub-section (2), for a period of two years from the commencement of this Ordinance, the Executive Committee shall be composed of the persons nominated by the Federal Government under sub-section (5) of section 3. (4) The members of the Executive Committee, other than the Registrar, shall, subject to sub-section (3), hold office for a term of two years and shall not hold office for more than two consecutive terms." }

def pcatpByeLawsText : StatutoryText :=
  { act := "Pakistan Council of Architects and Town Planners Ordinance, 1983"
    citation := "Section 26(2)(a)"
    pdfFile := pcatpPdf
    pdfPage := 13
    verbatim := "(a) the summoning and holding of meetings of the Council and Executive Committee, the time and places where such meetings are to be held, the conduct of business and the number of members necessary to constitute a quorum at a meeting of the Executive Committee" }

def pcatpTribunalMeetingText : StatutoryText :=
  { act := "Pakistan Council of Architects and Town Planners Ordinance, 1983"
    citation := "Section 22, second sub-section (4)"
    pdfFile := pcatpPdf
    pdfPage := 12
    verbatim := "(4) The Executive Committee shall meet to consider the recommendations of the Tribunal within a period of six weeks from the date of receipt thereof and pass such orders as it may deem fit." }

/-- The Executive Committee, the managing organ of the Council (the Council itself is every
registered architect and town planner, s. 3(4)), **in its steady state**: the Chairman and two Vice
Chairmen, the Registrar, ten elected members and two nominated members, sixteen in all (s. 9(2)).
Two-year nominal term, "not more than two consecutive terms" (s. 9(4)), a cap that excludes the
Registrar ("other than the Registrar"). For its first two years the Committee was instead the
fifteen persons nominated to the first Council under s. 3(5) (s. 9(3)), with a two-year tenure
(s. 3(6)); those transitional figures are `pcatpInitialCouncilSeats`, not the registry entry. Its
quorum is left to bye-laws (s. 26(2)(a)); the Act fixes a quorum only for general meetings of the
whole Council: fifty members in the steady state, five for the first Council (s. 7(2) and
proviso): see `pcatpGeneralMeetingQuorum`. No casting vote and no regular meeting frequency; the one
meeting the Ordinance times is ad hoc: the Committee must meet within six weeks of receiving a
Tribunal recommendation (s. 22, the sub-section printed as the second "(4)"). -/
def pcatpExecutiveCommittee : StatutoryBoard :=
  { name := "Pakistan Council of Architects and Town Planners"
    act := "Pakistan Council of Architects and Town Planners Ordinance, 1983"
    bodyName := "Executive Committee"
    minSeats := some 16
    maxSeats := some 16
    quorum := .delegatedToRules
    tenure := some { termYears := 2, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Quorum of an annual or extraordinary general meeting of the PCATP Council in its steady state
(s. 7(2)). -/
def pcatpGeneralMeetingQuorum : Nat := 50

/-- The first Council under s. 3(5): a Chairman, two Vice-Chairmen, ten members and two
institutional members, fifteen in all; its general-meeting quorum was five (s. 7(2) proviso). -/
def pcatpInitialCouncilSeats : Nat := 15
def pcatpInitialGeneralMeetingQuorum : Nat := 5

/-- Weeks within which the Executive Committee must meet on a Tribunal recommendation (s. 22). -/
def pcatpTribunalMeetingWeeks : Nat := 6

/-! ### 4.21 Pakistan Council of Research in Water Resources Act, 2007 — the Board of Governors -/

def pcrwrCompositionText : StatutoryText :=
  { act := "Pakistan Council of Research in Water Resources Act, 2007"
    citation := "Section 7(1)(f)-(g)"
    pdfFile := pcrwrPdf
    pdfPage := 6
    verbatim := "(f) Four representatives to be | nominated by Provincial | (g) Four Representatives of | the Farmers, one each to | be nominated by the | respective Provincial" }

def pcrwrMeetingText : StatutoryText :=
  { act := "Pakistan Council of Research in Water Resources Act, 2007"
    citation := "Sections 9(1), 9(6), 10(2)-(4)"
    pdfFile := pcrwrPdf
    pdfPage := 7
    verbatim := "9. Term of office of members.—(1) Save as hereinafter provided, a member, other than an ex-officio member, shall hold office for a period of three years from the date of his nomination. | (6) The Federal Government may increase or decrease the number of members of the Board of Governors | Provided that not less than two meetings shall be held in a year. (3) Eight members shall constitute the quorum for a meeting of the Board. (4) Each meeting of the Board shall be presided over by the President and, in his absence, by the Vice-president of the Board." }

/-- The Board of Governors: seventeen members as listed in s. 7(1), but "The Federal Government may
increase or decrease the number of members" (s. 9(6); no notification is required by its words), so
no seat bound is recorded. Quorum eight (s. 10(3)); at least two meetings a year (s. 10(2)); each
presided over by the President or, in his absence, the Vice-president (s. 10(4)), a presiding rule
separate from the quorum. Three-year nominal term with no cap (s. 9(1)). No casting vote. -/
def pcrwrBoard : StatutoryBoard :=
  { name := "Pakistan Council of Research in Water Resources"
    act := "Pakistan Council of Research in Water Resources Act, 2007"
    bodyName := "Board of Governors"
    minSeats := none
    maxSeats := none
    quorum := .fixedCount 8 false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 2 }

/-- Default membership of the PCRWR Board of Governors as listed in s. 7(1). -/
def pcrwrDefaultSeats : Nat := 17

/-! ### 4.22 Pakistan Council of Scientific and Industrial Research Act, 1973 — the Council -/

def pcsirCompositionText : StatutoryText :=
  { act := "Pakistan Council of Scientific and Industrial Research Act, 1973"
    citation := "Section 4(1)(e)-(f)"
    pdfFile := pcsirPdf
    pdfPage := 4
    verbatim := "4. Composition of the Council.—(1) The Council shall consist of the following twenty one members, namely:— | (e) Director of Industries in each Province, ex-officio; (f) three Directors of the institutes, to be nominated by the Federal Government so, however, that a Director shall not be nominated for another term until the other Directors have been members ;" }

def pcsirTermText : StatutoryText :=
  { act := "Pakistan Council of Scientific and Industrial Research Act, 1973"
    citation := "Section 5(1)"
    pdfFile := pcsirPdf
    pdfPage := 5
    verbatim := "5. Term of office of members, etc.—(1) Save as hereinafter provided, a members, other than an ex-officio member, shall hold office for a period of three years from the date of his nomination and shall be eligible for re-nomination for such further period or periods, not exceeding three years at any one time, as the Federal Government may deem fit." }

def pcsirMeetingText : StatutoryText :=
  { act := "Pakistan Council of Scientific and Industrial Research Act, 1973"
    citation := "Section 7(2)-(3)"
    pdfFile := pcsirPdf
    pdfPage := 6
    verbatim := "Provided that not less than two meetings shall be held in a year. (3) Ten members shall constitute the quorum for a meeting of the Council." }

/-- The Council: "twenty one members" (s. 4(1)); the itemised list gives seventeen plus a Director
of Industries "in each Province", which adds up to twenty-one with four Provinces. Quorum ten, just
under half (s. 7(3)); at least two meetings a year (s. 7(2)); three-year nominal term with uncapped
re-nomination for periods "not exceeding three years at any one time" (s. 5(1)). One class is
limited after all: the three institute Directors rotate, for "a Director shall not be nominated for
another term until the other Directors have been members" (s. 4(1)(f)); the registry's
`maxTerms := none` describes the general rule of s. 5(1), not this rotation bar. -/
def pcsirCouncil : StatutoryBoard :=
  { name := "Pakistan Council of Scientific and Industrial Research"
    act := "Pakistan Council of Scientific and Industrial Research Act, 1973"
    bodyName := "Council"
    minSeats := some 21
    maxSeats := some 21
    quorum := .fixedCount 10 false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 2 }

/-! ### 4.23 Pakistan Halal Authority Act, 2016 — the Board of Governors -/

def phaCompositionText : StatutoryText :=
  { act := "Pakistan Halal Authority Act, 2016"
    citation := "Section 5(j)"
    pdfFile := phaPdf
    pdfPage := 5
    verbatim := "5. Composition of the Board of Governors.—The Board of Governors shall consist of the following members, namely:— | (j) Chief Secretaries of the Provincial Governments, Azad | Jamu & Kashmir and Gilgit-Baltistan" }

def phaTermText : StatutoryText :=
  { act := "Pakistan Halal Authority Act, 2016"
    citation := "Sections 5(3), 6(1)"
    pdfFile := phaPdf
    pdfPage := 6
    verbatim := "(3) The Authority may, with the prior approval of the Government, co-opt any other person as a member. | 6. Terms of office of members.— (1) A member, other than an ex-officio member, shall hold office for a period of three years from the date of entering upon the office, but may be re-nominated for a second, and final, term of three years." }

def phaMeetingText : StatutoryText :=
  { act := "Pakistan Halal Authority Act, 2016"
    citation := "Section 11"
    pdfFile := phaPdf
    pdfPage := 8
    verbatim := "11. Meetings.—Meetings of the Board and the Executive Committee shall be in accordance with such procedure as may be prescribed." }

/-- The Board of Governors: eighteen rows in s. 5, one of them "Chief Secretaries of the Provincial
Governments" in an unstated number, and the Authority may "co-opt any other person as a member"
(s. 5(3)); no seat bound is recorded, and a person so co-opted is not counted in it. Meetings, and
so the quorum, are left to prescribed procedure (s. 11). Three-year nominal term with "a second,
and final, term" (s. 6(1)): a lifetime cap of six years. No casting vote. -/
def phaBoard : StatutoryBoard :=
  { name := "Pakistan Halal Authority"
    act := "Pakistan Halal Authority Act, 2016"
    bodyName := "Board of Governors"
    minSeats := none
    maxSeats := none
    quorum := .delegatedToRules
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := true,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-! ### 4.24 Pakistan Infrastructure Development and Assets Management Authority Act, 2026 -/

def pidamaCompositionText : StatutoryText :=
  { act := "Pakistan Infrastructure Development and Assets Management Authority Act, 2026"
    citation := "Section 6(1)"
    pdfFile := pidamaPdf
    pdfPage := 8
    verbatim := "6. Composition of the Authority.—(1) The Authority shall consist of the following members, namely: — | (a) Secretary of the Division concerned Chairperson" }

def pidamaAuthorityText : StatutoryText :=
  { act := "Pakistan Infrastructure Development and Assets Management Authority Act, 2026"
    citation := "Section 6(1)(g), (3), (5)-(6), (8)-(9), (11)"
    pdfFile := pidamaPdf
    pdfPage := 9
    verbatim := "(g) Two independent members from rivate sector Member | (3) Subject to sub-section (2), the Government may, by notification in the official Gazette, increase or decrease the number of independent members but it shall not be less than two. | (5) A member, other than ex-officio member, shall hold office for a term of three years unless he resigns or in the manner prescribed by the rules is removed earlier. (6) A member, other than ex-officio member, shall not be appointed for more than two consecutive terms. | (8) The decision of the Authority shall be through simple majority of the members present and voting and in case of tie, the Chairperson shall have a casting vote. (9) The Authority shall meet at least once in a quarter or as and when required or considered necessary by the Chairperson. | (11) The Chairperson shall preside over the meetings and in his absence any member elected by the members present shall preside the meeting." }

def pidamaQuorumReferenceText : StatutoryText :=
  { act := "Pakistan Infrastructure Development and Assets Management Authority Act, 2026"
    citation := "Section 29(3), (7)-(8)"
    pdfFile := pidamaPdf
    pdfPage := 14
    verbatim := "(3) A disclosure of interest under sub-section (2) shall be recorded in the minutes of the Authority or the committee, as the case may be, prior to any discussion of, or decision on, the matter and, after the disclosure, the member shall— (a) not take part nor be present in any deliberation or decision of the Authority or the committee, as the case may be; and (b) be disregarded for the purpose of constitution of a quorum of the Authority, or the committee, as the case may be. | (7) If the Chairperson becomes aware that a member has interest, the Chairperson shall— (a) if he considers that a member should not take part or continue to take part, as the case may be, direct such member accordingly; or | (8) A member in respect of whom a direction has been given under clause (a) of sub-section (7) shall comply with the direction." }

def pidamaInterestParticipationText : StatutoryText :=
  { act := "Pakistan Infrastructure Development and Assets Management Authority Act, 2026"
    citation := "Section 29(9)"
    pdfFile := pidamaPdf
    pdfPage := 15
    verbatim := "(9) Subject to sub-section (7), the Chairperson or a member who has any interest in any matter referred to in this section shall not take part or continue to take part" }

/-- The Authority: six federal office-holders (a)-(f) and two independent members (g) (s. 6(1));
the number of independent members may be changed by notification "but it shall not be less than
two" (s. 6(3)), so at least eight with no upper bound. Three-year nominal term, "not ... more than
two consecutive terms" (s. 6(5)-(6)); the casting vote is the Chairperson's by title (s. 6(8)), and
in his absence an elected member presides (s. 6(11)), who does not obviously inherit it; at least
quarterly meetings (s. 6(9)). The Act fixes no numeric quorum, yet its conflict rule is a genuine
statutory exclusion from whatever quorum applies: after disclosure the member shall "be disregarded
for the purpose of constitution of a quorum of the Authority" (s. 29(3)(b)), and an interested
Chairperson or member may not take part unless directed or permitted (s. 29(7)-(9)). -/
def pidamaAuthority : StatutoryBoard :=
  { name := "Pakistan Infrastructure Development and Assets Management Authority"
    act := "Pakistan Infrastructure Development and Assets Management Authority Act, 2026"
    bodyName := "Authority"
    minSeats := some 8
    maxSeats := none
    quorum := .delegatedToRules
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-- The twenty-four registered organs, in the order of the source list. -/
def boardsC : List StatutoryBoard :=
  [nchdCommission, nchrCommission, ncmrCommission, ncrcCommission, ncswCommission, nactaBoard,
    nefBoard, nhaCouncil, nlcBoard, rlaAuthority, nscCouncil, ntcCommission, navttcBoard, pacBoard,
    parcBoard, paecCommission, pbfscCommission, pbcBoard, pcstBoard, pcatpExecutiveCommittee,
    pcrwrBoard, pcsirCouncil, phaBoard, pidamaAuthority]

/-! ### 4.25 Presiding rules, kept apart from the quorum

Eight Acts name who must take the chair, and a substitute, in a sub-section separate from the
numeric quorum. None of these presiders is part of the head-count gate of `QuorumRule` (only the
NTC and PAEC quorum provisions name the Chairman, and the NLC's names the OIC and Director General,
not its presider). The PAEC rule is listed as well because s. 7(5) is the other half of the s. 7(4)
anomaly. -/

def ncswPresiding : PresidingRule :=
  { body := "National Commission on the Status of Women: Commission"
    citation := "Sections 2(a), 8, 12(2)"
    presider := "the Chairperson"
    substitute := "an acting Chairperson appointed under section 8 (s. 2(a))" }

def pcstPresiding : PresidingRule :=
  { body := "Pakistan Council for Science and Technology: Board of Governors"
    citation := "Section 10(2)"
    presider := "its President"
    substitute := "the Vice-President" }

def pcrwrPresiding : PresidingRule :=
  { body := "Pakistan Council of Research in Water Resources: Board of Governors"
    citation := "Section 10(4)"
    presider := "the President"
    substitute := "the Vice-president of the Board" }

def nlcPresiding : PresidingRule :=
  { body := "National Logistics Corporation: National Logistics Board"
    citation := "Section 7(3), in addition to the OIC and Director General under s. 7(7)"
    presider := "The Chairperson"
    substitute := "the Secretary of the division concerned" }

def nhaPresiding : PresidingRule :=
  { body := "National Highway Authority: National Highway Council"
    citation := "Section 5(5)"
    presider := "the Chairman"
    substitute := "such a member as the Chairman may nominate" }

def pbcPresiding : PresidingRule :=
  { body := "Pakistan Broadcasting Corporation: Board"
    citation := "Section 7(3)"
    presider := "The Chairman"
    substitute := "a member authorised by him" }

def parcPresiding : PresidingRule :=
  { body := "Pakistan Agricultural Research Council: Board of Governors"
    citation := "Section 12(1)"
    presider := "the President"
    substitute := "a member nominated by him for the purpose" }

def pacPresiding : PresidingRule :=
  { body := "Pakistan Aeronautical Complex Kamra: Board"
    citation := "Section 5(2)"
    presider := "The Chairman"
    substitute := "senior most member" }

def paecPresiding : PresidingRule :=
  { body := "Pakistan Atomic Energy Commission: Commission"
    citation := "Section 7(5)"
    presider := "the Chairman"
    substitute := "a member authorised in writing by the Chairman, or one elected by those present" }

/-- The presiding rules recorded: the eight separate presider provisions, then the PAEC's. -/
def presidingRules : List PresidingRule :=
  [ncswPresiding, pcstPresiding, pcrwrPresiding, nlcPresiding, nhaPresiding, pbcPresiding,
    parcPresiding, pacPresiding, paecPresiding]

/-- A meeting is properly constituted when the numeric head-count gate is met (with any
office-holders the quorum provision itself names, `namedOfficeHoldersPresent`) **and** someone the
Act entitles to preside, the presider or the named substitute, is in the chair. -/
def meetingProperlyConstituted (q : QuorumRule) (seats present : Nat)
    (namedOfficeHoldersPresent presiderOrSubstituteInChair : Bool) : Bool :=
  q.metBy seats present namedOfficeHoldersPresent && presiderOrSubstituteInChair

/-- The NLC Board, with each office-holder condition as its own input: half the members rounded up
with the OIC **and** the Director General present (s. 7(7)), **and** the Chairperson or, in his
absence, the Secretary of the division concerned presiding (s. 7(3)). -/
def nlcMeetingQuorate (seats present : Nat)
    (oicPresent dgPresent chairOrDivisionSecretaryPresides : Bool) : Bool :=
  meetingProperlyConstituted nlcBoard.quorum seats present (oicPresent && dgPresent)
    chairOrDivisionSecretaryPresides

/-! ### 4.26 The SOE Act 2023 overlay on the NHA Council and the PBC Board

Both Acts expressly apply the State-Owned Enterprises (Governance and Operations) Act, 2023 and
make it prevail over their own text: NHA s. 3(4) ("including sections 12, 15 and 22 thereof") with
the Council acting as the SOE Board (s. 3(5)) and deciding under SOE s. 22(2) (s. 5(6)); PBC s. 3A.
The registry fields `hasCastingVote` and `tenure` record each **enabling Act's own text**; this
section records what the SOE Act adds. Two SOE rules matter here: the Chairman's casting vote on
equal votes (SOE s. 22(3)), and the nine-year cap on independent members with a three-year gap
after two consecutive terms (SOE s. 12(4)). SOE s. 22(1)(a), meetings at least every two months,
is addressed to "The Board of a company"; the NHA and the PBC are statutory corporations, so this
module does not import that cadence into their entries. -/

def soeIndependentTenureText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 12(4)"
    pdfFile := soePdf
    pdfPage := 14
    verbatim := "(4) An independent member shall not serve for more than nine years on a Board, and shall not be appointed to the same Board after two consecutive terms unless a period of three years has lapsed." }

def soeBoardMeetingsText : StatutoryText :=
  { act := "State-Owned Enterprises (Governance and Operations) Act, 2023 (VII of 2023)"
    citation := "Section 22(1)(a), (3)"
    pdfFile := soePdf
    pdfPage := 17
    verbatim := "22. Board meetings.⸻(1)The Board of a company shall meet–– (a) at least once in every two months; and | (3) The Chairman of the Board shall in case of equal number of votes, have a casting vote." }

/-- The registered organs whose enabling Act applies the SOE Act 2023 with priority. -/
def soeIncorporatedBoards : List StatutoryBoard := [nhaCouncil, pbcBoard]

/-- SOE s. 22(3): the Chairman of the Board has a casting vote on equal votes. -/
def soeChairmanHasCastingVote : Bool := true

/-- SOE s. 12(4): an independent member serves at most nine years on a Board, and after two
consecutive terms may be re-appointed only once three years have lapsed. -/
def soeIndependentMaxYears : Nat := 9
def soeConsecutiveTermsBeforeGap : Nat := 2
def soeReappointmentGapYears : Nat := 3

/-- SOE s. 22(1)(a), for "The Board of a company": at least once in every two months. -/
def soeCompanyBoardMeetingsPerYear : Nat := 6

/-- Casting vote after the SOE overlay: the enabling Act's own flag, or the SOE s. 22(3) vote where
the enabling Act incorporates the SOE Act. -/
def effectiveHasCastingVote (b : StatutoryBoard) : Bool :=
  b.hasCastingVote || (soeIncorporatedBoards.contains b && soeChairmanHasCastingVote)

/-- Longest lifetime service of an independent member after the SOE overlay: the SOE nine-year cap,
or the enabling Act's own lifetime cap where that is shorter; for a board outside the overlay, the
enabling Act's lifetime cap alone. -/
def soeIndependentServiceCap (b : StatutoryBoard) : Option Nat :=
  match soeIncorporatedBoards.contains b, b.tenure.bind lifetimeServiceYears with
  | true, some l => some (min l soeIndependentMaxYears)
  | true, none => some soeIndependentMaxYears
  | false, l => l

/-! ## 5. Universal theorems over the registry -/

private theorem bor_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

/-- The registry holds exactly the twenty-four organs of the source list. -/
theorem boardsC_count : boardsC.length = 24 := rfl

/-- `p` holds of the tenure rule, or the Act fixes none. -/
def tenureSatisfies (b : StatutoryBoard) (p : TenureRule → Bool) : Bool :=
  match b.tenure with
  | some t => p t
  | none => true

private theorem tenure_elim {b : StatutoryBoard} {p : TenureRule → Bool} {t : TenureRule}
    (h : tenureSatisfies b p = true) (ht : b.tenure = some t) : p t = true := by
  unfold tenureSatisfies at h
  rw [ht] at h
  exact h

/-- `p` holds at every `n ≤ hi`. -/
def allUpTo (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | n + 1 => p (n + 1) && allUpTo p n

private theorem allUpTo_spec (p : Nat → Bool) :
    ∀ hi, allUpTo p hi = true → ∀ n, n ≤ hi → p n = true := by
  intro hi
  induction hi with
  | zero =>
    intro h n hn
    have h0 : n = 0 := Nat.eq_zero_of_le_zero hn
    rw [h0]
    exact h
  | succ k ih =>
    intro h n hn
    have h' : (p (k + 1) && allUpTo p k) = true := h
    cases Nat.lt_or_ge n (k + 1) with
    | inl hlt => exact ih (band_right h') n (Nat.le_of_lt_succ hlt)
    | inr hge =>
      have e1 : n = k + 1 := Nat.le_antisymm hn hge
      rw [e1]
      exact band_left h'

/-! ### 5.1 Quorums -/

private theorem min_quorum_positive_check :
    ∀ b ∈ boardsC, (match minQuorum b with
      | some q => decide (0 < q)
      | none => true) = true := by
  decide

private theorem shape_check : ∀ b ∈ boardsC, b.quorum.positiveShape = true := by
  decide

/-- **Positive quorums.** Every least quorum the Acts determine is at least one member, and under
every registered rule a meeting with nobody present is never a quorum, whatever the size of the
body. -/
theorem all_quorums_positive :
    (∀ b ∈ boardsC, ∀ q, minQuorum b = some q → 0 < q) ∧
    (∀ b ∈ boardsC, ∀ (seats : Nat) (chair : Bool), 0 < seats →
      b.quorum.metBy seats 0 chair = false) := by
  constructor
  · intro b hb q hq
    have h := min_quorum_positive_check b hb
    rw [hq] at h
    exact of_decide_eq_true h
  · intro b hb seats chair hs
    exact empty_meeting_never_quorum b.quorum seats chair (shape_check b hb) hs

/-- The check behind `all_fraction_quorums_round_up`. -/
def fractionOk : QuorumRule → Bool
  | .fraction num den ru _ => ru && decide (0 < den) && decide (0 < num) && decide (num ≤ den)
  | _ => true

private theorem fraction_check : ∀ b ∈ boardsC, fractionOk b.quorum = true := by
  decide

/-- **Ceiling rounding.** Every fractional quorum in the registry rounds up, has a positive
denominator and a positive numerator, and is a fraction of at most the whole body. -/
theorem all_fraction_quorums_round_up :
    ∀ b ∈ boardsC, ∀ (num den : Nat) (ru rc : Bool), b.quorum = .fraction num den ru rc →
      ru = true ∧ 0 < den ∧ 0 < num ∧ num ≤ den := by
  intro b hb num den ru rc hq
  have h := fraction_check b hb
  rw [hq] at h
  have h' : (ru && decide (0 < den) && decide (0 < num) && decide (num ≤ den)) = true := h
  exact ⟨band_left (band_left (band_left h')),
    of_decide_eq_true (band_right (band_left (band_left h'))),
    of_decide_eq_true (band_right (band_left h')), of_decide_eq_true (band_right h')⟩

/-- The check behind `all_fixed_quorums_within_max_seats`: a stated count never exceeds the
greatest membership the Act allows. -/
def fixedWithinMaxSeats (b : StatutoryBoard) : Bool :=
  match b.quorum, b.maxSeats with
  | .fixedCount m _, some hi => decide (m ≤ hi)
  | _, _ => true

private theorem fixed_within_max_check : ∀ b ∈ boardsC, fixedWithinMaxSeats b = true := by
  decide

/-- **Attainable fixed quorums at full size.** A stated quorum never exceeds the greatest
membership the same Act allows. -/
theorem all_fixed_quorums_within_max_seats :
    ∀ b ∈ boardsC, ∀ (m : Nat) (rc : Bool) (hi : Nat), b.quorum = .fixedCount m rc →
      b.maxSeats = some hi → m ≤ hi := by
  intro b hb m rc hi hq hhi
  have h := fixed_within_max_check b hb
  unfold fixedWithinMaxSeats at h
  rw [hq, hhi] at h
  exact of_decide_eq_true h

/-- Does the stated count exceed the least membership the Act allows? -/
def fixedAboveFloor (b : StatutoryBoard) : Bool :=
  match b.quorum, b.minSeats with
  | .fixedCount m _, some lo => decide (lo < m)
  | _, _ => false

/-- **The one unattainable floor.** Only the NTC Act allows a membership smaller than its stated
quorum: "upto seven" members allows a Commission of the Chairman alone, but the quorum is two. -/
theorem fixed_quorum_above_floor_only_ntc :
    boardsC.filter fixedAboveFloor = [ntcCommission] ∧
    ntcCommission.minSeats = some 1 ∧ ntcCommission.quorum.countAt 1 = some 2 := by
  decide

/-- The check behind `all_seat_ranges_quorum_positive` and `seat_ranges_quorum_attainable`: at
size `n ≥ lo` the threshold is positive and, unless `attainOptional`, within the membership. -/
def sizeQuorumOk (q : QuorumRule) (lo n : Nat) (attainOptional : Bool) : Bool :=
  decide (n < lo) ||
    (match q.countAt n with
      | some c => decide (0 < c) && (attainOptional || decide (c ≤ n))
      | none => true)

private theorem seat_ranges_check :
    ∀ b ∈ boardsC,
      (match b.minSeats, b.maxSeats with
        | some lo, some hi =>
          allUpTo (fun n => sizeQuorumOk b.quorum lo n (decide (b = ntcCommission))) hi
        | _, _ => true) = true := by
  decide

private theorem size_ok_spec (b : StatutoryBoard) (hb : b ∈ boardsC) (lo hi : Nat)
    (hlo : b.minSeats = some lo) (hhi : b.maxSeats = some hi) (n c : Nat) (hln : lo ≤ n)
    (hnh : n ≤ hi) (hc : b.quorum.countAt n = some c) :
    (decide (0 < c) && (decide (b = ntcCommission) || decide (c ≤ n))) = true := by
  have h := seat_ranges_check b hb
  rw [hlo, hhi] at h
  have h2 : sizeQuorumOk b.quorum lo n (decide (b = ntcCommission)) = true :=
    allUpTo_spec (fun n => sizeQuorumOk b.quorum lo n (decide (b = ntcCommission))) hi h n hnh
  unfold sizeQuorumOk at h2
  rw [hc, decide_eq_false (Nat.not_lt_of_ge hln)] at h2
  exact h2

/-- **Positive thresholds across every permitted size.** Where the Act bounds the membership on
both sides, the numeric threshold is at least one member at every size in the range. -/
theorem all_seat_ranges_quorum_positive :
    ∀ b ∈ boardsC, ∀ lo hi : Nat, b.minSeats = some lo → b.maxSeats = some hi →
      ∀ n q : Nat, lo ≤ n → n ≤ hi → b.quorum.countAt n = some q → 0 < q := by
  intro b hb lo hi hlo hhi n q hln hnh hq
  exact of_decide_eq_true (band_left (size_ok_spec b hb lo hi hlo hhi n q hln hnh hq))

/-- **Attainable thresholds across every permitted size, NTC apart.** Where the Act bounds the
membership on both sides, the threshold is within the membership at every size in the range, for
every organ except the NTC (see `ntc_one_member_commission_never_quorate`). -/
theorem seat_ranges_quorum_attainable :
    ∀ b ∈ boardsC, b ≠ ntcCommission → ∀ lo hi : Nat, b.minSeats = some lo →
      b.maxSeats = some hi → ∀ n q : Nat, lo ≤ n → n ≤ hi → b.quorum.countAt n = some q →
      q ≤ n := by
  intro b hb hne lo hi hlo hhi n q hln hnh hq
  have h := band_right (size_ok_spec b hb lo hi hlo hhi n q hln hnh hq)
  rw [decide_eq_false hne] at h
  exact of_decide_eq_true h

/-- The check behind `quorum_counts_are_exact_minimums`: at every positive size the computed
threshold meets the rule and one member fewer does not. -/
def exactAt (q : QuorumRule) (n : Nat) : Bool :=
  decide (n = 0) ||
    match q.countAt n with
    | some c =>
      !decide (c ≤ n) || (q.metBy n c true && (decide (c = 0) || !q.metBy n (c - 1) true))
    | none => true

private theorem exact_check : ∀ b ∈ boardsC, allUpTo (exactAt b.quorum) 40 = true := by
  decide

/-- **`countAt` is the true minimum.** For every registered rule and every non-empty body of up to
forty members (beyond any membership these Acts fix), the computed threshold `c`, where attainable,
satisfies the division-free statement of the rule (`metBy`), and no smaller attendance does. So the
ceiling in `countAt` is exactly "not less than the fraction". -/
theorem quorum_counts_are_exact_minimums :
    ∀ b ∈ boardsC, ∀ n c : Nat, 0 < n → n ≤ 40 → b.quorum.countAt n = some c → c ≤ n →
      b.quorum.metBy n c true = true ∧ ∀ p, p < c → b.quorum.metBy n p true = false := by
  intro b hb n c hn0 hn hc hcn
  have h := allUpTo_spec _ 40 (exact_check b hb) n hn
  unfold exactAt at h
  rw [hc, decide_eq_false (Nat.ne_of_gt hn0)] at h
  have h1 : (!decide (c ≤ n) || (b.quorum.metBy n c true &&
      (decide (c = 0) || !b.quorum.metBy n (c - 1) true))) = true := h
  rw [decide_eq_true hcn] at h1
  have hx : (b.quorum.metBy n c true &&
      (decide (c = 0) || !b.quorum.metBy n (c - 1) true)) = true := h1
  refine ⟨band_left hx, ?_⟩
  intro p hp
  apply not_true_eq_false'
  intro hmet
  have hprev : b.quorum.metBy n (c - 1) true = true :=
    metBy_mono b.quorum n p (c - 1) true (Nat.le_sub_one_of_lt hp)
      (Nat.le_trans (Nat.sub_le c 1) hcn) hmet
  cases bor_elim (band_right hx) with
  | inl hz =>
    have hc0 : c = 0 := of_decide_eq_true hz
    rw [hc0] at hp
    exact Nat.not_lt_zero p hp
  | inr hneg =>
    rw [hprev] at hneg
    exact Bool.noConfusion hneg

/-! ### 5.2 Seats -/

private theorem min_seats_check :
    ∀ b ∈ boardsC, (match b.minSeats with
      | some lo => decide (0 < lo)
      | none => true) = true := by
  decide

private theorem max_seats_check :
    ∀ b ∈ boardsC, (match b.maxSeats with
      | some hi => decide (0 < hi)
      | none => true) = true := by
  decide

private theorem range_check :
    ∀ b ∈ boardsC, (match b.minSeats, b.maxSeats with
      | some lo, some hi => decide (lo ≤ hi)
      | _, _ => true) = true := by
  decide

/-- **Coherent seat bounds.** Every stated bound is positive and no lower bound exceeds the upper
bound of the same Act. -/
theorem all_seat_bounds_coherent :
    ∀ b ∈ boardsC,
      (∀ lo, b.minSeats = some lo → 0 < lo) ∧ (∀ hi, b.maxSeats = some hi → 0 < hi) ∧
      (∀ lo hi, b.minSeats = some lo → b.maxSeats = some hi → lo ≤ hi) := by
  intro b hb
  refine ⟨?_, ?_, ?_⟩
  · intro lo hlo
    have h := min_seats_check b hb
    rw [hlo] at h
    exact of_decide_eq_true h
  · intro hi hhi
    have h := max_seats_check b hb
    rw [hhi] at h
    exact of_decide_eq_true h
  · intro lo hi hlo hhi
    have h := range_check b hb
    rw [hlo, hhi] at h
    exact of_decide_eq_true h

/-! ### 5.3 Tenure and meetings -/

private theorem tenures_positive_check :
    ∀ b ∈ boardsC,
      tenureSatisfies b (fun t =>
        decide (0 < t.termYears) &&
          (match t.maxTerms with
            | some k => decide (0 < k)
            | none => true)) = true := by
  decide

/-- **Positive tenure.** Every term the Acts fix runs for at least a year. -/
theorem all_tenures_positive :
    ∀ b ∈ boardsC, ∀ t : TenureRule, b.tenure = some t → 0 < t.termYears := by
  intro b hb t ht
  exact of_decide_eq_true (band_left (tenure_elim (tenures_positive_check b hb) ht))

/-- Every cap on the number of terms allows at least one term. -/
theorem all_term_caps_positive :
    ∀ b ∈ boardsC, ∀ (t : TenureRule) (k : Nat),
      b.tenure = some t → t.maxTerms = some k → 0 < k := by
  intro b hb t k ht hk
  have h := band_right (tenure_elim (tenures_positive_check b hb) ht)
  rw [hk] at h
  exact of_decide_eq_true h

private theorem lifetime_capped_check :
    ∀ b ∈ boardsC,
      tenureSatisfies b (fun t => !t.isLifetimeCap || t.maxTerms.isSome) = true := by
  decide

/-- A cap described as a lifetime cap is always an actual cap on the number of terms. -/
theorem all_lifetime_caps_have_term_cap :
    ∀ b ∈ boardsC, ∀ t : TenureRule, b.tenure = some t → t.isLifetimeCap = true →
      ∃ k, t.maxTerms = some k := by
  intro b hb t ht hl
  have h := tenure_elim (lifetime_capped_check b hb) ht
  have h' : (!t.isLifetimeCap || t.maxTerms.isSome) = true := h
  rw [hl] at h'
  cases hk : t.maxTerms with
  | none => rw [hk] at h'; exact Bool.noConfusion h'
  | some k => exact ⟨k, rfl⟩

private theorem no_ceiling_check :
    ∀ b ∈ boardsC, tenureSatisfies b (fun t => !t.isCeiling) = true := by
  decide

/-- No Act in Part C states an appointed member's first term as a maximum ("not exceeding N
years"); where "not exceeding" appears (PAEC, PCSIR, PCST) it limits re-appointment, not the term. -/
theorem no_ceiling_terms :
    ∀ b ∈ boardsC, ∀ t : TenureRule, b.tenure = some t → t.isCeiling = false := by
  intro b hb t ht
  have h := tenure_elim (no_ceiling_check b hb) ht
  cases hc : t.isCeiling with
  | false => rfl
  | true =>
    have h' : (!t.isCeiling) = true := h
    rw [hc] at h'
    exact Bool.noConfusion h'

/-- **Retirement bound.** On every registered board that has a retirement age, a member appointed
at or below that age never serves past it, whatever the term cap. -/
theorem max_service_bounded_by_retirement :
    ∀ b ∈ boardsC, ∀ (t : TenureRule) (r : Nat),
      b.tenure = some t → t.retirementAge = some r →
      ∀ startAge e : Nat, startAge ≤ r →
        effectiveServiceYears t startAge = some e → startAge + e ≤ r := by
  intro _ _ t r _ hr startAge e ha he
  exact effective_within_retirement t startAge r e hr ha he

private theorem meetings_check :
    ∀ b ∈ boardsC, (match b.meetingsPerYearMin with
      | some m => decide (1 ≤ m) && decide (m ≤ 4)
      | none => true) = true := by
  decide

/-- Every meeting frequency the Acts fix lies between once a year and once a quarter. -/
theorem all_meeting_minimums_between_one_and_four :
    ∀ b ∈ boardsC, ∀ m : Nat, b.meetingsPerYearMin = some m → 1 ≤ m ∧ m ≤ 4 := by
  intro b hb m hm
  have h := meetings_check b hb
  rw [hm] at h
  have h' : (decide (1 ≤ m) && decide (m ≤ 4)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-! ## 6. Comparative theorems -/

/-! ### 6.1 Quorum designs -/

/-- Seven of the twenty-four Acts fix no quorum for the registered organ. -/
theorem delegated_quorum_boards :
    boardsC.filter (fun b => b.quorum == .delegatedToRules) =
      [nchdCommission, rlaAuthority, nscCouncil, pbfscCommission, pcatpExecutiveCommittee,
        phaBoard, pidamaAuthority] := by
  decide

/-- Nine organs take one-half of their membership as quorum; one (PARC) takes one-third. -/
theorem fractional_quorum_boards :
    boardsC.filter (fun b => match b.quorum with
      | .fraction 1 2 _ _ => true
      | _ => false) =
      [nchrCommission, ncmrCommission, ncrcCommission, ncswCommission, nactaBoard, nhaCouncil,
        nlcBoard, navttcBoard, pbcBoard] ∧
    boardsC.filter (fun b => match b.quorum with
      | .fraction 1 3 _ _ => true
      | _ => false) = [parcBoard] := by
  decide

/-- Six Acts state a number of members, and only the NEF Board uses a "simple majority". -/
theorem fixed_and_majority_quorum_boards :
    boardsC.filter (fun b => match b.quorum with
      | .fixedCount _ _ => true
      | _ => false) =
      [ntcCommission, pacBoard, paecCommission, pcstBoard, pcrwrBoard, pcsirCouncil] ∧
    boardsC.filter (fun b => match b.quorum with
      | .strictMajority _ => true
      | _ => false) = [nefBoard] := by
  decide

/-- Three quorum provisions name office-holders whose presence the numeric gate requires: the OIC
and Director General of the NLC (not its presider), and the Chairman of the NTC and of the PAEC.
Every other presider is a separate presiding rule (section 4.25). -/
theorem chair_required_boards :
    boardsC.filter (fun b => b.quorum.requiresChair) = [nlcBoard, ntcCommission, paecCommission] := by
  decide

/-- The least head-count quorum wherever the Act determines it. A fixed count is known even when
the membership is not (NTC, PAEC, PCST, PCRWR); a fraction is computable only where the membership
is exact (NACTA, NEF, and the sixteen-seat PBC Board). -/
theorem determined_quorum_counts :
    minQuorum nactaBoard = some 14 ∧ minQuorum nefBoard = some 7 ∧
    minQuorum ntcCommission = some 2 ∧ minQuorum pacBoard = some 3 ∧
    minQuorum paecCommission = some 4 ∧ minQuorum pcstBoard = some 10 ∧
    minQuorum pcrwrBoard = some 8 ∧ minQuorum pcsirCouncil = some 10 ∧
    minQuorum pbcBoard = some 8 ∧ minQuorum nchrCommission = none ∧
    minQuorum ncrcCommission = none ∧ minQuorum nchdCommission = none := by
  decide

/-- Exactly nine organs have a head-count quorum the Act alone determines. -/
theorem determined_quorum_census :
    (boardsC.filter (fun b => (minQuorum b).isSome)).length = 9 := by
  decide

private theorem near_half_check :
    ∀ b ∈ boardsC, (match b.minSeats, b.maxSeats, minQuorum b with
      | some lo, some hi, some q => !decide (lo = hi) || (decide (lo ≤ 2 * q + 1) && decide (2 * q ≤ lo + 1))
      | _, _, _ => true) = true := by
  decide

/-- **Half, give or take one.** Wherever the Act fixes both the exact membership `n` and a least
quorum `q`, the quorum is within one member of half the body: `n ≤ 2q + 1` and `2q ≤ n + 1`. -/
theorem determined_quorums_near_half :
    ∀ b ∈ boardsC, ∀ n q : Nat, b.minSeats = some n → b.maxSeats = some n →
      minQuorum b = some q → n ≤ 2 * q + 1 ∧ 2 * q ≤ n + 1 := by
  intro b hb n q hlo hhi hq
  have h := near_half_check b hb
  rw [hlo, hhi, hq] at h
  have h1 : (!decide (n = n) || (decide (n ≤ 2 * q + 1) && decide (2 * q ≤ n + 1))) = true := h
  rw [decide_eq_true (rfl : n = n)] at h1
  have h' : (decide (n ≤ 2 * q + 1) && decide (2 * q ≤ n + 1)) = true := h1
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-- The PCSIR quorum (10 of 21) is less than half its Council, the only stated count in the
registry below half of a fixed membership; the NEF quorum (7 of 13) is more than half. -/
theorem pcsir_minority_and_nef_majority_quorums :
    minQuorum pcsirCouncil = some 10 ∧ 2 * 10 < 21 ∧
    minQuorum nefBoard = some 7 ∧ 13 < 2 * 7 := by
  decide

/-- The four rights commissions (human rights, minorities, children, women) share one **numeric
head-count rule**, one-half of the total membership rounded up, and all four give a casting vote;
the registry fields differ only in tenure. The head-count is not the whole quorum or decision rule
everywhere: the NCRC also needs half its ex-officio members present (s. 12(4) proviso,
`ncrcQuorumMet`), and an NCMR decision on a matter pertaining to a particular minority needs that
minority's members in the session (s. 16(5) proviso, `ncmrDecisionValid`). -/
theorem rights_commissions_share_quorum_design :
    nchrCommission.quorum = .fraction 1 2 true false ∧
    ncmrCommission.quorum = nchrCommission.quorum ∧
    ncrcCommission.quorum = nchrCommission.quorum ∧
    ncswCommission.quorum = nchrCommission.quorum ∧
    [nchrCommission, ncmrCommission, ncrcCommission, ncswCommission].all (·.hasCastingVote) = true ∧
    nchrCommission.tenure.map (·.termYears) = some 4 ∧
    ncmrCommission.tenure.map (·.termYears) = some 4 ∧
    ncrcCommission.tenure.map (·.termYears) = some 3 ∧
    ncswCommission.tenure.map (·.termYears) = some 3 := by
  decide

/-! ### 6.2 Per-authority quorum facts -/

/-- NACTA: fourteen of the twenty-eight members are a quorum, thirteen are not, and an attendance
of twenty-nine is rejected as malformed. -/
theorem nacta_quorum_fourteen :
    nactaBoard.quorum.metBy 28 14 false = true ∧ nactaBoard.quorum.metBy 28 13 true = false ∧
    nactaBoard.quorum.metBy 28 29 true = false := by
  decide

/-- With four Provinces the NCHR has nine members (Chairperson, five territorial members, the NCSW
Chairperson, a minorities member and the Secretary); its quorum is then five, since four members are
less than one-half of nine. -/
theorem nchr_quorum_if_nine :
    nchrCommission.quorum.countAt 9 = some 5 ∧ nchrCommission.quorum.metBy 9 4 true = false ∧
    nchrCommission.quorum.metBy 9 5 false = true := by
  decide

/-- With four Provinces the NCMR has seventeen members; its head-count quorum is then nine. -/
theorem ncmr_quorum_if_seventeen :
    ncmrCommission.quorum.countAt 17 = some 9 ∧ ncmrCommission.quorum.metBy 17 8 true = false := by
  decide

/-- The NCRC has at least its fifteen named seats, six of them ex officio; with no provincial
commission set up its head-count quorum is eight. -/
theorem ncrc_floor_fifteen :
    ncrcCommission.minSeats = some ncrcNamedSeats ∧ ncrcCommission.maxSeats = none ∧
    ncrcNamedSeats = 15 ∧ ncrcNamedExOfficioSeats = 6 ∧
    ncrcCommission.quorum.countAt 15 = some 8 := by
  decide

/-- The NHA Council's six rows give nine members by default (the Chairman is one of the five
independents), and the head-count quorum of nine is five. -/
theorem nha_quorum_at_default_nine :
    nhaDefaultSeats = nhaDefaultIndependentSeats + nhaDefaultExOfficioSeats + 1 ∧
    nhaDefaultSeats = 9 ∧ nhaCouncil.quorum.countAt nhaDefaultSeats = some 5 ∧
    nhaCouncil.quorum.metBy 9 4 false = false := by
  decide

/-- The PBC Board has sixteen seats (nine independents, the Chairman among them, and seven
ex-officio office-holders), so its head-count quorum is eight; seven members are not enough. -/
theorem pbc_quorum_eight_of_sixteen :
    pbcBoard.minSeats = some (pbcIndependentSeats + pbcExOfficioSeats) ∧
    pbcBoard.maxSeats = some 16 ∧ minQuorum pbcBoard = some 8 ∧
    pbcBoard.quorum.metBy 16 7 true = false := by
  decide

/-- The NLC Board's head-count gate cannot be met without the OIC and the Director General, even
with every member present (for the NLC, the `chairPresent` argument of `metBy` means both of them
are present); four of its eight named members with them pass the gate, three do not, and a ninth
notified member raises the threshold to five. -/
theorem nlc_needs_oic_and_director_general :
    nlcBoard.quorum.metBy 8 8 false = false ∧ nlcBoard.quorum.metBy 8 4 true = true ∧
    nlcBoard.quorum.metBy 8 3 true = false ∧ nlcBoard.quorum.countAt 9 = some 5 := by
  decide

/-- The NTC: the Chairman and one other member are a quorum of a seven-member Commission; all seven
without the Chairman are not; one member alone is not. -/
theorem ntc_two_with_chairman :
    ntcCommission.quorum.metBy 7 2 true = true ∧ ntcCommission.quorum.metBy 7 7 false = false ∧
    ntcCommission.quorum.metBy 7 1 true = false := by
  decide

/-- **NTC floor.** The Act allows a Commission of one member (the Chairman), but the quorum is two:
a one-member Commission can never be quorate, whoever attends. -/
theorem ntc_one_member_commission_never_quorate :
    ntcCommission.minSeats = some 1 ∧
    ∀ (p : Nat) (chair : Bool), ntcCommission.quorum.metBy 1 p chair = false := by
  refine ⟨rfl, ?_⟩
  intro p chair
  cases Nat.lt_or_ge 1 p with
  | inl hp => exact metBy_rejects_overfull ntcCommission.quorum 1 p chair hp
  | inr hp =>
    apply not_true_eq_false'
    intro h
    have hm := band_right h
    have h' : (decide (2 ≤ p) && (!true || chair)) = true := hm
    exact Nat.not_succ_le_self 1 (Nat.le_trans (of_decide_eq_true (band_left h')) hp)

/-- **PAEC, strict reading of s. 7(4).** Section 7(5) provides for meetings presided over "in the
absence of the Chairman", but read strictly, the quorum of s. 7(4) ("including the Chairman") is
never met without him, whatever the size of the Commission or the attendance. This is the literal
consequence of s. 7(4); how the two sub-sections are to be reconciled is left open. -/
theorem paec_meeting_without_chairman_never_quorate :
    ∀ seats p : Nat, paecCommission.quorum.metBy seats p false = false := by
  intro seats p
  exact metBy_needs_chair paecCommission.quorum seats p rfl

/-- NAVTTC: at its statutory maximum of twenty members the quorum is ten; at thirteen (the listed
members with six private-sector members) it is seven. -/
theorem navttc_quorum_by_size :
    navttcBoard.maxSeats = some 20 ∧ navttcBoard.quorum.countAt 20 = some 10 ∧
    navttcBoard.quorum.countAt 13 = some 7 := by
  decide

/-- **NAVTTC co-option.** A person co-opted "as a member of the Board" (s. 4(5)) can enlarge the
"total membership" whose half is the quorum (s. 5(3)) for the item concerned: a fourteen-member
Board needs seven, but with one co-opted member it is fifteen and needs eight. -/
theorem navttc_cooption_can_raise_quorum :
    navttcBoard.quorum.countAt 14 = some 7 ∧ navttcBoard.quorum.countAt (14 + 1) = some 8 ∧
    navttcBoard.quorum.metBy 15 7 false = false := by
  decide

/-- PARC: one-third, rounded up, is one member of a two-member Board (the President and the
Chairman alone) and three of a seven-member Board with all five whole-time members, at an ordinary
meeting and "Unless otherwise prescribed" (s. 12(3)). At an adjourned meeting no quorum is needed:
see `parc_adjourned_meeting_needs_no_quorum`. -/
theorem parc_one_third_quorum :
    parcBoard.quorum.countAt 2 = some 1 ∧ parcBoard.quorum.countAt 7 = some 3 ∧
    parcBoard.quorum.metBy 7 2 true = false := by
  decide

/-- A simple majority (NEF) is never a smaller attendance than a rounded-up half. -/
theorem nef_majority_meets_half (p : Nat) (chair : Bool)
    (h : nefBoard.quorum.metBy 13 p chair = true) :
    (QuorumRule.fraction 1 2 true false).metBy 13 p chair = true :=
  strictMajority_meets_half false 13 p chair h

/-! ### 6.3 Tenure -/

/-- Six organs have no member term in their Act: NCHD (members at pleasure), NACTA, the NHA Council
(whose independent members fall under the SOE nine-year cap: section 4.26), the NLC Board, the
National Security Council and the Banking and Finance Services Commission. -/
theorem untenured_boards :
    boardsC.filter (fun b => b.tenure.isNone) =
      [nchdCommission, nactaBoard, nhaCouncil, nlcBoard, nscCouncil, pbfscCommission] := by
  decide

private theorem term_band_check :
    ∀ b ∈ boardsC,
      tenureSatisfies b (fun t => decide (2 ≤ t.termYears) && decide (t.termYears ≤ 5)) = true := by
  decide

/-- **Term band.** Every fixed term in the registry runs from two to five years. -/
theorem all_terms_between_two_and_five_years :
    ∀ b ∈ boardsC, ∀ t : TenureRule,
      b.tenure = some t → 2 ≤ t.termYears ∧ t.termYears ≤ 5 := by
  intro b hb t ht
  have h := tenure_elim (term_band_check b hb) ht
  have h' : (decide (2 ≤ t.termYears) && decide (t.termYears ≤ 5)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-- The shortest term is the two years of the PCATP Executive Committee; the longest is the five
years of the NTC (six with its one-year extension). -/
theorem shortest_and_longest_terms :
    boardsC.filter (fun b => tenureSatisfies b (fun t => t.termYears == 2) && b.tenure.isSome) =
      [pcatpExecutiveCommittee] ∧
    boardsC.filter (fun b => tenureSatisfies b (fun t => t.termYears == 5) && b.tenure.isSome) =
      [ntcCommission] ∧
    ntcCommission.tenure.map (·.termYears + ntcTermExtensionYears) = some 6 := by
  decide

private theorem capped_service_check :
    ∀ b ∈ boardsC,
      tenureSatisfies b (fun t =>
        match maxServiceYears t with
        | some m => decide (4 ≤ m) && decide (m ≤ 8)
        | none => true) = true := by
  decide

/-- **Service band.** Wherever the Act caps the number of terms, the capped service is between four
and eight years. -/
theorem all_capped_service_between_four_and_eight_years :
    ∀ b ∈ boardsC, ∀ (t : TenureRule) (m : Nat),
      b.tenure = some t → maxServiceYears t = some m → 4 ≤ m ∧ m ≤ 8 := by
  intro b hb t m ht hm
  have h := tenure_elim (capped_service_check b hb) ht
  rw [hm] at h
  have h' : (decide (4 ≤ m) && decide (m ≤ 8)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-- The capped service on each board that has a cap, counting nominal full terms: 8 years on the
NCHR (assuming the one extension "in the manner provided in section 4" is a full four-year term;
the Act does not state its length), 6 on the NCRC, the PBC Board (before the SOE overlay), the PCST
Board, the Halal Authority Board and PIDAMA, and 4 on the PCATP Executive Committee. -/
theorem capped_service_years :
    nchrCommission.tenure.bind maxServiceYears = some 8 ∧
    ncrcCommission.tenure.bind maxServiceYears = some 6 ∧
    pbcBoard.tenure.bind maxServiceYears = some 6 ∧
    pcstBoard.tenure.bind maxServiceYears = some 6 ∧
    pcatpExecutiveCommittee.tenure.bind maxServiceYears = some 4 ∧
    phaBoard.tenure.bind maxServiceYears = some 6 ∧
    pidamaAuthority.tenure.bind maxServiceYears = some 6 := by
  decide

/-- Only two Acts word their cap as a lifetime limit, the NCRC ("not hold office for more than two
terms") and the Halal Authority ("a second, and final, term"): six years in a lifetime on each.
Elsewhere a cap limits consecutive or renewed terms only. -/
theorem lifetime_caps :
    boardsC.filter (fun b => tenureSatisfies b (·.isLifetimeCap) && b.tenure.isSome) =
      [ncrcCommission, phaBoard] ∧
    ncrcCommission.tenure.bind lifetimeServiceYears = some 6 ∧
    phaBoard.tenure.bind lifetimeServiceYears = some 6 ∧
    pbcBoard.tenure.bind lifetimeServiceYears = none := by
  decide

/-- Eleven Acts fix a term but no cap on re-appointment. -/
theorem uncapped_tenure_boards :
    boardsC.filter (fun b => tenureSatisfies b (fun t => t.maxTerms.isNone) && b.tenure.isSome) =
      [ncmrCommission, ncswCommission, nefBoard, rlaAuthority, ntcCommission, navttcBoard, pacBoard,
        parcBoard, paecCommission, pcrwrBoard, pcsirCouncil] := by
  decide

/-- NAVTTC is the only organ with a retirement age; with no cap on terms, the retirement age alone
limits service: fifteen years for a member appointed at fifty, three at sixty-two, none at
sixty-five. -/
theorem navttc_service_by_age :
    boardsC.filter (fun b => tenureSatisfies b (fun t => t.retirementAge.isSome) &&
        b.tenure.isSome) = [navttcBoard] ∧
    navttcBoard.tenure.bind maxServiceYears = none ∧
    navttcBoard.tenure.bind (effectiveServiceYears · 50) = some 15 ∧
    navttcBoard.tenure.bind (effectiveServiceYears · 62) = some 3 ∧
    navttcBoard.tenure.bind (effectiveServiceYears · 65) = some 0 := by
  decide

/-- Only the NCHD Chairman has a fixed term (five years); its Members serve at pleasure. -/
theorem nchd_chairman_only_fixed_term :
    nchdCommission.tenure = none ∧ nchdChairmanTermYears = 5 := by
  decide

/-! ### 6.4 Meetings and casting votes -/

/-- Ten of the twenty-four organs have a casting vote under their own Act (`hasCastingVote` is a
body-level flag; who holds the vote varies: see `castingVoteByTitle`). -/
theorem casting_vote_boards :
    boardsC.filter (·.hasCastingVote) =
      [nchrCommission, ncmrCommission, ncrcCommission, ncswCommission, nefBoard, nlcBoard,
        navttcBoard, pacBoard, paecCommission, pidamaAuthority] := by
  decide

/-- Organs whose Act gives the casting vote to the Chairperson **by title** rather than to whoever
presides: the NEF (s. 7(I)(19); s. 7(I)(20) lets the Vice-Chairperson or a chosen member preside),
the NLC (s. 7(6); the Secretary of the division concerned presides in the Chairperson's absence,
s. 7(3)) and PIDAMA (s. 6(8); an elected member presides in his absence, s. 6(11)). An acting
presider does not obviously inherit that vote. -/
def castingVoteByTitle : List StatutoryBoard := [nefBoard, nlcBoard, pidamaAuthority]

/-- The title-holder organs are among the casting-vote organs, and each also has a substitute
presider who is not the Chairperson. -/
theorem casting_vote_by_title_boards :
    castingVoteByTitle.all (·.hasCastingVote) = true ∧ castingVoteByTitle.length = 3 ∧
    nlcPresiding.substitute = "the Secretary of the division concerned" := by
  decide

/-- The organs whose Act requires a meeting in every quarter. The PAEC's four meetings a year
("not less than four meetings shall be held every year", s. 7(2)) are not on this list: they need
not be spread one to a quarter. -/
def quarterlyCadenceBoards : List StatutoryBoard :=
  [ncmrCommission, ncrcCommission, ncswCommission, navttcBoard, pbcBoard, pidamaAuthority]

/-- Six organs must meet in every quarter and the PAEC four times a year without a quarterly
spread (both recorded as 4); six must meet at least twice a year and NACTA at least once; the other
ten Acts fix no frequency (an annual-report duty, as in PAC, NCHR, PBFSC and RLA, is not one). -/
theorem meeting_frequency_census :
    boardsC.filter (fun b => b.meetingsPerYearMin == some 4) =
      [ncmrCommission, ncrcCommission, ncswCommission, navttcBoard, paecCommission, pbcBoard,
        pidamaAuthority] ∧
    (boardsC.filter (fun b => b.meetingsPerYearMin == some 4)).filter
        (fun b => !quarterlyCadenceBoards.contains b) = [paecCommission] ∧
    quarterlyCadenceBoards.all (fun b => b.meetingsPerYearMin == some 4) = true ∧
    boardsC.filter (fun b => b.meetingsPerYearMin == some 2) =
      [nefBoard, nlcBoard, parcBoard, pcstBoard, pcrwrBoard, pcsirCouncil] ∧
    boardsC.filter (fun b => b.meetingsPerYearMin == some 1) = [nactaBoard] ∧
    (boardsC.filter (fun b => b.meetingsPerYearMin.isNone)).length = 10 := by
  decide

/-- **PAEC meetings.** Four a year (s. 7(2)), not a quarterly cadence; one of them must adopt the
annual report and accounts within six months of the close of the financial year (s. 7(3)). -/
theorem paec_four_meetings_not_quarterly :
    paecCommission.meetingsPerYearMin = some 4 ∧
    quarterlyCadenceBoards.contains paecCommission = false ∧ paecAccountsMeetingMonths = 6 := by
  decide

/-- Annual reports are not meetings: the PAC, NCHR, PBFSC and RLA Acts require an annual report but
fix no meeting cadence. -/
theorem annual_report_is_not_a_meeting_cadence :
    [pacBoard, nchrCommission, pbfscCommission, rlaAuthority].all
      (fun b => b.meetingsPerYearMin.isNone) = true := by
  decide

/-- Three Acts fix nothing at all about the organ's quorum, tenure, casting vote or meetings: the
NCHD Ordinance, the National Security Council Act and the Banking and Finance Services Commission
Act. -/
theorem governance_silent_acts :
    boardsC.filter (fun b => b.quorum == .delegatedToRules && b.tenure.isNone &&
        !b.hasCastingVote && b.meetingsPerYearMin.isNone) =
      [nchdCommission, nscCouncil, pbfscCommission] := by
  decide

/-- Minimum ages the Acts fix: NCHR members 40 (s. 3(3)), the NCMR Chairperson 35 (s. 3(2)(a)),
the NCRC Chairperson 45 (s. 3(2)(a)) and NCSW members under s. 3(2)(b) 30 (s. 3(3)); the NCRC child
members are at least 15 (s. 3(2)(i)) and, being children, under 18 (s. 2(b)). -/
theorem minimum_ages :
    nchrMinimumMemberAge = 40 ∧ ncmrChairMinimumAge = 35 ∧ ncrcChairMinimumAge = 45 ∧
    ncswMemberMinimumAge = 30 ∧ ncrcChildMemberAgeOk 15 = true ∧ ncrcChildMemberAgeOk 17 = true ∧
    ncrcChildMemberAgeOk 14 = false ∧ ncrcChildMemberAgeOk 18 = false := by
  decide

/-- **PCATP steady state against transition.** The registry's sixteen-member Executive Committee
and fifty-member general-meeting quorum are the steady state; the first Council had fifteen
nominated members and a general-meeting quorum of five (ss. 3(5), 7(2) proviso), and the Committee
must meet within six weeks of a Tribunal recommendation (s. 22). -/
theorem pcatp_steady_state_and_transition :
    pcatpExecutiveCommittee.minSeats = some 16 ∧ pcatpInitialCouncilSeats = 15 ∧
    pcatpGeneralMeetingQuorum = 50 ∧ pcatpInitialGeneralMeetingQuorum = 5 ∧
    pcatpTribunalMeetingWeeks = 6 := by
  decide

/-! ### 6.5 Beyond the head-count: composition, presiders, conflicts and decision rules -/

/-- A head-count quorum that must also include at least `minA` members of one class and `minB` of
another (`classA`, `classB` present, counted among the `present`). -/
def compositeQuorumMet (q : QuorumRule) (seats present classA classB minA minB : Nat) : Bool :=
  decide (classA + classB ≤ present) && q.metBy seats present false &&
    decide (minA ≤ classA) && decide (minB ≤ classB)

/-- **The head-count is necessary.** No composite quorum is met unless the numeric gate is. -/
theorem composite_requires_headcount (q : QuorumRule) (seats present a b ma mb : Nat)
    (h : compositeQuorumMet q seats present a b ma mb = true) :
    q.metBy seats present false = true :=
  band_right (band_left (band_left h))

/-- NHA Council quorum, exactly as s. 5(4) states it: not less than fifty percent of the total
membership, **including** not less than three independent and one ex-officio member. (If the
membership is changed by notification, s. 5(2) requires the quorum rules to be "adjusted
accordingly"; this predicate is the unadjusted s. 5(4) rule.) -/
def nhaQuorumMet (seats present independentsPresent exOfficioPresent : Nat) : Bool :=
  compositeQuorumMet nhaCouncil.quorum seats present independentsPresent exOfficioPresent
    nhaQuorumIndependents nhaQuorumExOfficio

/-- **NHA: head-count not sufficient.** Five of the nine members pass the head-count gate, but not
as a quorum if only two are independent, or if none is ex officio; three independents, one
ex-officio member and the CEO are a quorum. -/
theorem nha_headcount_not_sufficient :
    nhaCouncil.quorum.metBy 9 5 false = true ∧ nhaQuorumMet 9 5 2 3 = false ∧
    nhaQuorumMet 9 5 5 0 = false ∧ nhaQuorumMet 9 5 3 1 = true ∧ nhaQuorumMet 9 4 3 1 = false := by
  decide

/-- PBC Board quorum, exactly as s. 7(2) states it: not less than fifty percent of the total
membership, **including** not less than four independent and one ex-officio member. -/
def pbcQuorumMet (seats present independentsPresent exOfficioPresent : Nat) : Bool :=
  compositeQuorumMet pbcBoard.quorum seats present independentsPresent exOfficioPresent
    pbcQuorumIndependents pbcQuorumExOfficio

/-- **PBC: head-count not sufficient.** Eight of the sixteen pass the head-count gate, but not as a
quorum with only three independents, or with eight independents and no ex-officio member; four of
each are a quorum. -/
theorem pbc_headcount_not_sufficient :
    pbcBoard.quorum.metBy 16 8 false = true ∧ pbcQuorumMet 16 8 3 5 = false ∧
    pbcQuorumMet 16 8 8 0 = false ∧ pbcQuorumMet 16 8 4 4 = true ∧ pbcQuorumMet 16 7 4 3 = false := by
  decide

/-- NCRC quorum, exactly as s. 12(4) states it: not less than fifty percent of the total membership
**and** "fifty percent of ex-officio members are also present" (read, like the head-count, as not
less than half). `exOfficioSeats` is the number of ex-officio members of the Commission. -/
def ncrcQuorumMet (seats exOfficioSeats present exOfficioPresent : Nat) : Bool :=
  decide (exOfficioSeats ≤ seats) && decide (exOfficioPresent ≤ exOfficioSeats) &&
    decide (exOfficioPresent ≤ present) && ncrcCommission.quorum.metBy seats present false &&
    decide (exOfficioSeats * ncrcExOfficioQuorumPercent ≤ exOfficioPresent * 100)

/-- The NCRC head-count is necessary for its quorum. -/
theorem ncrc_quorum_requires_headcount (seats exSeats present exPresent : Nat)
    (h : ncrcQuorumMet seats exSeats present exPresent = true) :
    ncrcCommission.quorum.metBy seats present false = true :=
  band_right (band_left h)

/-- **NCRC: head-count not sufficient.** With its fifteen named seats (six ex officio), eight members
pass the head-count gate, but not as a quorum if only two of them are ex officio; three are
enough. -/
theorem ncrc_headcount_not_sufficient :
    ncrcCommission.quorum.metBy 15 8 false = true ∧
    ncrcQuorumMet ncrcNamedSeats ncrcNamedExOfficioSeats 8 2 = false ∧
    ncrcQuorumMet ncrcNamedSeats ncrcNamedExOfficioSeats 8 3 = true := by
  decide

/-- The NCMR decision rule (s. 16(4)-(5)): a quorate meeting, a majority of the members present and
voting, and, where the matter "pertains to a particular minority", the members of that minority
community in the session. -/
def ncmrDecisionValid (seats present : Nat)
    (majorityOfPresentAndVoting pertainsToParticularMinority thatMinorityInSession : Bool) : Bool :=
  ncmrCommission.quorum.metBy seats present false && majorityOfPresentAndVoting &&
    (!pertainsToParticularMinority || thatMinorityInSession)

/-- **NCMR minority-participation proviso.** Nine of seventeen are a quorum, and a majority of them
decides an ordinary matter; but no decision on a matter pertaining to a particular minority is valid
without that minority's members in the session. -/
theorem ncmr_minority_matter_needs_that_minority :
    ncmrCommission.quorum.metBy 17 9 false = true ∧ ncmrDecisionValid 17 9 true false false = true ∧
    ncmrDecisionValid 17 9 true true false = false ∧ ncmrDecisionValid 17 9 true true true = true := by
  decide

/-- Members counted for a quorum where the Act disregards those with a disclosed interest (NTC
s. 24(6)(b), PIDAMA s. 29(3)(b)) or requires them to absent themselves (NCHR s. 16(2)). -/
def eligiblePresent (present conflicted : Nat) : Nat := present - conflicted

/-- Excluding conflicted members can only lose a quorum, never create one. -/
theorem conflict_exclusion_never_creates_quorum (q : QuorumRule) (seats p c : Nat) (chair : Bool)
    (hp : p ≤ seats) (h : q.metBy seats (eligiblePresent p c) chair = true) :
    q.metBy seats p chair = true :=
  metBy_mono q seats (eligiblePresent p c) p chair (Nat.sub_le p c) hp h

/-- **NTC conflict exclusion.** The Chairman and one other member are a quorum, but not if that
member has disclosed an interest in the matter (s. 24(6)(b)); a third, unconflicted member restores
it. -/
theorem ntc_conflicted_member_breaks_quorum :
    ntcCommission.quorum.metBy 7 2 true = true ∧
    ntcCommission.quorum.metBy 7 (eligiblePresent 2 1) true = false ∧
    ntcCommission.quorum.metBy 7 (eligiblePresent 3 1) true = true := by
  decide

/-- PARC Board quorum under s. 12(3) as a whole: at an ordinary meeting, one-third of the total
members "Unless otherwise prescribed" (the registry's default rule); at an adjourned meeting no
quorum, so any attendance within the membership will do. -/
def parcQuorumMet (seats present : Nat) (adjourned : Bool) : Bool :=
  match adjourned with
  | true => decide (0 < present) && decide (present ≤ seats)
  | false => parcBoard.quorum.metBy seats present false

/-- **PARC adjourned meetings.** Two of seven are not a quorum at an ordinary meeting but are
enough at a properly adjourned one, where "no quorum shall be necessary"; three of seven suffice
either way, and attendance above the membership is never accepted. -/
theorem parc_adjourned_meeting_needs_no_quorum :
    parcQuorumMet 7 2 false = false ∧ parcQuorumMet 7 2 true = true ∧
    parcQuorumMet 7 3 false = true ∧ parcQuorumMet 7 3 true = true ∧
    parcQuorumMet 7 8 true = false := by
  decide

/-- **Presiders are not quorum terms.** Nine presiding rules are recorded; for every organ among
them except the NLC and the PAEC, the numeric quorum names no office-holder, so the presider is a
separate requirement; the NLC's named office-holders are the OIC and Director General, not its
presider. -/
theorem presiding_rules_separate_from_quorum :
    presidingRules.length = 9 ∧
    [ncswCommission, pcstBoard, pcrwrBoard, nhaCouncil, pbcBoard, parcBoard, pacBoard].all
      (fun b => !b.quorum.requiresChair) = true ∧
    nlcBoard.quorum.requiresChair = true ∧ nlcPresiding.presider = "The Chairperson" := by
  decide

/-- With neither the presider nor the substitute in the chair, no meeting is properly constituted,
whatever the attendance. -/
theorem no_presider_no_meeting (q : QuorumRule) (seats present : Nat) (named : Bool) :
    meetingProperlyConstituted q seats present named false = false :=
  band_false_right rfl

/-- **PCST: head-count without the President or Vice-President.** On a Board of seventeen (for
illustration; its size is not fixed), ten members pass the head-count gate of s. 10(3), but the
meeting is not properly constituted unless the President or the Vice-President presides
(s. 10(2)). -/
theorem pcst_headcount_without_presider :
    pcstBoard.quorum.metBy 17 10 false = true ∧
    meetingProperlyConstituted pcstBoard.quorum 17 10 false false = false ∧
    meetingProperlyConstituted pcstBoard.quorum 17 10 false true = true := by
  decide

/-- **NLC: three separate conditions.** Half the members with the OIC and the Director General are
not enough without the Chairperson or the Secretary of the division concerned in the chair; with
the presider but without the Director General there is no meeting either. -/
theorem nlc_presider_separate_from_oic_and_dg :
    nlcMeetingQuorate 8 4 true true false = false ∧ nlcMeetingQuorate 8 4 true true true = true ∧
    nlcMeetingQuorate 8 8 true false true = false := by
  decide

/-! ### 6.6 The SOE Act 2023 overlay -/

/-- **SOE casting vote.** Neither the NHA Act nor the PBC Act gives a casting vote, but both apply
the SOE Act with priority, and SOE s. 22(3) gives the Chairman of the Board one; the overlay
changes the casting-vote position of those two organs and of no other. -/
theorem soe_overlay_casting_vote :
    nhaCouncil.hasCastingVote = false ∧ pbcBoard.hasCastingVote = false ∧
    effectiveHasCastingVote nhaCouncil = true ∧ effectiveHasCastingVote pbcBoard = true ∧
    boardsC.filter (fun b => effectiveHasCastingVote b != b.hasCastingVote) =
      [nhaCouncil, pbcBoard] := by
  decide

/-- **SOE nine-year cap.** The PBC Act alone caps consecutive terms (six years unbroken) but sets no
lifetime limit; SOE s. 12(4) caps an independent member at nine years on the Board, with a
three-year gap after two consecutive terms, so at most three three-year terms in all. The NHA Act
fixes no tenure, and the SOE cap of nine years applies to its independent members. Boards outside
the overlay keep their own lifetime caps. -/
theorem soe_overlay_independent_service_cap :
    pbcBoard.tenure.bind lifetimeServiceYears = none ∧
    pbcBoard.tenure.bind maxServiceYears = some 6 ∧
    soeIndependentServiceCap pbcBoard = some 9 ∧ soeIndependentServiceCap nhaCouncil = some 9 ∧
    pbcBoard.tenure.map (fun t => soeIndependentMaxYears / t.termYears) = some 3 ∧
    soeConsecutiveTermsBeforeGap = 2 ∧ soeReappointmentGapYears = 3 ∧
    soeIndependentServiceCap ncrcCommission = some 6 := by
  decide

/-- **SOE s. 22(1)(a) is for companies.** The SOE Act's bi-monthly meetings bind "The Board of a
company"; the registry keeps the enabling Acts' own cadences for the two statutory corporations
(quarterly for the PBC, none stated for the NHA). -/
theorem soe_company_meeting_rule_not_imported :
    soeCompanyBoardMeetingsPerYear = 6 ∧ pbcBoard.meetingsPerYearMin = some 4 ∧
    nhaCouncil.meetingsPerYearMin = none := by
  decide

end Statutes.StatutoryBoardsC
