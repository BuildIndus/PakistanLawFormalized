import Statutes.Source

/-! # Statutory Boards (Part B) — Federal Statutory Authorities, Commissions, Councils & Corporations Governance Registry

A self-contained, polymorphic, zero-axiom governance registry covering twenty-four federal
statutory bodies verified directly against their official primary-source PDFs in `src-data/pdfs/`.
For the twenty-three native-text PDFs, every numerical and structural attribute is anchored by
verbatim `StatutoryText` records placed directly above the entry that relies on it; for the
raster-scanned body pages of the DIPRAP Ordinance, 2026 (Entry 5, PDF pp. 2–38), governance
clauses were visually verified from rendered Gazette pages while its two verbatim `StatutoryText`
blocks anchor to the native-text Gazette pages (pp. 1 and 39).

**Types.**
* `QuorumRule`: fixed member count, fractional threshold (`num/den`, always ceiling-rounded in this
  registry), strict majority (`> seats / 2`), or delegated to rules/regulations/procedure.
* `TenureRule`: term length in years, whether the statute states a ceiling (`"not exceeding N years"`),
  term-count cap, whether that cap is a lifetime bar versus a consecutive-term cap, and mandatory
  retirement age.
* `StatutoryBoard`: institution, enabling statute, governing organ, statutory seat bounds
  (`minSeats`, `maxSeats`), quorum rule, appointed-member tenure rule, presiding casting vote, and
  statutory minimum meetings per year.

**Modeling conventions.**
* Whenever an Act leaves a figure to rules, regulations, notifications, or executive discretion, the
  corresponding field is `none` or `.delegatedToRules`. Nothing is interpolated from subordinate
  instruments or administrative practice.
* `minSeats` and `maxSeats` record exact bounds stated by the Act itself (`some n, some n` for a
  fixed seat count; `some lo, some hi` for a range; `some lo, none` where the Act fixes a floor or
  allows increases only; `none, some hi` where only a ceiling is fixed; `none, none` where the Act
  leaves total seats open-ended, relies on unenumerated `"each Province"` / `"High Courts"` phrases
  without stating a count, or contains an unharmonized amendment mismatch as in HEC).
* Fractional quorums always use ceiling division (`roundUp := true`), because meeting a threshold
  of `"one-third"`, `"fifty percent"`, or `"two-thirds"` requires *at least* that fraction of the
  body. Only the Inter-Boards Coordination Commission Act, 2023 expressly states `"a fraction may be
  counted as one"`; the remaining fractional rules achieve ceiling rounding by plain reading.
* `QuorumRule.metBy` models the **generic head-count and Chair-presence gate only**, rejecting
  malformed inputs (`seats = 0`, excess attendance `seats < present`, `m = 0`, `num = 0`, or
  `den = 0`). Statute-specific extra quorum prerequisites that go beyond headcount and Chair
  presence — namely NAFSA s. 7(3)'s mandatory MNFSR representative and IRSA s. 7(2)'s voting-member
  qualification excluding non-voting ex-officio members — are captured by dedicated predicates
  (`nafsaQuorumMet`, `irsaQuorumMet`).
* **Enabling-Act baseline scope (SOE Act & cross-statute overrides):** Part B models the baseline
  governance text of each body's enabling Act or Ordinance as printed in its primary-source PDF,
  without inferring unverified cross-statute overrides (such as potential application of the
  State-Owned Enterprises (Governance and Operations) Act, 2023 to commercial/corporate boards like
  APPC, CIRC, GPA, ICP, or KoFHA). Where another statute within this registry expressly addresses an
  entry's board — specifically DIPRAP Ordinance, 2026 ss. 19–20, 49, 54 and Schedule row 2 vis-à-vis
  Heavy Industries Taxila (Entry 13) — the enabling Act's baseline entry is explicitly framed as the
  historical/base text subject to that amending framework rather than an unqualified current invariant.
* **Scanned Gazette note (Entry 5 — DIPRAP Ordinance, 2026):** The official Gazette PDF
  (`administrator8a882d3e0bebbcdf5634c63465ae91b3-e38c5c5bf25a.pdf`, 39 pages) embeds native text
  only on page 1 (title, Ordinance No. IV of 2026, preamble) and page 39 (promulgation signatures);
  pages 2–38 are raster scans without an embedded text layer. Its `StatutoryText` blocks anchor
  verbatim to the native-text pages (pp. 1 and 39), while every substantive body clause (ss. 4–6,
  12, 14–15, 19–20, 46, 49, 54, and the Schedule table) was visually verified directly from rendered
  images of Gazette pages 9–23, 26–27, and 37–39.

**Registry** (seats · quorum rule · min quorum · tenure · casting vote · min meetings/yr):

| #  | Body | Seats | Quorum rule | Min Q | Tenure | Cast | Meet |
|----|------|-------|-------------|-------|--------|------|------|
| 1  | Allied Health Professionals Council | open | 2/3 voting | — | 4 y, uncapped | no | 4 |
| 2  | APP Corporation — Board | 11 | 6 incl. Chair | 6 | pleasure / rules | yes | 3 |
| 3  | CIRC — Board of Directors | 11–15 | strict majority | 6 | 2 y, uncapped | yes | — |
| 4  | DHA Islamabad — Governing Body | 7 | strict majority | 4 | ex officio | no | 1 |
| 5  | DIPRAP — Authority | open | 2/3 incl. Chair | — | regulations (Chair 3+2 y) | yes | — |
| 6  | ERRA — Council | ≥ 15 | rules | — | ex officio / nominated | yes | 4 |
| 7  | EPZA — Board | ≤ 9 | rules | — | 3 y (at pleasure) | no | — |
| 8  | FBISE — Board | open | regulations | — | 3 y, uncapped | no | — |
| 9  | Federal Board of Revenue — Board | ≥ 7 | rules | — | govt-determined | no | 6 |
| 10 | FGEHA — Executive Board | 11 | strict majority | 6 | ex officio | yes | — |
| 11 | FPSC — Commission | open | rules | — | 3 y × 1 life, retire 65 *(ord.; Judge proviso)* | no | — |
| 12 | Gwadar Port Authority — Board | 11 | 5 incl. Chair | 5 | 3 y × 2 *(PM discretion)* | no | 4 |
| 13 | Heavy Industries Taxila Board *(1997 Act base; see DIPRAP s. 20)* | 6 *(base)* | 3 *(base)* | 3 | 4 y, uncapped | yes | — |
| 14 | Higher Education Commission | open (18 vs 21) | 9 | 9 | 4 y × 2 life | yes | 2 |
| 15 | Indus River System Authority | 7 (5 voting) | 3 voting incl. Chair | 3 | 3 y, uncapped | yes *(Accord)* | 12 |
| 16 | IBCC — Board of Governors | open | 1/3 (ceil express) | — | 3 y × 2 | no | 1 |
| 17 | Investment Corp. of Pakistan — Board | 11 or 13 | 3 | 3 | 3 y, uncapped + holdover | yes | — |
| 18 | Korangi Fisheries Harbour Authority — Board | 7–11 | regulations | — | 3 y × 2 *(FG discretion)* | no | — |
| 19 | Law and Justice Commission of Pakistan | open | rules | — | 3 y × 2 | no | — |
| 20 | NAFSA — Board of Governors | 20 (19 voting) | strict maj. incl. Chair + MNFSR | 11 | 3 y × 2 consec. | no | 4 |
| 21 | National AML/CFT Authority | open | 1/2 | — | 3 y × 2 (Chair) | no (barred) | 2 |
| 22 | National Book Foundation — BoG | open | rules | — | 3 y, uncapped | no | — |
| 23 | National Civic Education Commission — BoG | open | 1/3 | — | 3 y, uncapped | yes | 4 |
| 24 | National Command Authority | 9 | rules | — | ex officio | no | — |

All theorems in this module are kernel-checked with zero axioms. -/

namespace Statutes.StatutoryBoardsB

/-! ### Primary-source PDF paths -/

private def ahpcPdf : String :=
  "pdfs/administrator85ca72c783ea32f5ab4b113a704d9662-5403a281fd60.pdf"

private def appcPdf : String :=
  "pdfs/administrator35f3c3a56df57b710eb5d1105cd833e4-101cfd5faab2.pdf"

private def circPdf : String :=
  "pdfs/administratorbdccd7d3e7e218ad92ac90d69dee703a-b2819704a4c5.pdf"

private def dhaiPdf : String :=
  "pdfs/administrator9c9e9721a3e79a2ba8d267c20dfdc0ec-834f8b2f2332.pdf"

private def diprapPdf : String :=
  "pdfs/administrator8a882d3e0bebbcdf5634c63465ae91b3-e38c5c5bf25a.pdf"

private def erraPdf : String :=
  "pdfs/administrator3c531ab67cce9c49cd840d365211bf28-037e1825d85a.pdf"

private def epzaPdf : String :=
  "pdfs/administrator8785fc23097fe350194e9e0ade5b970c-93facb548581.pdf"

private def fbisePdf : String :=
  "pdfs/administrator656ccf5dfe07a77b31ee5d2e1f2739f0-0a324535077e.pdf"

private def fbrPdf : String :=
  "pdfs/administratorf83e5737858923824793b623218c94ed-7c9952b9a424.pdf"

private def fgehaPdf : String :=
  "pdfs/administratord820ccc25bc041e6b29b3acf47cda52a-d2827d6cbc34.pdf"

private def fpscPdf : String :=
  "pdfs/administratorc601a6b9cded92f2ea7f770810282c2f-aa66f5f63295.pdf"

private def gpaPdf : String :=
  "pdfs/administratora054b6e4c0c801758ad7da94cac1a86a-9f2e1b115e89.pdf"

private def hitPdf : String :=
  "pdfs/administrator15ffb8f5901e6cdcb5aadf84cf2f1bc3-fcd4c8b5d9cb.pdf"

private def hecPdf : String :=
  "pdfs/administratora507e19d845bee722dd5e03f71d64817-edd2300b1a72.pdf"

private def irsaPdf : String :=
  "pdfs/administratorddefa532cd235246ebbdb8439d847510-b7e2b03221fe.pdf"

private def ibccPdf : String :=
  "pdfs/administrator481f773a82dc533e60d3ddee1767ff85-fcd271052d8e.pdf"

private def icpPdf : String :=
  "pdfs/administratorb707db1d2210df3a0e929c5463715dce-bef85550aea7.pdf"

private def kofhaPdf : String :=
  "pdfs/administrator0996fad25a7b29006833282d1ee171a0-77c4f3a25ea1.pdf"

private def ljcpPdf : String :=
  "pdfs/administratorbd873be667c86d4d586f078482a88662-91d54d3a5429.pdf"

private def nafsaPdf : String :=
  "pdfs/administratord7b32f7b43779d6d91b5de92f83669e6-a5ea83481364.pdf"

private def namlcftaPdf : String :=
  "pdfs/administrator9a62076c9f295ed8dadf6fcef69f0f0e-fcd6d4e826e6.pdf"

private def nbfPdf : String :=
  "pdfs/administrator67c2ad375b8297f6fd5c41dda169c595-a9fadee7b179.pdf"

private def ncecPdf : String :=
  "pdfs/administrator2b83805f6d56b8704b397ce21ef60601-7123f2391a18.pdf"

private def ncaPdf : String :=
  "pdfs/administrator889a399b4903ede69c297ecf86a4661a-3a71d86c7f9a.pdf"

/-! ## 0. Zero-axiom `Bool` and `Nat` helpers -/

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

private theorem band_false_right (a : Bool) : (a && false) = false := by
  cases a <;> rfl

private theorem chair_clause_true (rc : Bool) : (!rc || true) = true := by
  cases rc <;> rfl

private theorem z_sub_eq_zero_of_le : ∀ (b a : Nat), a ≤ b → a - b = 0
  | 0, a, h => by
    have h0 : a = 0 := Nat.eq_zero_of_le_zero h
    rw [h0]
  | b + 1, 0, _ => by
    rw [Nat.sub_succ, z_sub_eq_zero_of_le b 0 (Nat.zero_le b)]; rfl
  | b + 1, a + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact z_sub_eq_zero_of_le b a (Nat.le_of_succ_le_succ h)

private theorem z_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact Nat.add_le_add_right h c

/-! ## 1. Governance types -/

/-- How an Act or Ordinance specifies the meeting quorum of a governing body. `requiresChair`
records whether the statute makes the presence of the Chair (or designated office-holder/nominee)
a mandatory element of the quorum. -/
inductive QuorumRule where
  /-- A stated minimum number of members. -/
  | fixedCount (minMembers : Nat) (requiresChair : Bool)
  /-- `num/den` of the relevant membership; `roundUp := true` takes the least whole number of
  members not less than `seats * num / den` (ceiling division). -/
  | fraction (num den : Nat) (roundUp : Bool) (requiresChair : Bool)
  /-- Strictly more than half of the total membership (`seats / 2 + 1`). -/
  | strictMajority (requiresChair : Bool)
  /-- The Act fixes no quorum and delegates it to rules, regulations, or internal procedure. -/
  | delegatedToRules
  deriving Repr, DecidableEq

/-- Statutory tenure rule for appointed (non-ex-officio) members.
* `isCeiling := true` marks wording of the form `"not exceeding N years"`.
* `maxTerms` caps the number of permitted terms (`some 1` = non-renewable, `some 2` = renewable
  once / two consecutive terms, `none` = no statutory term cap).
* `isLifetimeCap := true` marks an absolute lifetime limit (e.g., FPSC `"shall not be eligible for
  re-appointment"` or HEC `"In no case ... for more than one similar term"`), so `maxServiceYears`
  gives **maximum lifetime service**. When `isLifetimeCap := false` and `maxTerms = some k`, the cap
  governs **continuous/consecutive service** across one unbroken run (e.g., NAFSA s. 4(4) bars
  `"more than two consecutive term"` without barring two terms, a break, and further service).
* `retirementAge` records a statutory upper age limit at which office terminates (for ordinary
  members where a statute also provides a separate proviso track, such as retired superior judges
  under FPSC s. 4(1)). -/
structure TenureRule where
  termYears : Nat
  isCeiling : Bool
  maxTerms : Option Nat
  isLifetimeCap : Bool
  retirementAge : Option Nat
  deriving Repr, DecidableEq

/-- One governing organ of a federal statutory authority, commission, council, or corporation.
`hasCastingVote` is a **body-level existence flag** recording whether the enabling statute confers
a casting vote at all — NOT a uniform claim that every presiding substitute exercises it or that it
applies to every agenda class (see FGEHA s. 5(3)–(4), NCEC s. 6(1)–(2), and IRSA s. 8(2)). -/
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

/-! ## 2. Quorum arithmetic and general theorems -/

/-- Number of members corresponding to `num/den` of `seats`, rounded up (ceiling) or down (floor). -/
def fractionCount (num den : Nat) (roundUp : Bool) (seats : Nat) : Nat :=
  match roundUp with
  | true => (seats * num + (den - 1)) / den
  | false => seats * num / den

/-- Whether the quorum rule requires the Chair (or named presiding office-holder) to be present. -/
def QuorumRule.requiresChair : QuorumRule → Bool
  | .fixedCount _ rc => rc
  | .fraction _ _ _ rc => rc
  | .strictMajority rc => rc
  | .delegatedToRules => false

/-- Minimum number of members constituting a quorum for a body of `seats` members. Returns `none`
for delegated quorums or malformed parameters (`m = 0`, `num = 0`, `den = 0`, or `seats = 0` for
size-dependent fractional and strict-majority rules). -/
def QuorumRule.countAt : QuorumRule → Nat → Option Nat
  | .fixedCount m _, _ =>
    match decide (0 < m) with
    | true => some m
    | false => none
  | .fraction num den roundUp _, seats =>
    match decide (0 < seats) && decide (0 < num) && decide (0 < den) with
    | true => some (fractionCount num den roundUp seats)
    | false => none
  | .strictMajority _, seats =>
    match decide (0 < seats) with
    | true => some (seats / 2 + 1)
    | false => none
  | .delegatedToRules, _ => none

/-- Generic division-free head-count and Chair-presence quorum gate: do `present` members out of
`seats`, with or without the Chair, satisfy the generic `QuorumRule`? Rejects malformed inputs
(`seats = 0`, `seats < present`, `m = 0`, `num = 0`, `den = 0`).

**Scope note:** `metBy` captures ONLY the generic head-count and Chair-presence gate. Statutes that
impose additional named-representative or voting-eligibility requirements beyond headcount + Chair
presence are modeled by dedicated predicates (see `nafsaQuorumMet` for NAFSA s. 7(3)'s mandatory
MNFSR representative and `irsaQuorumMet` for IRSA s. 7(2)'s voting-member-only requirement). -/
def QuorumRule.metBy (q : QuorumRule) (seats present : Nat) (chairPresent : Bool) : Bool :=
  decide (0 < seats) && decide (present ≤ seats) &&
    match q with
    | .fixedCount m rc =>
      decide (0 < m) && decide (m ≤ present) && (!rc || chairPresent)
    | .fraction num den true rc =>
      decide (0 < den) && decide (0 < num) && decide (seats * num ≤ present * den) &&
        (!rc || chairPresent)
    | .fraction num den false rc =>
      decide (0 < den) && decide (0 < num) && decide (seats * num < (present + 1) * den) &&
        (!rc || chairPresent)
    | .strictMajority rc =>
      decide (seats < 2 * present) && (!rc || chairPresent)
    | .delegatedToRules => false

/-- Well-formedness of a non-delegated quorum rule at a non-empty body size `seats`. -/
def QuorumRule.wellFormedAt (q : QuorumRule) (seats : Nat) : Prop :=
  match q with
  | .fixedCount m _ => 0 < m ∧ m ≤ seats
  | .fraction num den _ _ => 0 < seats ∧ 0 < den ∧ 0 < num ∧ num ≤ den
  | .strictMajority _ => 0 < seats
  | .delegatedToRules => False

/-- Constructive Boolean version of `QuorumRule.wellFormedAt` for kernel-checked invariant checks. -/
def QuorumRule.wellFormedBool (q : QuorumRule) (seats : Nat) : Bool :=
  match q with
  | .fixedCount m _ => decide (0 < m) && decide (m ≤ seats)
  | .fraction num den _ _ =>
    decide (0 < seats) && decide (0 < den) && decide (0 < num) && decide (num ≤ den)
  | .strictMajority _ => decide (0 < seats)
  | .delegatedToRules => false

/-- Minimum statutory quorum computable directly from the Act. A fixed-count quorum is independent
of seat count; a size-dependent rule is evaluated at `minSeats` whenever the Act fixes a lower seat
bound (which equals the exact strength when `minSeats = maxSeats`). -/
def minQuorum (b : StatutoryBoard) : Option Nat :=
  match b.quorum with
  | .fixedCount _ _ => b.quorum.countAt 0
  | q =>
    match b.minSeats with
    | some lo => q.countAt lo
    | none => none

/-- Maximum statutory quorum computable directly from the Act, evaluated at `maxSeats` for
size-dependent rules. -/
def maxQuorum (b : StatutoryBoard) : Option Nat :=
  match b.quorum with
  | .fixedCount _ _ => b.quorum.countAt 0
  | q =>
    match b.maxSeats with
    | some hi => q.countAt hi
    | none => none

/-- An empty body (`seats = 0`) is always rejected by `metBy`. -/
theorem metBy_rejects_zero_seats (q : QuorumRule) (present : Nat) (chair : Bool) :
    q.metBy 0 present chair = false := by
  unfold QuorumRule.metBy
  rfl

/-- Attendance exceeding the body's seats is always rejected by `metBy`. -/
theorem metBy_rejects_excess_attendance (q : QuorumRule) (seats present : Nat) (chair : Bool)
    (h : seats < present) : q.metBy seats present chair = false := by
  unfold QuorumRule.metBy
  rw [decide_eq_false (Nat.not_le_of_gt h), band_false_right]
  rfl

/-- A malformed fractional quorum with denominator zero is always rejected by `metBy`. -/
theorem metBy_rejects_zero_denominator (num : Nat) (ru rc : Bool) (seats present : Nat)
    (chair : Bool) : (QuorumRule.fraction num 0 ru rc).metBy seats present chair = false := by
  unfold QuorumRule.metBy
  cases ru <;> exact band_false_right (decide (0 < seats) && decide (present ≤ seats))

/-- A malformed fractional quorum with numerator zero returns `none` from `countAt`. -/
theorem countAt_rejects_zero_num (den : Nat) (ru rc : Bool) (seats : Nat) :
    (QuorumRule.fraction 0 den ru rc).countAt seats = none := by
  unfold QuorumRule.countAt
  change (match (decide (0 < seats) && false) && decide (0 < den) with
    | true => some (fractionCount 0 den ru seats) | false => none) = none
  rw [band_false_right]
  rfl

/-- A malformed fractional quorum with denominator zero returns `none` from `countAt`. -/
theorem countAt_rejects_zero_den (num : Nat) (ru rc : Bool) (seats : Nat) :
    (QuorumRule.fraction num 0 ru rc).countAt seats = none := by
  unfold QuorumRule.countAt
  change (match (decide (0 < seats) && decide (0 < num)) && false with
    | true => some (fractionCount num 0 ru seats) | false => none) = none
  rw [band_false_right]

/-- Adding more attending members (within the body's seat count) never breaks a quorum. -/
theorem metBy_mono (q : QuorumRule) (seats p p' : Nat) (chair : Bool)
    (hp : p ≤ p') (hbound : p' ≤ seats) (h : q.metBy seats p chair = true) :
    q.metBy seats p' chair = true := by
  unfold QuorumRule.metBy at h ⊢
  have hspos := band_left (band_left h)
  have hbody := band_right h
  refine band_intro (band_intro hspos (decide_eq_true hbound)) ?_
  cases q with
  | fixedCount m rc =>
    have h1 := band_left hbody
    have hrc := band_right hbody
    have hmpos := band_left h1
    have hmp := of_decide_eq_true (band_right h1)
    exact band_intro (band_intro hmpos (decide_eq_true (Nat.le_trans hmp hp))) hrc
  | fraction num den ru rc =>
    cases ru with
    | true =>
      have h1 := band_left hbody
      have hrc := band_right hbody
      have h2 := band_left h1
      have hle := of_decide_eq_true (band_right h1)
      exact band_intro
        (band_intro h2 (decide_eq_true (Nat.le_trans hle (Nat.mul_le_mul_right den hp)))) hrc
    | false =>
      have h1 := band_left hbody
      have hrc := band_right hbody
      have h2 := band_left h1
      have hlt := of_decide_eq_true (band_right h1)
      exact band_intro
        (band_intro h2 (decide_eq_true
          (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_right den (Nat.succ_le_succ hp))))) hrc
  | strictMajority rc =>
    have hlt := of_decide_eq_true (band_left hbody)
    have hrc := band_right hbody
    exact band_intro
      (decide_eq_true (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 hp))) hrc
  | delegatedToRules => exact Bool.noConfusion hbody

/-- Having the Chair attend never breaks a quorum that was already met without the Chair. -/
theorem metBy_chair_mono (q : QuorumRule) (seats p : Nat)
    (h : q.metBy seats p false = true) : q.metBy seats p true = true := by
  unfold QuorumRule.metBy at h ⊢
  refine band_intro (band_left h) ?_
  have hbody := band_right h
  cases q with
  | fixedCount m rc =>
    exact band_intro (band_left hbody) (chair_clause_true rc)
  | fraction num den ru rc =>
    cases ru with
    | true => exact band_intro (band_left hbody) (chair_clause_true rc)
    | false => exact band_intro (band_left hbody) (chair_clause_true rc)
  | strictMajority rc =>
    exact band_intro (band_left hbody) (chair_clause_true rc)
  | delegatedToRules => exact Bool.noConfusion hbody

/-- Whenever a rule requires the Chair, absence of the Chair prevents a quorum regardless of
headcount. -/
theorem metBy_requiresChair_rejects_no_chair (q : QuorumRule) (seats p : Nat)
    (hrc : q.requiresChair = true) : q.metBy seats p false = false := by
  unfold QuorumRule.metBy
  cases q with
  | fixedCount m rc =>
    have e : rc = true := hrc
    rw [e]
    change ((decide (0 < seats) && decide (p ≤ seats)) &&
      ((decide (0 < m) && decide (m ≤ p)) && false)) = false
    rw [band_false_right]
    exact band_false_right _
  | fraction num den ru rc =>
    have e : rc = true := hrc
    rw [e]
    cases ru with
    | true =>
      change ((decide (0 < seats) && decide (p ≤ seats)) &&
        ((decide (0 < den) && decide (0 < num) && decide (seats * num ≤ p * den)) && false)) = false
      rw [band_false_right]
      exact band_false_right _
    | false =>
      change ((decide (0 < seats) && decide (p ≤ seats)) &&
        ((decide (0 < den) && decide (0 < num) && decide (seats * num < (p + 1) * den)) && false)) = false
      rw [band_false_right]
      exact band_false_right _
  | strictMajority rc =>
    have e : rc = true := hrc
    rw [e]
    change ((decide (0 < seats) && decide (p ≤ seats)) && (decide (seats < 2 * p) && false)) = false
    rw [band_false_right]
    exact band_false_right _
  | delegatedToRules => exact Bool.noConfusion hrc

/-- Every well-formed quorum rule is satisfied by full attendance with the Chair present. -/
theorem full_attendance_meets_quorum (q : QuorumRule) (seats : Nat)
    (h : q.wellFormedAt seats) : q.metBy seats seats true = true := by
  unfold QuorumRule.metBy
  cases q with
  | fixedCount m rc =>
    have h' : 0 < m ∧ m ≤ seats := h
    have hs : 0 < seats := Nat.lt_of_lt_of_le h'.1 h'.2
    refine band_intro (band_intro (decide_eq_true hs) (decide_eq_true (Nat.le_refl seats))) ?_
    exact band_intro (band_intro (decide_eq_true h'.1) (decide_eq_true h'.2)) (chair_clause_true rc)
  | fraction num den ru rc =>
    have h' : 0 < seats ∧ 0 < den ∧ 0 < num ∧ num ≤ den := h
    have hle : seats * num ≤ seats * den := Nat.mul_le_mul_left seats h'.2.2.2
    refine band_intro (band_intro (decide_eq_true h'.1) (decide_eq_true (Nat.le_refl seats))) ?_
    cases ru with
    | true =>
      exact band_intro
        (band_intro (band_intro (decide_eq_true h'.2.1) (decide_eq_true h'.2.2.1))
          (decide_eq_true hle))
        (chair_clause_true rc)
    | false =>
      have hlt : seats * den < (seats + 1) * den := by
        rw [z_add_mul, Nat.one_mul]
        exact Nat.lt_add_of_pos_right h'.2.1
      exact band_intro
        (band_intro (band_intro (decide_eq_true h'.2.1) (decide_eq_true h'.2.2.1))
          (decide_eq_true (Nat.lt_of_le_of_lt hle hlt)))
        (chair_clause_true rc)
  | strictMajority rc =>
    have h' : 0 < seats := h
    have hlt : seats < 2 * seats := by
      rw [Nat.two_mul]
      exact Nat.lt_add_of_pos_right h'
    refine band_intro (band_intro (decide_eq_true h') (decide_eq_true (Nat.le_refl seats))) ?_
    exact band_intro (decide_eq_true hlt) (chair_clause_true rc)
  | delegatedToRules => exact False.elim h

/-- Any attendance satisfying a strict-majority quorum also satisfies a ceiling-rounded one-half
quorum. -/
theorem strictMajority_meets_half (rc : Bool) (seats p : Nat) (chair : Bool)
    (h : (QuorumRule.strictMajority rc).metBy seats p chair = true) :
    (QuorumRule.fraction 1 2 true rc).metBy seats p chair = true := by
  unfold QuorumRule.metBy at h ⊢
  refine band_intro (band_left h) ?_
  have hbody := band_right h
  have hlt : seats < 2 * p := of_decide_eq_true (band_left hbody)
  have hle : seats * 1 ≤ p * 2 := by
    rw [Nat.mul_one, Nat.mul_comm p 2]
    exact Nat.le_of_lt hlt
  exact band_intro
    (band_intro (band_intro (decide_eq_true (Nat.zero_lt_succ 1))
      (decide_eq_true (Nat.zero_lt_succ 0))) (decide_eq_true hle))
    (band_right hbody)

/-- Increasing the size of a governing body never lowers its computed quorum. -/
theorem countAt_mono (q : QuorumRule) (n n' a b : Nat) (hn : n ≤ n')
    (ha : q.countAt n = some a) (hb : q.countAt n' = some b) : a ≤ b := by
  cases q with
  | fixedCount m rc =>
    change (match decide (0 < m) with | true => some m | false => none) = some a at ha
    change (match decide (0 < m) with | true => some m | false => none) = some b at hb
    cases hm : decide (0 < m) with
    | false => rw [hm] at ha; exact Option.noConfusion ha
    | true =>
      rw [hm] at ha hb
      have ea : m = a := Option.some.inj ha
      have eb : m = b := Option.some.inj hb
      rw [← ea, ← eb]
      exact Nat.le_refl m
  | fraction num den ru rc =>
    change (match decide (0 < n) && decide (0 < num) && decide (0 < den) with
      | true => some (fractionCount num den ru n) | false => none) = some a at ha
    change (match decide (0 < n') && decide (0 < num) && decide (0 < den) with
      | true => some (fractionCount num den ru n') | false => none) = some b at hb
    cases hok : (decide (0 < n) && decide (0 < num) && decide (0 < den)) with
    | false => rw [hok] at ha; exact Option.noConfusion ha
    | true =>
      have h12 := band_left hok
      have hden := band_right hok
      have hnpos : 0 < n := of_decide_eq_true (band_left h12)
      have hnum := band_right h12
      have hn'pos : 0 < n' := Nat.lt_of_lt_of_le hnpos hn
      have hok' : (decide (0 < n') && decide (0 < num) && decide (0 < den)) = true :=
        band_intro (band_intro (decide_eq_true hn'pos) hnum) hden
      rw [hok] at ha
      rw [hok'] at hb
      cases ru with
      | true =>
        have ea : (n * num + (den - 1)) / den = a := Option.some.inj ha
        have eb : (n' * num + (den - 1)) / den = b := Option.some.inj hb
        rw [← ea, ← eb]
        exact z_div_le_div_right den
          (Nat.add_le_add_right (Nat.mul_le_mul_right num hn) (den - 1))
      | false =>
        have ea : n * num / den = a := Option.some.inj ha
        have eb : n' * num / den = b := Option.some.inj hb
        rw [← ea, ← eb]
        exact z_div_le_div_right den (Nat.mul_le_mul_right num hn)
  | strictMajority rc =>
    change (match decide (0 < n) with | true => some (n / 2 + 1) | false => none) = some a at ha
    change (match decide (0 < n') with | true => some (n' / 2 + 1) | false => none) = some b at hb
    cases hs : decide (0 < n) with
    | false => rw [hs] at ha; exact Option.noConfusion ha
    | true =>
      have hn'pos : 0 < n' := Nat.lt_of_lt_of_le (of_decide_eq_true hs) hn
      rw [hs] at ha
      rw [decide_eq_true hn'pos] at hb
      have ea : n / 2 + 1 = a := Option.some.inj ha
      have eb : n' / 2 + 1 = b := Option.some.inj hb
      rw [← ea, ← eb]
      exact Nat.succ_le_succ (z_div_le_div_right 2 hn)
  | delegatedToRules => exact Option.noConfusion ha

/-! ## 3. Tenure arithmetic and general theorems -/

/-- Longest statutory service permitted under a capped tenure rule (`termYears * maxTerms`), or
`none` when the Act sets no cap on re-appointment.

**Lifetime vs. continuous/consecutive service:**
* When `t.isLifetimeCap = true` (FPSC, HEC), `maxServiceYears t` is the appointee's **maximum
  lifetime service** across all appointments.
* When `t.isLifetimeCap = false` (e.g., NAFSA s. 4(4), GPA s. 6(4)–(5), KoFHA s. 6(2)–(3), IBCC
  s. 8(1), LJCP s. 3(3), NAMLCFTA s. 7(1)), `maxServiceYears t` is the **maximum continuous /
  consecutive service** in a single unbroken run under the statutory default terms (for instance,
  NAFSA s. 4(4) bars `"more than two consecutive term"` and does NOT bar `3 + 3` years, a break in
  service, and a subsequent `3 + 3` cycle; GPA and KoFHA further permit executive variation of the
  initial term or a shorter renewal term). -/
def maxServiceYears (t : TenureRule) : Option Nat :=
  match t.maxTerms with
  | some k => some (t.termYears * k)
  | none => none

/-- Effective maximum service available to an appointee starting at `startAge`, bounded by both
any term cap (`maxServiceYears`, representing lifetime service when `isLifetimeCap = true` and
continuous/consecutive service when `isLifetimeCap = false`) and any mandatory retirement age (for
ordinary appointees where a statute also provides a separate proviso track, such as retired
superior judges under FPSC s. 4(1)). Returns `none` when neither limit applies. -/
def effectiveServiceYears (t : TenureRule) (startAge : Nat) : Option Nat :=
  match maxServiceYears t, t.retirementAge with
  | some m, some r => some (min m (r - startAge))
  | some m, none => some m
  | none, some r => some (r - startAge)
  | none, none => none

/-- A retirement age can only curtail service; it never extends service past the term cap. -/
theorem effective_le_max (t : TenureRule) (startAge m e : Nat)
    (hm : maxServiceYears t = some m) (he : effectiveServiceYears t startAge = some e) :
    e ≤ m := by
  unfold effectiveServiceYears at he
  rw [hm] at he
  cases hr : t.retirementAge with
  | none =>
    rw [hr] at he
    have e1 : m = e := Option.some.inj he
    rw [← e1]
    exact Nat.le_refl m
  | some r =>
    rw [hr] at he
    have e1 : min m (r - startAge) = e := Option.some.inj he
    rw [← e1]
    exact z_min_le_left m (r - startAge)

/-- Nobody first appointed at or below the mandatory retirement age serves past that age. -/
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
    rw [← e1, hsum]
    exact Nat.le_refl r
  | some m =>
    rw [hm] at he
    have e1 : min m (r - startAge) = e := Option.some.inj he
    rw [← e1]
    have hle : startAge + min m (r - startAge) ≤ startAge + (r - startAge) :=
      z_add_le_add_left (z_min_le_right m (r - startAge)) startAge
    rw [hsum] at hle
    exact hle

/-- A person appointed at or beyond the mandatory retirement age has zero service remaining. -/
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

/-! ## 4. The 24-body governance registry (Part B)

Each entry is preceded directly by verbatim `StatutoryText` citations from its primary-source PDF
(for Entry 5, DIPRAP Ordinance, 2026, the two `StatutoryText` blocks anchor to native-text Gazette
pages 1 and 39, while substantive body clauses on raster-scanned pages 2–38 were visually verified
from rendered Gazette images). -/

/-! ### 4.1 Allied Health Professionals Council Act, 2022 -/

def ahpcExOfficioDefText : StatutoryText :=
  { act := "Allied Health Professionals Council Act, 2022"
    citation := "Section 2(1)(k)"
    pdfFile := ahpcPdf
    pdfPage := 5
    verbatim := "(k) “Ex-officio member” means members of the Council nominated under clauses (a) and (b) of sub-section 3 of section 3 of this Act and who shall not have the right to vote or hold any elected position in the Council;" }

def ahpcCompositionText : StatutoryText :=
  { act := "Allied Health Professionals Council Act, 2022"
    citation := "Section 3(3)"
    pdfFile := ahpcPdf
    pdfPage := 6
    verbatim := "(3) The Council shall consist of the following members, namely:- (a) Director General Health, of the Federal and Provincial Governments (Ex-officio member); (b) a Representative of the Medical Corps of the Armed Forces to be nominated by the Surgeon General; (c) one health professional to be nominated by each province, GB and AJK Government from the categories at Schedule-I from a public or private sector university or affiliated college/ institute in the province; (d) One health professional to be nominated by the Federal Government from the categories at Schedule-I from a public or private sector university or affiliated college in Islamabad Capital Territory; (e) three members of civil society from amongst nationally recognized philanthropists or persons of known repute, a legal professional and a chartered accountant nominated by the Prime Minister of Pakistan; and (f) upon the constitution of the advisory committees, the chairman of each advisory committee shall be a co-opted member of the Council subject having voting rights on issues of their discipline brought before the Council." }

def ahpcTenureAndMeetingsText : StatutoryText :=
  { act := "Allied Health Professionals Council Act, 2022"
    citation := "Sections 6(2), 7(1)"
    pdfFile := ahpcPdf
    pdfPage := 8
    verbatim := "(2) Subject to provisions of this section, a member, other than an ex-officio member, shall hold office for a term of four years from the date of notification of such member after nomination by the nominating authority. | 7. Meeting of the Council.- (1) The Council shall, for the purpose of transacting its business, meet at least once in every quarter at such time and place as the President of the Council may determine or on rotation basis in each Province and ICI." }

def ahpcQuorumText : StatutoryText :=
  { act := "Allied Health Professionals Council Act, 2022"
    citation := "Section 7(4)"
    pdfFile := ahpcPdf
    pdfPage := 9
    verbatim := "(4) The quorum of the meeting shall be two-third voting members for meeting of the Council and all decisions of the Council shall be made by a majority of the members present and voting. Only members present at the time of meeting shall vote and no proxy vote shall be admissible." }

/-- Allied Health Professionals Council (Act IX of 2022): seat count is open because s. 3(3)(a) and
(c) refer to Provincial Governments without fixing a number and s. 3(3)(f) co-opts the chairman of
each discipline-specific advisory committee (25 initial disciplines in Schedule-I plus any further
recognized disciplines). Ex-officio members under s. 3(3)(a)–(b) have no voting rights (s. 2(1)(k)).
**Agenda-dependent voting denominator (s. 3(3)(f), s. 7(4)):** Co-opted advisory committee chairs
hold voting rights *only* `"on issues of their discipline brought before the Council"`, so the
voting-eligible membership — and thus the two-thirds voting-member quorum under s. 7(4) — can vary
from one agenda item to another (e.g., on an unrelated item with 10 core voting members, 7 satisfies
2/3; on a discipline-specific item bringing a co-opted chair's vote into play, voting-eligible
membership rises to 11 and 7 fails because `⌈2/3 × 11⌉ = 8`). The Act is silent on rounding, so
ceiling division (`roundUp := true`) follows by plain reading. Appointed members serve 4-year terms
with no statutory re-appointment cap (s. 6(2)); quarterly meetings (s. 7(1), with Gazette typo
`"ICI"` for ICT); no casting vote; annual report due within 90 days of financial year end (s. 34(1)).
Note also a drafting anomaly in s. 5(1) referencing a non-existent clause `(g)` of s. 3(3). -/
def ahpcCouncil : StatutoryBoard :=
  { name := "Allied Health Professionals Council"
    act := "Allied Health Professionals Council Act, 2022"
    bodyName := "Council"
    minSeats := none
    maxSeats := none
    quorum := .fraction 2 3 true false
    tenure := some { termYears := 4, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 4 }

/-! ### 4.2 Associated Press of Pakistan Corporation Ordinance, 2002 -/

def appcPrescribedDefText : StatutoryText :=
  { act := "Associated Press of Pakistan Corporation Ordinance, 2002"
    citation := "Section 2(h)"
    pdfFile := appcPdf
    pdfPage := 4
    verbatim := "(h) “prescribed” means prescribed by rules or regulations made under this Ordinance;" }

def appcCompositionText : StatutoryText :=
  { act := "Associated Press of Pakistan Corporation Ordinance, 2002"
    citation := "Sections 7(1), 8(1)-(2)"
    pdfFile := appcPdf
    pdfPage := 6
    verbatim := "7. Constitution of the Board.___(1) The Board shall consist of eleven members including the Chairman, consisting of___ (a) Secretary, Ministry of Information and Media Development. Chairman (b) Managing Director, Associated Press of Pakistan Corporation Member ex-officio (c) Managing Director, P.T. V. Corporation Member ex-officio (d) Director General, Pakistan Broadcasting Corporation Member ex-officio (e) Principal Information Officer, Press Information Department, Government of Pakistan. Member ex-officio (f) the President, Council of Pakistan Newspaper’s Editors (CPNE). Member ex-officio (g) the Financial Adviser, Ministry of Information and Media Development. Member ex-officio (h) the Chairman, Department of Mass Communication, University of Punjab, Lahore. Member ex-officio (i) the Chairman, Department of Mass Communication, Karachi University, Karachi; and Member ex-officio (j) two renowned media persons from private sector to be nominated by the Prime Minister. Members | 8. Terms of office of the Chairman and members.___(1)Save as otherwise provided a member shall hold office during the pleasure of the President. (2) An ex-officio member shall hold office as member till such time he holds the office by virtue of which he is a member and upon his transfer therefrom or retirement, resignation or removal from office, the person appointed in such member’s place shall be the member." }

def appcMeetingsText : StatutoryText :=
  { act := "Associated Press of Pakistan Corporation Ordinance, 2002"
    citation := "Section 9(1)-(3), (5)"
    pdfFile := appcPdf
    pdfPage := 7
    verbatim := "9. Meeting of the Board.___(1) The Board shall meet at such time and such place as the Chairman may decide: Provided that not less than three meetings of the Board shall be held in a year including one mandatory meeting to be held in the month of December each year. (2) To constitute a quorum at the meeting of the Board not less than six members including the Chairman shall be present. (3) The Chairman and in his absence, any member so authorized by him, shall preside at the meeting of the Board. | (5) All questions at the meeting of the Board shall be decided by a majority vote and in case of equality of votes the person presiding shall have a casting vote." }

/-- Associated Press of Pakistan Corporation Board (Ord. LXXX of 2002, as amended by Act XXV of
2026): exact 11 seats (1 Chairman + 8 ex-officio + 2 private-sector media nominees, s. 7(1)); quorum
is at least 6 members *including the Chairman* (s. 9(2); note the drafting tension with s. 9(3),
which authorizes a Chairman-designated alternate member to preside in the Chairman's absence).
Subject to `"Save as otherwise provided"`, members hold office during the pleasure of the President
(s. 8(1)), ex-officio members hold office strictly while holding their underlying qualifying office
with automatic successor replacement (s. 8(2)), and private-sector terms are delegated to
`"prescribed"` rules **or regulations** (s. 2(h), s. 8(4) — note the 2026 amendment drafting typo
`"as the as may be prescribed may determine"`), so `tenure := none`. The person presiding has a
casting vote (s. 9(5)); at least 3 meetings a year including a mandatory December meeting (s. 9(1)
proviso); annual audit report submitted within 6 months of financial year close (s. 16(3)). -/
def appcBoard : StatutoryBoard :=
  { name := "Associated Press of Pakistan Corporation"
    act := "Associated Press of Pakistan Corporation Ordinance, 2002"
    bodyName := "Board"
    minSeats := some 11
    maxSeats := some 11
    quorum := .fixedCount 6 true
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := some 3 }

/-! ### 4.3 Corporate and Industrial Restructuring Corporation Ordinance, 2000 -/

def circExOfficioText : StatutoryText :=
  { act := "Corporate and Industrial Restructuring Corporation Ordinance, 2000"
    citation := "Section 6(1)(a)-(f)"
    pdfFile := circPdf
    pdfPage := 7
    verbatim := "6. Composition of the Board.-(1) The Board shall consist of the following directors, namely:- (a) the Minister for Finance, Government of Pakistan; (b) the Minister of Commerce, Government of Pakistan; (bb) the Minister of Industries, Government of Pakistan; (c) the Governor, State Bank of Pakistan; (d) the Chairman, Privatization Commission of Pakistan; (e) the Finance Secretary, Ministry of Finance; (f) the Chief Executive as defined in clause (f) section 2; and" }

def circPrivateAndTermText : StatutoryText :=
  { act := "Corporate and Industrial Restructuring Corporation Ordinance, 2000"
    citation := "Section 6(1)(g), (2)-(3), (5)-(6)"
    pdfFile := circPdf
    pdfPage := 8
    verbatim := "(g) a minimum of four and a maximum of eight persons of repute from the private sector and as far as possible from each Province, one of whom shall be from the banking sector. (2) The directors referred to in clauses (a) to (f) of sub-section (1) shall be ex officio directors. (3) The directors under clause (g) of sub-section (1) shall be appointed by the Federal Government, who shall hold office for a term of two years and shall be eligible for re-appointment for additional terms of two years each. | (5) No director shall have any direct or indirect financial interest in, or have business connection with any obligor or financial institution whose non-performing assets are the subject of this Ordinance. | (6) The directors shall not, for two years after the expiry of their term of office, enter into the employment of or accept any advisory or consultancy relationship with any obligor or financial institution whose non-performing assets are the subject of this Ordinance." }

def circMeetingsText : StatutoryText :=
  { act := "Corporate and Industrial Restructuring Corporation Ordinance, 2000"
    citation := "Section 14(1)-(2), (4)"
    pdfFile := circPdf
    pdfPage := 13
    verbatim := "14. Meeting of the Board and the Administration Committee.-(1) No business of the Board or of the Administration Committee shall be transacted except at a meeting at which a quorum of a majority of the directors then appointed in the case of the Board, and three members in the case of the Administration Committee, are present. (2) The meetings of the Board and of the Administration Committee shall be held at such times and at such places as the Federal Government may, by rules, prescribe. | (4) The decisions at the Board and the Administration Committee shall be taken by a majority provided that such majority includes the presiding officer as mentioned in sub-section (3)." }

def circCastingVoteText : StatutoryText :=
  { act := "Corporate and Industrial Restructuring Corporation Ordinance, 2000"
    citation := "Section 14(4)"
    pdfFile := circPdf
    pdfPage := 14
    verbatim := "the case may be, shall have one vote, and in the case of equality of votes, the presiding officer shall have a second or casting vote." }

/-- Corporate and Industrial Restructuring Corporation Board of Directors (Ord. L of 2000, as
amended by Act 3 of 2005): Act 3 of 2005 inserted clause `(bb)` (Minister of Industries), raising
ex-officio directors from 6 to 7; combined with 4–8 private-sector directors (s. 6(1)(g)), statutory
strength is 11 to 15. Quorum is a strict majority of directors then appointed (s. 14(1)); in the
Chairman's absence the Chief Executive presides (s. 14(3)), so `requiresChair := false`. Notably,
s. 14(4) gives the presiding officer both a decisive majority veto (`"provided that such majority
includes the presiding officer"`) and a casting vote. Private-sector directors (and the CE, s. 8(2))
serve 2-year uncapped renewable terms (s. 6(3)), subject to strict family-attributed conflict bars
(s. 6(5)) and a 2-year post-term cooling-off ban (s. 6(6)). Meeting cadence is delegated to rules
(s. 14(2)); annual report due within 180 days of financial year end (s. 29). -/
def circBoard : StatutoryBoard :=
  { name := "Corporate and Industrial Restructuring Corporation"
    act := "Corporate and Industrial Restructuring Corporation Ordinance, 2000"
    bodyName := "Board of Directors"
    minSeats := some 11
    maxSeats := some 15
    quorum := .strictMajority false
    tenure := some { termYears := 2, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := none }

/-- Two-year post-term cooling-off bar prohibiting former CIRC directors from employment or
consultancy with covered obligors or financial institutions (s. 6(6)). -/
def circPostTermCoolingOffYears : Nat := 2

/-! ### 4.4 Defence Housing Authority Islamabad Act, 2013 -/

def dhaiGoverningBodyText : StatutoryText :=
  { act := "Defence Housing Authority Islamabad Act, 2013"
    citation := "Section 4(1)"
    pdfFile := dhaiPdf
    pdfPage := 5
    verbatim := "4. Governing Body. - (1) The general administration, supervision and control of the affairs of the Authority shall vest in the Governing Body, which shall consist of, - (a) Secretary, Ministry of Defence; Chairman (b) Adjutant General Pakistan Army; Vice-Chairman (c) a serving or retired Major General of Pakistan Member Army to be nominated by the Chief of Army Staff: (d) Chief Commissioner, Islamabad; Member (c) Administrator; Member (f) Chairman, Capital Development Authority; and Member (g) Secretary. Member-cum-Secretary" }

def dhaiExecBoardTermText : StatutoryText :=
  { act := "Defence Housing Authority Islamabad Act, 2013"
    citation := "Section 5(2)(c)-(e), (3)"
    pdfFile := dhaiPdf
    pdfPage := 6
    verbatim := "(c) Administrator; Member (d) Secretary of the Authority to be appointed by the and Secretary President; (e) two residents of Schemes of the Authority Co-opted Members (3) The Government shall, for a period not exceeding five years at a time, appoint the co-opted members in accordance with the regulations but they shall serve during the pleasure of the Government." }

def dhaiMeetingsText : StatutoryText :=
  { act := "Defence Housing Authority Islamabad Act, 2013"
    citation := "Sections 10(1)-(4), 12"
    pdfFile := dhaiPdf
    pdfPage := 8
    verbatim := "10. Meetings. - (1) The Governing Body shall meet at least once each year on such date, time and place as may be fixed by the Chairman. (2) The Chairman and, in his absence, the most senior member of the Governing Body shall preside over meetings of the Governing Body. (3) The President and, in his absence, the most senior member of the Executive Board shall preside over meetings of the Executive Board. (4) The quorum of a meeting of the Governing Body or the Executive Board shall be a majority of the total membership. | 12. Annual report and accounts. -As soon as may be after conclusion of a financial year but before the 31st day of December, the Executive Board shall in respect of the said financial year, submit to the Governing Body a general report on its affairs including accounts, balance sheet and audit." }

/-- Defence Housing Authority Islamabad Governing Body (Act XII of 2013, as amended by Act XL of
2023): s. 4(1) vests general administration, supervision, and control in a 7-member Governing Body
(note Gazette printing typo repeating `(c)` in place of `(e)` for the Administrator). All seats are
ex-officio or COAS-nominated without a statutory term (`tenure := none`). Quorum is a strict
majority of total membership (s. 10(4), i.e., 4 of 7); no casting vote; must meet at least once a
year (s. 10(1)), receiving the Executive Board's annual report before 31 December (s. 12). The
subordinate Executive Board has 6 members (s. 5(2)), including 2 co-opted residents appointed for a
ceiling term `"not exceeding five years at a time"` serving at Government pleasure (s. 5(3)). -/
def dhaiGoverningBody : StatutoryBoard :=
  { name := "Defence Housing Authority Islamabad"
    act := "Defence Housing Authority Islamabad Act, 2013"
    bodyName := "Governing Body"
    minSeats := some 7
    maxSeats := some 7
    quorum := .strictMajority false
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := some 1 }

/-- Subordinate Executive Board membership under s. 5(2) (4 official/military + 2 co-opted
residents). -/
def dhaiExecutiveBoardSeats : Nat := 6

/-- Ceiling tenure rule for the two co-opted resident members of the DHAI Executive Board under
s. 5(3): `"for a period not exceeding five years at a time"` (`isCeiling := true`). -/
def dhaiExecutiveBoardCoOptedTenure : TenureRule :=
  { termYears := 5, isCeiling := true, maxTerms := none, isLifetimeCap := false,
    retirementAge := none }

/-! ### 4.5 Defence Industrial Production and Regulatory Authority of Pakistan Ordinance, 2026 -/

def diprapPreambleText : StatutoryText :=
  { act := "Defence Industrial Production and Regulatory Authority of Pakistan Ordinance, 2026"
    citation := "Gazette Title & Preamble (Ordinance No. IV of 2026)"
    pdfFile := diprapPdf
    pdfPage := 1
    verbatim := "ORDINANCE NO. IV OF 2026 AN ORDINANCE to provide for establishment of Defence Industrial Production and Regulatory Authority WHEREAS it is expedient to establish a Defence Industrial Production and Regulatory Authority to supervise, oversee and regulate defence industrial sector of Pakistan for making it an important segment of national development, national security, defence preparedness, technological sovereignty and national strategic interest to resultantly enhance Pakistan’s stature in regional and global defence markets;" }

def diprapPromulgationText : StatutoryText :=
  { act := "Defence Industrial Production and Regulatory Authority of Pakistan Ordinance, 2026"
    citation := "Promulgation Signatures (Gazette p. 507)"
    pdfFile := diprapPdf
    pdfPage := 39
    verbatim := "ASIF ALI ZARDARI, President. | RAJA NAEEM AKBAR, Secretary." }

/-- Defence Industrial Production and Regulatory Authority of Pakistan (Ordinance No. IV of 2026,
Gazette of Pakistan Extra., 3 June 2026, pp. 469–507):
**Primary-source scan verification note:** Pages 2–38 of the official Gazette PDF are raster-only
scans without embedded `pdftotext` text (native text exists only on pp. 1 and 39, anchored above).
The following governance rules were verified directly from rendered Gazette pages:
* **Composition (s. 4(1)–(2), PDF p. 9 / Gaz. p. 477):** Chairman plus 15 categories `(a)`–`(o)`,
  including `(i) All Chief Executive Officers of Defence Production Establishments` (expandable via
  Schedule), `(l)`–`(n)` co-opted members, and `(o) Any other Member nominated by the Chairman`
  (plus Chairman's co-option power under s. 4(2)); hence total seats are open-ended (`none, none`).
* **Quorum & casting vote (s. 6(4), PDF p. 10 / Gaz. p. 478):** `"The Chairman (or his nominee or
  the Acting Chairperson, as the case may be) and two thirds of the members present in person or
  through video-conference or tele-conference, shall constitute the quorum for a meeting of the
  Authority ... In the event of a tie, the Chairman, or the member presiding the meeting, shall
  have a casting vote."`
  **Explicit modeling interpretation:** `quorum := .fraction 2 3 true true` adopts the **inclusive
  all-seats 2/3 reading** (ceiling `⌈2/3 × totalSeats⌉` total attendees including the Chairman,
  nominee, or Acting Chairperson — e.g., `12` at 18 total seats and `13` at 19 total seats). Note
  the alternative **exclusive-of-Chair readings** of `"The Chairman ... and two thirds of the
  members"`: (i) Chair plus `⌈2/3 × (totalSeats - 1)⌉` non-Chair members diverges whenever 3 divides
  `totalSeats` (at 18 total seats = Chair + 17 others, requiring Chair + 12 = 13 total rather than
  12 total, while at 19 total seats = Chair + 18 others yielding Chair + 12 = 13 total); and (ii) an
  additive reading of Chair plus `⌈2/3 × totalSeats⌉` other members would require Chair + 12 = 13 at
  18 seats vs. Chair + 13 = 14 at 19 seats. Silent on rounding, so ceiling division
  (`roundUp := true`) follows by plain reading; `requiresChair := true`, `hasCastingVote := true`.
* **Tenure (ss. 5(2)–(3), 6(1)–(2), PDF pp. 9–10 / Gaz. pp. 477–478):** Ordinary members' terms and
  conditions are delegated to regulations (`tenure := none`, eligible for re-appointment `"for
  another similar term"` under s. 6(2)); the Chairman must be ≤ 62 on first appointment and serves
  3 years extendable by another 2 years (5 years total) subject to recommendation and annual review
  by the Executive Board.
* **Meetings, conflicts & oversight:** No minimum annual meeting frequency (s. 6(3), `"as may be
  specified by him"`). Under **s. 12(2)–(6) (PDF pp. 16–17 / Gaz. pp. 484–485)**, pecuniary
  interests of immediate family members or close personal/business associates are attributed to
  members, the Chairman, and **employees** (s. 12(2)); conflict of interest covers members, the
  Chairman, and **employees** who (i) act as an **employee, advisor, or consultant** of a business
  entity (or trade association of business entities) with a substantial pecuniary interest connected
  to the Authority's powers/functions, (ii) directly or indirectly hold, own, or control **>10%
  equity or management stakes** in such an entity, or (iii) directly or indirectly **benefit
  financially or otherwise from any other organization** (except one's parent government department
  or institution) for being a member, Chairman, or employee (s. 12(3)); mandatory written disclosure
  and recording apply (s. 12(4)–(5)); and under **s. 12(6)**, a member is barred from participating
  in Authority proceedings in which any question of conflict of interest of that member or the
  Chairman is **on the agenda**. Under **s. 46(1)–(2) (PDF p. 37 / Gaz. p. 505)**, subsidiary and
  Authority performance reports are submitted to the Executive Board `"on a quarterly basis or as
  otherwise specified by the Executive Board"` (so the Executive Board may vary cadence), the annual
  report is also submitted to DPAC through the Executive Board as deemed appropriate/prescribed, and
  **all reports under s. 46** are treated as confidential and non-disclosable unless determined
  otherwise by the Executive Board. Three-tier oversight: DPAC (PM-chaired, s. 14) → Executive Board
  (COAS & CDF-chaired, s. 15) → Authority (s. 4). Under **ss. 19–20, 49, 54 and the Schedule (PDF
  pp. 26–27, 38–39)**, DIPRAP also establishes a 10-named-office + co-option DPE Governing Board
  framework amending existing DPE Boards (including HIT, Schedule row 2; see Entry 13) as prescribed
  by Rules. -/
def diprapAuthority : StatutoryBoard :=
  { name := "Defence Industrial Production and Regulatory Authority of Pakistan"
    act := "Defence Industrial Production and Regulatory Authority of Pakistan Ordinance, 2026"
    bodyName := "Authority"
    minSeats := none
    maxSeats := none
    quorum := .fraction 2 3 true true
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := none }

/-- DIPRAP Chairman initial term in years (s. 5(3), Gazette p. 478). -/
def diprapChairmanInitialTermYears : Nat := 3

/-- DIPRAP Chairman maximum extension in years (s. 5(3), Gazette p. 478). -/
def diprapChairmanExtensionYears : Nat := 2

/-- DIPRAP Chairman maximum age at first appointment (s. 5(2), Gazette p. 477–478). -/
def diprapChairmanMaxAppointmentAge : Nat := 62

/-- Named offices enumerated for every Defence Production Establishment (DPE) Governing Board under
DIPRAP Ordinance, 2026 s. 20(1)(a)–(j) (Gazette pp. 494–495 / PDF pp. 26–27), excluding co-opted
members under s. 20(1)(k) and additional statutory-compliance appointees under s. 20(4). Applies to
listed DPE subsidiaries in the Schedule (including Heavy Industries Taxila, Schedule row 2) as
prescribed by Rules under s. 20(2). -/
def diprapDpeBoardNamedOffices : Nat := 10

/-! ### 4.6 Earthquake Reconstruction and Rehabilitation Authority Act, 2011 -/

def erraCouncilStartText : StatutoryText :=
  { act := "Earthquake Reconstruction and Rehabilitation Authority Act, 2011"
    citation := "Sections 7(1), 8(1)(a)-(c)"
    pdfFile := erraPdf
    pdfPage := 5
    verbatim := "7. Management and administration. ⎯(1) The general direction in all matters of policy and administration of the Authority and its affairs shall vest in the Council. | 8. The Council. ⎯(1) There shall be established the Earthquake Reconstruction and Rehabilitation Council which shall consist of the following members, namely: ⎯ (a) Prime Minister of Pakistan Chairperson (b) Prime Minister of Azad Jammu and Kashmir Member (c) Chief Ministers of Punjab, Khyber Pakhtunkhwa," }

def erraCouncilRestText : StatutoryText :=
  { act := "Earthquake Reconstruction and Rehabilitation Authority Act, 2011"
    citation := "Section 8(1)(c)-(i), (2)-(3)"
    pdfFile := erraPdf
    pdfPage := 6
    verbatim := "Sindh and Balochistan Members (d) Chief Minister, Gilgit-Baltistan Member (e) The Federal Minister for Finance or Advisor to the Prime Minister on Finance as the case may be; and Member (f) Deputy Chairman, Planning Commission Member (g) Chairman of the Authority Member (h) Deputy Chairman of the Authority Member (i) two members each from the National Assembly and the Senate to be nominated by the Speaker and Chairman respectively in consultation with the Leaders of the House and Leaders of the Opposition in the two House. Members (2) The Council may co-opt such other members as it deems necessary for the conduct of its business. (3) The Federal Government may, by notification in the Official Gazette, increase the membership of the Council." }

def erraMeetingsFreqText : StatutoryText :=
  { act := "Earthquake Reconstruction and Rehabilitation Authority Act, 2011"
    citation := "Section 14(1)-(2)"
    pdfFile := erraPdf
    pdfPage := 7
    verbatim := "14. Meetings. ⎯(1) Meetings of the Council and of the Board shall be held at such time, place and in such manner as may be specified. (2) The Council shall meet once in three months or as often as the Chairman of the Council may direct." }

def erraCastingVoteText : StatutoryText :=
  { act := "Earthquake Reconstruction and Rehabilitation Authority Act, 2011"
    citation := "Section 14(4)"
    pdfFile := erraPdf
    pdfPage := 8
    verbatim := "(4) The decisions of the Council and of the Board shall be taken by the majority of members present and, in the event of a tie, the Chairperson or, as the case may be, the Chairman shall have a casting vote." }

/-- Earthquake Reconstruction and Rehabilitation Council (Act V of 2011): s. 7(1) vests general
policy and administration in the Council. Section 8(1) enumerates 15 seats (PM + PM AJK + all 4
named Provincial Chief Ministers + CM GB + Finance Minister/Advisor + Deputy Chairman Planning
Commission + Chairman & Deputy Chairman ERRA + 2 NA + 2 Senate), and s. 8(3) authorizes the Federal
Government only to *increase* Council membership (contrast the Board in s. 12(6), which may be
increased or decreased), yielding `minSeats := some 15, maxSeats := none`. Quorum is not fixed by
the Act (`.delegatedToRules`, s. 14(1)); no fixed statutory member tenure (`tenure := none`);
Chairperson has a casting vote (s. 14(4)); Council meets at least once in three months (4/yr,
s. 14(2)); six-monthly performance reports must be laid before both Houses of Parliament
(s. 5(i)). -/
def erraCouncil : StatutoryBoard :=
  { name := "Earthquake Reconstruction and Rehabilitation Authority"
    act := "Earthquake Reconstruction and Rehabilitation Authority Act, 2011"
    bodyName := "Council"
    minSeats := some 15
    maxSeats := none
    quorum := .delegatedToRules
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-! ### 4.7 Export Processing Zones Authority Ordinance, 1980 -/

def epzaBoardText : StatutoryText :=
  { act := "Export Processing Zones Authority Ordinance, 1980"
    citation := "Sections 5, 6(1)-(2)"
    pdfFile := epzaPdf
    pdfPage := 4
    verbatim := "5. Management.-The general direction and administration of the Authority and its affairs shall vest in a Board. 6. Constitution of the Board.- (1) The Board shall consist of not more than nine members, including the Chairman to be appointed by the Federal Government. (2) The Chairman and other members of the Board shall hold office during the pleasure of the Federal Government and unless sooner removed shall hold office for a period of three years." }

/-- Export Processing Zones Authority Board (Ord. IV of 1980, as amended by Act XXXVI of 2023):
s. 6(1) states only an upper bound (`"not more than nine members, including the Chairman"`, hence
`minSeats := none, maxSeats := some 9`). Quorum, voting, and meeting frequency are omitted from the
Ordinance and left to rules/regulations (ss. 26–27). Members serve a 3-year term defeasible at
Federal Government pleasure with no statutory cap on re-appointment (s. 6(2)). Note a drafting
defect in s. 2(b), which defines `"Board"` as constituted under section 5 instead of section 6. -/
def epzaBoard : StatutoryBoard :=
  { name := "Export Processing Zones Authority"
    act := "Export Processing Zones Authority Ordinance, 1980"
    bodyName := "Board"
    minSeats := none
    maxSeats := some 9
    quorum := .delegatedToRules
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-! ### 4.8 Federal Board of Intermediate and Secondary Education Act, 1975 -/

def fbiseCompositionStartText : StatutoryText :=
  { act := "Federal Board of Intermediate and Secondary Education Act, 1975"
    citation := "Section 5(a)-(f)"
    pdfFile := fbisePdf
    pdfPage := 3
    verbatim := "5. Composition of the Board.__ The Board shall consist of the following members, namely:__ (a) the Chairman, to be appointed by the Prime Minister ; (b) two Vice‑Chancellors to be nominated by the Higher Education Commission; (c) a nominee of the Division administering the Board not below the rank of Joint Secretary in the Federal Government ; (d) a nominee of the Directorate of Military Lands and Cantonments to represent the Cantonment Boards; (e) one principal to be elected in the prescribed manner by the principals from amongst themselves ; (f) one headmaster of a school for boys to be elected in the prescribed manner by the headmasters of schools for boys from amongst themselves ;" }

def fbiseCompositionAndTermText : StatutoryText :=
  { act := "Federal Board of Intermediate and Secondary Education Act, 1975"
    citation := "Sections 5(g)-(p), 6(1), 6(5), 7(1)"
    pdfFile := fbisePdf
    pdfPage := 4
    verbatim := "(g) one headmistress of a school for girls to be elected in the prescribed manner by the headmistresses of schools for girls from amongst themselves ; (h) the Director, Federal Government Educational Institutions, Islamabad ; (i) the Director, Institute of Islamic Research, Islamabad ; (j) three members, of whom one shall be a woman, to be elected by the National Assembly from amongst its members ; (k) two members to be elected by the Senate from amongst its members ; * (l) one representative of each Provincial Government in the field of education and Secretary School Education of the Government of Azad Jammu and Kashmir and Government of Gilgit-Baltistan respectively; (m) Chief Executive Officer of the Software Export Board; (n) Chairperson of the Information Technology Department of the National University of Science and Teclinolowy; (o) Chairperson of the Information Technology Department of the National University of Technology; and (p) Director of the National Curriculum Council. 6. Terms of members of the Board.__ (1) Unless the Federal Government, being of the opinion that it is necessary in the public interest so to do, removes him from office, a member, other than an ex‑officio member, shall hold office for a period of three years from the date of his election or nomination, as the case may be. | (5) A member shall, on the expiry of his term of office, be eligible for re-election or renomination. 7. Meetings of the Board.__ (1) The meetings of the Board shall be held in such manner and at such time as may be prescribed:" }

def fbiseChairmanHoldoverText : StatutoryText :=
  { act := "Federal Board of Intermediate and Secondary Education Act, 1975"
    citation := "Section 11(2)"
    pdfFile := fbisePdf
    pdfPage := 7
    verbatim := "(2) The Chairman shall hold office for a term of three years but shall be eligible for reappointment for a renewable terms not exceeding three years: Provided that, notwithstanding the expiry of the term of his office, he shall continue to hold office until his successor is appointed and enters upon his office." }

def fbiseQuorumDelegationText : StatutoryText :=
  { act := "Federal Board of Intermediate and Secondary Education Act, 1975"
    citation := "Section 17(2)(a)"
    pdfFile := fbisePdf
    pdfPage := 9
    verbatim := "(a) the procedure for the conduct of, and the number of members required to form a quorum at, meetings of the Board and the committees;" }

/-- Federal Board of Intermediate and Secondary Education (Act LXVIII of 1975, as amended by Act
XIII of 2017 and Act XXII of 2025): s. 5 lists 21 fixed seats (clauses `(a)`–`(k)` = 15, AJK & GB
education secretaries in `(l)` = 2, and clauses `(m)`–`(p)` added in 2025 = 4) plus `"one
representative of each Provincial Government"` in `(l)` (25 with Pakistan's 4 Provinces; because
the Act does not state the count `"four"`, `minSeats := none, maxSeats := none`). Quorum and
meeting times are expressly delegated to regulations (ss. 7(1), 17(2)(a)). Non-ex-officio members
serve uncapped renewable 3-year terms (s. 6(1), (5)). The Chairman (s. 11(2)) serves a 3-year term
eligible for renewable ceiling terms `"not exceeding three years"` with a statutory holdover clause
until a successor enters office. No casting vote. Note Gazette typo `"Teclinolowy"` in s. 5(n). -/
def fbiseBoard : StatutoryBoard :=
  { name := "Federal Board of Intermediate and Secondary Education"
    act := "Federal Board of Intermediate and Secondary Education Act, 1975"
    bodyName := "Board"
    minSeats := none
    maxSeats := none
    quorum := .delegatedToRules
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Explicitly counted non-provincial seats on the FBISE Board under s. 5 (clauses `(a)`–`(k)`,
AJK & GB secretaries in `(l)`, and `(m)`–`(p)`). -/
def fbiseNonProvincialSeats : Nat := 21

/-- FBISE Board strength with Pakistan's four constitutional Provinces (`21 + 4 = 25`). -/
def fbiseFourProvinceSeats : Nat := fbiseNonProvincialSeats + 4

/-- FBISE Chairman renewal term rule under s. 11(2) (`"renewable terms not exceeding three years"`). -/
def fbiseChairmanRenewalTenure : TenureRule :=
  { termYears := 3, isCeiling := true, maxTerms := none, isLifetimeCap := false,
    retirementAge := none }

/-! ### 4.9 Federal Board of Revenue Act, 2007 -/

def fbrEstablishmentText : StatutoryText :=
  { act := "Federal Board of Revenue Act, 2007"
    citation := "Section 3(1), (3)"
    pdfFile := fbrPdf
    pdfPage := 4
    verbatim := "3. Establishment of the Federal Board of Revenue.⎯(1) There is hereby established a Board to be called the Federal Board of Revenue, which shall consist of not less than seven members to be appointed by the Federal Government. | (3) The Federal Government shall appoint the Chairman on such terms and conditions as it may determine." }

def fbrMeetingsText : StatutoryText :=
  { act := "Federal Board of Revenue Act, 2007"
    citation := "Section 3(7)"
    pdfFile := fbrPdf
    pdfPage := 5
    verbatim := "(7) The Board shall meet at least once in two months but a special meeting of the Board may be convened by the Chairman at any time or on the request of any member." }

/-- Federal Board of Revenue (Act IV of 2007, as amended by Act VI of 2011 and Finance Act 2024):
s. 3(1) establishes the Board with `"not less than seven members"` (`minSeats := some 7, maxSeats :=
none`). Quorum is not fixed by the Act (`.delegatedToRules`, ss. 21–22); tenure is left to Federal
Government terms (s. 3(3), `tenure := none`); no casting vote; must meet at least once in two
months (`meetingsPerYearMin := some 6`, s. 3(7)); annual report presented to the Prime Minister and
laid before both Houses of Parliament (s. 12). Section 6 separately authorizes an optional Policy
Board with open-ended honorary nominees. -/
def fbrBoard : StatutoryBoard :=
  { name := "Federal Board of Revenue"
    act := "Federal Board of Revenue Act, 2007"
    bodyName := "Board"
    minSeats := some 7
    maxSeats := none
    quorum := .delegatedToRules
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := some 6 }

/-! ### 4.10 Federal Government Employees Housing Authority Act, 2020 -/

def fgehaBoardStartText : StatutoryText :=
  { act := "Federal Government Employees Housing Authority Act, 2020"
    citation := "Section 4(1)(a)-(f)"
    pdfFile := fgehaPdf
    pdfPage := 4
    verbatim := "4. Executive Board. - (1) The general administration, supervision and control of the affairs of the Authority shall vest in the Executive Board, which shall consist of- (a) Minister for the Division, concerned with affairs of the Authority Chairman (b) Secretary of the Division concerned Member (c) Draftsman Law and Justice Division Member (d) Additional Secretary of the Division, concerned with the affairs of the Authority Member (e) Managing Director, Pakistan Housing Authority Foundation Member (f) Director General, Pakistan Public Works Department Member" }

def fgehaBoardRestText : StatutoryText :=
  { act := "Federal Government Employees Housing Authority Act, 2020"
    citation := "Section 4(1)(g)-(k), (2)"
    pdfFile := fgehaPdf
    pdfPage := 5
    verbatim := "(g) Chief Commissioner, Islamabad Capital Territory Member (h) Chairman, Capital Development Authority Islamabad Member (i) Joint Secretary Expenditure Ministry of Finance Member (j) Chief (Physical Planning and Housing) Planning Commission, Islamabad Member (k) Chief Engineer of the Authority Member (2) The Director General, Federal Government Employees Housing Authority shall act as the Secretary of the Executive Board." }

def fgehaMeetingsAndDGText : StatutoryText :=
  { act := "Federal Government Employees Housing Authority Act, 2020"
    citation := "Sections 5(3)-(5), 6(3)"
    pdfFile := fgehaPdf
    pdfPage := 6
    verbatim := "(3) The decision of the Executive Board shall be through simple majority of the members present. Simple majority of its total membership shall constitute quorum of the Executive Board and the Chairman shall have the casting vote. (4) The Chairman shall preside over the meetings and in his absence any senior member chosen by the members present, shall preside the meeting. (5) The Executive Board shall meet as and when required or considered necessary by the Chairman or on the request of Director General of the Authority. | (3) The tenure of Director General shall be for a fixed period of three years or till attaining the age of sixty years, whichever is earlier, however, with the approval of the Federal Government the tenure may be extended for further two years on satisfactory performance:" }

/-- Federal Government Employees Housing Authority Executive Board (Act II of 2020): exact 11
ex-officio members under s. 4(1)(a)–(k) (the Director General acts as Secretary under s. 4(2) and
is not listed as a member). Quorum is a simple (strict) majority of total membership (6 of 11,
s. 5(3)); in the Chairman's absence a senior member chosen by members present presides (s. 5(4)),
so `requiresChair := false`. **Casting-vote scope:** s. 5(3) confers the casting vote textually on
`"the Chairman"` rather than on a senior-member substitute presiding under s. 5(4) (`hasCastingVote`
is a body-level existence flag). Meetings are called as and when required (s. 5(5),
`meetingsPerYearMin := none`); all Board seats are ex-officio (`tenure := none`). The Director
General (Board Secretary) holds a 3-year tenure extendable by 2 years, capped by attaining age 60 /
superannuation (s. 6(3)). -/
def fgehaBoard : StatutoryBoard :=
  { name := "Federal Government Employees Housing Authority"
    act := "Federal Government Employees Housing Authority Act, 2020"
    bodyName := "Executive Board"
    minSeats := some 11
    maxSeats := some 11
    quorum := .strictMajority false
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := none }

/-- FGEHA Director General initial term in years (s. 6(3)). -/
def fgehaDGInitialTermYears : Nat := 3

/-- FGEHA Director General extension term in years (s. 6(3)). -/
def fgehaDGExtensionYears : Nat := 2

/-- FGEHA Director General statutory retirement age cap (s. 6(3)). -/
def fgehaDGRetirementAge : Nat := 60

/-! ### 4.11 Federal Public Service Commission Ordinance, 1977 -/

def fpscCompositionRegsText : StatutoryText :=
  { act := "Federal Public Service Commission Ordinance, 1977"
    citation := "Section 3(1)-(3)"
    pdfFile := fpscPdf
    pdfPage := 2
    verbatim := "3. Composition of commission, etc.- (1) There shall be a Federal Public Service Commission. (2) The President shall by regulations determine- (a) the number of members of the Commission and their conditions of service; and (b) the number of members of the staff of the Commission and their conditions of service: | (3) The Chairman and other members of the Commission shall be appointed by the President." }

def fpscQuotaAndTermText : StatutoryText :=
  { act := "Federal Public Service Commission Ordinance, 1977"
    citation := "Sections 3(4), 4(1), 5"
    pdfFile := fpscPdf
    pdfPage := 3
    verbatim := "(4) The Commission shall have- (a) not less than one half of the members who shall be persons having held office in the service of Pakistan in basic pay scale 21 or above post: Provided that no serving Government servant shall be appointed as a member: (b) at least one member each from- (i) retired judges of the superior judiciary; (ii) retired officers not below the rank of Major-General or equivalent of the Armed Forces; and (iii) women and the private sector possessing such qualifications and experience as the Federal Government may by rules prescribe. | 4. Term of office members, etc.- (1) A member of the Commission shall hold office for a term of three years from the date on which he enters upon office or till he attains the age of sixty-five years whichever is earlier: Provided that a member of the Commission who is a retired Judge of the Supreme Court or a High Court shall hold office for a term of three years within five years from the date of his retirement: Provided further that a member of the Commission shall not be eligible for re-appointment. | 5. Ineligibility for further employment. On ceasing to hold office a member shall not be eligible for further employment in the service of Pakistan." }

def fpscConductRulesText : StatutoryText :=
  { act := "Federal Public Service Commission Ordinance, 1977"
    citation := "Section 7A"
    pdfFile := fpscPdf
    pdfPage := 5
    verbatim := "7A. Conduct of Business of Commission, etc. The Chairman of the Commission may, with the approval of the Federal Government, make rules for regulating the conduct of the business of the Commission, and such rules may provide for any of the functions of the Commission specified by it being performed by a Committee composed of two or more members constituted by the Chairman for the purpose." }

/-- Federal Public Service Commission (Ord. XLV of 1977, as amended by Ord. LVI of 2000 and Act V
of 2006): the President determines the number of members by regulations (s. 3(2)(a)), subject to
representation quotas in s. 3(4) (≥ 1/2 retired BS-21+ civil servants, ≥ 1 retired superior judge,
≥ 1 retired Major-General+, ≥ 1 from women/private sector), so `minSeats := none, maxSeats := none`.
Conduct of business and quorum are delegated to rules under s. 7A (which permits 2-member
committees). **Ordinary members vs. retired-judge proviso (s. 4(1)):** `tenure` models **ordinary
members**, who serve a strict single non-renewable 3-year term or until age 65, whichever is
earlier (`maxTerms := some 1, isLifetimeCap := true, retirementAge := some 65`). The **first
proviso to s. 4(1)** establishes a separate statutory track for a member who is a **retired Judge
of the Supreme Court or a High Court**: such a Judge holds office `"for a term of three years within
five years from the date of his retirement"` — permitting service **past age 65** (see
`fpscRetiredJudgeAppointable`; Supreme Court Judges retire at 65 under Art. 179). Members also
enjoy constitutional-grade removal parity with a High Court Judge (s. 6) and face a post-office bar
on further employment in the service of Pakistan (s. 5). Annual report laid before both Houses of
Parliament (s. 9(1)). -/
def fpscCommission : StatutoryBoard :=
  { name := "Federal Public Service Commission"
    act := "Federal Public Service Commission Ordinance, 1977"
    bodyName := "Commission"
    minSeats := none
    maxSeats := none
    quorum := .delegatedToRules
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 1, isLifetimeCap := true,
                     retirementAge := some 65 }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Minimum committee size permitted under FPSC rules of business (s. 7A). -/
def fpscMinCommitteeMembers : Nat := 2

/-- First proviso to FPSC Ordinance, 1977 s. 4(1): whether a retired Supreme Court or High Court
Judge appointed `yearsSinceJudicialRetirement` years after judicial retirement can complete a full
3-year non-renewable FPSC term within the 5-year post-retirement window
(`yearsSinceJudicialRetirement + 3 ≤ 5`), independent of the ordinary member's age-65 ceiling (so a
retired Supreme Court Judge appointed at age 65–67 still qualifies). Note that on a broader
appointment-window reading of `"within five years"`, entry between years 2 and 5 may be considered
with service curtailed at the 5-year mark; this predicate encodes the strict full-3-year completion
criterion. -/
def fpscRetiredJudgeAppointable (yearsSinceJudicialRetirement : Nat) : Bool :=
  decide (yearsSinceJudicialRetirement + 3 ≤ 5)

/-! ### 4.12 Gwadar Port Authority Ordinance, 2002 -/

def gpaCompositionStartText : StatutoryText :=
  { act := "Gwadar Port Authority Ordinance, 2002"
    citation := "Section 6(1)(a)-(f)"
    pdfFile := gpaPdf
    pdfPage := 7
    verbatim := "6. Constitution of the Board.- (1) The Board shall consist of: - (a) The Chairman, Gwadar Port Authority to be appointed by the Prime Minister. Chairman (b) Joint Secretary Communications. Member (c) Chairman, National Highway Authority Member (d) Chairman, Coastal Development Authority, Government of Balochistan. Member (e) Additional Secretary, Ministry of Defence Member (f) Additional Chief Secretary (Development), Government of Balochistan. Member" }

def gpaCompositionAndProcedureText : StatutoryText :=
  { act := "Gwadar Port Authority Ordinance, 2002"
    citation := "Section 6(1)(g)-(j), (2)-(5)"
    pdfFile := gpaPdf
    pdfPage := 8
    verbatim := "(g) Representative of Quetta Chambers of Commerce and Industry, Quetta. Member (h) Two members to be nominated by the Prime Minister including a representative of the Finance Division. Member (i) General Manager, Railways. Member (j) Director General (Ports & Shipping). Member (2) The meetings of the Board shall be held at least once in three months. (3) The Chairman or in his absence, a member authorized by him in this behalf, and four members shall constitute a quorum for a meeting of the Board. (4) The Chairman and members, other than ex-officio members, shall, unless the Prime Minister otherwise directs, hold office for a period of three years. (5) Any person ceasing to be Chairman or a member of the Board by reason of expiry of the term of his office shall be eligible for re-appointment for another term of three years or for such shorter term as the Prime Minister may decide." }

def gpaAnnualReportText : StatutoryText :=
  { act := "Gwadar Port Authority Ordinance, 2002"
    citation := "Section 66(1)"
    pdfFile := gpaPdf
    pdfPage := 25
    verbatim := "66. Submission of yearly reports and returns.-(1) The Authority shall submit to the division concerned, as soon as possible after the end of every financial year but before the last day of December next following, a report on the conduct of its affairs for that year." }

/-- Gwadar Port Authority Board (Ord. LXXVII of 2002, as amended by Act XLII of 2021): exact 11
seats under s. 6(1)(a)–(j) (clause `(h)` supplies two nominated members). Quorum is `"The Chairman
or in his absence, a member authorized by him in this behalf, and four members"` = 5 members
requiring the Chair or authorized nominee (`.fixedCount 5 true`, s. 6(3)). **Tenure & executive
discretion:** non-ex-officio Chairman and members serve 3 years `"unless the Prime Minister
otherwise directs"` (s. 6(4)) and are eligible for re-appointment `"for another term of three years
or for such shorter term as the Prime Minister may decide"` (s. 6(5)); thus `maxServiceYears =
some 6` represents the statutory default continuous cap (initial term + one full renewal), subject
to Prime Ministerial term variation or shorter-renewal discretion (`isLifetimeCap := false`).
Meetings at least once in three months (4/yr, s. 6(2)); no casting vote; yearly report submitted to
the `"division concerned"` before the last day of December (s. 66(1), as amended by Act XLII of
2021, s. 19). -/
def gpaBoard : StatutoryBoard :=
  { name := "Gwadar Port Authority"
    act := "Gwadar Port Authority Ordinance, 2002"
    bodyName := "Board"
    minSeats := some 11
    maxSeats := some 11
    quorum := .fixedCount 5 true
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 4 }

/-! ### 4.13 Heavy Industries Taxila Board Act, 1997 -/

def hitCompositionText : StatutoryText :=
  { act := "Heavy Industries Taxila Board Act, 1997"
    citation := "Section 3(1)"
    pdfFile := hitPdf
    pdfPage := 2
    verbatim := "3. Establishment of the Board.-(1) As soon as may be, after commencement of this Act, the Federal Government shall, by notification in the Official Gazette, establish for carrying out the purposes of this Act, a Heavy Industries Taxila Board consisting of a Chairman and five members to be appointed by it." }

def hitDivestmentText : StatutoryText :=
  { act := "Heavy Industries Taxila Board Act, 1997"
    citation := "Section 4(2)-(3)"
    pdfFile := hitPdf
    pdfPage := 3
    verbatim := "(2) Every member, except member Ministerial Co-ordination,and Member (Private) shall be a whole time officer of the Board and shall perform such functions as are or may be assigned to him under this Act. (3) Every member except Member (private) shall, before assuming his office, relinquish or divest himself of any office or interest in any corporation, company or concern other than an industry owned by the Federal Government or sponsored by the Board or Cooperative Society, or a charitable organization: Provided that the Federal Government may permit a member to retain any shares in a company purchased by him if the company of which the shares have been acquired does not have any dealings with the Board; and in case of company of which a member holds shares starts dealings with the Board, the member shall immediately declare to the Board the extent of his share in the company." }

def hitTermAndMeetingsText : StatutoryText :=
  { act := "Heavy Industries Taxila Board Act, 1997"
    citation := "Sections 4(1), 5(1)-(4)"
    pdfFile := hitPdf
    pdfPage := 3
    verbatim := "4. Terms of office of the members.-(1) The Chairman and members shall hold office for a term of four years and shall be eligible for re-appointment and shall receive such salary and allowances as the Federal Government may, from time to time, determine: | 5. Meetings.-(1) No business of the Board shall be transacted except at a meeting at which a quorum of at least three members is present. (2) The Chairman and, in his absence, the senior most member shall preside at the meetings of the Board. (3) At the meetings of the Board each member shall have one vote and, in the event of equality of votes, the Chairman or the member presiding shall have a second or casting vote. (4) A resolution in writing signed by all the members for the time being in Pakistan shall be as valid and effective as if it has been passed at the meeting of the Board." }

/-- Heavy Industries Taxila Board (**1997 Act base / historical governance text** — Act XII of 1997,
as amended by Ord. XLVII of 2000 and Act VI of 2019):
**DIPRAP Ordinance, 2026 supersession warning:** The 6-member / 3-quorum values recorded in
`hitBoard` model the **base text of the 1997 Act** only and must **not** be read as an unqualified
current composition or quorum invariant while the DIPRAP Ordinance, 2026 (Entry 5, scanned Gazette
pp. 494–495, 506–507 / PDF pp. 26–27, 38–39) applies. DIPRAP's Schedule `[see sections 19]` (DPEs
row 2) explicitly lists `Heavy Industries Taxila (HIT)` (statute: `Heavy Industries Taxila Board
Act, 1997`) as a Defence Production Establishment (DPE) subsidiary; **s. 20(1)** establishes a DPE
Governing Board framework of **10 named offices** (`diprapDpeBoardNamedOffices = 10`, clauses
`(a)`–`(j)`) plus co-opted member(s) under `(k)` (and additional compliance appointees under
s. 20(4)); **s. 20(2)** mandates that notwithstanding any other law, existing DPE Boards `"shall
stand amended, in line with this Ordinance, as may be prescribed by Rules"`; **s. 49(1)** gives
DIPRAP overriding effect in case of conflict or inconsistency; and **s. 54** saves existing DPE
statutes only so far as they are not inconsistent with DIPRAP.
Under the **1997 Act base text**: exact 6 seats — Chairman plus 5 members (raised from 4 to 5 by
Ord. XLVII of 2000 adding Member (Private), s. 3(1), (3)); fixed quorum of 3 members (s. 5(1));
senior-most member presides in the Chairman's absence (s. 5(2), `requiresChair := false`); 4-year
uncapped renewable terms (s. 4(1)). Under **s. 4(2)–(3)**, mandatory pre-office commercial
relinquishment/divestment applies **beyond whole-time members** (Member Ministerial Co-ordination is
not a whole-time officer under s. 4(2) yet remains bound by s. 4(3); **only Member (Private)** is
exempted, and covered members have stated exceptions for federally owned industries, Board-sponsored
entities, co-operative societies, charitable organizations, and Federal-Government-permitted shares
in non-dealing companies with immediate disclosure if dealings start). Presiding officer has a
second/casting vote (s. 5(3)); no minimum meeting frequency; annual report due by 31 December
(s. 10(1)). -/
def hitBoard : StatutoryBoard :=
  { name := "Heavy Industries Taxila Board"
    act := "Heavy Industries Taxila Board Act, 1997"
    bodyName := "Board"
    minSeats := some 6
    maxSeats := some 6
    quorum := .fixedCount 3 false
    tenure := some { termYears := 4, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := none }

/-! ### 4.14 Higher Education Commission Ordinance, 2002 -/

def hecCompositionAndTermText : StatutoryText :=
  { act := "Higher Education Commission Ordinance, 2002"
    citation := "Section 6(1), (3), (5)"
    pdfFile := hecPdf
    pdfPage := 5
    verbatim := "6. Composition and constitution of the Commission.-(1) The Commission shall consist of following members, namely:- (a) the Chairperson; (b) the Secretary, Ministry of Education; (c) Secretary, (i) Information Technology and Telecommunications Division; or (ii) Scientific and Technologic Research Division; to be nominated by the Controlling Authority; (d) four nominees of the Provincial Governments, one from each of the provinces; (e) ten members appointed in the manner specified in sub-sections (3) and (4); and (f) Executive Director to the Commission. | (3) The Controlling Authority in the first instance shall appoint thirteen members of the Commission out of whom - (a) seven shall be persons of international eminence and proven ability with significant contribution to higher education as teacher, researcher or administrator provided that at least one of the members shall be a woman; (b) one member shall be a Rector or Vice-chancellor appointed by the Controlling Authority out of a panel of three persons suggested by a committee consisting of all Vice-chancellors of public sector universities to be set up by the Commission; and (c) Five members shall be persons of eminence from the private sector who have made significant contributions in the field of higher education or research and development. | (5) The Chairperson shall hold office for a period of two years and members shall hold office for period of four years. In no case the Chairperson and members shall be eligible for re-appointment for more than one similar term." }

def hecMeetingsText : StatutoryText :=
  { act := "Higher Education Commission Ordinance, 2002"
    citation := "Section 9(1)-(4)"
    pdfFile := hecPdf
    pdfPage := 6
    verbatim := "9. Meetings of the Commission.-(1) A meeting of the Commission shall be held at least twice in a financial year on such day, at such time and place as the Chairperson may determine. At least six members may also call a meeting of the Commission in relation to the functions of the Commission only. (2) For the purposes of a meeting of the Commission, nine members shall constitute a quorum. (3) The Chairperson or, in his absence, a Member, elected by the members present in the meeting for the purpose, shall preside over a meeting of the Commission. (4) All decisions of the Commission shall be expressed in terms of the opinion of the majority of its members present and voting. In the event of an equality of votes, the Chairperson or, as the case may be, the Member presiding the meeting shall have a casting vote:" }

/-- Higher Education Commission (Ord. LIII of 2002, as amended by Acts XXI and XXII of 2021):
**Statutory amendment discrepancy:** Act XXII of 2021 amended s. 6(3) to appoint 13 members
(7 + 1 + 5, yielding 21 total seats) while omitting a consequential amendment to s. 6(1)(e) (`"ten
members"`, yielding 18 total seats). Because the statute itself is internally unharmonized between
18 and 21, `minSeats` and `maxSeats` are recorded as `none` and both statutory counts are modeled
explicitly (`hecSeatsSubsec1 = 18`, `hecSeatsSubsec3 = 21`). Fixed quorum of 9 members (s. 9(2);
elected member presides in Chairperson's absence, s. 9(3), `requiresChair := false`). Under Act XXI
of 2021 (s. 6(5)), members serve 4 years and the Chairperson serves 2 years, each under an absolute
lifetime cap (`"In no case ... eligible for re-appointment for more than one similar term"`,
`maxTerms := some 2, isLifetimeCap := true`), reinforced by retroactive immediate cessation (s. 6(5A)).
Presiding officer has a casting vote (s. 9(4)); meets at least twice each financial year (s. 9(1));
annual report to Controlling Authority (s. 14(5)). -/
def hecCommission : StatutoryBoard :=
  { name := "Higher Education Commission"
    act := "Higher Education Commission Ordinance, 2002"
    bodyName := "Commission"
    minSeats := none
    maxSeats := none
    quorum := .fixedCount 9 false
    tenure := some { termYears := 4, isCeiling := false, maxTerms := some 2, isLifetimeCap := true,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 2 }

/-- HEC seat total summing s. 6(1)(a)–(f) literally (`1 + 1 + 1 + 4 + 10 + 1 = 18`). -/
def hecSeatsSubsec1 : Nat := 18

/-- HEC seat total substituting s. 6(3) as amended by Act XXII of 2021 (`1 + 1 + 1 + 4 + 13 + 1 = 21`). -/
def hecSeatsSubsec3 : Nat := 21

/-- HEC Chairperson tenure under s. 6(5) as amended by Act XXI of 2021 (2 years × 2 lifetime). -/
def hecChairpersonTenure : TenureRule :=
  { termYears := 2, isCeiling := false, maxTerms := some 2, isLifetimeCap := true,
    retirementAge := none }

/-! ### 4.15 Indus River System Authority Act, 1992 -/

def irsaCompositionAndTermText : StatutoryText :=
  { act := "Indus River System Authority Act, 1992"
    citation := "Section 4(1)-(4), (6)-(9)"
    pdfFile := irsaPdf
    pdfPage := 4
    verbatim := "4. Appointment and term of office of Chairman and members.-(1) The Authority shall consist of five members, one each to be nominated by each Province and the Federal Government from amongst high-ranking engineers in irrigation or related engineering fields. (2) The first Chairman shall be the member nominated by the Government of Balochistan to be followed by the nominees of the Government of North-West Frontier Province, Punjab, Sindh and the Federal Government and thereafter in that order. (3) The term of office of the Chairman shall be one year and that of a member three years. (4) Any member shall be eligible for re-appointment for one or more term or for such shorter term as the Provincial Government or, as the case may be, the Federal Government may decide. | (6) In the absence of the Chairman, the member next due for appointment as Chairman shall act as the Chairman. (7) In the absence of a member representing a Province, the Secretary, Irrigation Department of the Province shall represent that Province. (8) In the absence of member nominated by the Federal Government the Chief Engineering Adviser or his nominee shall represent the Federal Government. (9) The Chairman of the Water and Power Development Authority and Chief Engineering Adviser or their nominees shall be ex-officio members of the Authority, but they shall have no right to vote." }

def irsaMeetingsAndVoteText : StatutoryText :=
  { act := "Indus River System Authority Act, 1992"
    citation := "Sections 7(1)-(2), 8(2)"
    pdfFile := irsaPdf
    pdfPage := 5
    verbatim := "7. Meetings of the Authority.-(1) The Authority shall meet at least once in every month at such time and in such manner as may be specified by regulations: | (2) The Chairman and two other members entitled to vote shall constitute a quorum for a meeting of the Authority. | (2) Any question in respect of implementation of Water Accord shall be settled by the Authority by the votes of the majority of members and in case of an equality of votes, the Chairman shall have a casting vote." }

/-- Indus River System Authority (Act XXII of 1992, as amended by Ord. XLI of 2000): 5 voting
members (4 named Provinces in s. 4(2) + Federal Government, s. 4(1)) plus 2 non-voting ex-officio
members (Chairman WAPDA and Chief Engineering Adviser, s. 4(9)) = 7 total statutory members.
**Quorum & substitution (ss. 4(6)–(9), 7(2)):** Quorum requires the Chairman (or, in the Chairman's
absence, the next-in-rotation member acting as Chairman under s. 4(6)) plus **two other members
entitled to vote** (3 voting members total, modeled faithfully by `irsaQuorumMet`; the generic
`.fixedCount 3 true` records the 3-member Chair-inclusive headcount gate only). In a Provincial
member's absence, the Provincial Irrigation Secretary represents that Province (s. 4(7)); in the
Federal nominee's absence, the Chief Engineering Adviser or nominee represents the Federal
Government (s. 4(8)), which is distinct from CEA's own **non-voting** ex-officio seat under s. 4(9)
— Chairman WAPDA and CEA sitting in their s. 4(9) ex-officio capacity do NOT count toward the two
other voting-entitled members required by s. 7(2). Members serve uncapped renewable 3-year terms
(or shorter terms as the nominating Government decides, s. 4(4)) while the Chairmanship rotates
annually (1 year, s. 4(2)–(3)). **Casting-vote scope:** s. 8(2) confers the Chairman's casting vote
expressly on `"Any question in respect of implementation of Water Accord"`. Highest statutory
meeting cadence in this registry: at least once every month (`meetingsPerYearMin := some 12`,
s. 7(1)), alongside seasonal Kharif/Rabi Water Account Reports and an annual report due before
30 September (s. 15(1), (3)). -/
def irsaAuthority : StatutoryBoard :=
  { name := "Indus River System Authority"
    act := "Indus River System Authority Act, 1992"
    bodyName := "Authority"
    minSeats := some 7
    maxSeats := some 7
    quorum := .fixedCount 3 true
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 12 }

/-- Voting seats of IRSA under s. 4(1) (4 Provinces + Federal Government). -/
def irsaVotingSeats : Nat := 5

/-- Non-voting ex-officio seats of IRSA under s. 4(9) (Chairman WAPDA + Chief Engineering Adviser). -/
def irsaNonVotingExOfficio : Nat := 2

/-- Annual rotational term of the IRSA Chairman under s. 4(2)–(3). -/
def irsaChairmanRotationYears : Nat := 1

/-- Exact statutory quorum predicate for IRSA under s. 7(2) read with ss. 4(1), (6)–(9): requires
the Chairman (or next-in-rotation acting Chairman under s. 4(6)) **and** at least two *other*
members entitled to vote (out of the `irsaVotingSeats - 1 = 4` remaining voting seats, including
a Provincial Irrigation Secretary under s. 4(7) or CEA/nominee substituting for an absent Federal
nominee under s. 4(8)). Non-voting ex-officio members sitting in their own right under s. 4(9)
(Chairman WAPDA and CEA/nominee) do **not** count toward `otherVotingMembersPresent`. -/
def irsaQuorumMet (chairOrActingPresent : Bool) (otherVotingMembersPresent : Nat) : Bool :=
  chairOrActingPresent &&
    decide (2 ≤ otherVotingMembersPresent) &&
    decide (otherVotingMembersPresent ≤ irsaVotingSeats - 1)

/-! ### 4.16 Inter-Boards Coordination Commission Act, 2023 -/

def ibccCompositionStartText : StatutoryText :=
  { act := "Inter-Boards Coordination Commission Act, 2023"
    citation := "Section 7(a)-(c)"
    pdfFile := ibccPdf
    pdfPage := 6
    verbatim := "7. Composition of Board of Governors.-Secretariat of IBCC shall operate through BoG, as a controlling body with the following composition, namely:(a) the secretary of the division concerned shall be the Chairman of BoG and in his absence, the executive director shall preside over the meeting of BoG; (b) the executive director IBCC shall also be the member of the BoG; (c) the provincial or area government education secretary of secondary or higher secondary education or his nominee shall be the members of BoG;" }

def ibccRestAndProcedureText : StatutoryText :=
  { act := "Inter-Boards Coordination Commission Act, 2023"
    citation := "Sections 7(d)-(i), 8(1)-(2), 9(1), (3), 10(1)"
    pdfFile := ibccPdf
    pdfPage := 7
    verbatim := "(d) any officer nominated by the division concerned not below the rank of deputy secretary; (e) any eminent professor nominated by a public sector university; (f) an eminent educationist from the private or public sector to be nominated by the executive director; (g) Chairperson Federal Board of Intermediate and Secondary Education shall be the member of BoG (h) an eminent educationist closely connected with the examination and assessment system to be nominated by the executive director; and (i) the director general shall be the secretary of BoG. 8. Terms of the members of the Board of Governors.-(1) The member of BoG shall hold office for a term of three years extendable for only such one farther term, except ex-officio members of the BoG. (2) A member shall, on the expiry of his term of office, be eligible for re-nomination or re-appointment subject to assent and on the recommendation of the Chairperson of BOG. 9. Meetings of the Board of Governors.-(1) The meetings of the Board of Governors shall be held at least once in a year and also as and when required in such manner and at such place and time as may be prescribed. | (3) Quorum for meetings of the Board of Governors shall be one-third of the total members and a fraction may be counted as one as, and when any such situation arises. 10. Functions of Board of Governors.-( 1 ) The Board of Governors shall be the apex statutory body" }

def ibccEDHoldoverText : StatutoryText :=
  { act := "Inter-Boards Coordination Commission Act, 2023"
    citation := "Section 13(2)"
    pdfFile := ibccPdf
    pdfPage := 8
    verbatim := "(2) The executive director shall hold office for a term of three years and shall be eligible for re-appointment for a second term not exceeding three years: Provided that notwithstanding the expiry of the terms of his office, he shall continue to hold office until his/her successor is appointed and enters upon his office." }

/-- Inter-Boards Coordination Commission Board of Governors (Act XIII of 2023): declared `"the apex
statutory body"` (s. 10(1)). Seat total is unfixed (`none, none`) because s. 7(c) includes `"the
provincial or area government education secretary ..."` without fixing the number of provinces/areas.
Quorum is one-third of total members with **express statutory ceiling rounding** (`"and a fraction
may be counted as one"`, s. 9(3); the only statute in Part B that expressly writes ceiling rounding,
also echoed for the IBCC Forum in s. 6(3)); Executive Director presides in the Chairman's absence
(s. 7(a), `requiresChair := false`). Non-ex-officio members serve 3 years extendable for one further
term (`"farther"` in Gazette, s. 8(1)); no casting vote; must meet at least once a year (s. 9(1)).
The Executive Director serves 3 years plus a ceiling second term `"not exceeding three years"` with
a statutory holdover clause (s. 13(2)). -/
def ibccBoard : StatutoryBoard :=
  { name := "Inter-Boards Coordination Commission"
    act := "Inter-Boards Coordination Commission Act, 2023"
    bodyName := "Board of Governors"
    minSeats := none
    maxSeats := none
    quorum := .fraction 1 3 true false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 1 }

/-- IBCC Executive Director second-term ceiling under s. 13(2). -/
def ibccEDSecondTermTenure : TenureRule :=
  { termYears := 3, isCeiling := true, maxTerms := some 2, isLifetimeCap := false,
    retirementAge := none }

/-! ### 4.17 Investment Corporation of Pakistan Ordinance, 1966 -/

def icpCompositionAndTermText : StatutoryText :=
  { act := "Investment Corporation of Pakistan Ordinance, 1966"
    citation := "Sections 12(1)-(3), 13(2)"
    pdfFile := icpPdf
    pdfPage := 7
    verbatim := "12. Board.__ (1) The Board shall consist of the following Directors, namely:__ (a) the Chairman to be appointed by the Federal Government; (b) four persons to be appointed by the Federal Government of whom two shall be from amongst persons serving under the Federal Government and two from amongst the shareholders; (c) five persons to be elected by the shareholders in such manner as may be laid down in the regulations ; and (d) the Managing Director to be appointed by the Federal Government: Provided that the Federal Government may, if it so considers expedient, increase by two the number of the Directors to be appointed by it: | (2) Save as provided in sub-section (2) of section 13 in respect of the Chairman, and in sub-section (2) of section 14 in respect of the Managing Director a Director appointed by the Federal Government shall hold office during its pleasure. (3) A Director elected under clause (c) of sub-section (1) shall hold office for a term of three years and shall continue in office thereafter until his successor is elected and shall also be eligible for re-election: | (2) Unless the Federal Government otherwise directs, the Chairman shall hold office for term of three years and continue in office thereafter until his successor is appointed and shall be eligible for re-appointment." }

def icpMDTermText : StatutoryText :=
  { act := "Investment Corporation of Pakistan Ordinance, 1966"
    citation := "Section 14(2)"
    pdfFile := icpPdf
    pdfPage := 8
    verbatim := "(2) The Managing Director shall, unless the Federal Government otherwise directs, hold office for a term of five years which the Federal Government may, from time to time, extend." }

def icpAgmText : StatutoryText :=
  { act := "Investment Corporation of Pakistan Ordinance, 1966"
    citation := "Section 17(1)"
    pdfFile := icpPdf
    pdfPage := 9
    verbatim := "17. Annual general meetings and special meetings of the shareholders.__ (1) The annual general meeting of the shareholders shall be held on such date in the first week of September every year or as soon thereafter as is convenient, at such time and such place in Pakistan as may be fixed by the Board." }

def icpMeetingsText : StatutoryText :=
  { act := "Investment Corporation of Pakistan Ordinance, 1966"
    citation := "Section 18(1)-(4)"
    pdfFile := icpPdf
    pdfPage := 10
    verbatim := "18. Meeting of the Board and the Executive Committee.__ (1) No business of the Board or of the Executive Committee shall be transacted except at a meeting at which a quorum of three Directors in the case of the Board and two members in the case of the Executive Committee is present. (2) The meetings of the Board and of the Executive Committee shall be held at such time and at such places as may be laid down in the regulations: | (3) All meetings of the Board shall be presided over by the Chairman and in his absence by the person elected by the Directors present from amongst themselves and all meetings of the Executive Committee shall be presided over by the Managing Director. (4) At a meeting of the Board or of the Executive Committee each Director or member, as the case may be, shall have one vote, and in the case of equality of votes, the person presiding shall have a second or casting vote: Provided that no Director or member shall vote or participate in a discussion of any matter in which he is directly or indirectly interested and it shall be the obligation of the Director or member to disclose such interest." }

/-- Investment Corporation of Pakistan Board of Directors (Ord. IV of 1966): baseline 11 Directors
(Chairman + 4 Federal-appointed + 5 shareholder-elected + Managing Director). Under the first
proviso to s. 12(1), the Federal Government may `"increase by two"` the number of Directors
appointed by it — hence realizable statutory sizes are **`11` or `13` (NOT `12`)**, with bounding
endpoints `minSeats := some 11, maxSeats := some 13`. Fixed quorum of only 3 Directors (s. 18(1) —
lowest fixed quorum share in Part B: `3/11` or `3/13`); Directors elect a chair in the Chairman's
absence (s. 18(3), `requiresChair := false`). Elected Directors serve uncapped renewable 3-year
terms with **statutory holdover clauses** until successors enter office (s. 12(3)), while **both**
the Chairman's 3-year holdover term (s. 13(2)) and the Managing Director's extendable 5-year term
(s. 14(2)) are expressly subject to `"unless the Federal Government otherwise directs"`; other
Federal-appointed Directors serve at pleasure (s. 12(2)). Presiding officer holds a casting vote,
coupled with an express conflict-of-interest recusal and disclosure proviso (s. 18(4)). Board
meeting schedule is left to regulations (s. 18(2)), while shareholders' annual general meetings
must convene `"in the first week of September every year or as soon thereafter as is convenient"`
(s. 17(1)). -/
def icpBoard : StatutoryBoard :=
  { name := "Investment Corporation of Pakistan"
    act := "Investment Corporation of Pakistan Ordinance, 1966"
    bodyName := "Board of Directors"
    minSeats := some 11
    maxSeats := some 13
    quorum := .fixedCount 3 false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := none }

/-- ICP Managing Director statutory term in years (s. 14(2), extendable by Federal Government). -/
def icpMDTermYears : Nat := 5

/-! ### 4.18 Korangi Fisheries Harbour Authority Ordinance, 1982 -/

def kofhaCompositionAndTermText : StatutoryText :=
  { act := "Korangi Fisheries Harbour Authority Ordinance, 1982"
    citation := "Sections 6(1)-(3), 8(2)"
    pdfFile := kofhaPdf
    pdfPage := 5
    verbatim := "6. Constitution of the Board.-(1) The Board shall consist of not less than seven and not more than eleven members, including the Chairman, consisting of___ (a) the Chairman, to be appointed by the Federal Government ; (b) the Managing Director of the Authority ; (c) a Representative of the Government of Sind ; (d) the Director, Marine Fisheries Department ; (e) the Director, Fisheries Department, Government of Sind ; (f) a nominee of the Fish Processors’ Association ; (g) a nominee of local fishermen’s association ; and (h) such other members as the Federal, Government may appoint. (2) The Chairman and members, other than ex-officio members, shall, unless the Federal Government otherwise directs hold office for a period of three years. (3) Any person ceasing to be Chairman or a member of the Board by reason of the expiry of the term of his office shall be eligible for re-appointment for another term of three years or for such shorter term as the Federal Government may decide. | (2) The meetings of the Board shall be held at such times and places and in such manner as the regulations may provide:" }

/-- Korangi Fisheries Harbour Authority Board of Directors (Ord. XVI of 1982): 7 to 11 members
including the Chairman (7 enumerated seats `(a)`–`(g)` plus up to 4 further Federal appointees
under `(h)`, s. 6(1)). Quorum and meeting schedule are delegated to regulations (s. 8(2)); no
casting vote. **Tenure & executive discretion:** non-ex-officio Chairman and members serve 3 years
`"unless the Federal Government otherwise directs"` (s. 6(2)) and are eligible for re-appointment
`"for another term of three years or for such shorter term as the Federal Government may decide"`
(s. 6(3), identical in tenure structure to Gwadar Port Authority s. 6(4)–(5)); thus
`maxServiceYears = some 6` gives the statutory default continuous cap subject to Federal Government
term variation or shorter-renewal discretion (`isLifetimeCap := false`). Annual report due before
the last day of December (s. 25(1)). -/
def kofhaBoard : StatutoryBoard :=
  { name := "Korangi Fisheries Harbour Authority"
    act := "Korangi Fisheries Harbour Authority Ordinance, 1982"
    bodyName := "Board of Directors"
    minSeats := some 7
    maxSeats := some 11
    quorum := .delegatedToRules
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-! ### 4.19 Law and Justice Commission of Pakistan Ordinance, 1979 -/

def ljcpCompositionStartText : StatutoryText :=
  { act := "Law and Justice Commission of Pakistan Ordinance, 1979"
    citation := "Section 3(1)(a)-(d)"
    pdfFile := ljcpPdf
    pdfPage := 2
    verbatim := "3. Composition of Commission.-(1) There shall be a Law and Justice Commission of Pakistan consisting of- (a) the Chief Justice of Pakistan who shall be the Chairman, ex-officio; (b) the Chief Justice of the Federal Shariat Court, Member, ex-officio; (c) the Chief Justices of the High Courts, Members, ex-officio; (d) Attorney General for Pakistan, Member, ex-officio;" }

def ljcpCompositionAndTermText : StatutoryText :=
  { act := "Law and Justice Commission of Pakistan Ordinance, 1979"
    citation := "Section 3(1)(e)-(g), (1A), (3)"
    pdfFile := ljcpPdf
    pdfPage := 3
    verbatim := "(e) the Secretary, Ministry of Law, Justice and Human Rights, Member, ex-officio; (f) Chairperson for Commission on Women Status, Member, ex-officio; (g) four members, one from each Province, to be appointed by the Federal Government, on the recommendation of Chairman in Consultation with the Chief Justice of concerned High Court from amongst the persons who are or have been holders of a judicial or administrative office, eminenet lawyers or jursits, persons of repute and integrity from civil society, members of the Council of Islamic Ideology or teachers of law in a university or college; (1A) In addition to the members referred to in sub-section (1), the Chairman may, in his discretion, appoint a suitable person or persons as member or members for a specified period to perform specified functions. | (3) A member, other than an ex-officio member, shall hold office for a term of three years but shall be eligible for re-appointment for another term." }

def ljcpFundAllocationText : StatutoryText :=
  { act := "Law and Justice Commission of Pakistan Ordinance, 1979"
    citation := "Section 6-B(a)-(g)"
    pdfFile := ljcpPdf
    pdfPage := 5
    verbatim := "6-B. Expenditure to be charged on the Fund.- The annual income generated by investment of endowment grant under clause (a) of sub-section (2) of section 6-A shall be utilized for the purposes and to the extent provided as hereunder:- (a) 60.3% shall be allocated to the provinces and Islamabad Capital Territory on population basis to be called * Judicial Development Fund for improving the capacity and performance of the subordinate courts and providing amenities and facilities to courts and litigants, as may be determined by the respective High Courts; (b) 10% shall be set aside for special projects in the under-developed Provinces and regions; (c) not more than 4.5% on Legal and Judicial Research; (d) not more than 4.5% on the activities of the Federal and Provincial Judicial Academy not covered by its budgetary allocation; (e) not more than minimum of 13.5% with a cap of 20% for the legal empowerment of the poor and underprivileged persons for provision of legal aid or assistance to have access to Justice, in accordance with the criteria to be laid by the Commission; (f) not more than minimum 4.5% with a cap. of 10% to be spent on innovations in or promotion of legal education; (g) 2.7% shall be charged by the commission for management of the Fund:" }

def ljcpFundProvisoText : StatutoryText :=
  { act := "Law and Justice Commission of Pakistan Ordinance, 1979"
    citation := "Section 6-B proviso, (h)"
    pdfFile := ljcpPdf
    pdfPage := 6
    verbatim := "Provided that an amount allocated under clauses (a) to (g) if not spent for any category shall be carried forward for the same purposes for the next two years; (h) all other fund other than provided in clause (a) of sub-section (2) of section 6A and the proceeds thereof, shall be utilized by the Commission for discharging its duties and functions under this Ordinance." }

/-- Law and Justice Commission of Pakistan (Ord. XIV of 1979, as amended by Ord. LXX of 2002, Act
VIII of 2014, and Act IV of 2018): seats are open-ended (`none, none`) because s. 3(1)(c) includes
`"the Chief Justices of the High Courts"` without stating a count (currently 5 High Courts, giving
14 core seats with the 9 enumerated seats) and s. 3(1A) allows the Chairman to appoint discretionary
ad-hoc members. Quorum, voting, and meeting frequency are omitted from the Ordinance and delegated
to rules (s. 9). Non-ex-officio members serve 3 years eligible for re-appointment for one further
term (s. 3(3)). Annual report submitted to the President (s. 6-D). **Access to Justice Development
Fund (s. 6-B, PDF pp. 5–6):** Applies specifically to the annual income generated by investing the
s. 6-A(2)(a) endowment grant (non-endowment funds are governed generally by clause `(h)`). Clauses
`(a)`, `(b)`, `(g)` fix exact percentages (`60.3%`, `10%`, `2.7%`), clauses `(c)` and `(d)` are
upper **caps** (`"not more than 4.5%"` each), and clauses `(e)` and `(f)` pair baseline minimums
(`13.5%`, `4.5%`) with **separate higher caps** (`20%`, `10%`); the baseline statutory vector
`[603, 100, 45, 45, 135, 45, 27]` sums to `1000` per mille (`100.0%`), and under the p. 6 proviso
unspent amounts in any category carry forward for the **same purposes for the next two years**. -/
def ljcpCommission : StatutoryBoard :=
  { name := "Law and Justice Commission of Pakistan"
    act := "Law and Justice Commission of Pakistan Ordinance, 1979"
    bodyName := "Commission"
    minSeats := none
    maxSeats := none
    quorum := .delegatedToRules
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- **Baseline statutory vector** (in per mille / tenths of a percent) for the annual income
generated by investing the Access to Justice Development Fund endowment grant under s. 6-B(a)–(g):
fixed shares `(a) = 60.3%`, `(b) = 10%`, `(g) = 2.7%`; upper caps `(c) ≤ 4.5%`, `(d) ≤ 4.5%`; and
baseline minimums `(e) 13.5%` (separate higher cap `20%`) and `(f) 4.5%` (separate higher cap `10%`),
subject to the 2-year same-purpose carry-forward proviso on PDF p. 6. -/
def ljcpFundAllocationsPermille : List Nat := [603, 100, 45, 45, 135, 45, 27]

/-! ### 4.20 National Agri-trade and Food Safety Authority Act, 2026 -/

def nafsaCompositionAndTermText : StatutoryText :=
  { act := "National Agri-trade and Food Safety Authority Act, 2026"
    citation := "Section 4(1), (3)-(4)"
    pdfFile := nafsaPdf
    pdfPage := 9
    verbatim := "4. Board of Governors. - (1) The general superintendence, policy direction. oversight, and all matters pertaining to the policy and administration of the Authority shall vest in the Board. The Board shall consist of a Chairperson and the following members who shall be appointed by the Prime Minister for a term of three years, namely:- (a) six members who are Secretaries of the department concerned with the affairs of Agriculture or livestock Departments in the Punjab, Sindh, Khyber Pakhtunkhwa, Balochistan, Azad Jammu and Kashmir and Gilgit-Baltistan; (b) one representative each, not below the rank of Additional Secretary from division concerned with the affairs of national food security and research, climate change, commerce, science and technology and finance; (c) two female members with expertise in food safety, food technology, public health, agronomy, or a related field; (d) two members from academia or research organizations; and (e) three members, one each from- (i) plant related trading associations; (ii) animal trading associations; and (iii) the Federation of Pakistan Chambers of Commerce and Industry (FPCCI). | (3) The Director General of the Authority shall serve as an ex-officio member of the Board, having no right to vote, and shall act as the secretary of the Board. (4) The members, other than ex-officio member, shall be appointed on such terms and conditions as may be determined by the Prime Minister. No person shall be appointed as a member of the Board for more than two consecutive term." }

def nafsaMeetingsText : StatutoryText :=
  { act := "National Agri-trade and Food Safety Authority Act, 2026"
    citation := "Section 7(1)-(3)"
    pdfFile := nafsaPdf
    pdfPage := 12
    verbatim := "7. Meetings of the Board.-(1) The Board shall meet quarterly or as often as is expedient to perform its functions or on the specific advice of the Federal Government. (2) The Chairperson, and in his absence, any other member elected by the members present at a meeting, shall preside the meeting of the Authority. (3) The quorum of a meeting of the Board shall be simple majority of the total membership, including the Chairperson and a representative from the Ministry of National Food Security and Research." }

/-- National Agri-trade and Food Safety Authority Board of Governors (Act IV of 2026): s. 4(1)
constitutes 19 voting seats (Chairperson + 6 named regional Agriculture/Livestock Secretaries + 5
named federal Additional Secretaries + 2 female experts + 2 academia/research + 3 trade/FPCCI), and
s. 4(3) makes the Director General an additional non-voting ex-officio member and secretary, giving
20 total statutory seats (`minSeats := some 20, maxSeats := some 20`). **Quorum (s. 7(3)):**
requires a strict majority of total membership (11 of 20; 10 if counting only the 19 voting seats)
*including **both** the Chairperson **and** a representative from the Ministry of National Food
Security and Research (MNFSR)*. Here `quorum := .strictMajority true` captures the generic
head-count/Chair gate only, while `nafsaQuorumMet` enforces the complete s. 7(3) rule including the
mandatory MNFSR representative (11 of 20 with the Chairperson still fails without MNFSR!). Note also
the internal drafting paradox between s. 7(2) (providing for election of a presiding member in the
Chairperson's absence) and s. 7(3) (requiring the Chairperson for quorum). **Consecutive-term cap
(s. 4(1), (4)):** appointed members serve 3-year terms capped at 2 *consecutive* terms
(`isLifetimeCap := false`), so `maxServiceYears = some 6` bounds maximum **continuous/consecutive**
service and does NOT bar `3 + 3` years, a break in service, and a subsequent `3 + 3` cycle. No
casting vote; quarterly meetings (s. 7(1)). -/
def nafsaBoard : StatutoryBoard :=
  { name := "National Agri-trade and Food Safety Authority"
    act := "National Agri-trade and Food Safety Authority Act, 2026"
    bodyName := "Board of Governors"
    minSeats := some 20
    maxSeats := some 20
    quorum := .strictMajority true
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 4 }

/-- Voting seats on the NAFSA Board of Governors under s. 4(1) (`1 + 6 + 5 + 2 + 2 + 3 = 19`). -/
def nafsaVotingSeats : Nat := 19

/-- Non-voting ex-officio seat on the NAFSA Board of Governors under s. 4(3) (Director General). -/
def nafsaNonVotingExOfficio : Nat := 1

/-- Exact statutory quorum predicate for the NAFSA Board of Governors under s. 7(3): requires both
the generic head-count and Chairperson gate (`nafsaBoard.quorum.metBy 20 present chairPresent`,
i.e. at least 11 of 20 total members including the Chairperson) **and** the presence of a
representative from the Ministry of National Food Security and Research (`mnfsrRepPresent`). -/
def nafsaQuorumMet (present : Nat) (chairPresent mnfsrRepPresent : Bool) : Bool :=
  nafsaBoard.quorum.metBy 20 present chairPresent && mnfsrRepPresent

/-! ### 4.21 National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023 -/

def namlcftaCompositionText : StatutoryText :=
  { act := "National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023"
    citation := "Section 4(1)"
    pdfFile := namlcftaPdf
    pdfPage := 4
    verbatim := "4. Composition of the Authority.-(1) The Authority shall be comprised of the following: (a) Chairman - To appointed by the Prime Minister (b) Secretary, Finance Division of the Ministry of Finance-Member (c) Secretary, Foreign Affairs Division of the Ministry of Foreign Affairs-Member (d) Secretary, Interior Division of the Ministry of Interior - Member (e) Governor, State Bank of Pakistan - Member (f) Chairman, Securities and Exchange Commission of Pakistan-Member (g) Chairman, National Accountability Bureau - Member (h) Director General, Federal Investigation Agency - Member (i) Director General, Anti Narcotics Force - Member (j) Chairman, Federal Board of Revenue - Member (k) Director General, Financial Monitoring Unit - Member (l) National Coordinator, National Counter Terrorism Authority-Member (m) The Director General of the Authority - Member/Secretary (n) Chief Secretary for his nominee not below BPS-21 of each province including Azad Jammu and Kashmir and Gilgit Baitistan-Member (o) Any other member as recommended by the Prime Minister." }

def namlcftaProcedureText : StatutoryText :=
  { act := "National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023"
    citation := "Section 5(1)-(4)"
    pdfFile := namlcftaPdf
    pdfPage := 5
    verbatim := "5. Procedures of Authority.-(1) The Authority may meet any time on requisition of the Chairman or at requisition of at least fifty percent of the members. Provided however, the Authority shall meet at least twice a year. (2) The quorum of the Authority’s meeting shall be fifty percent of the total membership. (3) A meeting of the Authority shall be presided over by the Chairman. In the absence of the Chairman, a member nominated by the Chairman shall preside over the meeting. A meeting of the Authority may also be convened virtually. (4) The Director General shall, at least five days prior to the meeting, circulate to all the members working papers of each agenda item to be discussed in the meeting alongwith proposed actions on which decisions of the Authority is required. All decisions in the meeting shall be made with majority of the present members. The Chairman or the member presiding the meeting, as the case may be, shall not have second vote." }

def namlcftaChairmanTermText : StatutoryText :=
  { act := "National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023"
    citation := "Section 7(1)"
    pdfFile := namlcftaPdf
    pdfPage := 6
    verbatim := "7. Chairman of the Authority.-(1) There shall be a Chairman of the Authority to be appointed by the Prime Minister for term of three years on such terms and conditions as may be prescribed. The Chairman shall be eligible fur reappointment for another term." }

def namlcftaDGTermText : StatutoryText :=
  { act := "National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023"
    citation := "Section 9(1)"
    pdfFile := namlcftaPdf
    pdfPage := 7
    verbatim := "9. Director General of the Authority.-(1) There shall be a Director General of the Authority appointed by the Prime Minister upon recommendation of the Authority. The Director General shall be appointed for a term of three years. A Director General shall be eligible for reappointment provided that his age shall not exceed sixty-five years at the time of appointment or re-appointment, as the case may be and, in case he achieves the age of sixty-five during the term, he shall be deemed retired." }

/-- National Anti-Money Laundering and Counter Financing of Terrorism Authority (Act LIII of 2023):
seats are open-ended (`none, none`) due to s. 4(1)(n) (each province incl. AJK & GB, note Gazette
typos `"for his nominee"` and `"Gilgit Baitistan"`) and s. 4(1)(o) (`"Any other member as
recommended by the Prime Minister"`). Quorum is 50% of total membership (`.fraction 1 2 true false`,
s. 5(2); ceiling rounding by plain reading since silent on rounding; nominee presides in Chairman's
absence and virtual meetings are expressly permitted, s. 5(3)). **Express casting-vote bar:** s. 5(4)
affirmatively prohibits a second/casting vote (`"shall not have second vote"`). Meets at least twice
a year (s. 5(1)); annual report to Federal Government (s. 16). The appointed Chairman serves 3 years
eligible for one further term (s. 7(1), Gazette typo `"fur"`); the Director General (Member/Secretary,
s. 9(1)) serves 3-year renewable terms subject to mandatory retirement at age 65 (`namlcftaDGTenure`). -/
def namlcftaAuthority : StatutoryBoard :=
  { name := "National Anti-Money Laundering and Counter Financing of Terrorism Authority"
    act := "National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023"
    bodyName := "Authority"
    minSeats := none
    maxSeats := none
    quorum := .fraction 1 2 true false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := some 2, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 2 }

/-- Tenure rule for the NAMLCFTA Director General (Member/Secretary) under s. 9(1): 3-year
renewable terms with mandatory retirement upon attaining age 65. -/
def namlcftaDGTenure : TenureRule :=
  { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
    retirementAge := some 65 }

/-! ### 4.22 National Book Foundation Act, 1972 -/

def nbfCompositionStartText : StatutoryText :=
  { act := "National Book Foundation Act, 1972"
    citation := "Section 4(1)(1)-(5)"
    pdfFile := nbfPdf
    pdfPage := 2
    verbatim := "4. Constitution of the Foundation.-(1) The management, overall control and supervision of the affairs of the Foundation shall vest in a Board of Governors consisting of the following members, namely:- (1) the Minister for Education and Provincial Coordination, who shall also be the chairman of the Board; (2) the Secretary, Ministry of Education and Provincial Coordination; (3) one representative of each of the Provinces; (4) one representative of the areas not forming part of any province, to be appointed by the Federal Government; (5) a representative of the University Grants Commission;" }

def nbfCompositionAndTermText : StatutoryText :=
  { act := "National Book Foundation Act, 1972"
    citation := "Section 4(1)(6)-(9), (2)"
    pdfFile := nbfPdf
    pdfPage := 3
    verbatim := "(6) the Chairman, Committee of Chairmen of Education Board; (7) (i) five persons to be appointed by the Federal Government from amongst eminent educationists scholars, scientists, men of letters and persons connected with education or the production of books; (ii) five representatives of whom one shall be a female to be elected by the National Assembly of Pakistan from amongst themselves; (8) the Managing Director of the Foundation, to be appointed by the Federal Government; and (9) the Secretary of the Foundation, to be appointed by the Federal Government. (2) The members of the Board of Governors, other than the ex-officio members, shall hold office for three years and shall be eligible for re-appointment." }

/-- National Book Foundation Board of Governors (Act XIX of 1972): s. 4(1) enumerates 17 fixed
seats plus `(3) one representative of each of the Provinces` (21 with 4 Provinces; because the Act
does not state `"four"`, `minSeats := none, maxSeats := none`). Quorum, voting, and meeting cadence
are omitted from the Act and left to rules under s. 8 (`.delegatedToRules`, `hasCastingVote :=
false`, `meetingsPerYearMin := none`). Non-ex-officio members serve uncapped renewable 3-year terms
(s. 4(2)). -/
def nbfBoard : StatutoryBoard :=
  { name := "National Book Foundation"
    act := "National Book Foundation Act, 1972"
    bodyName := "Board of Governors"
    minSeats := none
    maxSeats := none
    quorum := .delegatedToRules
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Explicitly counted non-provincial seats on the NBF Board of Governors under s. 4(1). -/
def nbfNonProvincialSeats : Nat := 17

/-- NBF Board strength with Pakistan's four constitutional Provinces (`17 + 4 = 21`). -/
def nbfFourProvinceSeats : Nat := nbfNonProvincialSeats + 4

/-! ### 4.23 National Civic Education Commission Act, 2018 -/

def ncecCompositionStartText : StatutoryText :=
  { act := "National Civic Education Commission Act, 2018"
    citation := "Section 4(1)(a)"
    pdfFile := ncecPdf
    pdfPage := 2
    verbatim := "4. Composition of the Commission. ___ (1) The management, overall control and supervision of the affairs of the Commission shall vest in a Board of Governors consisting of the following members: (a) the Minister for Federal Education and Professional Training, who shall be the Chairman of the Board;" }

def ncecCompositionAndMeetingsText : StatutoryText :=
  { act := "National Civic Education Commission Act, 2018"
    citation := "Sections 4(1)(b)-(g), 4(2), 5(2), 6(1)-(2)"
    pdfFile := ncecPdf
    pdfPage := 3
    verbatim := "(b) three Members of the Senate nominated by the Chairman Senate; (c) three members of the National Assembly nominated by the Speaker National Assembly; (d) one member from each Provincial Assembly nominated by Speaker of respective Assembly; (e) three civic education experts nominated by the Government; (f) two representatives from media; and (g) the Director General of the Commission, who shall be the Secretary of the Board. (2) The members of the Board of Governors, other than the ex-officio members, shall hold office for three years and shall be eligible for re-appointment. | (2) The Director General of the Commission shall be appointed for a term of three years. 6. Meetings of the Commission. ___ (1) The meetings of the Commission shall be held quarterly, and shall be presided over by the Chairperson or, in his absence, by a member nominated by the Chairperson for the purpose. One third of the total members shall constitute the quorum and no quorum shall be necessary for adjourning the meeting. (2) All decisions of the Commission shall be taken with simple majority of the members of the Commission present in the meeting. The Chairperson shall have a casting vote in case of a tie." }

/-- National Civic Education Commission Board of Governors (Act XIV of 2018): s. 4(1) enumerates 13
fixed seats plus `(d) one member from each Provincial Assembly` (17 with 4 Provinces; because the
Act does not state `"four"`, `minSeats := none, maxSeats := none`). Quorum is one-third of total
members (`.fraction 1 3 true false`, s. 6(1); ceiling rounding by plain reading since silent on
rounding; no quorum required to adjourn; Chairperson-nominated member presides in the Chairperson's
absence). Non-ex-officio members serve uncapped renewable 3-year terms (s. 4(2); DG also 3 years,
s. 5(2)). **Casting-vote scope:** s. 6(2) confers the casting vote textually on `"The Chairperson"`
rather than on a nominated substitute presiding under s. 6(1) (`hasCastingVote` is a body-level
existence flag). Quarterly meetings (4/yr, s. 6(1)), with decisions circulated for confirmation
within 15 days (s. 6(3)). -/
def ncecBoard : StatutoryBoard :=
  { name := "National Civic Education Commission"
    act := "National Civic Education Commission Act, 2018"
    bodyName := "Board of Governors"
    minSeats := none
    maxSeats := none
    quorum := .fraction 1 3 true false
    tenure := some { termYears := 3, isCeiling := false, maxTerms := none, isLifetimeCap := false,
                     retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 4 }

/-- Explicitly counted non-provincial seats on the NCEC Board of Governors under s. 4(1). -/
def ncecNonProvincialSeats : Nat := 13

/-- NCEC Board strength with Pakistan's four constitutional Provinces (`13 + 4 = 17`). -/
def ncecFourProvinceSeats : Nat := ncecNonProvincialSeats + 4

/-! ### 4.24 National Command Authority Act, 2010 -/

def ncaCompositionAndMeetingsText : StatutoryText :=
  { act := "National Command Authority Act, 2010"
    citation := "Sections 3(3)-(5), 6(1)"
    pdfFile := ncaPdf
    pdfPage := 4
    verbatim := "(3) The Chairman of the Authority shall be the Prime Minister of Pakistan. (4) The other members of the Authority shall be the, (a) Minister for Foreign Affairs; (b) Minister for Defence; (c) Minister for Finance; (d) Minister for Interior; (e) Chief of the Army Staff concurrently the Chief of the Defense Forces; | (f) Chief of Naval Staff; * (g) Chief of Air Staff.; and (h) Commander of the National Strategic Command. (5) The Director General Strategic Plans Division shall act as the Secretary of the Authority. | 6. Meetings of the Authority.__ (1) The Authority shall meet at such time and place and in such manner as may be prescribed." }

/-- National Command Authority (Act V of 2010, as amended by Act LI of 2016 and Act XLVIII of 2026
w.e.f. 27 November 2025): Act XLVIII of 2026 omitted the Chairman Joint Chiefs of Staff Committee,
designated COAS concurrently as Chief of the Defense Forces, and added `(h) Commander of the
National Strategic Command`, preserving the exact statutory strength of 9 ex-officio members
(Prime Minister + 4 Federal Ministers + COAS/CDF + CNS + CAS + Commander National Strategic
Command; DG Strategic Plans Division serves as Secretary under s. 3(5) and is not listed as a
member). Meetings and quorum are delegated to rules (`.delegatedToRules`, s. 6(1)); all seats are
ex-officio (`tenure := none`); no statutory casting vote or meeting cadence. -/
def ncaAuthority : StatutoryBoard :=
  { name := "National Command Authority"
    act := "National Command Authority Act, 2010"
    bodyName := "Authority"
    minSeats := some 9
    maxSeats := some 9
    quorum := .delegatedToRules
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := none }

/-! ### Master registry list -/

/-- All twenty-four federal statutory governing bodies in Part B, ordered alphabetically by statute. -/
def boardsB : List StatutoryBoard :=
  [ ahpcCouncil
  , appcBoard
  , circBoard
  , dhaiGoverningBody
  , diprapAuthority
  , erraCouncil
  , epzaBoard
  , fbiseBoard
  , fbrBoard
  , fgehaBoard
  , fpscCommission
  , gpaBoard
  , hitBoard
  , hecCommission
  , irsaAuthority
  , ibccBoard
  , icpBoard
  , kofhaBoard
  , ljcpCommission
  , nafsaBoard
  , namlcftaAuthority
  , nbfBoard
  , ncecBoard
  , ncaAuthority ]

/-! ## 5. Universal zero-axiom registry invariants -/

/-- Predicate helper: `p` holds for every natural number `n ≤ hi`. -/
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

/-- Whether a quorum rule delegates quorum to subordinate rules/regulations rather than stating a
statutory rule in the Act. -/
def QuorumRule.isDelegated : QuorumRule → Bool
  | .delegatedToRules => true
  | _ => false

/-- Predicate helper: for every permitted size `n ≥ lo`, any non-delegated rule must be well-formed
at `n` (`wellFormedBool n = true`), yield a defined positive quorum `c ≤ n`, and be exact (`c` with
Chair satisfies `metBy`, `c - 1` does not); delegated rules have no statutory quorum count and pass
vacuously. -/
def sizeQuorumExact (q : QuorumRule) (lo n : Nat) : Bool :=
  decide (n < lo) || q.isDelegated ||
    (q.wellFormedBool n &&
      match q.countAt n with
      | some c =>
        decide (0 < c) && decide (c ≤ n) && q.metBy n c true && !q.metBy n (c - 1) true
      | none => false)

/-- Boolean list-uniqueness check (constructively decidable without `Classical`). -/
def allDistinct : List String → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x == y)) && allDistinct xs

/-- **Registry size.** Part B registers exactly twenty-four federal statutory governing bodies. -/
theorem boardsB_count : boardsB.length = 24 := by
  decide

/-- Every institution name and every enabling Act title in Part B is unique across the 24 entries. -/
theorem all_names_and_acts_distinct :
    allDistinct (boardsB.map (·.name)) = true ∧
    allDistinct (boardsB.map (·.act)) = true := by
  decide

private theorem quorums_positive_check :
    ∀ b ∈ boardsB,
      (match minQuorum b with
        | some q => decide (0 < q)
        | none => true) = true := by
  decide

/-- **Quorum positivity.** Every statutory minimum quorum computed in Part B requires at least one
member. -/
theorem all_quorums_positive :
    ∀ b ∈ boardsB, ∀ q : Nat, minQuorum b = some q → 0 < q := by
  intro b hb q hq
  have h := quorums_positive_check b hb
  rw [hq] at h
  exact of_decide_eq_true h

private theorem fraction_round_up_check :
    ∀ b ∈ boardsB,
      (match b.quorum with
        | .fraction num den ru _ =>
          ru && decide (0 < num) && decide (num ≤ den) && decide (0 < den)
        | _ => true) = true := by
  decide

/-- **Ceiling-rounding invariant.** Every fractional quorum in Part B uses ceiling division
(`roundUp = true`). -/
theorem all_fraction_quorums_round_up :
    ∀ b ∈ boardsB, ∀ (num den : Nat) (ru rc : Bool),
      b.quorum = .fraction num den ru rc → ru = true := by
  intro b hb num den ru rc hq
  have h := fraction_round_up_check b hb
  rw [hq] at h
  exact band_left (band_left (band_left h))

/-- **Proper fractions.** Every fractional quorum in Part B satisfies `0 < num ≤ den` with `0 < den`. -/
theorem all_fraction_rules_proper :
    ∀ b ∈ boardsB, ∀ (num den : Nat) (ru rc : Bool),
      b.quorum = .fraction num den ru rc → 0 < num ∧ num ≤ den ∧ 0 < den := by
  intro b hb num den ru rc hq
  have h := fraction_round_up_check b hb
  rw [hq] at h
  have hden := of_decide_eq_true (band_right h)
  have h1 := band_left h
  have hle := of_decide_eq_true (band_right h1)
  have hnum := of_decide_eq_true (band_right (band_left h1))
  exact ⟨hnum, hle, hden⟩

private theorem tenures_positive_check :
    ∀ b ∈ boardsB,
      (match b.tenure with
        | some t =>
          decide (0 < t.termYears) &&
            (match t.maxTerms with
              | some k => decide (0 < k)
              | none => true)
        | none => true) = true := by
  decide

/-- **Tenure positivity.** Every statutory term fixed in Part B runs for at least one year. -/
theorem all_tenures_positive :
    ∀ b ∈ boardsB, ∀ t : TenureRule, b.tenure = some t → 0 < t.termYears := by
  intro b hb t ht
  have h := tenures_positive_check b hb
  rw [ht] at h
  exact of_decide_eq_true (band_left h)

/-- **Term-cap positivity.** Every statutory cap on re-appointment allows at least one term. -/
theorem all_term_caps_positive :
    ∀ b ∈ boardsB, ∀ (t : TenureRule) (k : Nat),
      b.tenure = some t → t.maxTerms = some k → 0 < k := by
  intro b hb t k ht hk
  have h := tenures_positive_check b hb
  rw [ht] at h
  have h2 := band_right h
  rw [hk] at h2
  exact of_decide_eq_true h2

private theorem seat_bounds_coherent_check :
    ∀ b ∈ boardsB,
      ((match b.minSeats with | some lo => decide (0 < lo) | none => true) &&
       (match b.maxSeats with | some hi => decide (0 < hi) | none => true) &&
       (match b.minSeats, b.maxSeats with
         | some lo, some hi => decide (lo ≤ hi)
         | _, _ => true)) = true := by
  decide

/-- **Seat-bound coherence.** Every stated lower or upper seat bound in Part B is positive, and
whenever both bounds are stated, `minSeats ≤ maxSeats`. -/
theorem all_seat_bounds_coherent :
    ∀ b ∈ boardsB,
      (∀ lo : Nat, b.minSeats = some lo → 0 < lo) ∧
      (∀ hi : Nat, b.maxSeats = some hi → 0 < hi) ∧
      (∀ lo hi : Nat, b.minSeats = some lo → b.maxSeats = some hi → lo ≤ hi) := by
  intro b hb
  have h := seat_bounds_coherent_check b hb
  have h12 := band_left h
  have h3 := band_right h
  have h1 := band_left h12
  have h2 := band_right h12
  refine ⟨?_, ?_, ?_⟩
  · intro lo hlo; rw [hlo] at h1; exact of_decide_eq_true h1
  · intro hi hhi; rw [hhi] at h2; exact of_decide_eq_true h2
  · intro lo hi hlo hhi; rw [hlo, hhi] at h3; exact of_decide_eq_true h3

private theorem quorums_feasible_min_check :
    ∀ b ∈ boardsB,
      (match b.minSeats, minQuorum b with
        | some lo, some q => decide (q ≤ lo)
        | _, _ => true) = true := by
  decide

/-- **Feasibility at minimum strength.** Whenever a board specifies a lower seat bound and a
computable minimum quorum, that quorum never exceeds the minimum membership. -/
theorem all_quorums_feasible_at_minSeats :
    ∀ b ∈ boardsB, ∀ lo q : Nat, b.minSeats = some lo → minQuorum b = some q → q ≤ lo := by
  intro b hb lo q hlo hq
  have h := quorums_feasible_min_check b hb
  rw [hlo, hq] at h
  exact of_decide_eq_true h

private theorem min_le_max_quorum_check :
    ∀ b ∈ boardsB,
      (match minQuorum b, maxQuorum b with
        | some qMin, some qMax => decide (qMin ≤ qMax)
        | _, _ => true) = true := by
  decide

/-- **Quorum-bound monotonicity.** Wherever both `minQuorum` and `maxQuorum` are defined,
`minQuorum ≤ maxQuorum`. -/
theorem all_minQuorum_le_maxQuorum :
    ∀ b ∈ boardsB, ∀ qMin qMax : Nat,
      minQuorum b = some qMin → maxQuorum b = some qMax → qMin ≤ qMax := by
  intro b hb qMin qMax hmin hmax
  have h := min_le_max_quorum_check b hb
  rw [hmin, hmax] at h
  exact of_decide_eq_true h

private theorem seat_ranges_exact_check :
    ∀ b ∈ boardsB,
      (match b.minSeats, b.maxSeats with
        | some lo, some hi => allUpTo (sizeQuorumExact b.quorum lo) hi
        | _, _ => true) = true := by
  decide

/-- **Feasibility, well-formedness, and exact tightness across every permitted board size.** For
every bounded board in Part B (`lo ≤ n ≤ hi`) with a defined statutory quorum `q`, the rule is
well-formed at `n`, `q` is positive and at most `n`, satisfied by `q` members with the Chair, and
NOT satisfied by `q - 1` members even with the Chair. -/
theorem all_seat_ranges_quorum_feasible_and_tight :
    ∀ b ∈ boardsB, ∀ lo hi : Nat, b.minSeats = some lo → b.maxSeats = some hi →
      ∀ n q : Nat, lo ≤ n → n ≤ hi → b.quorum.countAt n = some q →
        b.quorum.wellFormedBool n = true ∧
        0 < q ∧ q ≤ n ∧ b.quorum.metBy n q true = true ∧
        b.quorum.metBy n (q - 1) true = false := by
  intro b hb lo hi hlo hhi n q hln hnh hq
  have h := seat_ranges_exact_check b hb
  rw [hlo, hhi] at h
  have h2 : sizeQuorumExact b.quorum lo n = true := allUpTo_spec _ hi h n hnh
  have hndel : b.quorum.isDelegated = false := by
    cases hqr : b.quorum with
    | delegatedToRules => rw [hqr] at hq; exact Option.noConfusion hq
    | fixedCount _ _ => rfl
    | fraction _ _ _ _ => rfl
    | strictMajority _ => rfl
  unfold sizeQuorumExact at h2
  rw [decide_eq_false (Nat.not_lt_of_le hln), hndel, hq] at h2
  have hpair : (b.quorum.wellFormedBool n &&
      (decide (0 < q) && decide (q ≤ n) && b.quorum.metBy n q true &&
        !b.quorum.metBy n (q - 1) true)) = true := h2
  have hwf := band_left hpair
  have hbody := band_right hpair
  have hnot := band_right hbody
  have h123 := band_left hbody
  have hmet := band_right h123
  have h12 := band_left h123
  refine ⟨hwf, of_decide_eq_true (band_left h12), of_decide_eq_true (band_right h12), hmet, ?_⟩
  cases hm : b.quorum.metBy n (q - 1) true with
  | false => rfl
  | true => rw [hm] at hnot; exact Bool.noConfusion hnot

private theorem term_band_check :
    ∀ b ∈ boardsB,
      (match b.tenure with
        | some t => decide (2 ≤ t.termYears) && decide (t.termYears ≤ 4)
        | none => true) = true := by
  decide

/-- **Term band.** Every fixed appointed-member term in Part B lies between two and four years
inclusive. -/
theorem all_terms_between_two_and_four_years :
    ∀ b ∈ boardsB, ∀ t : TenureRule, b.tenure = some t → 2 ≤ t.termYears ∧ t.termYears ≤ 4 := by
  intro b hb t ht
  have h := term_band_check b hb
  rw [ht] at h
  exact ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩

private theorem capped_service_band_check :
    ∀ b ∈ boardsB,
      (match b.tenure with
        | some t =>
          match maxServiceYears t with
          | some m => decide (3 ≤ m) && decide (m ≤ 8)
          | none => true
        | none => true) = true := by
  decide

/-- **Service band.** Wherever an Act in Part B caps the number of terms, the statutory capped
service (`maxServiceYears`, representing lifetime service when `isLifetimeCap = true` and default
continuous/consecutive service when `isLifetimeCap = false`) runs from three years (FPSC) to eight
years (HEC). -/
theorem all_capped_service_between_three_and_eight_years :
    ∀ b ∈ boardsB, ∀ (t : TenureRule) (m : Nat),
      b.tenure = some t → maxServiceYears t = some m → 3 ≤ m ∧ m ≤ 8 := by
  intro b hb t m ht hm
  have h := capped_service_band_check b hb
  rw [ht] at h
  change (match maxServiceYears t with
    | some m => decide (3 ≤ m) && decide (m ≤ 8)
    | none => true) = true at h
  rw [hm] at h
  exact ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩

private theorem meetings_positive_check :
    ∀ b ∈ boardsB,
      (match b.meetingsPerYearMin with
        | some m => decide (0 < m)
        | none => true) = true := by
  decide

/-- **Positive meeting floor.** Every statutory annual meeting requirement in Part B mandates at
least one meeting per year. -/
theorem all_meetings_min_positive :
    ∀ b ∈ boardsB, ∀ m : Nat, b.meetingsPerYearMin = some m → 0 < m := by
  intro b hb m hm
  have h := meetings_positive_check b hb
  rw [hm] at h
  exact of_decide_eq_true h

/-! ## 6. Comparative censuses and per-authority theorems -/

/-! ### 6.1 Registry-wide comparative censuses -/

/-- **Quorum-regime partition.** Across the 24 bodies in Part B, 6 fix a constant member count, 5
use a ceiling-rounded fraction, 4 require a strict majority, and 9 delegate quorum to rules or
regulations (`6 + 5 + 4 + 9 = 24`). -/
theorem quorum_regime_census :
    boardsB.filter (fun b => match b.quorum with | .fixedCount _ _ => true | _ => false) =
      [appcBoard, gpaBoard, hitBoard, hecCommission, irsaAuthority, icpBoard] ∧
    boardsB.filter (fun b => match b.quorum with | .fraction _ _ _ _ => true | _ => false) =
      [ahpcCouncil, diprapAuthority, ibccBoard, namlcftaAuthority, ncecBoard] ∧
    boardsB.filter (fun b => match b.quorum with | .strictMajority _ => true | _ => false) =
      [circBoard, dhaiGoverningBody, fgehaBoard, nafsaBoard] ∧
    boardsB.filter (fun b => match b.quorum with | .delegatedToRules => true | _ => false) =
      [erraCouncil, epzaBoard, fbiseBoard, fbrBoard, fpscCommission, kofhaBoard, ljcpCommission,
       nbfBoard, ncaAuthority] := by
  decide

/-- **Chair-presence requirement.** Five Acts in Part B make the Chair (or named presiding
office-holder/nominee) an indispensable element of the quorum: APPC, DIPRAP, Gwadar Port Authority,
IRSA (which further requires 2 other *voting-entitled* members, `irsaQuorumMet`), and NAFSA (which
further requires an MNFSR representative, `nafsaQuorumMet`). -/
theorem chair_required_boards :
    boardsB.filter (fun b => b.quorum.requiresChair) =
      [appcBoard, diprapAuthority, gpaBoard, irsaAuthority, nafsaBoard] := by
  decide

/-- **Casting-vote census (body-level existence flag).** Ten of the twenty-four organs confer a
casting vote in their enabling Act; fourteen do not (including NAMLCFTA, which affirmatively
prohibits a second vote under s. 5(4)).

**Scope note:** `hasCastingVote` is a **body-level existence flag**, NOT a claim that every
presiding substitute exercises a casting vote or that it covers every question. Contrast Acts that
expressly grant the casting vote to the presiding officer/substitute (APPC s. 9(5), CIRC s. 14(4),
DIPRAP s. 6(4), HIT s. 5(3), HEC s. 9(4), ICP s. 18(4)) with:
* **FGEHA s. 5(3)–(4)** and **NCEC s. 6(1)–(2)** (as well as ERRA s. 14(4)), which textually
  reserve the casting vote to `"the Chairman"` / `"The Chairperson"` even when a substitute presides
  in their absence; and
* **IRSA s. 8(2)**, which limits the Chairman's casting vote to `"Any question in respect of
  implementation of Water Accord"`. -/
theorem casting_vote_census :
    boardsB.filter (·.hasCastingVote) =
      [appcBoard, circBoard, diprapAuthority, erraCouncil, fgehaBoard, hitBoard, hecCommission,
       irsaAuthority, icpBoard, ncecBoard] ∧
    (boardsB.filter (fun b => !b.hasCastingVote)).length = 14 := by
  decide

/-- **Meeting-frequency census.** Twelve Acts fix a minimum annual cadence — monthly (IRSA),
bi-monthly (FBR), quarterly (5 bodies), three times/year (APPC), semi-annual (2 bodies), and annual
(2 bodies) — while twelve leave scheduling to the Chair or subordinate rules. -/
theorem meeting_frequency_census :
    boardsB.filter (fun b => b.meetingsPerYearMin == some 12) = [irsaAuthority] ∧
    boardsB.filter (fun b => b.meetingsPerYearMin == some 6) = [fbrBoard] ∧
    boardsB.filter (fun b => b.meetingsPerYearMin == some 4) =
      [ahpcCouncil, erraCouncil, gpaBoard, nafsaBoard, ncecBoard] ∧
    boardsB.filter (fun b => b.meetingsPerYearMin == some 3) = [appcBoard] ∧
    boardsB.filter (fun b => b.meetingsPerYearMin == some 2) =
      [hecCommission, namlcftaAuthority] ∧
    boardsB.filter (fun b => b.meetingsPerYearMin == some 1) =
      [dhaiGoverningBody, ibccBoard] ∧
    (boardsB.filter (fun b => b.meetingsPerYearMin.isNone)).length = 12 := by
  decide

/-- **Tenure-regime census.** Two bodies impose absolute lifetime caps (FPSC: 3y × 1 ordinary
members; HEC: 4y × 2), six cap continuous/consecutive runs at 3y × 2 = 6y (noting NAFSA s. 4(4)
caps *consecutive* terms only, and GPA/KoFHA allow executive term variation or shorter renewals),
nine fix a term without capping re-appointment, and seven fix no statutory member term
(`2 + 6 + 9 + 7 = 24`). -/
theorem tenure_regime_census :
    boardsB.filter (fun b =>
      match b.tenure with | some t => t.isLifetimeCap | none => false) =
      [fpscCommission, hecCommission] ∧
    boardsB.filter (fun b =>
      match b.tenure with | some t => t.maxTerms.isSome && !t.isLifetimeCap | none => false) =
      [gpaBoard, ibccBoard, kofhaBoard, ljcpCommission, nafsaBoard, namlcftaAuthority] ∧
    boardsB.filter (fun b =>
      match b.tenure with | some t => t.maxTerms.isNone | none => false) =
      [ahpcCouncil, circBoard, epzaBoard, fbiseBoard, hitBoard, irsaAuthority, icpBoard,
       nbfBoard, ncecBoard] ∧
    boardsB.filter (fun b => b.tenure.isNone) =
      [appcBoard, dhaiGoverningBody, diprapAuthority, erraCouncil, fbrBoard, fgehaBoard,
       ncaAuthority] := by
  decide

/-- **Seat-bound architecture census.** Eight enabling Acts fix an exact seat count (noting
`hitBoard` records the 1997 Act base text, subject to DIPRAP s. 20), three fix a bounded range
(noting `icpBoard`'s `11..13` bounds realize only `11` or `13` via s. 12(1)'s `"increase by two"`
proviso), two fix a floor only, one fixes a ceiling only, and ten leave total seats open
(`8 + 3 + 2 + 1 + 10 = 24`). -/
theorem seat_bound_architecture_census :
    boardsB.filter (fun b => b.minSeats.isSome && b.minSeats == b.maxSeats) =
      [appcBoard, dhaiGoverningBody, fgehaBoard, gpaBoard, hitBoard, irsaAuthority, nafsaBoard,
       ncaAuthority] ∧
    boardsB.filter (fun b =>
      match b.minSeats, b.maxSeats with | some lo, some hi => decide (lo < hi) | _, _ => false) =
      [circBoard, icpBoard, kofhaBoard] ∧
    boardsB.filter (fun b => b.minSeats.isSome && b.maxSeats.isNone) =
      [erraCouncil, fbrBoard] ∧
    boardsB.filter (fun b => b.minSeats.isNone && b.maxSeats.isSome) =
      [epzaBoard] ∧
    (boardsB.filter (fun b => b.minSeats.isNone && b.maxSeats.isNone)).length = 10 := by
  decide

/-! ### 6.2 Per-authority governance theorems -/

/-- **AHPC (2022):** Under ss. 2(1)(k), 3(3)(f), and 7(4), ex-officio members do not vote and
co-opted advisory committee chairs vote *only* on issues of their own discipline, so the
voting-eligible denominator (and thus the 2/3 ceiling quorum) varies by agenda item: 7 voting
members suffice on an unrelated item with 10 voting-eligible members (`metBy 10 7 false = true`),
yet FAIL when a co-opted disciplinary chair votes on their discipline (`11` voting-eligible,
`countAt 11 = some 8`, `metBy 11 7 true = false`, `metBy 11 8 false = true`). -/
theorem ahpc_two_thirds_voting_quorum :
    ahpcCouncil.quorum.countAt 10 = some 7 ∧
    ahpcCouncil.quorum.countAt 11 = some 8 ∧
    ahpcCouncil.quorum.countAt 12 = some 8 ∧
    ahpcCouncil.quorum.metBy 10 6 true = false ∧
    ahpcCouncil.quorum.metBy 10 7 false = true ∧
    ahpcCouncil.quorum.metBy 11 7 true = false ∧
    ahpcCouncil.quorum.metBy 11 8 false = true := by
  decide

/-- **APP Corporation (2002, Ord. LXXX of 2002):** Under s. 9(2), without the Chairman even all 11
Board members cannot form a quorum (notwithstanding s. 9(3)'s alternate-presider provision); 6
members including the Chairman suffice, while 5 do not. -/
theorem appc_quorum_requires_chairman :
    minQuorum appcBoard = some 6 ∧
    appcBoard.quorum.metBy 11 11 false = false ∧
    appcBoard.quorum.metBy 11 6 true = true ∧
    appcBoard.quorum.metBy 11 5 true = false := by
  decide

/-- **CIRC (2000, am. 2005):** Across the 11-to-15 director range (7 ex-officio after Act 3 of 2005
plus 4–8 private-sector directors), strict-majority quorum runs monotonically from 6 to 8. -/
theorem circ_quorum_across_range :
    minQuorum circBoard = some 6 ∧
    maxQuorum circBoard = some 8 ∧
    circBoard.quorum.countAt 12 = some 7 ∧
    circBoard.quorum.countAt 13 = some 7 ∧
    circBoard.quorum.countAt 14 = some 8 ∧
    circPostTermCoolingOffYears = 2 := by
  decide

/-- **DHA Islamabad (2013, am. 2023):** Both the 7-seat Governing Body and the 6-seat Executive
Board share an identical strict-majority quorum threshold of 4 members, while the Executive Board's
co-opted residents serve under an express 5-year ceiling term (`isCeiling = true`). -/
theorem dhai_governing_body_and_exec_board :
    minQuorum dhaiGoverningBody = some 4 ∧
    dhaiGoverningBody.quorum.countAt dhaiExecutiveBoardSeats = some 4 ∧
    dhaiExecutiveBoardCoOptedTenure.isCeiling = true ∧
    dhaiExecutiveBoardCoOptedTenure.termYears = 5 := by
  decide

/-- **DIPRAP (2026):** Under the explicit **inclusive all-seats 2/3 modeling interpretation** of
s. 6(4), quorum requires `⌈2/3 × totalSeats⌉` including the Chairman (or nominee/Acting Chair): 12
at 18 seats and 13 at 19 seats, and even full attendance without the Chair fails (contrast the
alternative exclusive-of-Chair readings noted on `diprapAuthority`, where Chair + 12 of 18 differs
from Chair + 13 of 19). The Chairman's asymmetric 3+2 term totals 5 years with a 62-year
appointment age cap, and s. 20(1)(a)–(j) enumerates 10 named DPE Governing Board offices. -/
theorem diprap_quorum_and_chairman_term :
    diprapAuthority.quorum.countAt 18 = some 12 ∧
    diprapAuthority.quorum.countAt 19 = some 13 ∧
    diprapAuthority.quorum.metBy 18 18 false = false ∧
    diprapAuthority.quorum.metBy 19 12 true = false ∧
    diprapAuthority.quorum.metBy 19 13 true = true ∧
    diprapChairmanInitialTermYears + diprapChairmanExtensionYears = 5 ∧
    diprapChairmanMaxAppointmentAge = 62 ∧
    diprapDpeBoardNamedOffices = 10 := by
  decide

/-- **ERRA (2011):** Council has a statutory floor of 15 seats (expandable only upward by
notification), quarterly meetings, a Chairperson's casting vote, and a delegated quorum. -/
theorem erra_council_floor_and_cadence :
    erraCouncil.minSeats = some 15 ∧
    erraCouncil.maxSeats = none ∧
    erraCouncil.quorum = .delegatedToRules ∧
    erraCouncil.hasCastingVote = true ∧
    erraCouncil.meetingsPerYearMin = some 4 := by
  decide

/-- **EPZA (1980):** Upper-bounded-only Board (≤ 9 members including Chairman), 3-year term at
Federal Government pleasure, and delegated quorum. -/
theorem epza_ceiling_seats_and_tenure :
    epzaBoard.minSeats = none ∧
    epzaBoard.maxSeats = some 9 ∧
    epzaBoard.tenure.map (·.termYears) = some 3 ∧
    epzaBoard.quorum = .delegatedToRules := by
  decide

/-- **FBISE (1975, am. 2017 & 2025):** 21 non-provincial seats yield 25 seats across four
Provinces; quorum is expressly delegated to regulations; Chairman renewals use a 3-year ceiling. -/
theorem fbise_strength_and_chairman_renewal :
    fbiseFourProvinceSeats = 25 ∧
    fbiseBoard.quorum = .delegatedToRules ∧
    fbiseChairmanRenewalTenure.isCeiling = true ∧
    fbiseChairmanRenewalTenure.termYears = 3 := by
  decide

/-- **FBR (2007):** At least 7 members and bi-monthly meetings (6/year) — the second-highest
statutory meeting cadence in Part B after IRSA's monthly mandate. -/
theorem fbr_floor_and_bimonthly_cadence :
    fbrBoard.minSeats = some 7 ∧
    fbrBoard.maxSeats = none ∧
    fbrBoard.meetingsPerYearMin = some 6 ∧
    fbrBoard.meetingsPerYearMin ≠ irsaAuthority.meetingsPerYearMin := by
  decide

/-- **FGEHA (2020):** 11 ex-officio members with strict-majority quorum of 6 and casting vote; the
Director General (Board Secretary) faces a 3+2 year tenure capped by age 60. -/
theorem fgeha_board_and_dg_caps :
    minQuorum fgehaBoard = some 6 ∧
    fgehaBoard.quorum.metBy 11 5 true = false ∧
    fgehaBoard.quorum.metBy 11 6 false = true ∧
    fgehaDGInitialTermYears + fgehaDGExtensionYears = 5 ∧
    fgehaDGRetirementAge = 60 := by
  decide

/-- **FPSC (1977, am. 2000 & 2006) — ordinary members:** Single non-renewable 3-year
lifetime-capped term with hard retirement at age 65 for **ordinary members** (s. 4(1) main clause):
appointed at 60 → 3 years; at 63 → 2 years; at 64 → 1 year; at 65 → 0. (For the retired Supreme /
High Court Judge exception past age 65 under the first proviso to s. 4(1), see
`fpsc_retired_judge_proviso_exception`.) -/
theorem fpsc_single_term_and_retirement_age :
    fpscCommission.tenure.bind maxServiceYears = some 3 ∧
    fpscCommission.tenure.bind (effectiveServiceYears · 60) = some 3 ∧
    fpscCommission.tenure.bind (effectiveServiceYears · 63) = some 2 ∧
    fpscCommission.tenure.bind (effectiveServiceYears · 64) = some 1 ∧
    fpscCommission.tenure.bind (effectiveServiceYears · 65) = some 0 ∧
    fpscMinCommitteeMembers = 2 := by
  decide

/-- **FPSC s. 4(1) first proviso (retired SC/HC Judge exception):** Whereas an ordinary member
appointed at age 65 has zero remaining service (`effectiveServiceYears = some 0`), a retired
Supreme Court or High Court Judge may serve a full 3-year non-renewable term within 5 years of
judicial retirement even past age 65 (passing when `yearsSinceJudicialRetirement ≤ 2`, failing the
full-3-year-within-5-years test at `3` or `5` years post-retirement). -/
theorem fpsc_retired_judge_proviso_exception :
    fpscCommission.tenure.bind (effectiveServiceYears · 65) = some 0 ∧
    fpscRetiredJudgeAppointable 0 = true ∧
    fpscRetiredJudgeAppointable 2 = true ∧
    fpscRetiredJudgeAppointable 3 = false ∧
    fpscRetiredJudgeAppointable 5 = false := by
  decide

/-- **Gwadar Port Authority (2002) & Korangi Fisheries Harbour Authority (1982):** Both port
authorities share the identical default 3-year × 2-term continuous tenure structure (6 years
default continuous max, subject to Prime Ministerial / Federal Government direction otherwise or
shorter renewal discretion under GPA s. 6(4)–(5) and KoFHA s. 6(2)–(3)); GPA additionally fixes
exact 11 seats, quarterly meetings, and a 5-member Chair-inclusive quorum. -/
theorem gpa_and_kofha_shared_tenure_design :
    gpaBoard.tenure = kofhaBoard.tenure ∧
    gpaBoard.tenure.bind maxServiceYears = some 6 ∧
    minQuorum gpaBoard = some 5 ∧
    gpaBoard.quorum.metBy 11 5 true = true ∧
    gpaBoard.quorum.metBy 11 11 false = false := by
  decide

/-- **Heavy Industries Taxila Board (1997 Act base / historical text, am. 2000):** Under the base
1997 Act text, the Board has 6 seats (Chairman + 5), a fixed quorum of 3 (exact half of the Board,
valid even in the Chairman's absence), 4-year uncapped renewable terms, and a presiding casting
vote. Note that this is NOT an unqualified current invariant while DIPRAP Ordinance, 2026
ss. 20(1)–(2), 49, 54 and Schedule row 2 apply (`diprapDpeBoardNamedOffices = 10` named offices
plus co-option amending existing DPE Boards as prescribed by Rules). -/
theorem hit_half_strength_quorum :
    minQuorum hitBoard = some 3 ∧
    2 * 3 = 6 ∧
    hitBoard.quorum.metBy 6 3 false = true ∧
    hitBoard.quorum.metBy 6 2 true = false ∧
    diprapDpeBoardNamedOffices = 10 := by
  decide

/-- **Higher Education Commission (2002, am. 2021):** The unharmonized 2021 amendment leaves s. 6(1)
summing to 18 seats and s. 6(3) to 21 seats; the fixed quorum of 9 is feasible under both (exact
half of 18, below half of 21). Members face an 8-year lifetime cap (4y × 2) while the Chairperson
faces a 4-year lifetime cap (2y × 2). -/
theorem hec_amendment_discrepancy_and_lifetime_caps :
    hecSeatsSubsec1 = 18 ∧ hecSeatsSubsec3 = 21 ∧
    minQuorum hecCommission = some 9 ∧
    hecCommission.quorum.metBy hecSeatsSubsec1 9 false = true ∧
    hecCommission.quorum.metBy hecSeatsSubsec3 9 false = true ∧
    hecCommission.tenure.bind maxServiceYears = some 8 ∧
    maxServiceYears hecChairpersonTenure = some 4 := by
  decide

/-- **Indus River System Authority (1992):** 7 total members (5 voting + 2 non-voting ex-officio),
generic Chair-inclusive headcount gate of 3 (strict majority of the 5 voting members; for the full
s. 7(2) voting-entitlement rule excluding non-voting ex-officio members see
`irsa_quorum_excludes_nonvoting_ex_officio`), annual Chair rotation (with next-in-rotation acting
Chair under s. 4(6)), and the registry's sole monthly meeting mandate (12/year). -/
theorem irsa_voting_quorum_and_monthly_cadence :
    irsaVotingSeats + irsaNonVotingExOfficio = 7 ∧
    minQuorum irsaAuthority = some 3 ∧
    irsaAuthority.quorum.metBy irsaVotingSeats 3 true = true ∧
    irsaAuthority.quorum.metBy irsaVotingSeats 3 false = false ∧
    irsaAuthority.quorum.metBy irsaVotingSeats 2 true = false ∧
    irsaChairmanRotationYears = 1 ∧
    irsaAuthority.meetingsPerYearMin = some 12 := by
  decide

/-- Absence of both the Chairman and any acting Chairman under s. 4(6) always defeats IRSA quorum. -/
theorem irsaQuorumMet_requires_chair (otherVoting : Nat) :
    irsaQuorumMet false otherVoting = false := by
  unfold irsaQuorumMet
  rfl

/-- **IRSA s. 7(2) voting-member qualification witness:** Although 3 total attendees including the
Chairman pass the generic head-count gate (`irsaAuthority.quorum.metBy 7 3 true = true`), the
Chairman plus the 2 non-voting ex-officio members under s. 4(9) (Chairman WAPDA and Chief
Engineering Adviser sitting in their non-voting capacity) supply `0` other voting-entitled members
and FAIL s. 7(2) (`irsaQuorumMet true 0 = false`), as does Chair + 1 voting member + 2 non-voting
ex-officio members (`irsaQuorumMet true 1 = false`). Quorum succeeds with the Chair (or
next-in-rotation acting Chair under s. 4(6)) plus `2` to `4` other voting-entitled members
(including a Provincial Irrigation Secretary under s. 4(7) or CEA/nominee representing an absent
Federal nominee under s. 4(8)), and rejects Chair absence or impossible `> 4` counts. -/
theorem irsa_quorum_excludes_nonvoting_ex_officio :
    irsaAuthority.quorum.metBy 7 3 true = true ∧
    irsaQuorumMet true 0 = false ∧
    irsaQuorumMet true 1 = false ∧
    irsaQuorumMet true 2 = true ∧
    irsaQuorumMet true 4 = true ∧
    irsaQuorumMet false 4 = false ∧
    irsaQuorumMet true 5 = false := by
  decide

/-- **IBCC (2023):** Express statutory ceiling rounding (`"a fraction may be counted as one"`) for
the one-third quorum yields 5 at 13–15 members and 6 at 16 members; 4 of 13 fails while 5 passes. -/
theorem ibcc_express_ceiling_one_third :
    ibccBoard.quorum.countAt 13 = some 5 ∧
    ibccBoard.quorum.countAt 14 = some 5 ∧
    ibccBoard.quorum.countAt 15 = some 5 ∧
    ibccBoard.quorum.countAt 16 = some 6 ∧
    ibccBoard.quorum.metBy 13 4 true = false ∧
    ibccBoard.quorum.metBy 13 5 false = true ∧
    ibccEDSecondTermTenure.isCeiling = true := by
  decide

/-- **Investment Corporation of Pakistan (1966):** Board of `11` or `13` Directors (s. 12(1) first
proviso permits increase *by two*, so `12` is not a realizable statutory size) with a fixed quorum
of just 3 Directors — the lowest fixed quorum share in Part B (`3/13` at expanded size, `3/11` at
baseline) — alongside 3-year elected-director holdover terms vs. the 3-year Chairman and 5-year MD
terms (both expressly subject to `"unless the Federal Government otherwise directs"`). -/
theorem icp_low_fixed_quorum_and_md_term :
    minQuorum icpBoard = some 3 ∧
    maxQuorum icpBoard = some 3 ∧
    icpBoard.quorum.metBy 13 3 false = true ∧
    icpBoard.quorum.metBy 13 2 true = false ∧
    icpBoard.quorum.metBy 11 12 true = false ∧
    icpMDTermYears = 5 := by
  decide

/-- **Law and Justice Commission of Pakistan (1979, am. 2002, 2014, 2018):** 3y × 2 = 6y continuous
member cap and exact `1000` per mille (`100.0%`) sum across the **baseline statutory vector**
`[603, 100, 45, 45, 135, 45, 27]` for invested endowment-grant annual income under s. 6-B(a)–(g)
(with `(c),(d)` upper caps, `(e),(f)` separate higher caps of 20%/10%, and the p. 6 two-year
same-purpose carry-forward proviso). -/
theorem ljcp_tenure_and_fund_allocations :
    ljcpCommission.tenure.bind maxServiceYears = some 6 ∧
    ljcpFundAllocationsPermille.foldl (· + ·) 0 = 1000 := by
  decide

/-- **NAFSA (2026) — generic head-count/Chair gate and consecutive-term cap:** 20 total statutory
seats (19 voting + 1 non-voting ex-officio DG); strict majority of total membership is 11 (vs. 10
of 19 voting), and despite s. 7(2)'s absent-chair clause, s. 7(3) makes the Chairperson mandatory
so even 20 without the Chairperson fails the generic gate (`metBy 20 20 false = false`). Note that
`metBy 20 11 true = true` tests ONLY the generic head-count/Chair gate (for the mandatory MNFSR
representative requirement under s. 7(3), see `nafsa_quorum_requires_mnfsr_rep`), and `maxServiceYears
= some 6` with `isLifetimeCap = false` bounds maximum *consecutive* service only (s. 4(4) does not
bar `3 + 3`, a break, then `3 + 3`). -/
theorem nafsa_total_vs_voting_and_chair_paradox :
    nafsaVotingSeats + nafsaNonVotingExOfficio = 20 ∧
    minQuorum nafsaBoard = some 11 ∧
    nafsaBoard.quorum.countAt nafsaVotingSeats = some 10 ∧
    nafsaBoard.quorum.metBy 20 11 true = true ∧
    nafsaBoard.quorum.metBy 20 10 true = false ∧
    nafsaBoard.quorum.metBy 20 20 false = false ∧
    nafsaBoard.tenure.bind maxServiceYears = some 6 ∧
    nafsaBoard.tenure.map (·.isLifetimeCap) = some false := by
  decide

/-- Absence of the Ministry of National Food Security and Research representative always defeats
NAFSA Board quorum under s. 7(3), regardless of total attendance or Chairperson presence. -/
theorem nafsaQuorumMet_rejects_no_mnfsr (present : Nat) (chairPresent : Bool) :
    nafsaQuorumMet present chairPresent false = false := by
  unfold nafsaQuorumMet
  exact band_false_right _

/-- **NAFSA s. 7(3) mandatory MNFSR representative failure witness:** Passing the generic
head-count/Chair gate (`11` of `20` with the Chairperson present, `metBy 20 11 true = true`) STILL
FAILS NAFSA Board quorum without a representative from the Ministry of National Food Security and
Research (`nafsaQuorumMet 11 true false = false`), and even `19` of `20` with the Chairperson fails
without MNFSR (`nafsaQuorumMet 19 true false = false`); quorum succeeds once both the Chairperson
and the MNFSR representative are among the 11+ present (`nafsaQuorumMet 11 true true = true`). -/
theorem nafsa_quorum_requires_mnfsr_rep :
    nafsaBoard.quorum.metBy 20 11 true = true ∧
    nafsaQuorumMet 11 true false = false ∧
    nafsaQuorumMet 19 true false = false ∧
    nafsaQuorumMet 11 true true = true ∧
    nafsaQuorumMet 10 true true = false ∧
    nafsaQuorumMet 19 false true = false := by
  decide

/-- **NAMLCFTA (2023):** Ceiling-rounded 50% quorum requires 10 at both 19 and 20 seats; casting
vote is affirmatively barred (`false`); Chairman is capped at 6 years (3y × 2) while the Director
General (Member/Secretary) retires mandatorily at 65 (`effectiveServiceYears` at 62 = 3, at 65 = 0). -/
theorem namlcfta_quorum_no_casting_vote_and_dg_retirement :
    namlcftaAuthority.quorum.countAt 19 = some 10 ∧
    namlcftaAuthority.quorum.countAt 20 = some 10 ∧
    namlcftaAuthority.quorum.metBy 19 9 true = false ∧
    namlcftaAuthority.quorum.metBy 19 10 false = true ∧
    namlcftaAuthority.hasCastingVote = false ∧
    namlcftaAuthority.tenure.bind maxServiceYears = some 6 ∧
    effectiveServiceYears namlcftaDGTenure 62 = some 3 ∧
    effectiveServiceYears namlcftaDGTenure 65 = some 0 := by
  decide

/-- **National Book Foundation (1972) & National Civic Education Commission (2018):** Both
education-sector Boards of Governors share the exact 3-year uncapped tenure design and provincial
seat formula (21 and 17 seats respectively with four Provinces); NCEC fixes a one-third ceiling
quorum (6 of 17), quarterly meetings, and a Chairperson's casting vote. -/
theorem nbf_and_ncec_shared_education_tenure :
    nbfBoard.tenure = ncecBoard.tenure ∧
    nbfFourProvinceSeats = 21 ∧
    ncecFourProvinceSeats = 17 ∧
    ncecBoard.quorum.countAt ncecFourProvinceSeats = some 6 ∧
    ncecBoard.quorum.metBy ncecFourProvinceSeats 5 true = false ∧
    ncecBoard.quorum.metBy ncecFourProvinceSeats 6 false = true := by
  decide

/-- **National Command Authority (2010, am. 2016 & 2026):** Post-Act XLVIII of 2026 preserves
exact 9 ex-officio seats (Prime Minister + 4 Federal Ministers + COAS/CDF + CNS + CAS + Commander
National Strategic Command), with delegated quorum and no statutory term or casting vote. -/
theorem nca_post_2026_nine_seats :
    ncaAuthority.minSeats = some 9 ∧
    ncaAuthority.maxSeats = some 9 ∧
    ncaAuthority.quorum = .delegatedToRules ∧
    ncaAuthority.tenure = none ∧
    ncaAuthority.hasCastingVote = false := by
  decide

end Statutes.StatutoryBoardsB
