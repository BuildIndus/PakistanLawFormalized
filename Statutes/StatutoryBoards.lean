import Statutes.Source

/-! # Statutory Boards — a typed governance registry of federal statutory bodies

A polymorphic, zero-axiom registry of nineteen governing organs of eighteen federal statutory
bodies, one per Act or Ordinance except that the SECP Act contributes both the Commission and its
Policy Board.
Every figure is taken from the cited page of the official primary-source PDF and is anchored by a
`StatutoryText` placed directly above the entry that relies on it.

**Types.** `QuorumRule` (fixed count, fraction of the membership, strict majority, or left to
subordinate rules), `TenureRule` (term, cap on terms and whether that cap is for life, retirement
age), `StatutoryBoard` (one governing organ; `StatutoryBody` is a synonym) and `BoardEntry` (a
board with its seat bounds, co-option power and sources).

**Conventions (read these before relying on a number).**
* A field is `none` or `.delegatedToRules` whenever the Act does not itself fix the figure. Nothing
  is filled in from rules, regulations, notifications or practice.
* `totalSeats` is the exact number of seats the Act itself constitutes. It is `none` when the Act
  fixes a range, leaves the number to a notification, makes it turn on a number the Act does not
  state (for example "each Province"), or adds a deemed member to the appointed ones (the
  Sovereign Wealth Fund's CEO). Persons who may be co-opted are not counted; `coOption` records
  that the power exists. Where co-opted persons are members, a quorum stated as a share of the
  total members rises with them (`nitb_quorum_with_co_option`, `cpec_quorum_rounding`).
* `tenure` describes the appointed (non ex-officio) members; ex-officio members sit for as long as
  they hold the qualifying office. `maxTerms` is the cap on terms that may be served back to back;
  `isLifetimeCap` says whether the same cap also bars a return after a break. `termYears` is the
  full term: a person appointed to a casual vacancy serves only the remainder of the predecessor's
  term under PMDC s. 7(6), PPRA s. 6(6), BOI s. 6(3) and NAPHDA s. 6(2).
* A fractional quorum is the least whole number of members that is not less than the fraction
  (`roundUp := true`). Only the CPEC Authority Act says so in terms ("a fraction being counted as
  one"); for the other fractional quorums the Act is silent on rounding and this reading is the
  model's, because fewer members than that are not the stated fraction of the body.
* `QuorumRule.metBy` is the head-count and presiding-officer gate only, and its `present` argument
  counts members who may lawfully be counted. Three Acts add a condition it cannot express, each
  with its own predicate: two independent directors among the EXIM Bank's four (`eximQuorumMet`),
  the disregard of a Member with a disclosed interest on the SECP Policy Board
  (`secpPolicyBoardQuorumMet`), and the President or Managing Director of the Land Port Governing
  Council (`plpaQuorumMet`).
* PPRA s. 7(2) and NITB s. 6(2) state their quorum for meetings "requiring a decision by the
  Board". It is recorded as the board's quorum; the Act fixes none for any other meeting
  (`decisionMeetingQuorumBoards`).
* `meetingsPerYearMin` is the least number of meetings a year the Act itself requires. A meeting in
  every quarter or every three months is recorded as 4 with `meetsEveryQuarter := true`; a bare
  "four times in a year" is 4 with `meetsEveryQuarter := false`, since those four meetings need
  not be spread over the year. The National Forensics Agency's 1 is not a stated frequency: it
  follows from s. 8(2), which requires the annual report and accounts to go to a meeting of the
  Board each year.
* `hasCastingVote` is `true` only where the Act gives the person presiding a casting vote at
  meetings of that body.
* Ages are whole numbers of years, to be read as the exact age on the date in question: "more
  than sixty-two years of age" is modelled as `62 < age`, so a person is appointable up to and
  including the sixty-second birthday.

**Registry** (seats · quorum rule · least quorum · term × cap, retirement · casting vote · meetings).
In the tenure column "life" marks a cap that is not confined to consecutive terms and "consec." one
that is; in the last column "q" marks a meeting required in every quarter.

| #  | Body | Seats | Quorum rule | Least | Tenure | Cast | Meet |
|----|------|-------|-------------|-------|--------|------|------|
| 1  | SECP — Commission | 5–7 | regulations | — | 3 y × 2 life, appointed by 62, retire 65 | no | — |
| 2  | SECP — Policy Board | 11 | 5 incl. Chairman, conflicted Members disregarded | 5 | 4 y × 2 life | yes | 4 |
| 3  | PMDC — Council | 15 | 7 | 7 | 4 y × 2 life | no | 4 q |
| 4  | PPRA — Board | 10 | 5 (decision meetings) | 5 | 3 y, uncapped | yes | — |
| 5  | CDA — Board | ≥ 3 | regulations | — | 4 y, uncapped | no | — |
| 6  | BISP — Board | 9–11 | majority of total | — | 3 y, uncapped | yes | 4 |
| 7  | Legal Aid and Justice Authority — Board | open | 7 | 7 | none fixed | no | — |
| 8  | STZA — Board of Governors | 10–28 | 1/3 of total | — | 4 y, uncapped | no | 2 |
| 9  | Sovereign Wealth Fund — Board | 7 directors, and the CEO | regulations | — | 5 y, uncapped | no | — |
| 10 | NITB — Board | 8, and co-opted experts | 1/2 of total (decision meetings) | 4 | ex officio | yes | — |
| 11 | Board of Investment — Board | 10–28 | 1/3 of total | — | 2 y, uncapped | yes | 4 q |
| 12 | National Forensics Agency — Board | 5 | 3 | 3 | ex officio | no | 1 |
| 13 | Pakistan Single Window — Governing Council | notified | not fixed | — | — | yes | — |
| 14 | EXIM Bank — Board of directors | 7 | 4 incl. 2 independent | 4 | 3 y × 2 consec., 9 y in all | yes | 4 q |
| 15 | Cannabis Authority — Board of Governors | open | majority of total | — | 4 y × 2 life, retire 63 | no | 3 |
| 16 | CPEC Authority | 9 | 2/3 of total | 6 | 4 y × 2 consec. | no | 4 q |
| 17 | NAPHDA — Policy Board | 5–11 | 2/3 incl. Chairman or nominee | — | 5 y × 2 consec. | yes | 4 q |
| 18 | Land Port Authority — Governing Council | 15 | 1/2, President or MD present | 8 | none fixed | no | 2 |
| 19 | Daanish Schools Authority | 13 | own procedure | — | 3 y, uncapped | no | — |

All theorems are kernel-checked with zero axioms. -/

namespace Statutes.StatutoryBoards

private def secpPdf : String :=
  "pdfs/administratore813326417ec81a69687b4bac90a9c49-192ac6e843bc.pdf"

private def pmdcPdf : String :=
  "pdfs/administrator2a75a77b815ebaf2408f390aeae8602d-cec2076b31c1.pdf"

private def ppraPdf : String :=
  "pdfs/administrator28cd90a18aea57042f8ddc40ccd8cf98-736393289869.pdf"

private def cdaPdf : String :=
  "pdfs/administrator61805913d2877bbf319c042d8394196d-61e326c2c340.pdf"

private def bispPdf : String :=
  "pdfs/administratorbac164cd85a24294d846d43deaea87f6-bf9dec9d0e2d.pdf"

private def lajaPdf : String :=
  "pdfs/administrator11e683b2b54d0251e10b6fa8181d73e4-88816e59962b.pdf"

private def stzaPdf : String :=
  "pdfs/administrator409d308eed57a4497b2d8df073f1ec80-46c7ad9d43c0.pdf"

private def swfPdf : String :=
  "pdfs/administratorc9e056c0aefabeb19b5afda700822628-ce82af777d0c.pdf"

private def nitbPdf : String :=
  "pdfs/administrator9e230a59250fb6485a7c2f7cf95b1e57-acc123f09bdb.pdf"

private def boiPdf : String :=
  "pdfs/administrator0ec3cfea1b3f330a93b185f57df04634-41fe6727720e.pdf"

private def nfaPdf : String :=
  "pdfs/administrator1354cfc63164d41dcb26c247a31f8b98-e1638e2c71a4.pdf"

private def pswPdf : String :=
  "pdfs/administrator6da33fd5c8a2f7047f0cc629319c28e9-66c43dc6f651.pdf"

private def eximPdf : String :=
  "pdfs/administratorb87388a1160ea881955aaab7c836f3e1-cefc6f8f83d6.pdf"

private def ccraPdf : String :=
  "pdfs/administrator135567794d629a6ce6f1b32daadc651d-b264348d4608.pdf"

private def cpecPdf : String :=
  "pdfs/administrator1e1c92ed50f5da2b533d5c6f24df075a-45888c8b13e1.pdf"

private def naphdaPdf : String :=
  "pdfs/administratorbc103c7f3e2b3b1cf5445bd0673da0f6-b2ad799f7321.pdf"

private def plpaPdf : String :=
  "pdfs/administrator0645a6163f8e6165c7cd88e11320641b-7f6d2b5d1ede.pdf"

private def dsaPdf : String :=
  "pdfs/administrator1b97868717364d9c657075538007cf60-77db49f7bb36.pdf"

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

private theorem band_false (a : Bool) : (a && false) = false := by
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

/-! ## 1. The governance types -/

/-- How an Act fixes the quorum of a body. `requiresChair` records that the Act makes the presence
of the person chairing, or of another named office-holder, a condition of the quorum; the board
that uses it says which office-holder satisfies it.

A `QuorumRule` is the head-count and presiding-officer part of a quorum only. It cannot express a
condition on who makes up the count (the two independent directors of the EXIM Bank quorum,
s. 23(3)) or on who may be counted at all (a Member of the SECP Policy Board with a disclosed
interest, s. 16(3)(b)). Each such condition has its own predicate beside the board:
`eximQuorumMet`, `secpPolicyBoardQuorumMet`, `plpaQuorumMet`. -/
inductive QuorumRule where
  /-- A stated number of members. -/
  | fixedCount (minMembers : Nat) (requiresChair : Bool)
  /-- `num/den` of the total membership; `roundUp` takes the least whole number of members that is
  not less than the fraction, otherwise the fraction is rounded down. A zero `den` is not a
  fraction: `countAt` gives `none` for it and `metBy` is never satisfied. -/
  | fraction (num den : Nat) (roundUp : Bool) (requiresChair : Bool)
  /-- More than half of the total membership. -/
  | strictMajority (requiresChair : Bool)
  /-- The Act fixes no quorum: it is left to rules, regulations or the body's own procedure. -/
  | delegatedToRules
  deriving Repr, DecidableEq

/-- Tenure of an appointed member: `maxTerms := some 1` is a single non-renewable term, `some 2`
is renewable once, `none` means the Act sets no cap. `retirementAge` is the age at which a member
ceases to hold office.

`isLifetimeCap` says how far the cap in `maxTerms` reaches. It is `true` where the Act limits the
number of terms without confining the limit to consecutive terms, so that nothing in the Act lets
a person return after a break (PMDC s. 7(1): "No member of the Council shall serve for more than
two terms"). It is `false` where the Act words the cap as one on consecutive terms (CPEC s. 7(2),
NAPHDA s. 6(4), EXIM s. 17(4)), and where there is no cap. -/
structure TenureRule where
  termYears : Nat
  maxTerms : Option Nat
  retirementAge : Option Nat
  isLifetimeCap : Bool := false
  deriving Repr, DecidableEq

/-- One governing organ of a statutory body, as constituted by its Act. `name` is the institution,
`bodyName` the organ inside it. See the module conventions for `none` and `totalSeats`.
`meetsEveryQuarter` is `true` where the Act requires a meeting in every quarter or every three
months, which is more than a count of four meetings a year. -/
structure StatutoryBoard where
  name : String
  act : String
  bodyName : String
  totalSeats : Option Nat
  quorum : QuorumRule
  tenure : Option TenureRule
  hasCastingVote : Bool
  meetingsPerYearMin : Option Nat
  meetsEveryQuarter : Bool := false
  deriving Repr, DecidableEq

/-- Synonym: several registered organs are councils or authorities rather than boards. -/
abbrev StatutoryBody := StatutoryBoard

/-- A registered board with the bounds the Act puts on its statutory membership, whether further
members may be co-opted, and the verbatim provisions that every field, and every side constant
declared with the entry, was read from. `minSeats` and `maxSeats` are `none` where the Act states
no such bound. -/
structure BoardEntry where
  board : StatutoryBoard
  minSeats : Option Nat
  maxSeats : Option Nat
  coOption : Bool
  sources : List StatutoryText
  deriving Repr

/-! ## 2. Quorum arithmetic -/

/-- Members needed to make `num/den` of `seats`: rounded up (the least whole number not less than
the fraction) or down. Meaningful only for a positive `den`; `QuorumRule.countAt` checks that. -/
def fractionCount (num den : Nat) (roundUp : Bool) (seats : Nat) : Nat :=
  match roundUp with
  | true => (seats * num + (den - 1)) / den
  | false => seats * num / den

/-- Whether the rule makes the presence of the chair a condition of the quorum. -/
def QuorumRule.requiresChair : QuorumRule → Bool
  | .fixedCount _ rc => rc
  | .fraction _ _ _ rc => rc
  | .strictMajority rc => rc
  | .delegatedToRules => false

/-- Least number of members that makes a quorum of a body of `seats` members. `none` when the Act
leaves the quorum to subordinate rules, and for a fraction with a zero denominator, which states
no quorum at all. -/
def QuorumRule.countAt : QuorumRule → Nat → Option Nat
  | .fixedCount m _, _ => some m
  | .fraction num den roundUp _, seats =>
    if 0 < den then some (fractionCount num den roundUp seats) else none
  | .strictMajority _, seats => some (seats / 2 + 1)
  | .delegatedToRules, _ => none

/-- Least quorum of a registered board at its statutory strength, that is with every statutory
seat filled and nobody co-opted. A fixed count needs no seat number; a fraction or majority is
computable only when the Act fixes `totalSeats`. -/
def minQuorumCount (b : StatutoryBoard) : Option Nat :=
  match b.quorum with
  | .fixedCount m _ => some m
  | q =>
    match b.totalSeats with
    | some seats => q.countAt seats
    | none => none

/-- Head-count limb of a quorum rule, stated without division: are `present` members enough of a
body of `seats`? A fraction with a zero denominator is never satisfied, and neither is a delegated
quorum. -/
def QuorumRule.countMetBy : QuorumRule → Nat → Nat → Bool
  | .fixedCount m _, _, present => decide (m ≤ present)
  | .fraction num den true _, seats, present =>
    decide (0 < den) && decide (seats * num ≤ present * den)
  | .fraction num den false _, seats, present =>
    decide (0 < den) && decide (seats * num < (present + 1) * den)
  | .strictMajority _, seats, present => decide (seats < 2 * present)
  | .delegatedToRules, _, _ => false

/-- The head-count and presiding-officer quorum gate: do `present` members out of `seats`, with or
without the chair, satisfy the rule? A delegated quorum is never certified from the Act alone.

How to read the arguments:
* `present` counts only members who may lawfully be counted towards the quorum. Where an Act
  disregards a member for that purpose (SECP Act s. 16(3)(b): a Member who has disclosed an
  interest in the matter), that member is not in `present`, and a disregarded Chairman is not
  `chairPresent`. `secpPolicyBoardQuorumMet` makes that subtraction.
* `chairPresent` stands for the Act's own presiding-officer condition, which need not be the
  attendance of one person: for the NAPHDA Policy Board it is the Chairman or his nominee
  (s. 6(5)), and for the Land Port Governing Council it is `plpaMeetingChairCondition`.
* The gate does not test who makes up the count. `eximQuorumMet` adds the EXIM Bank's two
  independent directors (s. 23(3)); `metBy` alone does not enforce them.

Two guards reject inputs that describe no meeting and no rule: more members present than the body
has (`present ≤ seats`), and a fraction with a zero denominator. -/
def QuorumRule.metBy (q : QuorumRule) (seats present : Nat) (chairPresent : Bool) : Bool :=
  decide (present ≤ seats) && q.countMetBy seats present && (!q.requiresChair || chairPresent)

/-- A rule that can be met by a body of `seats` members: a fixed count within the membership, a
fraction not above one with a positive denominator, or a majority of a non-empty body. -/
def QuorumRule.wellFormedAt (q : QuorumRule) (seats : Nat) : Prop :=
  match q with
  | .fixedCount m _ => m ≤ seats
  | .fraction num den _ _ => 0 < den ∧ num ≤ den
  | .strictMajority _ => 0 < seats
  | .delegatedToRules => False

private theorem metBy_parts {q : QuorumRule} {seats p : Nat} {chair : Bool}
    (h : q.metBy seats p chair = true) :
    p ≤ seats ∧ q.countMetBy seats p = true ∧ (!q.requiresChair || chair) = true := by
  have h' : (decide (p ≤ seats) && q.countMetBy seats p && (!q.requiresChair || chair)) = true := h
  exact ⟨of_decide_eq_true (band_left (band_left h')), band_right (band_left h'), band_right h'⟩

private theorem metBy_intro {q : QuorumRule} {seats p : Nat} {chair : Bool} (h1 : p ≤ seats)
    (h2 : q.countMetBy seats p = true) (h3 : (!q.requiresChair || chair) = true) :
    q.metBy seats p chair = true := by
  unfold QuorumRule.metBy
  exact band_intro (band_intro (decide_eq_true h1) h2) h3

/-- **Membership guard.** A quorum is never certified for more members than the body has. -/
theorem metBy_within_membership (q : QuorumRule) (seats p : Nat) (chair : Bool)
    (h : q.metBy seats p chair = true) : p ≤ seats :=
  (metBy_parts h).1

/-- The same guard as a rejection: attendance above the membership is a quorum under no rule. -/
theorem metBy_rejects_overcount (q : QuorumRule) (seats p : Nat) (chair : Bool) (h : seats < p) :
    q.metBy seats p chair = false := by
  cases hm : q.metBy seats p chair with
  | false => rfl
  | true => exact absurd (metBy_within_membership q seats p chair hm) (Nat.not_le_of_gt h)

/-- **Presiding-officer guard.** Where the rule requires the chair, no attendance without the chair
is a quorum. -/
theorem metBy_needs_chair (q : QuorumRule) (seats p : Nat) (hrc : q.requiresChair = true) :
    q.metBy seats p false = false := by
  unfold QuorumRule.metBy
  rw [hrc]
  exact band_false _

/-- **Denominator guard.** A "fraction" with a zero denominator fixes no quorum count and is met by
no attendance. -/
theorem zero_denominator_rejected (num : Nat) (roundUp rc : Bool) (seats p : Nat) (chair : Bool) :
    (QuorumRule.fraction num 0 roundUp rc).countAt seats = none ∧
    (QuorumRule.fraction num 0 roundUp rc).metBy seats p chair = false := by
  refine ⟨rfl, ?_⟩
  have hc : (QuorumRule.fraction num 0 roundUp rc).countMetBy seats p = false := by
    cases roundUp <;> rfl
  unfold QuorumRule.metBy
  rw [hc, band_false]
  rfl

/-- More members present never fails the head-count limb. -/
theorem countMetBy_mono (q : QuorumRule) (seats p p' : Nat) (hp : p ≤ p')
    (h : q.countMetBy seats p = true) : q.countMetBy seats p' = true := by
  cases q with
  | fixedCount m rc =>
    have h' : decide (m ≤ p) = true := h
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true h') hp)
  | fraction num den ru rc =>
    cases ru with
    | true =>
      have h' : (decide (0 < den) && decide (seats * num ≤ p * den)) = true := h
      exact band_intro (band_left h')
        (decide_eq_true (Nat.le_trans (of_decide_eq_true (band_right h'))
          (Nat.mul_le_mul_right den hp)))
    | false =>
      have h' : (decide (0 < den) && decide (seats * num < (p + 1) * den)) = true := h
      exact band_intro (band_left h')
        (decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true (band_right h'))
          (Nat.mul_le_mul_right den (Nat.succ_le_succ hp))))
  | strictMajority rc =>
    have h' : decide (seats < 2 * p) = true := h
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h') (Nat.mul_le_mul_left 2 hp))
  | delegatedToRules => exact h

/-- More members present never loses a quorum, so long as they are members of the body. -/
theorem metBy_mono (q : QuorumRule) (seats p p' : Nat) (chair : Bool) (hp : p ≤ p')
    (hs : p' ≤ seats) (h : q.metBy seats p chair = true) : q.metBy seats p' chair = true := by
  have hparts := metBy_parts h
  exact metBy_intro hs (countMetBy_mono q seats p p' hp hparts.2.1) hparts.2.2

/-- Every well-formed rule is met when the whole body attends with its chair: no such quorum is
impossible to form. -/
theorem full_attendance_meets_quorum (q : QuorumRule) (seats : Nat)
    (h : q.wellFormedAt seats) : q.metBy seats seats true = true := by
  refine metBy_intro (Nat.le_refl seats) ?_ (chair_clause_true q.requiresChair)
  cases q with
  | fixedCount m rc =>
    have h' : m ≤ seats := h
    exact decide_eq_true h'
  | fraction num den ru rc =>
    have h' : 0 < den ∧ num ≤ den := h
    have hle : seats * num ≤ seats * den := Nat.mul_le_mul_left seats h'.2
    cases ru with
    | true => exact band_intro (decide_eq_true h'.1) (decide_eq_true hle)
    | false =>
      have hlt : seats * den < (seats + 1) * den := by
        rw [z_add_mul, Nat.one_mul]
        exact Nat.lt_add_of_pos_right h'.1
      exact band_intro (decide_eq_true h'.1) (decide_eq_true (Nat.lt_of_le_of_lt hle hlt))
  | strictMajority rc =>
    have h' : 0 < seats := h
    have hlt : seats < 2 * seats := by
      rw [Nat.two_mul]
      exact Nat.lt_add_of_pos_right h'
    exact decide_eq_true hlt
  | delegatedToRules => exact False.elim h

/-- A majority of the total membership is always at least half of it: any attendance meeting a
`strictMajority` quorum also meets a rounded-up one-half quorum. -/
theorem strictMajority_meets_half (rc : Bool) (seats p : Nat) (chair : Bool)
    (h : (QuorumRule.strictMajority rc).metBy seats p chair = true) :
    (QuorumRule.fraction 1 2 true rc).metBy seats p chair = true := by
  have hparts := metBy_parts h
  have hd : decide (seats < 2 * p) = true := hparts.2.1
  have hlt : seats < 2 * p := of_decide_eq_true hd
  have hle : seats * 1 ≤ p * 2 := by
    rw [Nat.mul_one, Nat.mul_comm p 2]
    exact Nat.le_of_lt hlt
  have h2 : 0 < 2 := Nat.succ_pos 1
  exact metBy_intro hparts.1 (band_intro (decide_eq_true h2) (decide_eq_true hle)) hparts.2.2

/-- Enlarging a body (for instance by co-option) never lowers its quorum. -/
theorem countAt_mono (q : QuorumRule) (n n' a b : Nat) (hn : n ≤ n')
    (ha : q.countAt n = some a) (hb : q.countAt n' = some b) : a ≤ b := by
  cases q with
  | fixedCount m rc =>
    have ea : m = a := Option.some.inj ha
    have eb : m = b := Option.some.inj hb
    rw [← ea, ← eb]
    exact Nat.le_refl m
  | fraction num den ru rc =>
    have ha' : (if 0 < den then some (fractionCount num den ru n) else none) = some a := ha
    have hb' : (if 0 < den then some (fractionCount num den ru n') else none) = some b := hb
    by_cases hd : 0 < den
    · rw [if_pos hd] at ha' hb'
      cases ru with
      | true =>
        have ea : (n * num + (den - 1)) / den = a := Option.some.inj ha'
        have eb : (n' * num + (den - 1)) / den = b := Option.some.inj hb'
        rw [← ea, ← eb]
        exact z_div_le_div_right den
          (Nat.add_le_add_right (Nat.mul_le_mul_right num hn) (den - 1))
      | false =>
        have ea : n * num / den = a := Option.some.inj ha'
        have eb : n' * num / den = b := Option.some.inj hb'
        rw [← ea, ← eb]
        exact z_div_le_div_right den (Nat.mul_le_mul_right num hn)
    · rw [if_neg hd] at ha'
      exact Option.noConfusion ha'
  | strictMajority rc =>
    have ea : n / 2 + 1 = a := Option.some.inj ha
    have eb : n' / 2 + 1 = b := Option.some.inj hb
    rw [← ea, ← eb]
    exact Nat.succ_le_succ (z_div_le_div_right 2 hn)
  | delegatedToRules => exact Option.noConfusion ha

/-! ## 3. Tenure arithmetic -/

/-- Longest unbroken service the Act allows, in years: `termYears × maxTerms`; `none` when the Act
puts no cap on the number of terms. It assumes full terms, so it is an upper bound where a further
term may be shorter (EXIM s. 17(3)) or a member is filling a casual vacancy. -/
def maxServiceYears (t : TenureRule) : Option Nat :=
  match t.maxTerms with
  | some k => some (t.termYears * k)
  | none => none

/-- Longest service the Act allows over a lifetime, in years. Known from the term cap only where
that cap is not confined to consecutive terms; `none` otherwise, because a consecutive-terms cap
leaves a return after a break open. -/
def maxLifetimeServiceYears (t : TenureRule) : Option Nat :=
  match t.isLifetimeCap with
  | true => maxServiceYears t
  | false => none

/-- Service available to a person first appointed at `startAge`, from the term cap and the
retirement age alone: the term cap, cut short by the retirement age where the Act has one. `none`
when neither limit exists.

This does not model a bar on appointment at a given age. Where the Act has one that bites before
the retirement age, the figure is an upper bound and the board has its own function
(`secpCommissionerEffectiveServiceYears`). -/
def effectiveServiceYears (t : TenureRule) (startAge : Nat) : Option Nat :=
  match maxServiceYears t, t.retirementAge with
  | some m, some r => some (min m (r - startAge))
  | some m, none => some m
  | none, some r => some (r - startAge)
  | none, none => none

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

/-! ## 4. The registry

Each entry is preceded by the verbatim provisions it is read from. -/

/-! ### 4.1 Securities and Exchange Commission of Pakistan Act, 1997 — the Commission -/

def secpCommissionCompositionText : StatutoryText :=
  { act := "Securities and Exchange Commission of Pakistan Act, 1997"
    citation := "Section 5(1), (3)"
    pdfFile := secpPdf
    pdfPage := 9
    verbatim := "5. The Commissioners.-(1) Subject to sub-section (2), the Commission shall consist of such number of Commissioners, including the Chairman, appointed by the Federal Government as may be fixed by the Federal Government but such number shall not be less than five and more than seven. | (3) Subject to the provisions of this Act, the Commission shall, in discharge of its functions and exercise of its powers, conduct its proceedings in accordance with the regulations made by the Commission." }

def secpCommissionTermText : StatutoryText :=
  { act := "Securities and Exchange Commission of Pakistan Act, 1997"
    citation := "Section 7(1)-(3)"
    pdfFile := secpPdf
    pdfPage := 10
    verbatim := "7. Term of office of the Commissioners.-(1) Not less than three of the Commissioners (excluding the Chairman) first appointed under this Act, to be selected at random ballot in accordance with such procedure as may be approved by the Board (the “Term A Commissioner”) shall hold office for a term of two years, shall retire on the expiration of that term and may be re-appointed for a further term of three years. The Commissioners, other than the Term A Commissioners (including the Chairman, the “Term B Commissioners”) shall hold office for a term of three years, shall retire on the expiration of that term and may be re-appointed for a further term of three years. | (2) At the end of each term, initial or further, or at the end of the cumulative period of five years, in case of the Term A Commissioners, or six years, in case of Term B Commissioners, as provided for in sub-section (1), the relevant number of Commissioners shall cease to hold office and any vacancy thus arising shall in each case be filled by appointment of the requisite number of qualified persons as Commissioners, each for a term of three years starting from the date of appointment: Provided that a Commissioner shall be deemed to have retired at the end of such three-years unless, being eligible for re-appointment, he is re-appointed. | (3) Notwithstanding anything contained in sub-sections (1) and (2),- (a) a person who, on the date of his appointment is more than sixty-two years of age, shall not be appointed as a Commissioner; and (b) a Commissioner shall cease to hold office attaining the age of sixty-five years." }

/-- The Commission: five to seven Commissioners (s. 5(1)); proceedings under the Commission's own
regulations (s. 5(3)), so no quorum is fixed by the Act; three-year terms, one further term, six
years in all (s. 7(1)–(2)); nobody over sixty-two is appointed and office ends at sixty-five
(s. 7(3)).

`tenure` is that of a Term B Commissioner, which is every Commissioner other than the at least
three first appointees balloted into Term A; those served two years and then one further term of
three (`secpTermAInitialTermYears`, `secpTermACumulativeYears`). The cap is recorded as a lifetime
one because the Act allows "a further term" and a "cumulative period" of six years and provides
no route back after it; the Act does not state the bar in so many words.

The age bar of s. 7(3)(a) is not in `tenure`: see `secpCommissionerEffectiveServiceYears`. A
Commissioner with a disclosed interest is disregarded for the quorum the regulations fix
(s. 16(3)(b), quoted in `secpConflictOfInterestText`). -/
def secpCommission : StatutoryBoard :=
  { name := "Securities and Exchange Commission of Pakistan"
    act := "Securities and Exchange Commission of Pakistan Act, 1997"
    bodyName := "Commission"
    totalSeats := none
    quorum := .delegatedToRules
    tenure := some
      { termYears := 3, maxTerms := some 2, retirementAge := some 65, isLifetimeCap := true }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Registry entry for the Commission. -/
def secpCommissionEntry : BoardEntry :=
  { board := secpCommission, minSeats := some 5, maxSeats := some 7, coOption := false
    sources := [secpCommissionCompositionText, secpCommissionTermText] }

/-- Oldest age at which a person may be appointed a Commissioner (s. 7(3)(a): not "more than
sixty-two years of age" on the date of appointment). -/
def secpCommissionerMaxAppointmentAge : Nat := 62

/-- Age at which a Commissioner ceases to hold office (s. 7(3)(b)). -/
def secpCommissionerRetirementAge : Nat := 65

/-- Initial term of a Term A Commissioner (s. 7(1)): two years, against three for Term B. Term A
is the cohort of not less than three of the Commissioners "first appointed under this Act",
chosen by ballot. -/
def secpTermAInitialTermYears : Nat := 2

/-- Cumulative period of a Term A Commissioner (s. 7(2)): the two-year initial term and the one
further term of three years. -/
def secpTermACumulativeYears : Nat := 5

/-- Years served in one three-year term begun at `age`: none if the person is too old to be
appointed (s. 7(3)(a)), otherwise the term, cut short on attaining sixty-five (s. 7(3)(b)). -/
def secpCommissionerTermServed (age : Nat) : Nat :=
  if age ≤ secpCommissionerMaxAppointmentAge then min 3 (secpCommissionerRetirementAge - age)
  else 0

/-- Service open to a Term B Commissioner first appointed at `startAge`: the first term, then the
further term only if the Commissioner can still be appointed when the first one ends.

Sub-section (3) applies "notwithstanding anything contained in sub-sections (1) and (2)", and the
model reads a re-appointment as an appointment within clause (a): a Commissioner who is past
sixty-two when the first term expires cannot be given the further term. So a Commissioner first
appointed at sixty serves three years, not five. `effectiveServiceYears` knows only the retirement
age and overstates the service of a Commissioner appointed at sixty or sixty-one
(`secp_appointment_bar_binds_before_retirement`). -/
def secpCommissionerEffectiveServiceYears (startAge : Nat) : Nat :=
  secpCommissionerTermServed startAge + secpCommissionerTermServed (startAge + 3)

/-! ### 4.2 Securities and Exchange Commission of Pakistan Act, 1997 — the Policy Board -/

def secpPolicyBoardCompositionText : StatutoryText :=
  { act := "Securities and Exchange Commission of Pakistan Act, 1997"
    citation := "Section 12(1), 12(2)(a)"
    pdfFile := secpPdf
    pdfPage := 11
    verbatim := "12. The Securities and Exchange Policy Board.-(1) The Federal Government shall appoint a Securities and Exchange Policy Board consisting of eleven Members. | (2) Of the Members- (a) five shall be- | (iv) a Deputy Governor of the State Bank of Pakistan nominated by the Governor of the State Bank of Pakistan" }

def secpPolicyBoardProcedureText : StatutoryText :=
  { act := "Securities and Exchange Commission of Pakistan Act, 1997"
    citation := "Sections 12(2)(b), 12(3), 12(7), 13(1)-(2)"
    pdfFile := secpPdf
    pdfPage := 12
    verbatim := "(b) six appointed by the Federal Government from private sector | (3) A Member, not being an ex-officio Member, shall hold office for a term of four years and shall be eligible for re-appointment for one further four-year term but not more | (7) The Federal Government shall designate one of the Members to be the Chairman of the Board who shall, in the event of a tie, have a casting vote. | 13. Procedure of the Board.-(1) The Board shall meet as often as may be necessary for the performance of its functions but not less than four times in a calendar year. (2) The quorum for a meeting of the Board shall be five Members, including the Chairman." }

def secpConflictOfInterestText : StatutoryText :=
  { act := "Securities and Exchange Commission of Pakistan Act, 1997"
    citation := "Section 16(3)"
    pdfFile := secpPdf
    pdfPage := 13
    verbatim := "(3) A disclosure of interest under sub-section (2) shall be recorded in the minutes of the Commission, the Board, or a committee, as the case may be, prior to any discussion of, or decision on, the matter and, after the disclosure, the Commissioner or, as the case may be the Member- (a) shall not, save, in the case of Commissioners, as provided in sub-sections (7) to (9), take part nor be present in any deliberation or decision of the Commission, the Board or a committee, as the case may be, and (b) shall be disregarded for the purpose of constitution of a quorum of the Board, the Commission or a committee, as the case may be." }

/-- The Securities and Exchange Policy Board: eleven Members (s. 12(1)), five in the group of
s. 12(2)(a) and six from the private sector (s. 12(2)(b)); four-year term and one further term
"but not more" for the Members who are not ex officio (s. 12(3)); Chairman's casting vote
(s. 12(7)); not less than four meetings a calendar year, with no requirement to spread them, and a
quorum of five including the Chairman (s. 13).

Of the five in s. 12(2)(a), three Secretaries and the Chairman of the Commission sit by office. The
fifth is a Deputy Governor of the State Bank nominated by its Governor (sub-clause (iv)): the Act
treats that Member as ex officio (s. 12(6)(b)), but the seat is filled by nomination.

The quorum is counted among Members who may be counted. A Member who has disclosed an interest in
a matter may not be present for it and is disregarded for the quorum (s. 16(3)); the count and the
Chairman's presence in `quorum.metBy` are therefore those of the Members without such an interest.
`secpPolicyBoardQuorumMet` applies this. -/
def secpPolicyBoard : StatutoryBoard :=
  { name := "Securities and Exchange Commission of Pakistan"
    act := "Securities and Exchange Commission of Pakistan Act, 1997"
    bodyName := "Securities and Exchange Policy Board"
    totalSeats := some 11
    quorum := .fixedCount 5 true
    tenure := some
      { termYears := 4, maxTerms := some 2, retirementAge := none, isLifetimeCap := true }
    hasCastingVote := true
    meetingsPerYearMin := some 4
    meetsEveryQuarter := false }

/-- Registry entry for the Policy Board. -/
def secpPolicyBoardEntry : BoardEntry :=
  { board := secpPolicyBoard, minSeats := some 11, maxSeats := some 11, coOption := false
    sources :=
      [secpPolicyBoardCompositionText, secpPolicyBoardProcedureText, secpConflictOfInterestText] }

/-- Quorum of the Policy Board for one matter, with s. 16(3) applied. `attending` Members are at
the meeting; `conflictedAttending` of them have disclosed an interest in the matter and are
"disregarded for the purpose of constitution of a quorum" (s. 16(3)(b)), and so is the Chairman
when `chairConflicted`. What is left must still be five Members including the Chairman (s. 13(2)).

That a conflicted Chairman leaves the Board without a quorum for the matter is the result of
reading s. 13(2) and s. 16(3)(b) together as they stand; neither provision names a substitute. -/
def secpPolicyBoardQuorumMet (attending conflictedAttending : Nat)
    (chairAttending chairConflicted : Bool) : Bool :=
  decide (attending ≤ 11) && decide (conflictedAttending ≤ attending) &&
    secpPolicyBoard.quorum.metBy 11 (attending - conflictedAttending)
      (chairAttending && !chairConflicted)

/-! ### 4.3 Pakistan Medical and Dental Council Act, 2022 — the Council -/

def pmdcCouncilCompositionText : StatutoryText :=
  { act := "Pakistan Medical and Dental Council Act, 2022"
    citation := "Section 3(1)"
    pdfFile := pmdcPdf
    pdfPage := 6
    verbatim := "3. Constitution and composition of the Council.-(1) The Prime Minister shall, by notification in the official Gazette, constitute the Council consisting of the following members, namely:- (a) three members of civil society nominated by the Prime Minister | (b) five members being licensed medical practitioners one of whom shall be a dentist | (c) one member being the surgeon general of the armed forces medical services; (d) the secretary of the division concerned; (e) secretaries, health departments of all four Provinces; and (f) one member to be elected by the Council of the College of Physicians and Surgeons of Pakistan." }

def pmdcCouncilTermText : StatutoryText :=
  { act := "Pakistan Medical and Dental Council Act, 2022"
    citation := "Section 7(1)-(2)"
    pdfFile := pmdcPdf
    pdfPage := 7
    verbatim := "7. Terms of office.-(1) The term of a member nominated or elected to the Council shall be four years unless earlier withdrawn by the nominating. No member of the Council shall serve for more than two terms. (2) The President of the Council shall hold office either for a term not exceeding three years or till completion of their term as member of the Council whichever is earlier." }

def pmdcCouncilVacancyText : StatutoryText :=
  { act := "Pakistan Medical and Dental Council Act, 2022"
    citation := "Section 7(6)"
    pdfFile := pmdcPdf
    pdfPage := 8
    verbatim := "(6) A vacancy in the Council shall be filled by the respective nominating authority. Any nomination required to fill a vacancy shall be submitted within fifteen days of such vacancy having occurred. The nomination shall be for the remaining period of the member." }

def pmdcCouncilMeetingsText : StatutoryText :=
  { act := "Pakistan Medical and Dental Council Act, 2022"
    citation := "Section 8(1)-(3)"
    pdfFile := pmdcPdf
    pdfPage := 8
    verbatim := "8. Meetings of the Council.-(1) The Council shall meet as often as required but at least once in every three months at such time and place as may be decided by the President. | (2) Decision of majority members of the Council present and voting shall be construed a decision of the Council. (3) Seven members of the Council shall constitute a quorum for meetings of the Council." }

/-- The Council: 3 civil-society members, 5 practitioners, the surgeon general, the federal
secretary, the 4 provincial health secretaries and 1 CPSP member, 15 in all (s. 3(1)); four-year
term, at most two terms (s. 7(1)); at least one meeting every three months and a quorum of seven
(s. 8). No casting vote is given.

The two-term limit is for life, not a limit on consecutive terms: "No member of the Council shall
serve for more than two terms" bars a third term even after a break (`isLifetimeCap := true`,
`pmdc_two_term_lifetime_cap`). Two further limits sit beside `tenure`: the President holds that
office for at most three years, or until the term as member ends if that is sooner (s. 7(2),
`pmdcPresidentMaxTermYears`), and a person nominated to a vacancy serves only "the remaining
period of the member" replaced (s. 7(6)). -/
def pmdcCouncil : StatutoryBoard :=
  { name := "Pakistan Medical and Dental Council"
    act := "Pakistan Medical and Dental Council Act, 2022"
    bodyName := "Council"
    totalSeats := some 15
    quorum := .fixedCount 7 false
    tenure := some
      { termYears := 4, maxTerms := some 2, retirementAge := none, isLifetimeCap := true }
    hasCastingVote := false
    meetingsPerYearMin := some 4
    meetsEveryQuarter := true }

/-- Registry entry for the Council. -/
def pmdcCouncilEntry : BoardEntry :=
  { board := pmdcCouncil, minSeats := some 15, maxSeats := some 15, coOption := false
    sources :=
      [pmdcCouncilCompositionText, pmdcCouncilTermText, pmdcCouncilVacancyText,
        pmdcCouncilMeetingsText] }

/-- Longest the President of the Council may hold that office (s. 7(2)): three years, or less if
the President's term as member ends first. -/
def pmdcPresidentMaxTermYears : Nat := 3

/-! ### 4.4 Public Procurement Regulatory Authority Ordinance, 2002 — the Board -/

def ppraBoardCompositionText : StatutoryText :=
  { act := "Public Procurement Regulatory Authority Ordinance, 2002"
    citation := "Section 6(2), (4), (6)"
    pdfFile := ppraPdf
    pdfPage := 6
    verbatim := "(2) The Board shall consist of the following Members, namely: | (1) Secretary, Finance Division. Chairperson (2) Secretary, Ministry of Industries and Production. Member (3) Secretary, Defence Production Division. Member (4) Secretary Ministry of Water and Power. Member (5) Secretary, Ministry of Housing and Works. Member (6) Secretary, Ministry of Communications. Member (7) Three Members from private sector to be nominated by the Federal Government. Members (8) Managing Director. Member | (4) A member appointed from the private sector shall hold office for a period of three years and shall be entitled to such terms and conditions as the Federal Government may determine. | (6) A casual vacancy in the office of a private sector member shall be filled by appointment of another member from the private sector for the residue of the terms of his predecessor." }

def ppraBoardMeetingText : StatutoryText :=
  { act := "Public Procurement Regulatory Authority Ordinance, 2002"
    citation := "Section 7(2)-(5)"
    pdfFile := ppraPdf
    pdfPage := 7
    verbatim := "(2) Five members shall constitute a quorum for a meeting of the Board requiring a decision by the Board. (3) The meeting of the Board shall be held at such times, places and in such manner as may be prescribed by regulation. | (5) The decision of the Board shall be taken by the majority of its members present and, in case of a tie, the member presiding a meeting shall have a casting vote." }

/-- The Board: six Secretaries, three private-sector Members and the Managing Director, 10 in all
(s. 6(2)); private-sector members hold office for three years with no stated cap (s. 6(4)), and a
member filling a casual vacancy serves only the residue of the predecessor's term (s. 6(6)); quorum
of five (s. 7(2)); meeting times left to regulation (s. 7(3)); the member presiding has a casting
vote (s. 7(5)).

The quorum of five is stated for "a meeting of the Board requiring a decision by the Board"; the
Ordinance fixes none for a meeting that takes no decision. -/
def ppraBoard : StatutoryBoard :=
  { name := "Public Procurement Regulatory Authority"
    act := "Public Procurement Regulatory Authority Ordinance, 2002"
    bodyName := "Board"
    totalSeats := some 10
    quorum := .fixedCount 5 false
    tenure := some { termYears := 3, maxTerms := none, retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := none }

/-- Registry entry for the PPRA Board. -/
def ppraBoardEntry : BoardEntry :=
  { board := ppraBoard, minSeats := some 10, maxSeats := some 10, coOption := false
    sources := [ppraBoardCompositionText, ppraBoardMeetingText] }

/-! ### 4.5 Capital Development Authority Ordinance, 1960 — the Board -/

def cdaBoardConstitutionText : StatutoryText :=
  { act := "Capital Development Authority Ordinance, 1960"
    citation := "Section 6(1)-(4)"
    pdfFile := cdaPdf
    pdfPage := 6
    verbatim := "(1) The Board shall consist of not less than three members, to be appointed by the Federal Government. | (3) The Chairman and other members shall hold office during the pleasure of the Federal Government and unless sooner removed the Chairman and the Financial Adviser shall hold office for a period of five years and other members shall hold office for a period of four years. (4) Any person ceasing to be Chairman, Vice Chairman or member of the Board, by reason of the expiry of the term of his office, shall be eligible for reappointment for another term or for such shorter term as the Federal Government may decide." }

def cdaBoardMeetingsText : StatutoryText :=
  { act := "Capital Development Authority Ordinance, 1960"
    citation := "Section 10(2)"
    pdfFile := cdaPdf
    pdfPage := 7
    verbatim := "(2) The meetings of the Board shall be held at such times and places and in such manner as the regulations may provide; Provided that until regulations are made in this behalf, the meetings of the Board shall be held as and when convened by the Chairman." }

/-- The Board: not less than three members with no upper limit (s. 6(1)); ordinary members hold
office for four years and may be reappointed (s. 6(3)–(4)); the manner of meetings, and so the
quorum, is left to regulations (s. 10(2)). The Chairman and the Financial Adviser serve five
years: see `cdaChairmanTermYears`.

The four years are a ceiling, not a guarantee. Every member holds office "during the pleasure of
the Federal Government" and may be removed sooner (s. 6(3)), and a reappointment is "for another
term or for such shorter term as the Federal Government may decide" (s. 6(4)), so both renewal and
its length are in the Government's discretion. -/
def cdaBoard : StatutoryBoard :=
  { name := "Capital Development Authority"
    act := "Capital Development Authority Ordinance, 1960"
    bodyName := "Board"
    totalSeats := none
    quorum := .delegatedToRules
    tenure := some { termYears := 4, maxTerms := none, retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Registry entry for the CDA Board. -/
def cdaBoardEntry : BoardEntry :=
  { board := cdaBoard, minSeats := some 3, maxSeats := none, coOption := false
    sources := [cdaBoardConstitutionText, cdaBoardMeetingsText] }

/-- Term of the Chairman and of the Financial Adviser of the CDA Board (s. 6(3)). -/
def cdaChairmanTermYears : Nat := 5

/-! ### 4.6 Benazir Income Support Programme Act, 2010 — the Board -/

def bispBoardText : StatutoryText :=
  { act := "Benazir Income Support Programme Act, 2010"
    citation := "Section 5(3), (4), (7), (9)"
    pdfFile := bispPdf
    pdfPage := 5
    verbatim := "(3) The Board shall, at any time, consist of not less than nine and not more than eleven Members including the Chairperson to be appointed by the Chief Patron on the advice of the Executive Patron. | (4) The Members of the Board shall be appointed from amongst Government, non-governmental organizations and technical experts who have relevance to the purposes of the Programme having such qualifications and experience as may be determined by the Federal Government by notification in the official Gazette for a term of three years. | (7) The Board shall meet at least four times in a year | (9) Simple majority of the total membership of the Board shall constitute the quorum for a meeting of the Board, and the decisions of the Board shall be made by simple majority of the total membership of the Board. The Chairperson shall have in case of equality of votes a casting vote." }

/-- The Board: nine to eleven Members including the Chairperson (s. 5(3)); three-year term with no
stated cap (s. 5(4)); at least four meetings a year, with nothing said about spacing them
(s. 5(7)); quorum is a simple majority of the total membership and the Chairperson has a casting
vote (s. 5(9)). -/
def bispBoard : StatutoryBoard :=
  { name := "Benazir Income Support Programme"
    act := "Benazir Income Support Programme Act, 2010"
    bodyName := "Board"
    totalSeats := none
    quorum := .strictMajority false
    tenure := some { termYears := 3, maxTerms := none, retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 4
    meetsEveryQuarter := false }

/-- Registry entry for the BISP Board. -/
def bispBoardEntry : BoardEntry :=
  { board := bispBoard, minSeats := some 9, maxSeats := some 11, coOption := false
    sources := [bispBoardText] }

/-! ### 4.7 Legal Aid and Justice Authority Act, 2020 — the Board of Governors -/

def lajaBoardCompositionText : StatutoryText :=
  { act := "Legal Aid and Justice Authority Act, 2020"
    citation := "Section 5(1)"
    pdfFile := lajaPdf
    pdfPage := 4
    verbatim := "5. Composition of the Board.-(1) The Board of Governors shall consist of the following members, namely:- (a) Federal Minister for Law and Justice Chairperson (b) Attorney-General for Pakistan Member (c) one Member from the Senate of Pakistan to Member be nominated by the Chairman Senate (d) one Member of the National Assembly to be Member appointed by the Speaker National Assembly (e) Advocate General of each Province and Member Islamabad Capital Territory (f) Secretary, Ministry of Human Rights Member (g) Secretary, Ministry of Finance Member (h) Secretary, Ministry of Law and Justice Member" }

def lajaBoardMeetingsText : StatutoryText :=
  { act := "Legal Aid and Justice Authority Act, 2020"
    citation := "Sections 5(1)(i)-(k), 5(3), 6(1)-(3)"
    pdfFile := lajaPdf
    pdfPage := 5
    verbatim := "(i) Vice-Chairman, Pakistan Bar Council Member (j) one prominent female social worker Member (k) Director General of the Authority Member-cum Secretary | (3) The Authority may, with the prior approval of the Government, co-opt any other person as a member. | 6. Meetings of the Board.-(1) The Chairperson may convene meetings of the Board at such time and place as he considers necessary for the efficient performance of the functions of the Board. (2) At any meeting of the Board the quorum shall be seven members. (3) All issues arising at any meeting of the Board shall be decided by the majority of votes of the members present and voting." }

/-- The Board of Governors: office-holders listed in s. 5(1), among them the Advocate General "of
each Province and Islamabad Capital Territory", so the Act itself states no seat total, and the
Authority may co-opt further members (s. 5(3)); quorum of seven (s. 6(2)). No term, casting vote or
meeting frequency is fixed. -/
def lajaBoard : StatutoryBoard :=
  { name := "Legal Aid and Justice Authority"
    act := "Legal Aid and Justice Authority Act, 2020"
    bodyName := "Board of Governors"
    totalSeats := none
    quorum := .fixedCount 7 false
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Registry entry for the Legal Aid and Justice Authority Board. -/
def lajaBoardEntry : BoardEntry :=
  { board := lajaBoard, minSeats := none, maxSeats := none, coOption := true
    sources := [lajaBoardCompositionText, lajaBoardMeetingsText] }

/-! ### 4.8 Special Technology Zones Authority Act, 2021 — the Board of Governors -/

def stzaBoardText : StatutoryText :=
  { act := "Special Technology Zones Authority Act, 2021"
    citation := "Section 6(1)-(3), (5), (7)"
    pdfFile := stzaPdf
    pdfPage := 11
    verbatim := "(1) There shall be a Board of Governors of the Authority comprising of the following members, namely: | (a) the Prime Minister of the Islamic Republic of Pakistan shall be its President; (b) Federal Minister in Charge of the Division Concerned; (c) Chairperson of the Authority; and (d) not less than seven and not more than twenty-five ex-officio and Independent members, provided that not less than five Independent members shall be appointed from private sector | (2) The ex-officio | members shall be appointed by the Federal Government for a term of four years | Provided that the independent members shall be appointed for a term of four years by the Prime Minister on recommendation of the Secretary of the Division concerned. | (3) An ex-officio member shall hold office as member till such time he holds the office by virtue of which he is a member | (5) The Board shall meet at least twice in a year. | (7) The quorum for a meeting of the Board shall be one-third of the total membership of the Board, and decisions of the Board shall be made with majority of total present members of the Board." }

/-- The Board of Governors: the Prime Minister, the Minister in charge, the Chairperson of the
Authority and seven to twenty-five further members, so 10 to 28 (s. 6(1)); four-year terms with no
stated cap (s. 6(2)); at least two meetings a year (s. 6(5)); quorum of one-third of the total
membership (s. 6(7)). No casting vote is given.

`tenure` is that of the independent members, whom the proviso to s. 6(2) appoints for four years.
As amended, the body of s. 6(2) gives the same four-year term to "the ex-officio members", while
s. 6(3) keeps an ex-officio member in office only for as long as he holds the qualifying office;
the model follows s. 6(3) for them, as it does for every ex-officio member in the registry. -/
def stzaBoard : StatutoryBoard :=
  { name := "Special Technology Zones Authority"
    act := "Special Technology Zones Authority Act, 2021"
    bodyName := "Board of Governors"
    totalSeats := none
    quorum := .fraction 1 3 true false
    tenure := some { termYears := 4, maxTerms := none, retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := some 2 }

/-- Registry entry for the STZA Board of Governors. -/
def stzaBoardEntry : BoardEntry :=
  { board := stzaBoard, minSeats := some 10, maxSeats := some 28, coOption := false
    sources := [stzaBoardText] }

/-! ### 4.9 Pakistan Sovereign Wealth Fund Act, 2023 — the Board -/

def swfBoardText : StatutoryText :=
  { act := "Pakistan Sovereign Wealth Fund Act, 2023"
    citation := "Sections 15, 16(1)"
    pdfFile := swfPdf
    pdfPage := 11
    verbatim := "The Board shall consist of seven directors appointed by Supervisor Council from the private sector | (1) Term of every director of the Board shall be five years from the date of his appointment. Director of the Board shall be eligible for reappointment for one or more additional terms." }

def swfBoardRegulationsText : StatutoryText :=
  { act := "Pakistan Sovereign Wealth Fund Act, 2023"
    citation := "Section 17(2)(t)"
    pdfFile := swfPdf
    pdfPage := 13
    verbatim := "(t) to develop regulations regulating the Board work and meetings;" }

def swfCeoText : StatutoryText :=
  { act := "Pakistan Sovereign Wealth Fund Act, 2023"
    citation := "Section 22(1)"
    pdfFile := swfPdf
    pdfPage := 15
    verbatim := "(1) The Board shall appoint CEO of the Fund for a term of five years renewable for other periods and he shall be deemed member of the Board." }

/-- The Board: seven directors appointed by the Supervisory Council (s. 15), each for five years
and eligible for one or more further terms (s. 16(1)); the Board regulates its own work and
meetings (s. 17(2)(t)), so the Act fixes no quorum. The casting votes in the Act belong to the
Supervisory Council and to Board committees, not to the Board.

Seats: s. 15 fixes the appointed directors at seven (`swfAppointedDirectors`), and s. 22(1) adds
that the CEO, whom the Board itself appoints, "shall be deemed member of the Board". The Act does
not say whether the CEO may be one of the seven. The membership is therefore eight if the CEO is a
person other than the seven directors and seven if not, and it is recorded as that range
(`minSeats := some 7`, `maxSeats := some 8`) with `totalSeats := none`. -/
def swfBoard : StatutoryBoard :=
  { name := "Pakistan Sovereign Wealth Fund"
    act := "Pakistan Sovereign Wealth Fund Act, 2023"
    bodyName := "Board"
    totalSeats := none
    quorum := .delegatedToRules
    tenure := some { termYears := 5, maxTerms := none, retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Directors the Supervisory Council appoints to the Sovereign Wealth Fund Board (s. 15). -/
def swfAppointedDirectors : Nat := 7

/-- Members the Act deems to sit on the Board beside the appointed directors: the CEO (s. 22(1)). -/
def swfDeemedMembers : Nat := 1

/-- Registry entry for the Sovereign Wealth Fund Board. -/
def swfBoardEntry : BoardEntry :=
  { board := swfBoard, minSeats := some swfAppointedDirectors
    maxSeats := some (swfAppointedDirectors + swfDeemedMembers), coOption := false
    sources := [swfBoardText, swfBoardRegulationsText, swfCeoText] }

/-! ### 4.10 National Information Technology Board Act, 2022 — the Board -/

def nitbBoardCompositionText : StatutoryText :=
  { act := "National Information Technology Board Act, 2022"
    citation := "Sections 4(1)(a)-(i), 4(3)"
    pdfFile := nitbPdf
    pdfPage := 5
    verbatim := "(a) Federal Minister of the division concerned. Chairman (b) Secretary of the division concerned. Member ex-officio (c) Secretary, Finance Division. Member ex-officio (d) Secretary of the division to which Business of science and technology stands allocated. Member ex-officio (e) Chief Executive Officer of Board. Member ex-officio (f) Member IT of the division to which business of IT stands allocated. Member ex-officio (g) Director General (Technical), Inter-Services Intelligence. Member ex-officio (h) Secretary, National Telecommunication and Information Technology Security Board. Member ex-officio (i) any expert from public or private sector as may be co-opted with approval of the Board. Co-opted members | (3) The business of the Board shall be conducted as may be prescribed by regulations." }

def nitbBoardMeetingsText : StatutoryText :=
  { act := "National Information Technology Board Act, 2022"
    citation := "Section 6(2)-(3)"
    pdfFile := nitbPdf
    pdfPage := 6
    verbatim := "(2) One half of the total members shall constitute a quorum for meetings of the Board requiring a decision by the Board. (3) The decisions of the Board shall be taken by majority of its members present and in case of a tie, the member presiding a meeting shall have a casting vote." }

/-- The Board: eight listed office-holders, clauses (a) to (h), plus any co-opted experts
(s. 4(1)); business as prescribed by regulations (s. 4(3)); quorum of one half of the total
members and a casting vote for the member presiding (s. 6(2)–(3)). The members sit ex officio.

`totalSeats := some 8` and the least quorum of four are the Board with nobody co-opted. Clause (i)
of s. 4(1) lists co-opted experts in the membership table itself, as "Co-opted members", so they
count in "the total members" of s. 6(2): with one expert co-opted the Board has nine members and
the quorum is five (`nitb_quorum_with_co_option`).

The quorum is stated for "meetings of the Board requiring a decision by the Board"; the Act fixes
none for a meeting that takes no decision. -/
def nitbBoard : StatutoryBoard :=
  { name := "National Information Technology Board"
    act := "National Information Technology Board Act, 2022"
    bodyName := "Board"
    totalSeats := some 8
    quorum := .fraction 1 2 true false
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := none }

/-- Registry entry for the NITB. -/
def nitbBoardEntry : BoardEntry :=
  { board := nitbBoard, minSeats := some 8, maxSeats := some 8, coOption := true
    sources := [nitbBoardCompositionText, nitbBoardMeetingsText] }

/-! ### 4.11 Board of Investment Ordinance, 2001 — the Board -/

def boiBoardCompositionText : StatutoryText :=
  { act := "Board of Investment Ordinance, 2001"
    citation := "Section 3(2)"
    pdfFile := boiPdf
    pdfPage := 4
    verbatim := "(2) The Board shall consist of | (a) the Chief Executive of the Islamic Republic of Pakistan who shall be its President; (b) Federal Minister in Charge of the Division, to which the business relating to the BOI is allocated, who shall be its Vice-President; (c) Chairman of the BOI; and (d) not less than seven and not more than twenty-five ex-officio members and non-official members, provided that not less than three non-official members shall be appointed from private sector" }

def boiBoardMeetingsText : StatutoryText :=
  { act := "Board of Investment Ordinance, 2001"
    citation := "Sections 6(1), 6(3)-(4), 7(2), 7(4)-(5)"
    pdfFile := boiPdf
    pdfPage := 5
    verbatim := "hereinafter referred to as non-official members, shall hold office for a term of two years and shall be eligible for re-appointment. | (3) A casual vacancy of any non-official member shall be filled in by appointment of another member for the residue of the term of his predecessor. (4) A non-official member shall hold office during the pleasure of the Federal Government | (2) The Board shall meet at least once every three months. | (4) The quorum for meeting shall be one-third of the total membership of the Board. (5) All questions in the meetings of the Board shall be decided by a majority of the members present and voting; and in case of equality of votes, the person presiding over the meeting" }

def boiBoardCastingVoteText : StatutoryText :=
  { act := "Board of Investment Ordinance, 2001"
    citation := "Section 7(5)"
    pdfFile := boiPdf
    pdfPage := 6
    verbatim := "shall have a second or casting vote." }

/-- The Board: the President, the Vice-President, the Chairman and seven to twenty-five further
members, so 10 to 28 (s. 3(2)); non-official members serve two years and may be re-appointed
(s. 6(1)); a meeting at least once every three months (s. 7(2)); quorum of one-third of the total
membership (s. 7(4)); the person presiding has a second or casting vote (s. 7(5)).

The two years are a ceiling: a non-official member holds office during the pleasure of the Federal
Government (s. 6(4)), and one appointed to a casual vacancy serves only the residue of the
predecessor's term (s. 6(3)). -/
def boiBoard : StatutoryBoard :=
  { name := "Board of Investment"
    act := "Board of Investment Ordinance, 2001"
    bodyName := "Board"
    totalSeats := none
    quorum := .fraction 1 3 true false
    tenure := some { termYears := 2, maxTerms := none, retirementAge := none }
    hasCastingVote := true
    meetingsPerYearMin := some 4
    meetsEveryQuarter := true }

/-- Registry entry for the Board of Investment. -/
def boiBoardEntry : BoardEntry :=
  { board := boiBoard, minSeats := some 10, maxSeats := some 28, coOption := false
    sources := [boiBoardCompositionText, boiBoardMeetingsText, boiBoardCastingVoteText] }

/-! ### 4.12 National Forensics Agency Act, 2024 — the Board of Governors -/

def nfaBoardText : StatutoryText :=
  { act := "National Forensics Agency Act, 2024"
    citation := "Sections 6, 7(1)-(2)"
    pdfFile := nfaPdf
    pdfPage := 6
    verbatim := "6. Board of Governors.-There shall be a Board of Governors of the Agency which shall comprise- | 1. Secretary of the division to which business of the Agency stands allocated Chairperson 2. Inspector General of Police, Islamabad Capital Territory or in his absence his nominee not below an officer of BPS-20 or equivalent Member 3. National Coordinator of National Counter Terrorism Authority (NACTA) or in his absence his nominee not below an officer of BPS-20 or equivalent Member 4. Director General of National Police Bureau (NPB) or in his absence his nominee not below an officer of BPS-20 or equivalent Member 5. Director General of the Agency Member-cum-Secretary | 7. Meetings of the Board.-(1) The Chairperson may convene meetings of the Board at such time and place as he considers necessary for the efficient performance of the functions of the Board. (2) At any meeting of the Board the quorum shall be three members." }

def nfaAnnualReportText : StatutoryText :=
  { act := "National Forensics Agency Act, 2024"
    citation := "Section 8(2)"
    pdfFile := nfaPdf
    pdfPage := 7
    verbatim := "(2) The annual report and accounts of the Agency for every financial year shall be submitted at a meeting of the Board within three months after the end of the financial year to which the accounts relate." }

/-- The Board of Governors: the five office-holders of the s. 6 table; quorum of three
(s. 7(2)). All sit ex officio; no casting vote is given.

Three of the five seats may be filled by a substitute: the Inspector General of Police, the
National Coordinator of NACTA and the Director General of the National Police Bureau each sit "or
in his absence his nominee not below an officer of BPS-20 or equivalent" (s. 6). The Chairperson
and the Director General of the Agency have no such substitute.

The Act states no meeting frequency; the Chairperson convenes the Board as he considers necessary
(s. 7(1)). `meetingsPerYearMin := some 1` is implied by s. 8(2): the annual report and accounts of
every financial year must be submitted "at a meeting of the Board" within three months after the
year ends, so the Board cannot lawfully go a year without meeting. -/
def nfaBoard : StatutoryBoard :=
  { name := "National Forensics Agency"
    act := "National Forensics Agency Act, 2024"
    bodyName := "Board of Governors"
    totalSeats := some 5
    quorum := .fixedCount 3 false
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := some 1 }

/-- Registry entry for the National Forensics Agency Board. -/
def nfaBoardEntry : BoardEntry :=
  { board := nfaBoard, minSeats := some 5, maxSeats := some 5, coOption := false
    sources := [nfaBoardText, nfaAnnualReportText] }

/-- Seats on the National Forensics Agency Board that a nominee may fill in the member's absence
(s. 6, items 2 to 4). -/
def nfaSeatsWithNominee : Nat := 3

/-! ### 4.13 Pakistan Single Window Act, 2021 — the Governing Council -/

def pswGoverningCouncilText : StatutoryText :=
  { act := "Pakistan Single Window Act, 2021"
    citation := "Section 4(1), (3), (6)"
    pdfFile := pswPdf
    pdfPage := 6
    verbatim := "4. The Governing Council.-(l) The Federal Government may, by notification in the official Gazette, establish a Governing Council comprising Chairperson and such members as the Federal Government may specify therein. | (3) The Federal Minister-in-charge of the Division to which business of this Act stands allocated shall be the Chairperson of the Governing Council. | (6) Decision of the Governing Council shall be by simple majority of the members present and voting and the Chairperson or member presiding shall have a casting vote in case of equality of the votes." }

/-- The Governing Council: a Chairperson and such members as the Federal Government notifies
(s. 4(1)); decisions by simple majority of those present and voting with a casting vote for the
Chairperson or member presiding (s. 4(6)). The Act states no quorum, term or meeting frequency. -/
def pswGoverningCouncil : StatutoryBoard :=
  { name := "Pakistan Single Window"
    act := "Pakistan Single Window Act, 2021"
    bodyName := "Governing Council"
    totalSeats := none
    quorum := .delegatedToRules
    tenure := none
    hasCastingVote := true
    meetingsPerYearMin := none }

/-- Registry entry for the Pakistan Single Window Governing Council. -/
def pswGoverningCouncilEntry : BoardEntry :=
  { board := pswGoverningCouncil, minSeats := none, maxSeats := none, coOption := false
    sources := [pswGoverningCouncilText] }

/-! ### 4.14 Export-Import Bank of Pakistan Act, 2022 — the Board of directors -/

def eximBoardCompositionText : StatutoryText :=
  { act := "Export-Import Bank of Pakistan Act, 2022"
    citation := "Section 11(2)"
    pdfFile := eximPdf
    pdfPage := 12
    verbatim := "(a) A person, nominated by the Federal Government. Chairman (b) Secretary, Ministry of Commerce or any other person nominated by him on his behalf not below the rank of Additional Secretary ex-officio director (c) Additional Secretary, Ministry of Finance ex-officio director (d) three directors to be appointed by the Federal Government from the private sector in accordance with section 17 Independent director (e) The President to be appointed under section 15 Executive director" }

def eximDirectorTermText : StatutoryText :=
  { act := "Export-Import Bank of Pakistan Act, 2022"
    citation := "Section 17(2)-(4)"
    pdfFile := eximPdf
    pdfPage := 14
    verbatim := "(2) An independent director shall be appointed for a term of three years and on such terms and conditions as the Board may determine under section 19. | (3) On the expiry of his term of office, an independent director may be reappointed by the Federal Government for an additional term of three years or less | (4) An independent director shall not serve for more than nine years on the Board and shall not be appointed after two consecutive terms unless a period of three years has lapsed." }

def eximDirectorHoldoverText : StatutoryText :=
  { act := "Export-Import Bank of Pakistan Act, 2022"
    citation := "Section 22(5)"
    pdfFile := eximPdf
    pdfPage := 16
    verbatim := "(5) Upon resignation or expiration of the term of office of independent director, if the new independent director has not yet been appointed, the director resigning or retiring at the end of such term, shall remain in office until the appointment of the new independent director." }

def eximBoardMeetingsText : StatutoryText :=
  { act := "Export-Import Bank of Pakistan Act, 2022"
    citation := "Section 23(1)-(4)"
    pdfFile := eximPdf
    pdfPage := 16
    verbatim := "23. Board meetings.-(1) There shall be at least one meeting of the Board every quarter to be convened by the Chairman | (2) The Chairman shall preside the meetings of the Board. If the Chairman is not present at the meeting, | the directors attending the meeting shall, if they constitute a quorum, elect a director to act as the Chairman and preside over such meeting. | (3) The quorum for a meeting of the Board shall not be less than four including at least two independent directors directors attending in person or through video-link. | (4) The Board shall make decisions by a majority of the votes of the directors present and voting at a meeting of the Board at which quorum is present. Each director shall have one vote. In case of an equality of votes, the Chairman shall have a casting vote. However, the following decisions shall require a decision by three-fourth majority, which shall include the vote of the ex-officio director representing the Ministry of Finance" }

/-- The Board: the Chairman, two ex-officio directors, three independent directors and the
President, 7 in all (s. 11(2)); an independent director serves three-year terms, no more than two
consecutively without a three-year gap, and no more than nine years on the Board in all
(s. 17(2)–(4)); at least one meeting every quarter (s. 23(1)); quorum of not less than four, of whom
at least two independent (s. 23(3)); the Chairman has a casting vote (s. 23(4)). `maxTerms` is the
consecutive cap; the nine-year total is `eximIndependentDirectorMaxTotalYears`.

`quorum := .fixedCount 4 false` is the head count only. Four directors of whom fewer than two are
independent are not a quorum; the whole rule of s. 23(3) is `eximQuorumMet`. The Chairman is not a
condition of the quorum: in his absence the directors attending elect one of themselves to preside
(s. 23(2)).

The casting vote breaks a tie on an ordinary majority decision. Three kinds of decision (the
statement of corporate intent and business plan, the annual budget statement, and the sale of
assets) need a three-fourths majority that includes the vote of the ex-officio director
representing the Ministry of Finance (s. 23(4)), where a tie cannot carry the decision and the
casting vote has no part.

A term may end later than its three years: an independent director whose term has expired, or who
has resigned, "shall remain in office until the appointment of the new independent director"
(s. 22(5)). A further term may be shorter than three years (s. 17(3)). -/
def eximBoard : StatutoryBoard :=
  { name := "Export-Import Bank of Pakistan"
    act := "Export-Import Bank of Pakistan Act, 2022"
    bodyName := "Board of directors"
    totalSeats := some 7
    quorum := .fixedCount 4 false
    tenure := some
      { termYears := 3, maxTerms := some 2, retirementAge := none, isLifetimeCap := false }
    hasCastingVote := true
    meetingsPerYearMin := some 4
    meetsEveryQuarter := true }

/-- Registry entry for the EXIM Bank Board. -/
def eximBoardEntry : BoardEntry :=
  { board := eximBoard, minSeats := some 7, maxSeats := some 7, coOption := false
    sources :=
      [eximBoardCompositionText, eximDirectorTermText, eximDirectorHoldoverText,
        eximBoardMeetingsText] }

/-- Independent directors who must be among the EXIM Bank quorum (s. 23(3)). -/
def eximQuorumMinIndependent : Nat := 2

/-- Independent directors on the EXIM Bank Board (s. 11(2)(d)); the other four seats are the
Chairman, the two ex-officio directors and the President. -/
def eximIndependentSeats : Nat := 3

/-- The whole quorum of s. 23(3): `present` directors, of whom `independentPresent` are
independent, are a quorum when there are at least four and at least two are independent. The
other three conditions only reject attendance that cannot exist: more independent directors than
the three seats or than the directors present, or more of the other directors than the four other
seats. -/
def eximQuorumMet (present independentPresent : Nat) : Bool :=
  eximBoard.quorum.metBy 7 present false &&
    decide (eximQuorumMinIndependent ≤ independentPresent) &&
    decide (independentPresent ≤ eximIndependentSeats) &&
    decide (independentPresent ≤ present) &&
    decide (present ≤ independentPresent + 4)

/-- Most years an independent director may serve on the EXIM Bank Board in all (s. 17(4)). -/
def eximIndependentDirectorMaxTotalYears : Nat := 9

/-- Gap required before an independent director who has served two consecutive terms may be
appointed again (s. 17(4)). -/
def eximIndependentDirectorCoolingOffYears : Nat := 3

/-! ### 4.15 Cannabis Control and Regulatory Authority Act, 2024 — the Board of Governors -/

def ccraBoardCompositionText : StatutoryText :=
  { act := "Cannabis Control and Regulatory Authority Act, 2024"
    citation := "Section 4(1)(a)-(f)"
    pdfFile := ccraPdf
    pdfPage := 5
    verbatim := "4. Board of Governors.-(1) The General administration, supervision and control of the affairs of the Authority shall vest in the Board which shall consist of,- (a) Secretary, Defence Division Chairperson (b) Secretary, Cabinet Division or Member his nominee not below the rank of (BPS-20) (c) Secretary, Ministry of Law and Justice Member or his nominee not below the rank of (BPS-20) (d) Secretary, Ministry of National Food Security Member and Research or his nominee not below the rank of (BPS-20) (e) Chief Secretary of each Province or Member his nominee not below the rank of (BPS-20) (f) two members from whom-" }

def ccraBoardTenureText : StatutoryText :=
  { act := "Cannabis Control and Regulatory Authority Act, 2024"
    citation := "Section 4(1)(g)-(m), 4(3)"
    pdfFile := ccraPdf
    pdfPage := 6
    verbatim := "(g) one Member of the National Assembly Ex-officio Member nominated by the Speaker of the National Assembly and one member of the Senate nominated by the Chairman of the Senate of Pakistan; (h) the Chairman of the PCSIR or any Ex-officio Member other officer nominated by the Chairman, PCSIR not below the rank of BPS-20; (i) a representative of the Inter-Services Ex-officio Member Intelligence not below the rank of Deputy Director General (BPS-20) nominated by the head of intelligence agency; (j) a representative of Intelligence Bureau Ex-officio Member not below the rank of Deputy Director General (BPS-20) nominated by the head of intelligence agency; (k) one member from Anti-Narcotics Force Ex-officio Member not below the rank of BPS-20; (l) one member from DRAP not below Ex-officio Member the rank of BPS-20 (m) Director General Member/ Cum Secretary | (3) The Members appointed under clause (f) of sub-section (1) shall hold office for a period of four years which term may be extended for a further period of four years on demonstration of satisfactory performance: Provided that no Member shall be appointed or continue in office if he has attained the age of sixty-three years: Provided further that the member shall be eligible for the re-appointment only once." }

def ccraBoardMeetingsText : StatutoryText :=
  { act := "Cannabis Control and Regulatory Authority Act, 2024"
    citation := "Section 6(2)-(3), (7)"
    pdfFile := ccraPdf
    pdfPage := 8
    verbatim := "(2) The Board shall meet as often as may be necessary for the performance of its functions but not less than three times in a calendar year. (3) A simple majority of the total membership shall constitute the quorum for a meeting of the Board. Agenda of the meeting shall be presented only once the quorum is complete. The decision of the Board shall be adopted by simple majority of the Members present and voting: | (7) The Authority may, with the prior approval of the Government, co-opt any other person as a member with no right to vote." }

/-- The Board of Governors: the office-holders of s. 4(1), among them the Chief Secretary "of each
Province", so the Act itself states no seat total; the two private-sector members serve four
years, extendable once, and not past the age of sixty-three (s. 4(3)); not less than three meetings
a calendar year (s. 6(2)); quorum is a simple majority of the total membership (s. 6(3)); a
non-voting member may be co-opted (s. 6(7)). No casting vote is given.

The second four years are not automatic: the term "may be extended ... on demonstration of
satisfactory performance" (s. 4(3)), so `maxTerms := some 2` is the most the Act allows, not an
entitlement. A member is "eligible for the re-appointment only once", which is not confined to
consecutive terms (`isLifetimeCap := true`). The age limit bars appointment and continuance alike
("appointed or continue in office"), so here `effectiveServiceYears` needs no separate
appointment-age rule. -/
def ccraBoard : StatutoryBoard :=
  { name := "Cannabis Control and Regulatory Authority"
    act := "Cannabis Control and Regulatory Authority Act, 2024"
    bodyName := "Board of Governors"
    totalSeats := none
    quorum := .strictMajority false
    tenure := some
      { termYears := 4, maxTerms := some 2, retirementAge := some 63, isLifetimeCap := true }
    hasCastingVote := false
    meetingsPerYearMin := some 3 }

/-- Registry entry for the Cannabis Control and Regulatory Authority Board. -/
def ccraBoardEntry : BoardEntry :=
  { board := ccraBoard, minSeats := none, maxSeats := none, coOption := true
    sources := [ccraBoardCompositionText, ccraBoardTenureText, ccraBoardMeetingsText] }

/-! ### 4.16 China Pakistan Economic Corridor Authority Act, 2021 — the Authority -/

def cpecMemberDefinitionText : StatutoryText :=
  { act := "China Pakistan Economic Corridor Authority Act, 2021"
    citation := "Section 2(ix)"
    pdfFile := cpecPdf
    pdfPage := 4
    verbatim := "(ix) “Member” means a Member of the Authority appointed under section 7 and shall include the Chairperson, Executive Director Operations and Executive Director Research;" }

def cpecCompositionText : StatutoryText :=
  { act := "China Pakistan Economic Corridor Authority Act, 2021"
    citation := "Section 5(1), (3)"
    pdfFile := cpecPdf
    pdfPage := 6
    verbatim := "5. Composition of the Authority.-(1) The Authority shall comprise a Chairperson, an Executive Director Operations, an Executive Director Research and six other Members. | (3) The Authority may, with the prior approval of the Prime Minister, co-opt any other person, as a Member, from time to time." }

def cpecMemberTermText : StatutoryText :=
  { act := "China Pakistan Economic Corridor Authority Act, 2021"
    citation := "Section 7(1)-(2)"
    pdfFile := cpecPdf
    pdfPage := 7
    verbatim := "7. Appointment of the Members.-(1) Members of the Authority shall be appointed by the Prime Minister for a term of four years, on such terms and conditions as may be determined by the Prime Minister. (2) Upon completion of the first term, each Member shall be eligible for re-appointment for one additional term of four years: Provided that no person shall be appointed as Member for more than two consecutive terms." }

def cpecMeetingsText : StatutoryText :=
  { act := "China Pakistan Economic Corridor Authority Act, 2021"
    citation := "Section 12(5)"
    pdfFile := cpecPdf
    pdfPage := 8
    verbatim := "(5) The Authority shall meet at least once in every quarter of the financial year." }

def cpecQuorumText : StatutoryText :=
  { act := "China Pakistan Economic Corridor Authority Act, 2021"
    citation := "Section 12(7)-(8)"
    pdfFile := cpecPdf
    pdfPage := 9
    verbatim := "(7) The decision of the Authority shall be taken by the majority of total Members. (8) The quorum for a meeting shall be two-third of the total Members with a fraction being counted as one." }

/-- The Authority: a Chairperson, two Executive Directors and six other Members, 9 in all, with a
power to co-opt (s. 5(1), (3)); four-year terms and one additional term (s. 7); a meeting at least
once in every quarter of the financial year (s. 12(5)); quorum of two-thirds of the total Members,
a fraction counted as one (s. 12(8)). Decisions need a majority of total Members and no casting
vote is given.

The cap is on consecutive terms only: "no person shall be appointed as Member for more than two
consecutive terms" (s. 7(2)), so `isLifetimeCap := false`.

Whether a co-opted person counts in "the total Members" of s. 12(8) is not settled by the text.
Section 5(3) co-opts a person "as a Member", but s. 2(ix) defines a Member as one "appointed under
section 7" (with the Chairperson and the two Executive Directors), and a co-opted person is not so
appointed. The registered quorum of six is that of the nine statutory Members, which is the reading
on which a co-opted person is outside the total. On the other reading one co-opted Member makes the
total ten and the quorum seven (`cpec_quorum_rounding`). -/
def cpecAuthority : StatutoryBoard :=
  { name := "China Pakistan Economic Corridor Authority"
    act := "China Pakistan Economic Corridor Authority Act, 2021"
    bodyName := "Authority"
    totalSeats := some 9
    quorum := .fraction 2 3 true false
    tenure := some
      { termYears := 4, maxTerms := some 2, retirementAge := none, isLifetimeCap := false }
    hasCastingVote := false
    meetingsPerYearMin := some 4
    meetsEveryQuarter := true }

/-- Registry entry for the CPEC Authority. -/
def cpecAuthorityEntry : BoardEntry :=
  { board := cpecAuthority, minSeats := some 9, maxSeats := some 9, coOption := true
    sources :=
      [cpecMemberDefinitionText, cpecCompositionText, cpecMemberTermText, cpecMeetingsText,
        cpecQuorumText] }

/-! ### 4.17 Naya Pakistan Housing and Development Authority Act, 2020 — the Policy Board -/

def naphdaPolicyBoardText : StatutoryText :=
  { act := "Naya Pakistan Housing and Development Authority Act, 2020"
    citation := "Section 6(2)-(5)"
    pdfFile := naphdaPdf
    pdfPage := 9
    verbatim := "(2) The Patron shall, by notification in the official Gazette, constitute the Policy Board comprising not less than five and not more than eleven members (including the Chairman), for a term of five years. In case of any casual vacancy, a member (other than the Chairman) may, in the like manner, be nominated by the Patron for the remaining unexpired term of the outgoing member. (3) The Chairman shall preside over the meetings of the Policy Board, however, in his absence, a member nominated by the Chairman may so preside. | provided that no individual shall serve for more than two consecutive terms as a member. | (5) Two thirds (2/3rd) of the members, including the Chairman or his nominee under" }

def naphdaPolicyBoardQuorumText : StatutoryText :=
  { act := "Naya Pakistan Housing and Development Authority Act, 2020"
    citation := "Section 6(5)-(6)"
    pdfFile := naphdaPdf
    pdfPage := 10
    verbatim := "present in person or through video-conference or tele-conference, shall constitute the quorum for a meeting of the Policy Board. | provided that in the event of a tie, the Chairman or his nominee under sub-section (3) of this Section 6 presiding at such meeting shall have a second and casting vote. (6) The Policy Board shall meet at least once in every calendar quarter" }

def naphdaChairmanAgeText : StatutoryText :=
  { act := "Naya Pakistan Housing and Development Authority Act, 2020"
    citation := "Section 10(3)"
    pdfFile := naphdaPdf
    pdfPage := 11
    verbatim := "(3) The Chairman shall not be more than sixty two years of age on the date of first appointment as Chairman." }

def naphdaChairmanTermText : StatutoryText :=
  { act := "Naya Pakistan Housing and Development Authority Act, 2020"
    citation := "Section 10(5)"
    pdfFile := naphdaPdf
    pdfPage := 12
    verbatim := "(5) The Chairman shall, subject to this Act, hold office for a term of five years and may be re-appointed by the Patron for an additional term of five years. Explanation: In the event of reappointment as Chairman, sub-section (3) of this section, shall not apply." }

/-- The Policy Board: five to eleven members including the Chairman, for five years (s. 6(2)); no
more than two consecutive terms (s. 6(4)); quorum of two-thirds of the members including the
Chairman or his nominee, who has a second and casting vote on a tie (s. 6(5)); a meeting at least
once in every calendar quarter (s. 6(6)).

The cap is on consecutive terms only (`isLifetimeCap := false`). A member nominated to a casual
vacancy serves "the remaining unexpired term of the outgoing member" (s. 6(2)). The
presiding-officer condition of the quorum is met by the Chairman or by the member he has nominated
to preside in his absence (s. 6(3), (5)).

The Chairman, who is one of the members, has rules of his own in s. 10: a five-year term and one
additional term (s. 10(5)), and an age limit that applies to the first appointment only
(`naphdaChairmanMaxFirstAppointmentAge`, `naphdaChairmanAppointable`). -/
def naphdaPolicyBoard : StatutoryBoard :=
  { name := "Naya Pakistan Housing and Development Authority"
    act := "Naya Pakistan Housing and Development Authority Act, 2020"
    bodyName := "Policy Board"
    totalSeats := none
    quorum := .fraction 2 3 true true
    tenure := some
      { termYears := 5, maxTerms := some 2, retirementAge := none, isLifetimeCap := false }
    hasCastingVote := true
    meetingsPerYearMin := some 4
    meetsEveryQuarter := true }

/-- Registry entry for the NAPHDA Policy Board. -/
def naphdaPolicyBoardEntry : BoardEntry :=
  { board := naphdaPolicyBoard, minSeats := some 5, maxSeats := some 11, coOption := false
    sources :=
      [naphdaPolicyBoardText, naphdaPolicyBoardQuorumText, naphdaChairmanAgeText,
        naphdaChairmanTermText] }

/-- Oldest age at which a person may be appointed Chairman of NAPHDA for the first time
(s. 10(3): not "more than sixty two years of age on the date of first appointment"). -/
def naphdaChairmanMaxFirstAppointmentAge : Nat := 62

/-- Term of the Chairman of NAPHDA, who may be re-appointed for one additional term of the same
length (s. 10(5)). -/
def naphdaChairmanTermYears : Nat := 5

/-- May a person of `age` be appointed Chairman of NAPHDA? A first appointment is barred after
sixty-two (s. 10(3)); a re-appointment is not, because the Explanation to s. 10(5) disapplies
sub-section (3) "in the event of reappointment". The Act sets no retirement age for the
Chairman. -/
def naphdaChairmanAppointable (age : Nat) (isReappointment : Bool) : Bool :=
  isReappointment || decide (age ≤ naphdaChairmanMaxFirstAppointmentAge)

/-! ### 4.18 Pakistan Land Port Authority Act, 2025 — the Governing Council -/

def plpaGoverningCouncilHeadText : StatutoryText :=
  { act := "Pakistan Land Port Authority Act, 2025"
    citation := "Section 4(1)(a)"
    pdfFile := plpaPdf
    pdfPage := 7
    verbatim := "shall constitute a Governing Council consisting of the following members, namely: | (a) Minister of the Administrative Division President" }

def plpaGoverningCouncilText : StatutoryText :=
  { act := "Pakistan Land Port Authority Act, 2025"
    citation := "Sections 4(1)(b)-(o), 5(1)-(2)"
    pdfFile := plpaPdf
    pdfPage := 8
    verbatim := "(b) Secretary of the Administrative Division Member (c) Secretary, Ministry of Commerce Member (d) Secretary, Ministry of Communications Member (e) Secretary, Ministry of Defence Member (f) Secretary, Revenue Division Member (g) Secretary, Ministry of Planning, Development and Special Initiatives Member (h) Secretary, Ministry of National Food Security & Research Member (i) Managing Director Member (j) Director General, Immigration and Passport Member (k) Chief Executive, Trade Development Authority Pakistan Member (l) Member Customs (Operations) Member (m) (n) President of Federation of Pakistan Chambers of Commerce and Industry or his nominee Economic Expert, having at least a Master degree in Economics or Trade from a recognized institution or University, and a minimum of ten years of professional experience in the fields of trade, commerce, or economic policy Member Member (o) Legal Expert, who is an advocate of the High Court with at least fifteen years experience with demonstrated expertise in customs laws; Member | (1) The meetings of the Governing Council shall be called by the President at least twice a year | (2) The quorum for a meeting of the Governing Council shall be half of the total members: Provided that no meeting of the Governing Council shall be held in the absence of the President and the Managing Director." }

def plpaPresidingText : StatutoryText :=
  { act := "Pakistan Land Port Authority Act, 2025"
    citation := "Section 5(4)"
    pdfFile := plpaPdf
    pdfPage := 9
    verbatim := "(4) The President or in his absence, the Managing Director shall preside over the meetings of the Governing Council." }

/-- The Governing Council: the fifteen members of clauses (a) to (o) of s. 4(1); invitees have no
vote (s. 4(3)); meetings at least twice a year (s. 5(1)); quorum of half of the total members
(s. 5(2)). Thirteen members sit ex officio and the Act fixes no term for the two experts; no
casting vote is given.

`requiresChair := true` records the proviso to s. 5(2): "no meeting of the Governing Council shall
be held in the absence of the President and the Managing Director". The words can be read two
ways, and the two differ when exactly one of the two office-holders attends.
* Joint absence: a meeting is barred only when both are absent, so at least one of them must
  attend. This is `plpaMeetingChairCondition` and the reading the model adopts.
* Both required: a meeting is barred when either is absent. This is
  `plpaMeetingChairConditionStrict`.

Section 5(4) supports the first: "The President or in his absence, the Managing Director shall
preside". It provides for a meeting held without the President, which the second reading forbids;
on that reading the Managing Director would never preside at a meeting that may be held
(`plpa_chair_readings`). The first reading gives both provisions effect and is the one the model
adopts. The second stays arguable on the words of the proviso alone, which is why it is kept as a
definition. The `chairPresent` argument of `quorum.metBy` is `plpaMeetingChairCondition`, as in
`plpaQuorumMet`. -/
def plpaGoverningCouncil : StatutoryBoard :=
  { name := "Pakistan Land Port Authority"
    act := "Pakistan Land Port Authority Act, 2025"
    bodyName := "Governing Council"
    totalSeats := some 15
    quorum := .fraction 1 2 true true
    tenure := none
    hasCastingVote := false
    meetingsPerYearMin := some 2 }

/-- Registry entry for the Land Port Authority Governing Council. -/
def plpaGoverningCouncilEntry : BoardEntry :=
  { board := plpaGoverningCouncil, minSeats := some 15, maxSeats := some 15, coOption := false
    sources := [plpaGoverningCouncilHeadText, plpaGoverningCouncilText, plpaPresidingText] }

/-- The proviso to s. 5(2) as the model reads it, in harmony with s. 5(4): a meeting may be held
unless the President and the Managing Director are both absent. -/
def plpaMeetingChairCondition (presidentPresent mdPresent : Bool) : Bool :=
  presidentPresent || mdPresent

/-- The stricter reading of the same proviso, which the model does not adopt: a meeting may be
held only if the President and the Managing Director both attend. -/
def plpaMeetingChairConditionStrict (presidentPresent mdPresent : Bool) : Bool :=
  presidentPresent && mdPresent

/-- Does the Managing Director preside under s. 5(4)? Only in the President's absence. -/
def plpaManagingDirectorPresides (presidentPresent mdPresent : Bool) : Bool :=
  !presidentPresent && mdPresent

/-- Quorum of the Governing Council: half of the fifteen members, with the President or the
Managing Director among those present (s. 5(2) read with s. 5(4)). -/
def plpaQuorumMet (present : Nat) (presidentPresent mdPresent : Bool) : Bool :=
  plpaGoverningCouncil.quorum.metBy 15 present
    (plpaMeetingChairCondition presidentPresent mdPresent)

/-! ### 4.19 Daanish Schools Authority Act, 2026 — the Authority -/

def dsaCompositionText : StatutoryText :=
  { act := "Daanish Schools Authority Act, 2026"
    citation := "Section 3(3)"
    pdfFile := dsaPdf
    pdfPage := 4
    verbatim := "(3) The Authority shall consist of the following, namely: S. No. Membership Status (1) (2) (3) 1. Prime Minister or a person of eminence nominated by him Chairperson 2. Federal Minister of the Division concerned Vice-Chairperson 3. Secretary of the Division concerned Member 4. Secretary, Ministry of Finance or his nominee, an officer not below the rank of BS-21 Member 5. Secretary, Ministry of Planning, Development and Special Initiatives or his nominee, an officer not below the rank of BS-21 Member 6. five prominent educationists, at least one from each Province Members 7. two prominent persons from private sector having experience in the field of business, finance, social service or philanthropy Members 8. Managing Director Member" }

def dsaProcedureText : StatutoryText :=
  { act := "Daanish Schools Authority Act, 2026"
    citation := "Section 3(5), (6), (8)"
    pdfFile := dsaPdf
    pdfPage := 5
    verbatim := "(5) The Chairperson may co-opt any government servant or private individual having expertise in the field of education, literature, fine arts, social work or development sector, as member of the Authority for a meeting only or for a specified period. | (6) The members mentioned at S.No. 6 and 7 in sub-section (3) shall be nominated by the Chairperson for a renewable term of three years and shall serve on pro bono basis. | (8) The Authority may determine its procedure for meetings and related affairs." }

/-- The Authority: the Chairperson, the Vice-Chairperson, three Secretaries, five educationists,
two private-sector persons and the Managing Director, 13 in all (s. 3(3)), with a power to co-opt
(s. 3(5)); the nominated members serve a renewable three-year term (s. 3(6)); the Authority settles
its own meeting procedure (s. 3(8)), so the Act fixes no quorum. -/
def dsaAuthority : StatutoryBoard :=
  { name := "Daanish Schools Authority"
    act := "Daanish Schools Authority Act, 2026"
    bodyName := "Authority"
    totalSeats := some 13
    quorum := .delegatedToRules
    tenure := some { termYears := 3, maxTerms := none, retirementAge := none }
    hasCastingVote := false
    meetingsPerYearMin := none }

/-- Registry entry for the Daanish Schools Authority. -/
def dsaAuthorityEntry : BoardEntry :=
  { board := dsaAuthority, minSeats := some 13, maxSeats := some 13, coOption := true
    sources := [dsaCompositionText, dsaProcedureText] }

/-! ### 4.20 The registry -/

/-- The full registry: nineteen governing organs with their seat bounds and sources. -/
def registry : List BoardEntry :=
  [ secpCommissionEntry, secpPolicyBoardEntry, pmdcCouncilEntry, ppraBoardEntry, cdaBoardEntry,
    bispBoardEntry, lajaBoardEntry, stzaBoardEntry, swfBoardEntry, nitbBoardEntry, boiBoardEntry,
    nfaBoardEntry, pswGoverningCouncilEntry, eximBoardEntry, ccraBoardEntry, cpecAuthorityEntry,
    naphdaPolicyBoardEntry, plpaGoverningCouncilEntry, dsaAuthorityEntry ]

/-- The registered boards themselves. -/
def statutoryBoards : List StatutoryBoard := registry.map (·.board)

/-- Boards whose Act states the quorum only for meetings "requiring a decision by the Board"
(PPRA s. 7(2), NITB s. 6(2)). The registered quorum is that one; the Act fixes none for a meeting
that takes no decision. -/
def decisionMeetingQuorumBoards : List StatutoryBoard := [ppraBoard, nitbBoard]

/-! ## 5. Registry-wide invariants

Each invariant is a `Bool` check evaluated by the kernel over the whole registry, then restated
in plain quantified form. -/

/-- `P seats quorum` for a board whose Act fixes both; vacuously true otherwise. -/
def seatsAndQuorumSatisfy (b : StatutoryBoard) (P : Nat → Nat → Bool) : Bool :=
  match b.totalSeats, minQuorumCount b with
  | some n, some q => P n q
  | _, _ => true

private theorem seatsAndQuorum_elim {b : StatutoryBoard} {P : Nat → Nat → Bool} {n q : Nat}
    (h : seatsAndQuorumSatisfy b P = true) (hn : b.totalSeats = some n)
    (hq : minQuorumCount b = some q) : P n q = true := by
  unfold seatsAndQuorumSatisfy at h
  rw [hn, hq] at h
  exact h

/-- `P tenure` for a board whose Act fixes a tenure; vacuously true otherwise. -/
def tenureSatisfies (b : StatutoryBoard) (P : TenureRule → Bool) : Bool :=
  match b.tenure with
  | some t => P t
  | none => true

private theorem tenure_elim {b : StatutoryBoard} {P : TenureRule → Bool} {t : TenureRule}
    (h : tenureSatisfies b P = true) (ht : b.tenure = some t) : P t = true := by
  unfold tenureSatisfies at h
  rw [ht] at h
  exact h

/-- The registry holds nineteen governing organs. -/
theorem registry_size : registry.length = 19 := by decide

/-- They are constituted by eighteen distinct Acts and Ordinances. -/
theorem registry_covers_eighteen_acts :
    ((statutoryBoards.map (·.act)).eraseDups).length = 18 := by decide

/-- Every entry carries at least one verbatim source, and every source is a provision of the very
Act the board is registered under. -/
theorem all_entries_sourced :
    ∀ e ∈ registry,
      e.sources.isEmpty = false ∧ e.sources.all (fun s => s.act == e.board.act) = true := by
  decide

/-- Seat bounds are coherent: a lower bound never exceeds the upper bound, and an exact
`totalSeats` coincides with both. -/
theorem all_seat_bounds_coherent :
    ∀ e ∈ registry,
      (match e.minSeats, e.maxSeats with
        | some lo, some hi => decide (lo ≤ hi)
        | _, _ => true) = true ∧
      (match e.board.totalSeats with
        | some n => e.minSeats == some n && e.maxSeats == some n
        | none => !(e.minSeats.isSome && e.minSeats == e.maxSeats)) = true := by
  decide

/-- Every fractional quorum in the registry is a genuine fraction: positive, not above one, with a
positive denominator. -/
theorem all_fraction_rules_proper :
    ∀ b ∈ statutoryBoards,
      (match b.quorum with
        | .fraction num den _ _ => decide (0 < num) && decide (num ≤ den) && decide (0 < den)
        | _ => true) = true := by
  decide

private theorem quorums_feasible_check :
    ∀ b ∈ statutoryBoards, seatsAndQuorumSatisfy b (fun n q => decide (q ≤ n)) = true := by
  decide

/-- **Feasibility.** No registered quorum exceeds the membership of its body. -/
theorem all_quorums_feasible :
    ∀ b ∈ statutoryBoards, ∀ n q : Nat,
      b.totalSeats = some n → minQuorumCount b = some q → q ≤ n := by
  intro b hb n q hn hq
  exact of_decide_eq_true (seatsAndQuorum_elim (quorums_feasible_check b hb) hn hq)

private theorem quorums_positive_check :
    ∀ b ∈ statutoryBoards,
      (match minQuorumCount b with
        | some q => decide (0 < q)
        | none => true) = true := by
  decide

/-- **Positivity.** Every quorum the Acts fix needs at least one member. -/
theorem all_quorums_positive :
    ∀ b ∈ statutoryBoards, ∀ q : Nat, minQuorumCount b = some q → 0 < q := by
  intro b hb q hq
  have h := quorums_positive_check b hb
  rw [hq] at h
  exact of_decide_eq_true h

private theorem quorums_tight_check :
    ∀ b ∈ statutoryBoards,
      seatsAndQuorumSatisfy b
        (fun n q => b.quorum.metBy n q true && !b.quorum.metBy n (q - 1) true) = true := by
  decide

/-- **Exactness of the head count.** The computed quorum is the least attendance that passes the
head-count and presiding-officer gate `metBy`: `q` members with the chair pass it and `q - 1` do
not.

This is a statement about `metBy` only. It does not say that `q` members are a quorum where the
Act adds a condition the gate does not test: for the EXIM Bank, four directors pass the gate but
are a quorum only if two of them are independent (`exim_quorum_needs_two_independent`); for the
SECP Policy Board the five must be Members without a disclosed interest
(`secp_conflicted_members_disregarded_for_quorum`). -/
theorem all_quorum_counts_exact :
    ∀ b ∈ statutoryBoards, ∀ n q : Nat,
      b.totalSeats = some n → minQuorumCount b = some q →
      b.quorum.metBy n q true = true ∧ b.quorum.metBy n (q - 1) true = false := by
  intro b hb n q hn hq
  have h := seatsAndQuorum_elim (quorums_tight_check b hb) hn hq
  have h' : (b.quorum.metBy n q true && !b.quorum.metBy n (q - 1) true) = true := h
  refine ⟨band_left h', ?_⟩
  have h2 : (!b.quorum.metBy n (q - 1) true) = true := band_right h'
  cases hm : b.quorum.metBy n (q - 1) true with
  | false => rfl
  | true => rw [hm] at h2; exact Bool.noConfusion h2

/-- The check behind `all_seat_ranges_quorum_feasible`: at size `n ≥ lo` the quorum is positive
and within the membership. -/
def sizeQuorumOk (q : QuorumRule) (lo n : Nat) : Bool :=
  decide (n < lo) ||
    (match q.countAt n with
      | some c => decide (0 < c) && decide (c ≤ n)
      | none => true)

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

private theorem seat_ranges_check :
    ∀ e ∈ registry,
      (match e.minSeats, e.maxSeats with
        | some lo, some hi => allUpTo (sizeQuorumOk e.board.quorum lo) hi
        | _, _ => true) = true := by
  decide

/-- **Feasibility across every permitted size.** Where the Act lets the membership vary between
`lo` and `hi`, the quorum is positive and attainable at every size in that range. -/
theorem all_seat_ranges_quorum_feasible :
    ∀ e ∈ registry, ∀ lo hi : Nat, e.minSeats = some lo → e.maxSeats = some hi →
      ∀ n q : Nat, lo ≤ n → n ≤ hi → e.board.quorum.countAt n = some q → 0 < q ∧ q ≤ n := by
  intro e he lo hi hlo hhi n q hln hnh hq
  have h := seat_ranges_check e he
  rw [hlo, hhi] at h
  have h2 : sizeQuorumOk e.board.quorum lo n = true := allUpTo_spec _ hi h n hnh
  unfold sizeQuorumOk at h2
  rw [hq, decide_eq_false (Nat.not_lt_of_le hln)] at h2
  have h3 : (decide (0 < q) && decide (q ≤ n)) = true := h2
  exact ⟨of_decide_eq_true (band_left h3), of_decide_eq_true (band_right h3)⟩

private theorem tenures_positive_check :
    ∀ b ∈ statutoryBoards,
      tenureSatisfies b (fun t =>
        decide (0 < t.termYears) &&
          (match t.maxTerms with
            | some k => decide (0 < k)
            | none => true)) = true := by
  decide

/-- **Positive tenure.** Every term the Acts fix runs for at least a year. -/
theorem all_tenures_positive :
    ∀ b ∈ statutoryBoards, ∀ t : TenureRule, b.tenure = some t → 0 < t.termYears := by
  intro b hb t ht
  exact of_decide_eq_true (band_left (tenure_elim (tenures_positive_check b hb) ht))

/-- Every cap on the number of terms allows at least one term. -/
theorem all_term_caps_positive :
    ∀ b ∈ statutoryBoards, ∀ (t : TenureRule) (k : Nat),
      b.tenure = some t → t.maxTerms = some k → 0 < k := by
  intro b hb t k ht hk
  have h := band_right (tenure_elim (tenures_positive_check b hb) ht)
  rw [hk] at h
  exact of_decide_eq_true h

/-- **Retirement bound.** On every registered board that has a retirement age, a member appointed
at or below that age never serves past it, whatever the term cap. -/
theorem max_service_bounded_by_retirement :
    ∀ b ∈ statutoryBoards, ∀ (t : TenureRule) (r : Nat),
      b.tenure = some t → t.retirementAge = some r →
      ∀ startAge e : Nat, startAge ≤ r →
        effectiveServiceYears t startAge = some e → startAge + e ≤ r := by
  intro _ _ t r _ hr startAge e ha he
  exact effective_within_retirement t startAge r e hr ha he

private theorem retirement_capped_check :
    ∀ b ∈ statutoryBoards,
      tenureSatisfies b (fun t =>
        match t.retirementAge, maxServiceYears t with
        | some r, some m => decide (m < r)
        | some _, none => false
        | none, _ => true) = true := by
  decide

/-- Every registered board with a retirement age also caps the number of terms, and the capped
service is shorter than the retirement age itself. -/
theorem retirement_always_paired_with_term_cap :
    ∀ b ∈ statutoryBoards, ∀ (t : TenureRule) (r : Nat),
      b.tenure = some t → t.retirementAge = some r →
      ∃ m, maxServiceYears t = some m ∧ m < r := by
  intro b hb t r ht hr
  have h := tenure_elim (retirement_capped_check b hb) ht
  rw [hr] at h
  cases hm : maxServiceYears t with
  | none => rw [hm] at h; exact Bool.noConfusion h
  | some m => rw [hm] at h; exact ⟨m, rfl, of_decide_eq_true h⟩

/-- Every registered lifetime cap is a cap: `isLifetimeCap` is never set on a tenure without
`maxTerms`. -/
theorem lifetime_cap_only_where_capped :
    ∀ b ∈ statutoryBoards,
      tenureSatisfies b (fun t => !t.isLifetimeCap || t.maxTerms.isSome) = true := by
  decide

private theorem meetings_check :
    ∀ b ∈ statutoryBoards,
      (match b.meetingsPerYearMin with
        | some m => decide (1 ≤ m) && decide (m ≤ 4)
        | none => true) = true := by
  decide

/-- Every meeting minimum in the registry lies between one and four a year. The one is the
National Forensics Agency Board's annual meeting, implied by s. 8(2); every frequency an Act
states in terms is between twice a year and once a quarter. -/
theorem all_meeting_minimums_between_one_and_four :
    ∀ b ∈ statutoryBoards, ∀ m : Nat, b.meetingsPerYearMin = some m → 1 ≤ m ∧ m ≤ 4 := by
  intro b hb m hm
  have h := meetings_check b hb
  rw [hm] at h
  have h' : (decide (1 ≤ m) && decide (m ≤ 4)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-- A board that must meet in every quarter must meet at least four times a year. The converse
fails: see `meeting_frequency_census`. -/
theorem quarterly_boards_meet_four_times :
    ∀ b ∈ statutoryBoards, b.meetsEveryQuarter = true → b.meetingsPerYearMin = some 4 := by
  decide

/-- The two boards whose quorum is stated for decision meetings are registered and have a quorum
the Act fixes. -/
theorem decision_meeting_quorum_boards_registered :
    ∀ b ∈ decisionMeetingQuorumBoards,
      statutoryBoards.contains b = true ∧ (minQuorumCount b).isSome = true := by
  decide

/-! ## 6. Comparative theorems -/

/-! ### 6.1 Quorums -/

/-- The least quorum of every board whose Act fixes both its seats and its quorum, at statutory
strength with nobody co-opted. The NITB's four becomes five once an expert is co-opted
(`nitb_quorum_with_co_option`), and the EXIM Bank's four is a head count that also needs two
independent directors. -/
theorem fixed_size_quorum_counts :
    minQuorumCount secpPolicyBoard = some 5 ∧ minQuorumCount pmdcCouncil = some 7 ∧
    minQuorumCount ppraBoard = some 5 ∧ minQuorumCount nitbBoard = some 4 ∧
    minQuorumCount nfaBoard = some 3 ∧ minQuorumCount eximBoard = some 4 ∧
    minQuorumCount cpecAuthority = some 6 ∧ minQuorumCount plpaGoverningCouncil = some 8 := by
  decide

/-- A fixed-count quorum is known even when the seat total is not: seven for the Legal Aid and
Justice Authority Board. A majority or fraction of an unstated total is not computable. -/
theorem quorum_without_seat_total :
    minQuorumCount lajaBoard = some 7 ∧ minQuorumCount bispBoard = none ∧
    minQuorumCount ccraBoard = none ∧ minQuorumCount stzaBoard = none := by
  decide

/-- Five Acts fix no quorum for the registered organ. -/
theorem delegated_quorum_boards :
    statutoryBoards.filter (fun b => b.quorum == .delegatedToRules) =
      [secpCommission, cdaBoard, swfBoard, pswGoverningCouncil, dsaAuthority] := by
  decide

private theorem quorum_band_check :
    ∀ b ∈ statutoryBoards,
      seatsAndQuorumSatisfy b (fun n q => decide (5 * n ≤ 11 * q) && decide (3 * q ≤ 2 * n)) =
        true := by
  decide

/-- **Quorum band of the fixed-size boards.** Wherever the Act fixes both the exact number of seats
and the quorum, the quorum lies between 5/11 and 2/3 of the membership.

The band is not a property of the whole registry. A board whose size the Act lets vary has no
`totalSeats`, so the hypothesis is never met for it, and such boards do leave the band: the Board
of Investment's one-third quorum is exactly one-third of a twelve-member Board, below 5/11, and the
NAPHDA Policy Board's two-thirds quorum is four of five at its smallest size, above 2/3
(`variable_size_quorums_leave_the_band`). -/
theorem all_quorums_between_five_elevenths_and_two_thirds :
    ∀ b ∈ statutoryBoards, ∀ n q : Nat,
      b.totalSeats = some n → minQuorumCount b = some q → 5 * n ≤ 11 * q ∧ 3 * q ≤ 2 * n := by
  intro b hb n q hn hq
  have h := seatsAndQuorum_elim (quorum_band_check b hb) hn hq
  have h' : (decide (5 * n ≤ 11 * q) && decide (3 * q ≤ 2 * n)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-- Both ends of the band are attained: the SECP Policy Board sits exactly at 5/11 (the lowest
quorum share among the fixed-size boards) and the CPEC Authority exactly at 2/3 (the highest). -/
theorem quorum_band_is_attained :
    secpPolicyBoard.totalSeats = some 11 ∧ minQuorumCount secpPolicyBoard = some 5 ∧
    cpecAuthority.totalSeats = some 9 ∧ minQuorumCount cpecAuthority = some 6 ∧ 3 * 6 = 2 * 9 := by
  decide

/-- Outside the fixed-size boards the 5/11-to-2/3 band does not hold. A twelve-member Board of
Investment has a quorum of 4, exactly one-third and less than 5/11; a five-member NAPHDA Policy
Board has a quorum of 4, four-fifths and more than 2/3. -/
theorem variable_size_quorums_leave_the_band :
    boiBoard.quorum.countAt 12 = some 4 ∧ 3 * 4 = 12 ∧ 11 * 4 < 5 * 12 ∧
    naphdaPolicyBoard.quorum.countAt 5 = some 4 ∧ 2 * 5 < 3 * 4 := by
  decide

/-- Four fixed quorums are at most half of the body (SECP Policy Board 5 of 11, PMDC Council 7 of
15, PPRA Board 5 of 10, NITB 4 of 8); the other four are more than half (NFA 3 of 5, EXIM 4 of 7,
CPEC 6 of 9, Land Port 8 of 15). -/
theorem minority_and_majority_quorums :
    statutoryBoards.filter
        (fun b => seatsAndQuorumSatisfy b (fun n q => decide (2 * q ≤ n)) &&
          b.totalSeats.isSome && (minQuorumCount b).isSome) =
      [secpPolicyBoard, pmdcCouncil, ppraBoard, nitbBoard] ∧
    statutoryBoards.filter
        (fun b => seatsAndQuorumSatisfy b (fun n q => decide (n < 2 * q)) &&
          b.totalSeats.isSome && (minQuorumCount b).isSome) =
      [nfaBoard, eximBoard, cpecAuthority, plpaGoverningCouncil] := by
  decide

/-- Three quorum rules name office-holders who must be present: the Chairman of the SECP Policy
Board, the Chairman (or his nominee) of the NAPHDA Policy Board, and the President or the Managing
Director for the Land Port Governing Council. -/
theorem chair_required_boards :
    statutoryBoards.filter (fun b => b.quorum.requiresChair) =
      [secpPolicyBoard, naphdaPolicyBoard, plpaGoverningCouncil] := by
  decide

/-- Without the Chairman, even all eleven Members of the SECP Policy Board are not a quorum; five
with the Chairman are. The Members counted are those without a disclosed interest in the matter:
see the next theorem. -/
theorem secp_policy_board_needs_chairman :
    secpPolicyBoard.quorum.metBy 11 11 false = false ∧
    secpPolicyBoard.quorum.metBy 11 5 true = true ∧
    secpPolicyBoard.quorum.metBy 11 4 true = false := by
  decide

/-- **Conflicted Members do not count (s. 16(3)(b)).** Five Members attending with the Chairman are
a quorum when none has disclosed an interest. If one of the five has, four remain and there is no
quorum for that matter; a sixth Member restores it. If the Chairman is the one with the interest,
there is no quorum for the matter even with all eleven Members at the meeting. -/
theorem secp_conflicted_members_disregarded_for_quorum :
    secpPolicyBoardQuorumMet 5 0 true false = true ∧
    secpPolicyBoardQuorumMet 5 1 true false = false ∧
    secpPolicyBoardQuorumMet 6 1 true false = true ∧
    secpPolicyBoardQuorumMet 11 1 true true = false := by
  decide

/-- Whatever the attendance, a Chairman with a disclosed interest leaves the Policy Board without
a quorum for that matter. -/
theorem secp_conflicted_chairman_blocks_quorum (attending conflictedAttending : Nat)
    (chairAttending : Bool) :
    secpPolicyBoardQuorumMet attending conflictedAttending chairAttending true = false := by
  unfold secpPolicyBoardQuorumMet
  have hc : (chairAttending && !true) = false := band_false chairAttending
  rw [hc, metBy_needs_chair secpPolicyBoard.quorum 11 (attending - conflictedAttending) rfl]
  exact band_false _

/-- Every quorum of the Policy Board has five Members left after the conflicted ones are taken
out, and a Chairman who is attending and not conflicted. -/
theorem secp_quorum_needs_five_eligible (attending conflictedAttending : Nat)
    (chairAttending chairConflicted : Bool)
    (h : secpPolicyBoardQuorumMet attending conflictedAttending chairAttending chairConflicted =
      true) :
    5 ≤ attending - conflictedAttending ∧ chairAttending = true ∧ chairConflicted = false := by
  have h' : (decide (attending ≤ 11) && decide (conflictedAttending ≤ attending) &&
      secpPolicyBoard.quorum.metBy 11 (attending - conflictedAttending)
        (chairAttending && !chairConflicted)) = true := h
  have hm := metBy_parts (band_right h')
  have hcount : decide (5 ≤ attending - conflictedAttending) = true := hm.2.1
  have hch : (chairAttending && !chairConflicted) = true := hm.2.2
  have hcc : chairConflicted = false := by
    cases chairConflicted with
    | false => rfl
    | true => exact Bool.noConfusion (band_right hch)
  exact ⟨of_decide_eq_true hcount, band_left hch, hcc⟩

/-- **Head count alone is not the EXIM Bank quorum (s. 23(3)).** Four directors pass the
head-count gate. The four directors who are not independent (the Chairman, the two ex-officio
directors and the President) are nevertheless not a quorum, nor are four of whom one is
independent; four of whom two are independent are. The three independent directors by themselves
are too few, and the full Board is a quorum. -/
theorem exim_quorum_needs_two_independent :
    eximBoard.quorum.metBy 7 4 false = true ∧
    eximBoard.totalSeats = some (eximIndependentSeats + 4) ∧
    eximQuorumMet 4 0 = false ∧ eximQuorumMet 4 1 = false ∧ eximQuorumMet 4 2 = true ∧
    eximQuorumMet 3 3 = false ∧ eximQuorumMet 7 3 = true := by
  decide

/-- Every quorum of the EXIM Bank Board has at least four directors, at least two of them
independent. -/
theorem exim_quorum_requires (present independentPresent : Nat)
    (h : eximQuorumMet present independentPresent = true) :
    4 ≤ present ∧ eximQuorumMinIndependent ≤ independentPresent := by
  have h' : (eximBoard.quorum.metBy 7 present false &&
      decide (eximQuorumMinIndependent ≤ independentPresent) &&
      decide (independentPresent ≤ eximIndependentSeats) &&
      decide (independentPresent ≤ present) &&
      decide (present ≤ independentPresent + 4)) = true := h
  have h1 := band_left (band_left (band_left h'))
  have hm := metBy_parts (band_left h1)
  have hcount : decide (4 ≤ present) = true := hm.2.1
  exact ⟨of_decide_eq_true hcount, of_decide_eq_true (band_right h1)⟩

/-- With two of the three independent directors absent the EXIM Bank Board cannot form a quorum,
however many other directors attend. -/
theorem exim_two_absent_independents_block_quorum (present independentPresent : Nat)
    (hi : independentPresent ≤ 1) : eximQuorumMet present independentPresent = false := by
  cases h : eximQuorumMet present independentPresent with
  | false => rfl
  | true =>
    have h2 : 2 ≤ independentPresent := (exim_quorum_requires present independentPresent h).2
    exact absurd (Nat.le_trans h2 hi) (by decide)

/-- BISP Board quorum (majority of total membership) at each permitted size: 5 of 9, 6 of 10 and
6 of 11. -/
theorem bisp_quorum_by_size :
    bispBoard.quorum.countAt 9 = some 5 ∧ bispBoard.quorum.countAt 10 = some 6 ∧
    bispBoard.quorum.countAt 11 = some 6 := by
  decide

/-- The Board of Investment and the STZA Board of Governors share one design: the same 10-to-28
membership range and the same one-third quorum, which is 4 at the smallest size and 10 at the
largest. -/
theorem boi_and_stza_share_quorum_design :
    boiBoard.quorum = stzaBoard.quorum ∧
    boiBoardEntry.minSeats = stzaBoardEntry.minSeats ∧
    boiBoardEntry.maxSeats = stzaBoardEntry.maxSeats ∧
    boiBoard.quorum.countAt 10 = some 4 ∧ boiBoard.quorum.countAt 28 = some 10 := by
  decide

/-- Across its whole 10-to-28 range the one-third quorum stays between 4 and 10 members. -/
theorem one_third_quorum_range :
    ∀ n, n ≤ 28 → 10 ≤ n → 4 ≤ fractionCount 1 3 true n ∧ fractionCount 1 3 true n ≤ 10 := by
  decide

/-- NAPHDA Policy Board quorum (two-thirds) at the smallest and largest permitted sizes: 4 of 5
and 8 of 11. -/
theorem naphda_quorum_by_size :
    naphdaPolicyBoard.quorum.countAt 5 = some 4 ∧ naphdaPolicyBoard.quorum.countAt 11 = some 8 := by
  decide

/-- The NITB quorum of four is the Board of eight with nobody co-opted. Co-opted experts are
members (s. 4(1)(i)), so one of them makes nine total members and a quorum of five (four are then
not one half); the quorum is still five with two co-opted. -/
theorem nitb_quorum_with_co_option :
    nitbBoard.quorum.countAt 8 = some 4 ∧ nitbBoard.quorum.countAt 9 = some 5 ∧
    nitbBoard.quorum.metBy 9 4 true = false ∧ nitbBoard.quorum.countAt 10 = some 5 := by
  decide

/-- The Sovereign Wealth Fund Board has the seven directors of s. 15 and, by s. 22(1), the CEO as
a deemed member: seven members if the CEO is one of the directors and eight if not. The Act fixes
the number of appointed directors exactly but not the size of the Board. -/
theorem swf_board_membership :
    swfBoardEntry.minSeats = some swfAppointedDirectors ∧
    swfBoardEntry.maxSeats = some 8 ∧
    swfBoard.totalSeats = none ∧
    swfBoardEntry.sources.contains swfCeoText = true := by
  decide

/-- "A fraction being counted as one": two-thirds of the nine CPEC Members is exactly 6. If a
co-opted Member counts in "the total Members", which the Act leaves open (s. 2(ix) against
s. 5(3)), two-thirds of ten is 7, and 6 are then not a quorum. -/
theorem cpec_quorum_rounding :
    cpecAuthority.quorum.countAt 9 = some 6 ∧ cpecAuthority.quorum.countAt 10 = some 7 ∧
    cpecAuthority.quorum.metBy 10 6 true = false := by
  decide

/-- Seven of the fifteen Land Port Governing Council members are not half of the Council. Eight
are a quorum with the President and the Managing Director both present, and also with only one of
them; the thirteen other members without either are not. -/
theorem plpa_quorum_needs_eight_and_president_or_md :
    plpaQuorumMet 7 true true = false ∧ plpaQuorumMet 8 true true = true ∧
    plpaQuorumMet 8 true false = true ∧ plpaQuorumMet 8 false true = true ∧
    plpaQuorumMet 13 false false = false := by
  decide

/-- The two readings of the proviso to s. 5(2), set against s. 5(4). The strict reading (both the
President and the Managing Director must attend) implies the adopted one (at least one must), and
both forbid a meeting with neither. They differ when the Managing Director attends without the
President: the adopted reading allows the meeting and the Managing Director presides, as s. 5(4)
provides. Under the strict reading the Managing Director never presides at any meeting that may be
held, which would leave that part of s. 5(4) with nothing to do. -/
theorem plpa_chair_readings :
    (∀ p m : Bool,
      plpaMeetingChairConditionStrict p m = true → plpaMeetingChairCondition p m = true) ∧
    (∀ p m : Bool,
      plpaMeetingChairConditionStrict p m = true → plpaManagingDirectorPresides p m = false) ∧
    plpaMeetingChairCondition false false = false ∧
    plpaMeetingChairConditionStrict false true = false ∧
    plpaMeetingChairCondition false true = true ∧
    plpaManagingDirectorPresides false true = true := by
  decide

/-! ### 6.2 Tenure -/

private theorem term_band_check :
    ∀ b ∈ statutoryBoards,
      tenureSatisfies b (fun t => decide (2 ≤ t.termYears) && decide (t.termYears ≤ 5)) = true := by
  decide

/-- **Term band.** Every fixed term in the registry runs from two to five years. -/
theorem all_terms_between_two_and_five_years :
    ∀ b ∈ statutoryBoards, ∀ t : TenureRule,
      b.tenure = some t → 2 ≤ t.termYears ∧ t.termYears ≤ 5 := by
  intro b hb t ht
  have h := tenure_elim (term_band_check b hb) ht
  have h' : (decide (2 ≤ t.termYears) && decide (t.termYears ≤ 5)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-- The shortest term is the two years of a non-official member of the Board of Investment; the
longest is the five years of a Sovereign Wealth Fund director or a NAPHDA Policy Board member. -/
theorem shortest_and_longest_terms :
    statutoryBoards.filter (fun b => tenureSatisfies b (fun t => t.termYears == 2) &&
        b.tenure.isSome) = [boiBoard] ∧
    statutoryBoards.filter (fun b => tenureSatisfies b (fun t => t.termYears == 5) &&
        b.tenure.isSome) = [swfBoard, naphdaPolicyBoard] := by
  decide

private theorem capped_service_check :
    ∀ b ∈ statutoryBoards,
      tenureSatisfies b (fun t =>
        match maxServiceYears t with
        | some m => decide (6 ≤ m) && decide (m ≤ 10)
        | none => true) = true := by
  decide

/-- **Service band.** Wherever the Act caps the number of terms, the longest unbroken service is
between six and ten years. -/
theorem all_capped_service_between_six_and_ten_years :
    ∀ b ∈ statutoryBoards, ∀ (t : TenureRule) (m : Nat),
      b.tenure = some t → maxServiceYears t = some m → 6 ≤ m ∧ m ≤ 10 := by
  intro b hb t m ht hm
  have h := tenure_elim (capped_service_check b hb) ht
  rw [hm] at h
  have h' : (decide (6 ≤ m) && decide (m ≤ 10)) = true := h
  exact ⟨of_decide_eq_true (band_left h'), of_decide_eq_true (band_right h')⟩

/-- The longest unbroken service on each board that has a cap: 6 years on the SECP and the EXIM
Bank Board, 8 on the SECP Policy Board, the PMDC Council, the Cannabis Authority Board and the CPEC
Authority, and 10 on the NAPHDA Policy Board. -/
theorem capped_service_years :
    secpCommission.tenure.bind maxServiceYears = some 6 ∧
    secpPolicyBoard.tenure.bind maxServiceYears = some 8 ∧
    pmdcCouncil.tenure.bind maxServiceYears = some 8 ∧
    ccraBoard.tenure.bind maxServiceYears = some 8 ∧
    cpecAuthority.tenure.bind maxServiceYears = some 8 ∧
    eximBoard.tenure.bind maxServiceYears = some 6 ∧
    naphdaPolicyBoard.tenure.bind maxServiceYears = some 10 := by
  decide

/-- Seven Acts fix a term but no cap on re-appointment. -/
theorem uncapped_tenure_boards :
    statutoryBoards.filter (fun b => tenureSatisfies b (fun t => t.maxTerms.isNone) &&
        b.tenure.isSome) =
      [ppraBoard, cdaBoard, bispBoard, stzaBoard, swfBoard, boiBoard, dsaAuthority] := by
  decide

/-- Four caps are for life: the Act limits the number of terms without confining the limit to
consecutive ones (SECP Commission, SECP Policy Board "one further four-year term but not more",
PMDC Council "No member ... shall serve for more than two terms", Cannabis Authority
"re-appointment only once"). Three are caps on consecutive terms only (EXIM Bank, CPEC Authority,
NAPHDA Policy Board), after which a return is possible. -/
theorem lifetime_and_consecutive_caps :
    statutoryBoards.filter (fun b => tenureSatisfies b (fun t => t.isLifetimeCap) &&
        b.tenure.isSome) = [secpCommission, secpPolicyBoard, pmdcCouncil, ccraBoard] ∧
    statutoryBoards.filter (fun b =>
        tenureSatisfies b (fun t => t.maxTerms.isSome && !t.isLifetimeCap) && b.tenure.isSome) =
      [eximBoard, cpecAuthority, naphdaPolicyBoard] := by
  decide

/-- **PMDC: two terms in a lifetime (s. 7(1)).** The cap of two terms is not confined to
consecutive terms, so a member's service on the Council can never exceed eight years; a third
term is barred even after a break. The consecutive-terms caps of the CPEC Authority and the NAPHDA
Policy Board give no such lifetime figure. The President's term in that office, at most three
years (s. 7(2)), is shorter than a member's term.

The eight years assume two full terms. A person nominated to a vacancy serves only the remaining
period of the member replaced (s. 7(6)); the Act does not say whether that part-term is one of the
two. -/
theorem pmdc_two_term_lifetime_cap :
    pmdcCouncil.tenure.map (·.maxTerms) = some (some 2) ∧
    pmdcCouncil.tenure.map (·.isLifetimeCap) = some true ∧
    pmdcCouncil.tenure.bind maxLifetimeServiceYears = some 8 ∧
    cpecAuthority.tenure.bind maxLifetimeServiceYears = none ∧
    naphdaPolicyBoard.tenure.bind maxLifetimeServiceYears = none ∧
    pmdcCouncil.tenure.map (fun t => decide (pmdcPresidentMaxTermYears < t.termYears)) =
      some true := by
  decide

/-- The arithmetic of s. 17(2)–(4) for an independent director of the EXIM Bank: two consecutive
three-year terms make six years; a further appointment then needs a lapse of three years; and one
more full term brings the total to the nine-year ceiling exactly.

These are maxima, and the theorem does not say when a director leaves. A further term may be for
less than three years (s. 17(3)). A director whose term has expired, or who has resigned, remains
in office until the new independent director is appointed (s. 22(5)), so there is no stepping down
on the last day of the term while the seat has no successor; the Act does not say whether that
time counts towards the nine years. -/
theorem exim_nine_year_ceiling :
    eximBoard.tenure.bind maxServiceYears = some 6 ∧
    eximBoard.tenure.map (fun t => 6 + t.termYears) =
      some eximIndependentDirectorMaxTotalYears ∧
    eximBoard.tenure.map (·.termYears) = some eximIndependentDirectorCoolingOffYears := by
  decide

/-- **SECP Commissioner, service by age at first appointment (s. 7(1)–(3)).** Appointed at 59, a
Commissioner is 62 when the first term ends, can still be re-appointed, and serves the full six
years to 65. Appointed at 60 or 61, the Commissioner is over 62 when the first term ends and
cannot be re-appointed: three years, not five. Appointed at 62, the oldest permitted age, the
Commissioner serves one term to 65. At 63 no appointment is possible. -/
theorem secp_commissioner_service_by_age :
    secpCommissionerEffectiveServiceYears 59 = 6 ∧
    secpCommissionerEffectiveServiceYears 60 = 3 ∧
    secpCommissionerEffectiveServiceYears 61 = 3 ∧
    secpCommissionerEffectiveServiceYears secpCommissionerMaxAppointmentAge = 3 ∧
    secpCommissionerEffectiveServiceYears 63 = 0 := by
  decide

/-- The same for every age: six years for a first appointment at 59 or younger, three years for one
at 60, 61 or 62. -/
theorem secp_commissioner_service_bands :
    (∀ a, a ≤ 59 → secpCommissionerEffectiveServiceYears a = 6) ∧
    (∀ a, a ≤ 62 → 60 ≤ a → secpCommissionerEffectiveServiceYears a = 3) := by
  decide

/-- Nobody older than sixty-two can be appointed a Commissioner at all. -/
theorem secp_no_appointment_after_sixty_two (a : Nat)
    (h : secpCommissionerMaxAppointmentAge < a) : secpCommissionerEffectiveServiceYears a = 0 := by
  have h1 : ¬ a ≤ secpCommissionerMaxAppointmentAge := Nat.not_le_of_gt h
  have h2 : ¬ a + 3 ≤ secpCommissionerMaxAppointmentAge :=
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right a 3))
  unfold secpCommissionerEffectiveServiceYears secpCommissionerTermServed
  rw [if_neg h1, if_neg h2]

/-- Because nobody is appointed after sixty-two and a term is three years, the cessation of office
at sixty-five (s. 7(3)(b)) never cuts a term short in whole years, and no Commissioner serves past
sixty-five. -/
theorem secp_commissioner_terms_end_by_retirement :
    (∀ a, a ≤ 62 → secpCommissionerTermServed a = 3) ∧
    (∀ a, a ≤ 62 →
      a + secpCommissionerEffectiveServiceYears a ≤ secpCommissionerRetirementAge) := by
  decide

/-- Why the Commission needs its own function. The generic `effectiveServiceYears` applies the
term cap and the retirement age only, and gives five years for an appointment at 60 and four at
61; the bar on appointment after sixty-two (s. 7(3)(a)) stops the second term in both cases and
leaves three. At 59 the two agree. -/
theorem secp_appointment_bar_binds_before_retirement :
    secpCommission.tenure.bind (effectiveServiceYears · 60) = some 5 ∧
    secpCommissionerEffectiveServiceYears 60 = 3 ∧
    secpCommission.tenure.bind (effectiveServiceYears · 61) = some 4 ∧
    secpCommissionerEffectiveServiceYears 61 = 3 ∧
    secpCommission.tenure.bind (effectiveServiceYears · 59) = some 6 ∧
    secpCommissionerEffectiveServiceYears 59 = 6 := by
  decide

/-- The two cohorts of s. 7(1)–(2). A Term A Commissioner, one of the first appointees chosen by
ballot, serves two years and one further term of three, five in all; every other Commissioner
(Term B) serves three and three, six in all. The registered `tenure` is Term B, and its
retirement age is that of s. 7(3)(b). -/
theorem secp_term_a_and_term_b_cumulative :
    secpCommission.tenure.map (fun t => secpTermAInitialTermYears + t.termYears) =
      some secpTermACumulativeYears ∧
    secpCommission.tenure.bind maxServiceYears = some 6 ∧
    secpCommission.tenure.bind (·.retirementAge) = some secpCommissionerRetirementAge := by
  decide

/-- **NAPHDA Chairman, age at appointment (s. 10(3), (5)).** A first appointment is possible at 62
and barred at 63. A re-appointment at 63 is allowed, because the Explanation to s. 10(5)
disapplies the age limit on reappointment; so a Chairman first appointed at 62 may be re-appointed
at 67. The SECP Act has no such exemption for its Commissioners. -/
theorem naphda_chairman_first_appointment_age :
    naphdaChairmanAppointable naphdaChairmanMaxFirstAppointmentAge false = true ∧
    naphdaChairmanAppointable 63 false = false ∧
    naphdaChairmanAppointable 63 true = true ∧
    naphdaChairmanAppointable (naphdaChairmanMaxFirstAppointmentAge + naphdaChairmanTermYears)
      true = true := by
  decide

/-- No age bars the reappointment of the NAPHDA Chairman. -/
theorem naphda_chairman_reappointment_has_no_age_bar (age : Nat) :
    naphdaChairmanAppointable age true = true :=
  rfl

/-- A private-sector member of the Cannabis Authority Board appointed at 55 can serve both
four-year terms; appointed at 60 the member reaches sixty-three before the first term ends; at 63
no appointment is possible. -/
theorem ccra_member_service_by_age :
    ccraBoard.tenure.bind (effectiveServiceYears · 55) = some 8 ∧
    ccraBoard.tenure.bind (effectiveServiceYears · 60) = some 3 ∧
    ccraBoard.tenure.bind (effectiveServiceYears · 63) = some 0 := by
  decide

/-- The Chairman of the CDA Board serves one year longer than an ordinary member. -/
theorem cda_chairman_term_exceeds_member_term :
    cdaBoard.tenure.map (·.termYears + 1) = some cdaChairmanTermYears := by
  decide

/-! ### 6.3 Meetings and casting votes -/

/-- Eight of the nineteen organs give the person presiding a casting vote. -/
theorem casting_vote_boards :
    statutoryBoards.filter (·.hasCastingVote) =
      [secpPolicyBoard, ppraBoard, bispBoard, nitbBoard, boiBoard, pswGoverningCouncil, eximBoard,
        naphdaPolicyBoard] := by
  decide

/-- Meeting minimums. Five organs must meet in every quarter: the PMDC Council ("once in every
three months"), the Board of Investment ("once every three months"), the EXIM Bank Board ("every
quarter"), the CPEC Authority ("every quarter of the financial year") and the NAPHDA Policy Board
("every calendar quarter"). Two must meet four times a year with nothing said about spacing: the
SECP Policy Board ("not less than four times in a calendar year") and the BISP Board ("at least
four times in a year"). One must meet three times a year and two twice; the National Forensics
Agency Board must meet once, by implication from s. 8(2). The other eight Acts fix no
frequency. -/
theorem meeting_frequency_census :
    statutoryBoards.filter (·.meetsEveryQuarter) =
      [pmdcCouncil, boiBoard, eximBoard, cpecAuthority, naphdaPolicyBoard] ∧
    statutoryBoards.filter (fun b => b.meetingsPerYearMin == some 4 && !b.meetsEveryQuarter) =
      [secpPolicyBoard, bispBoard] ∧
    statutoryBoards.filter (fun b => b.meetingsPerYearMin == some 3) = [ccraBoard] ∧
    statutoryBoards.filter (fun b => b.meetingsPerYearMin == some 2) =
      [stzaBoard, plpaGoverningCouncil] ∧
    statutoryBoards.filter (fun b => b.meetingsPerYearMin == some 1) = [nfaBoard] ∧
    (statutoryBoards.filter (fun b => b.meetingsPerYearMin.isNone)).length = 8 := by
  decide

/-- Five Acts let further members be co-opted beyond the statutory seats. -/
theorem co_option_boards :
    (registry.filter (·.coOption)).map (·.board) =
      [lajaBoard, nitbBoard, ccraBoard, cpecAuthority, dsaAuthority] := by
  decide

end Statutes.StatutoryBoards
