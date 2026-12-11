import Statutes.Source

/-! # Social Security, Public Health, Professional Councils, Shops & Quarantine Statutes

Formalization of exact statutory detention, assessment, treatment and review clocks,
contribution and benefit rates, waiting periods, working-hour, overtime and leave caps,
professional council compositions, quorums and tenures, licensing and tribunal clocks, and
public-health penalty bands, read directly from eleven official primary-source PDFs in
`src-data/pdfs/`:

1. **Mental Health Ordinance, 2001 (Ord. VIII of 2001)** — Federal Mental Health Authority
   composition/tenure (no statutory quorum, s. 3), Provincial Board of Visitors (7 members,
   2-year tenure, s. 4), four statutory detention regimes (`24h` emergency holding ending on
   earlier arrival of psychiatrist in-charge or nominated medical officer, `72h` urgent admission
   requiring both 72h second recommendation and s. 17 compliance before transitioning to
   assessment/treatment authority & `72h` public-place safety, `28d` assessment beginning with
   application day, `6m`/`6m`/`12m` treatment & renewals, ss. 9–13, 19), application/examination/
   conveyance/rectification/discharge clocks (ss. 15–18, 24), Court of Protection inventory/
   accounts/appeal clocks (raw `60d` High Court appeal clock subject to Limitation Act
   ss. 4, 12(2), 29(2)(a), ss. 31, 37, 43, 46), offence penalty bands (s. 52), six-month
   prisoner inspection (s. 54), and six-specialist psychosurgery panel (s. 56(5)).
2. **Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)** — Territorial
   scope note: adapted by P.O. No. 4 of 1975 to extend to the whole of Pakistan (s. 1(2)),
   applying by Gazette notification to specified areas, classes of persons, industries,
   establishments, and benefits (s. 1(3)), and amended federally through Finance Act I of 2008,
   while retaining provincialised text (Punjab Labour Minister in s. 5(1)(a), Lahore head office
   in s. 14). Formalizes the Rs. 10,000 entry wage cap & continuation proviso (s. 2(8)(f)),
   the post-1969 exact `20%` disablement classification gap (s. 2(7)), 13-member Governing Body
   with 5-member quorum and 3-year term (ss. 5, 7, 12), employer `≤ 6%` rate on Rs. 400/day or
   Rs. 5,000/month (s. 20) vs. Rs. 360+20 Self-Assessment Scheme (for employees secured on
   30 June 2001, s. 20A) vs. Rs. 200/day benefit wage cap (s. 54-A) vs. Rs. 120/day special tax
   cap (s. 70), sickness (`365d` TB/Cancer incapacity to earn livelihood, `121d` other, `2d` wait
   / `15d` relapse, `90d/6m` qualifying, s. 35, wage-paid exclusion s. 51(2)), maternity (`12w`
   period / `≤ 6w` pre-confinement, `180d/12m` qualifying, s. 36), death grant floor
   (`max (30 * rate) 1500`, ss. 37, 43), non-employment-injury post-death dependent care
   (s. 38-A), injury (`180d`, s. 39), 5-year life vesting (s. 40), survivor's pension fifths &
   proportionate cap (s. 42), Social Security Court qualifications (judicial office or High Court
   advocate/pleader) and `30d` High Court appeal with Limitation Act ss. 5 & 12 (ss. 60, 62, 64),
   and offences/cognizance (ss. 66–67).
3. **West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)** —
   Territorial scope note: adapted by P.O. No. 4 of 1975 to extend to the whole of Pakistan
   (s. 1(2)) and amended federally by Finance Act, 2006 (III of 2006), while s. 2(m) defines
   `Government` as Provincial Government and s. 18 excludes commercial establishments *as defined*
   in s. 2(b) of the Standing Orders Ordinance, 1968 from ss. 14–17. Formalizes age bands
   (`< 12` child barred, `12..16` young person, `≥ 17` adult), weekly holiday, 8:00 p.m. closing
   + 30 min grace, continuous work & women/young-person window for non-exempt establishments
   (ss. 1, 4–7), daily/weekly working-hour caps (`9h/48h` adult, `7h/42h` young person, exclusive
   of rest intervals under s. 2(n)), annual overtime caps (`624h`/`468h` for specified operations/
   periods, `2×` overtime with `0` statutory overtime payable to piece-rate contract workers,
   ss. 8–9), daily/weekly spread-over caps inclusive of rest intervals (`12h/60h` adult, `9h/54h`
   young person, s. 10), wage payment & `4m`/`6m` claim / `30d` appeal clocks incl. s. 12(6)(c)
   penalty appeals (ss. 11–12), annual/casual/sick/festival leave (`14`/`10`/`8`/`10` days,
   ss. 14–17), `1`-month termination notice (s. 19), registration fee tiers & exemptions (one-man
   shops and factory-premises clerical staff, s. 24), and tiered penalties/3-month cognizance
   (ss. 27, 29, 32).
4. **Pharmacy Act, 1967 (Act XI of 1967)** — Central and Provincial Pharmacy Councils
   (baseline `15`/`16` and `7`/`8` seats before executive variation, 3-year non-ex-officio member
   term, 6-month casual-vacancy floor, 1-year Vice-President term, express `1/3` ceiling quorum,
   ss. 3–5, 8–9, 11, 13), Register A/B/C Council-recognised qualifications & court/Council
   disqualifications (ss. 2(f), 24–25), `90d` rejection notice with deemed acceptance, `60d`
   rejection appeal, `30d` revocation review (ss. 26, 28), twice-yearly exams & `17`-year /
   `2`-year registered-apprenticeship admission rules (ss. 29–30), and s. 31(3) penalty ceiling
   (subject to s. 31(1) notified date and s. 31(4) practitioner/activity exemptions).
5. **Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act II of 1965, as amended up
   to Act LI of 2021)** — National Council for Tib (`22` seats) and National Council for
   Homoeopathy (`21` seats), rules-delegated term, `3`-month pre-expiry election lead, `1`-year
   caretaker cap, `8`-member quorum with casting vote, `3`-meeting unexcused-absence vacancy
   declaration, `1+1`-year supersession cap (ss. 4–5, 9, 12, 15, 42), `4`-year courses (Unani/
   Ayurvedic course & Homoeopathy diploma course), 2021 Matric vs. F.Sc. (or equivalent) admission
   qualifications, `6`-month non-reply removal, `4`-year list publication (ss. 20–22, 30–31),
   and ss. 36–39 penalty bands (including s. 39(3)'s mandatory 1–5 year prison AND positive fine).
6. **Pakistan General Cosmetics Act, 2023** — 11-member Authority across eight clauses (a)–(h)
   (President drawn from clauses (a)–(d), s. 4(1) & (3)), `10`/`15`-year experience & `BPS-20`
   floors, `4 × 2 = 8`-year term cap, `90d` vacancy-fill clock, quarterly meetings, `3`-member /
   `5`-working-day requisition, President/nominee presiding (s. 6(5)), express `60%` ceiling
   quorum (`7` of `11`) with casting vote, `3`-month annual report, and s. 11 counterfeit penalty
   (`3`-year rigorous imprisonment AND mandatory positive fine up to Rs. 5,000,000).
7. **Medical Tribunal Act, 2020 (Act XXXIV of 2020)** — Full Tribunal composition: Chairman
   (former High Court Judge) plus `≥ 4` members split 50/50 between jurists and medical technical
   members (`≥ 5` total; no statutory retirement age; benches constituted by Chairman, s. 4(5)),
   `3 × 2 = 6`-year term cap (ss. 4–5), `1/4` default-imprisonment cap on a fine actually imposed
   (s. 6(4)–(5)), mandatory `120`-day disposal clock for appeals/complaints/claims (s. 6(11)),
   residuary ceiling Rs. 50M / 7y with recorded reasons (s. 6(12)), `30d` appeals to Tribunal and
   to Supreme Court, `90d` abatement refiling, and express Limitation Act ss. 5 & 12 overlay
   (ss. 8–11).
8. **Islamabad Transfusion of Safe Blood Ordinance, 2002 (Ord. LXXIII of 2002)** — Territorial
   scope: Islamabad Capital Territory only (s. 1(2)). Authority composition categories & prescribed
   qualifications without numeric seat/quorum/tenure in the Ordinance (s. 5), healthy blood +
   5-pathogen + federally notified agent screening, blood-bank certification & ban on professional
   donors (ss. 2(e), 3, 10(g)), annual blood-bank licence renewal (s. 6(1)(c)), Rs. 2,000,000
   initial grant (s. 8(3)(a)), s. 11 penalty ceiling (`≤ 1y` / `≤ Rs. 100,000`), and Schedule
   `1%`/`10%` sodium hypochlorite bio-safety standards.
9. **Prohibition of Smoking and Protection of Non-Smokers Health Ordinance, 2002 (Ord. LXXIV
   of 2002)** — `18`-year buyer age floor (s. 8), `50`-metre educational-institution buffer
   (s. 9), and s. 11(a)–(b) tiered penalties (including s. 11(b)'s Rs. 100,000 subsequent-
   offence floor with NO express numeric upper fine ceiling in the Ordinance, subject to PPC
   s. 63's non-excessiveness limit via s. 16 & General Clauses Act ss. 25, 30).
10. **Pakistan Animal Quarantine (Import and Export of Animals and Animal Products) Ordinance,
    1979 (Ord. XLIX of 1979)** — 11 named points of entry/exit, officer-determined quarantine
    duration (ss. 2(j), 6(b)), s. 8(1) penalty ceiling (`≤ 3y` / `≤ Rs. 5,000`, without prejudice
    to Customs Act, 1969 penalties), and `30d` Federal Government revision clock (s. 10(1)).
11. **Pakistan Plant Quarantine Act, 1976 (Act LXXV of 1976)** — Customs Act s. 16 linkage
    (s. 4; no separate statutory appeal/seizure clock in the Act) and s. 6 tiered penalties
    (first `≤ Rs. 500` fine only; subsequent `≤ 6m` / `≤ Rs. 2,000`, without prejudice to
    Customs Act, 1969 confiscation or penalties).

What a PDF leaves to rules, notifications, or judicial discretion is explicitly recorded as `none`
rather than interpolated. All public theorems are kernel-checked with zero axioms. -/

namespace Statutes.SocialSecurityAndHealth

/-! ### Primary-source PDF paths -/

private def mhoPdf : String :=
  "pdfs/administratorf3bd8ebe041346ad002f70ddae5d0799-827d0e06287d.pdf"

private def pessoPdf : String :=
  "pdfs/administratora522f8db17a8fa28b29b5444ded32b3c-ba513d9e7635.pdf"

private def shopsPdf : String :=
  "pdfs/administrator3e8c074aca99ce94319896ecd3769195-265ccab1ed19.pdf"

private def pharmacyPdf : String :=
  "pdfs/administratorcbdcef72d4a97fe69a4052196887fa95-bb0468ee59fe.pdf"

private def uahPdf : String :=
  "pdfs/administrator0fe839ca47be25af43e93b0624d381fa-0b15c1e4512d.pdf"

private def cosmeticsPdf : String :=
  "pdfs/administrator7a849d0d2949c3ba717b581a01e7fed8-8958f1aa156b.pdf"

private def medTribunalPdf : String :=
  "pdfs/administratore6b17de4844dfe52bea95a42c1fc6202-4efa230c0659.pdf"

private def safeBloodPdf : String :=
  "pdfs/administratoraf08741de601982d29ac2f0c3fee482e-0fa18d5015c0.pdf"

private def smokingPdf : String :=
  "pdfs/administrator8c110f44e5704a7341a88640e1c4fa5d-c7af2b51126b.pdf"

private def animalQuarantinePdf : String :=
  "pdfs/administratord50e1a1544614d7c09baf7d09783b1d2-43d4492a7073.pdf"

private def plantQuarantinePdf : String :=
  "pdfs/administratora4e506db9561c9da7c6be880946d03fa-eb8dcfa4e385.pdf"

/-! ## 0. Shared Constructive Helpers & Domain Types (Zero-Axiom) -/

private theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

private theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem z_add_sub_cancel' (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => exact Nat.sub_zero a
  | succ b ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem add_sub_self_left' (a b : Nat) : a + b - a = b := by
  rw [Nat.add_comm]
  exact z_add_sub_cancel' b a

private theorem z_sub_lt_of_pos_le {a k f : Nat} (hk : 0 < k) (hka : k ≤ a) (ha : a < f + 1) :
    a - k < f := by
  have hle : a ≤ f := Nat.le_of_succ_le_succ ha
  have h1 : a - k + 1 ≤ a - k + k := Nat.add_le_add_left hk (a - k)
  rw [z_sub_add_cancel hka] at h1
  exact Nat.le_trans h1 hle

private theorem z_div_go_mul_le (k : Nat) (hk : 0 < k) :
    ∀ f a (ha : a < f), k * Nat.div.go k hk f a ha ≤ a := by
  intro f
  induction f with
  | zero => intro a ha; exact absurd ha (Nat.not_lt_zero a)
  | succ f ih =>
    intro a ha
    change k * (if h : k ≤ a then Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk h ha) + 1 else 0) ≤ a
    by_cases hka : k ≤ a
    · rw [dif_pos hka, Nat.mul_succ]
      have h1 : k * Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk hka ha) ≤ a - k :=
        ih (a - k) (z_sub_lt_of_pos_le hk hka ha)
      have h2 : k * Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk hka ha) + k ≤ a - k + k :=
        Nat.add_le_add_right h1 k
      rw [z_sub_add_cancel hka] at h2
      exact h2
    · rw [dif_neg hka, Nat.mul_zero]
      exact Nat.zero_le a

private theorem z_mul_div_le (k a : Nat) : k * (a / k) ≤ a := by
  change k * a.div k ≤ a
  rw [Nat.div.eq_def a k]
  by_cases hk : 0 < k
  · rw [dif_pos hk]
    exact z_div_go_mul_le k hk (a + 1) a (Nat.lt_succ_self a)
  · rw [dif_neg hk, Nat.mul_zero]
    exact Nat.zero_le a

private theorem z_div_go_lt_mul_succ (k : Nat) (hk : 0 < k) :
    ∀ f a (ha : a < f), a < k * (Nat.div.go k hk f a ha + 1) := by
  intro f
  induction f with
  | zero => intro a ha; exact absurd ha (Nat.not_lt_zero a)
  | succ f ih =>
    intro a ha
    change a < k * ((if h : k ≤ a then Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk h ha) + 1 else 0) + 1)
    by_cases hka : k ≤ a
    · rw [dif_pos hka, Nat.mul_succ]
      have h1 : a - k < k * (Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk hka ha) + 1) :=
        ih (a - k) (z_sub_lt_of_pos_le hk hka ha)
      have h2 : a - k + k < k * (Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk hka ha) + 1) + k :=
        Nat.add_lt_add_right h1 k
      rw [z_sub_add_cancel hka] at h2
      exact h2
    · rw [dif_neg hka, Nat.zero_add, Nat.mul_one]
      exact Nat.lt_of_not_ge hka

private theorem z_lt_mul_div_succ {k : Nat} (hk : 0 < k) (a : Nat) : a < k * (a / k + 1) := by
  change a < k * (a.div k + 1)
  rw [Nat.div.eq_def a k, dif_pos hk]
  exact z_div_go_lt_mul_succ k hk (a + 1) a (Nat.lt_succ_self a)

private theorem z_le_mul_ceil_div {k : Nat} (hk : 0 < k) (x : Nat) :
    x ≤ k * ((x + k - 1) / k) := by
  have h1 : x + k - 1 < k * ((x + k - 1) / k + 1) := z_lt_mul_div_succ hk (x + k - 1)
  rw [Nat.mul_succ] at h1
  have h2 : x + k - 1 + 1 ≤ k * ((x + k - 1) / k) + k := h1
  have hk1 : 1 ≤ x + k := Nat.le_trans hk (Nat.le_add_left k x)
  rw [z_sub_add_cancel hk1] at h2
  exact z_le_of_add_le_add_right h2

/-- Whether an action at timestamp `action` falls within a statutory clock of `limit` units
starting from `trigger`. The chronological guard `trigger ≤ action` prevents `Nat` subtraction
underflow from falsely accepting timestamps prior to the triggering event. -/
def withinClock (trigger action limit : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action - trigger ≤ limit)

theorem withinClock_before_trigger {trigger action limit : Nat} (h : action < trigger) :
    withinClock trigger action limit = false := by
  unfold withinClock
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem withinClock_at_trigger (trigger limit : Nat) :
    withinClock trigger trigger limit = true := by
  unfold withinClock
  rw [decide_eq_true (Nat.le_refl trigger), Nat.sub_self, decide_eq_true (Nat.zero_le limit)]
  rfl

theorem withinClock_at_deadline (trigger limit : Nat) :
    withinClock trigger (trigger + limit) limit = true := by
  unfold withinClock
  rw [decide_eq_true (Nat.le_add_right trigger limit), add_sub_self_left',
      decide_eq_true (Nat.le_refl limit)]
  rfl

theorem withinClock_past_deadline (trigger limit : Nat) :
    withinClock trigger (trigger + limit + 1) limit = false := by
  unfold withinClock
  have hle : trigger ≤ trigger + limit + 1 :=
    Nat.le_trans (Nat.le_add_right trigger limit) (Nat.le_succ _)
  have hsub : trigger + limit + 1 - trigger = limit + 1 := by
    rw [Nat.add_assoc, add_sub_self_left']
  rw [decide_eq_true hle, hsub, decide_eq_false (Nat.not_succ_le_self limit)]
  rfl

theorem withinClock_mono {trigger action l₁ l₂ : Nat} (hle : l₁ ≤ l₂)
    (h : withinClock trigger action l₁ = true) :
    withinClock trigger action l₂ = true := by
  unfold withinClock at h ⊢
  have h1 : trigger ≤ action := of_decide_eq_true (band_left h)
  have h2 : action - trigger ≤ l₁ := of_decide_eq_true (band_right h)
  rw [decide_eq_true h1, decide_eq_true (Nat.le_trans h2 hle)]
  rfl

/-- Exact ceiling of `seats * num / den`, returning `none` when `den = 0`. -/
def ceilFrac (seats num den : Nat) : Option Nat :=
  if den = 0 then none else some ((seats * num + den - 1) / den)

theorem ceilFrac_zero_den (seats num : Nat) : ceilFrac seats num 0 = none := rfl

/-- Whether `present` members satisfy a ceiling-rounded fractional quorum `num / den` of `seats`,
rejecting zero denominators (`den = 0`) and impossible attendance (`seats < present`). -/
def quorumMetCeil (seats num den present : Nat) : Bool :=
  decide (0 < den) && decide (present ≤ seats) && decide (seats * num ≤ present * den)

theorem quorumMetCeil_zero_den (seats num present : Nat) :
    quorumMetCeil seats num 0 present = false := rfl

theorem quorumMetCeil_over_seats {seats num den present : Nat} (h : seats < present) :
    quorumMetCeil seats num den present = false := by
  unfold quorumMetCeil
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  cases decide (0 < den) <;> rfl

/-- Whether a motion is carried on binary votes cast (without abstentions) when the presiding
member holds a second or casting vote in case of equality of votes. -/
def carriedWithCastingVote (votesFor votesAgainst : Nat) (castingVoteFor : Bool) : Bool :=
  decide (votesAgainst < votesFor) || (decide (votesFor = votesAgainst) && castingVoteFor)

theorem carried_of_majority {f a : Nat} (c : Bool) (h : a < f) :
    carriedWithCastingVote f a c = true := by
  unfold carriedWithCastingVote
  rw [decide_eq_true h]
  rfl

theorem tie_follows_casting_vote (n : Nat) (c : Bool) :
    carriedWithCastingVote n n c = c := by
  unfold carriedWithCastingVote
  rw [decide_eq_false (Nat.lt_irrefl n), decide_eq_true (rfl : n = n)]
  rfl

/-- Continuing-contravention fine ceiling: `base + perDay * extraDays`. -/
def continuingCap (base perDay extraDays : Nat) : Nat := base + perDay * extraDays

theorem continuingCap_mono (base perDay : Nat) {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    continuingCap base perDay d₁ ≤ continuingCap base perDay d₂ :=
  Nat.add_le_add_left (Nat.mul_le_mul_left perDay h) base

/-- Statutory criminal penalty band.
* `maxImprisonMonths = none` means imprisonment is NOT authorised for the offence.
* `maxFineRupees = none` (with `fineAllowed = true`) means the statute fixes no express numeric
  upper fine ceiling (for example, the Rs. 100,000 minimum fine in Smoking Ordinance s. 11(b),
  where PPC s. 63's non-excessiveness limit still applies via s. 16 & General Clauses Act ss. 25, 30).
* `minImprisonMonths` / `minFineRupees` record any express statutory numeric floor; when a
  component is mandatory or actually imposed, `sentenceWithinBand` additionally enforces strict
  positivity (`0 < m` / `0 < f`) so neither a zero sentence `(0, 0)` nor a zero fine on a
  mandatory `"and ... fine"` offence is accepted.
* `conjunctive = true` models mandatory cumulative `"and"` / `"and also with fine"` penalties;
  `false` models disjunctive `"or ... or with both"` or fine-only penalties. -/
structure PenaltyBand where
  minImprisonMonths : Nat
  maxImprisonMonths : Option Nat
  minFineRupees     : Nat
  maxFineRupees     : Option Nat
  fineAllowed       : Bool
  conjunctive       : Bool
  deriving Repr, DecidableEq

/-- Whether `m` months of imprisonment complies with `b`'s imprisonment bounds. -/
def imprisonWithinBand (b : PenaltyBand) (m : Nat) : Bool :=
  match b.maxImprisonMonths with
  | none => decide (m = 0)
  | some hi => decide (b.minImprisonMonths ≤ m) && decide (m ≤ hi)

/-- Whether a fine of `f` rupees complies with `b`'s fine bounds. -/
def fineWithinBand (b : PenaltyBand) (f : Nat) : Bool :=
  if !b.fineAllowed then decide (f = 0)
  else
    decide (b.minFineRupees ≤ f) &&
    match b.maxFineRupees with
    | none => true
    | some hi => decide (f ≤ hi)

/-- Whether a sentence `(imprisonMonths, fineRupees)` lies within `b`.
* For conjunctive bands (`"and"` / `"and also with fine"`, e.g. UAH s. 39(3) and Cosmetics s. 11),
  every authorised component is mandatory and must be strictly positive (`0 < imprisonMonths` when
  imprisonment is authorised, and `0 < fineRupees` when fine is allowed) as well as within bounds.
* For disjunctive / fine-only bands (`"or ... or with both"` or fine-only, e.g. Safe Blood s. 11
  and Plant Quarantine s. 6), the sentence must impose imprisonment alone (`0 < m, f = 0`), fine
  alone (`m = 0, 0 < f`), or BOTH positive imprisonment and positive fine (`0 < m, 0 < f`) within
  their bounds; the zero sentence `(0, 0)` is rejected. -/
def sentenceWithinBand (b : PenaltyBand) (imprisonMonths fineRupees : Nat) : Bool :=
  if b.conjunctive then
    (if b.maxImprisonMonths.isSome then decide (0 < imprisonMonths) else true) &&
    (if b.fineAllowed then decide (0 < fineRupees) else true) &&
    imprisonWithinBand b imprisonMonths && fineWithinBand b fineRupees
  else
    (b.maxImprisonMonths.isSome && decide (0 < imprisonMonths) &&
      imprisonWithinBand b imprisonMonths && decide (fineRupees = 0)) ||
    (b.fineAllowed && decide (0 < fineRupees) &&
      fineWithinBand b fineRupees && decide (imprisonMonths = 0)) ||
    (b.maxImprisonMonths.isSome && b.fineAllowed &&
      decide (0 < imprisonMonths) && decide (0 < fineRupees) &&
      imprisonWithinBand b imprisonMonths && fineWithinBand b fineRupees)

theorem no_imprisonment_rejects_positive (b : PenaltyBand)
    (hnone : b.maxImprisonMonths = none) {m f : Nat} (hm : 0 < m) :
    sentenceWithinBand b m f = false := by
  unfold sentenceWithinBand imprisonWithinBand
  rw [hnone]
  have hne : m ≠ 0 := Nat.ne_of_gt hm
  rw [decide_eq_false hne]
  cases b.conjunctive
  · cases b.fineAllowed <;> cases decide (0 < f) <;> cases fineWithinBand b f <;> rfl
  · cases b.fineAllowed <;> cases decide (0 < f) <;> rfl

/-- Any penalty band authorising imprisonment or a fine rejects the zero sentence `(0, 0)`. -/
theorem zero_sentence_rejected (b : PenaltyBand)
    (h : (b.maxImprisonMonths.isSome || b.fineAllowed) = true) :
    sentenceWithinBand b 0 0 = false := by
  unfold sentenceWithinBand
  cases b.conjunctive
  · cases b.maxImprisonMonths <;> cases b.fineAllowed <;> rfl
  · cases hmax : b.maxImprisonMonths with
    | none =>
      rw [hmax] at h
      cases hfine : b.fineAllowed with
      | false => rw [hfine] at h; exact Bool.noConfusion h
      | true => rfl
    | some _ => rfl

/-- Any conjunctive penalty band that includes a mandatory fine (`conjunctive = true`,
`fineAllowed = true`) rejects a sentence with `fineRupees = 0`. -/
theorem conjunctive_mandatory_fine_rejects_zero (b : PenaltyBand)
    (hconj : b.conjunctive = true) (hfine : b.fineAllowed = true) (m : Nat) :
    sentenceWithinBand b m 0 = false := by
  unfold sentenceWithinBand
  rw [hconj, hfine]
  cases b.maxImprisonMonths <;> cases decide (0 < m) <;> rfl

/-! ## 1. Mental Health Ordinance, 2001 (Ordinance No. VIII of 2001)

Extends to the whole of Pakistan (s. 1(2)).
Note: s. 3 fixes the Federal Mental Health Authority's composition and 4-year tenure, but fixes
NO statutory quorum in the Ordinance. Note also a subtle statutory discrepancy between s. 9(c)
("up to 72 hours from the time of application made under section 12") and s. 12(iii) ("after
72 hours from the time when the patient is admitted under this section"), and similarly between
s. 9(d) ("from the time of application made under section 13") and s. 13 ("from the time when
the fact is so recorded"). -/

def mhoMinorAgeText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 2(1)(o)"
    pdfFile := mhoPdf
    pdfPage := 7
    verbatim := "(o) “minor” means a child or adolescent not having attained the age of eighteen years;" }

/-- Age threshold for minority under s. 2(1)(o): strictly below 18 completed years. -/
def mhoMinorAgeLimit : Nat := 18

def mhoIsMinor (ageYears : Nat) : Bool := decide (ageYears < mhoMinorAgeLimit)

def mhoAuthoritySeatsText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 3(2)–(3)(i)–(ii)"
    pdfFile := mhoPdf
    pdfPage := 8
    verbatim := "The Authority shall consist of a Chairperson and not more than fourteen members to be appointed by the Federal Government. (3) The members of the Authority shall be as follows: (i) Secretary, Ministry of Health, Government of Pakistan; (ii) Director General, Ministry of Health, Government of Pakistan;" }

def mhoAuthorityMembersAndTenureText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 3(3)(iii)–(v), (5)"
    pdfFile := mhoPdf
    pdfPage := 9
    verbatim := "(iii) Provincial Health Secretaries; (iv) Advisor psychiatry, Medical Directorate, General Headquarters (GHQ); and (v) Seven eminent psychiatrists of at least ten years good standing. | (5) The Chairperson and the members of the Authority shall be appointed for a tenure of four years." }

/-- Federal Mental Health Authority (s. 3): Chairperson + up to 14 members (`15` seats max).
With 4 Provinces, the enumerated categories in s. 3(3) total `1 + 1 + 4 + 1 + 7 = 14` members.
The Ordinance prescribes no statutory quorum (`none`). -/
def mhoAuthorityMaxOtherMembers : Nat := 14
def mhoAuthorityMaxTotalSeats : Nat := 1 + mhoAuthorityMaxOtherMembers
def mhoAuthorityEnumeratedMembers (provinces : Nat) : Nat := 1 + 1 + provinces + 1 + 7
def mhoAuthorityPsychiatristMinStandingYears : Nat := 10
def mhoAuthorityTenureYears : Nat := 4
def mhoAuthorityStatutoryQuorum : Option Nat := none

def mhoBoardOfVisitorsText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 4(2)–(3)"
    pdfFile := mhoPdf
    pdfPage := 10
    verbatim := "(2) There shall be a Board of Visitors at the provincial level which shall consist of: (a) A Chairperson who is or has been a Judge of the High Court; (b) two psychiatrists, one having a minimum experience ten years to Government service; (c) one prominent citizen of good standing; (d) two medical practitioners of repute with a minimum standing of twelve years, one of whom shall be nominee of Pakistan Medical and Dental Council; and (e) Director‑General Health Services of the Province, or his nominee. (3) The Chairperson and members of the Board shall be appointed for a tenure of two years." }

def mhoBoardSubCommitteeText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 5(4)"
    pdfFile := mhoPdf
    pdfPage := 11
    verbatim := "the board may visit the facility or nominate a sub‑committee of not less than two members:" }

/-- Provincial Board of Visitors (s. 4(2)): `1 + 2 + 1 + 2 + 1 = 7` members, 2-year tenure;
visiting sub-committee requires at least 2 members (s. 5(4)). -/
def mhoBoardOfVisitorsSeats : Nat := 1 + 2 + 1 + 2 + 1
def mhoBoardPsychiatristMinGovtYears : Nat := 10
def mhoBoardPractitionerMinStandingYears : Nat := 12
def mhoBoardTenureYears : Nat := 2
def mhoBoardMinSubCommittee : Nat := 2

def mhoDetentionSummaryP12Text : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 9(a)–(b)"
    pdfFile := mhoPdf
    pdfPage := 12
    verbatim := "For the purposes of this Ordinance, there at a four types of detention of a patient, namely; (1) admission for assessment, (2) admission for treatment, (3) urgent admission, and (4) emergency holding. The duration for each type of detention shall be as follows: (a) The period of detention for the purposes of assessment shall be up to 28 days from the date of application made under section 10; (b) The period of detention for the purposes of treatment shall be up to six months from the date of application made under section 11, and is renewable under the provisions of the said section;" }

def mhoDetentionSummaryP13Text : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 9(c)–(d), Section 10(4), (6)"
    pdfFile := mhoPdf
    pdfPage := 13
    verbatim := "(c) The period of detention for the purposes of urgent admission shall be up to 72 hours from the time of application made under section 12; and (d) The period of detention in the case of a patient for the purposes of emergency holding already in hospital, shall be up to 24 hours from the time of application made under section 13. | A patient admitted to a psychiatric facility in pursuance of an application for admission for assessment may be detained for a period not exceeding 28 days beginning with the day on which application was made under this section | (6) The patient, his relatives or guardian shall have the right of filing only one appeal against the order of detention under this section to a Court of Protection within a period of 14 days from the day on which the application was made." }

/-- Assessment detention ceiling (`28` days), Court of Protection appeal clock (`14` days), and
single-appeal cap (`1`) under ss. 9(a) and 10(4), (6). -/
def mhoAssessmentMaxDays : Nat := 28
def mhoAssessmentAppealDays : Nat := 14
def mhoAssessmentMaxAppeals : Nat := 1

/-- Lawfulness of detention solely under a s. 10(4) assessment application. Because s. 10(4)
specifies `"a period not exceeding 28 days beginning with the day on which application was made"`,
the application day itself counts as day 1, so lawful calendar days satisfy
`appDay ≤ nowDay ∧ nowDay < appDay + 28` (days `appDay .. appDay + 27`, inclusive; day 29 from
day 1 is past 28 days unless superseded by a subsequent application, order, or direction).
Contrast s. 10(6)'s `"within a period of 14 days from the day"`, which excludes the trigger day. -/
def mhoAssessmentDetentionLawful (appDay nowDay : Nat) : Bool :=
  decide (appDay ≤ nowDay) && decide (nowDay < appDay + mhoAssessmentMaxDays)

def mhoAssessmentAppealTimely (appDay fileDay priorAppeals : Nat) : Bool :=
  withinClock appDay fileDay mhoAssessmentAppealDays && decide (priorAppeals < mhoAssessmentMaxAppeals)

def mhoTreatmentDetentionText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 11(4)(a)–(b)"
    pdfFile := mhoPdf
    pdfPage := 14
    verbatim := "(4) A patient admitted to a psychiatric facility in pursuance of an application under this section may be detained in a psychiatric facility, for a period not exceeding six months allowed by clause (b) of section 9 but shall not be so detained or kept for any longer period unless the authority for his detention is renewed under this section (a) the authority for detention of a patient may, unless the patient has previously been discharged, be renewed from the expiration of the period of six months referred to in sub-section above, for a further period of six months; (b) from the expiration of any period of renewal under clause (a) above, for a further period of one year, if necessary and so on for periods of one year at a time." }

def mhoTreatmentAppealAndUrgentText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 11(5) proviso, Section 12(iii)(a)–(b)"
    pdfFile := mhoPdf
    pdfPage := 15
    verbatim := "Provided that only one appeal shall lie during the subsistence of each period of detention. | (iii) an urgent application shall cease to have effect after 72 hours from the time when the patient is admitted under this section to the psychiatric facility unless (a) the second medical recommendation required by section 11 above is given and received by the psychiatrist in-charge of the facility within the said period of 72 hours; and (b) that such recommendation and the recommendation referred to in sub‑clause (ii)above together comply with all the requirements as contained in section 17." }

/-- Duration in months of each treatment detention period under s. 11(4):
`0` (initial) → 6 months; `1` (first renewal) → 6 months; `k ≥ 2` (subsequent renewals) → 12 months. -/
def mhoTreatmentPeriodMonths : Nat → Nat
  | 0 => 6
  | 1 => 6
  | _ => 12

/-- Cumulative maximum months of treatment detention after `renewals` renewals (0 = initial only). -/
def mhoTreatmentCumulativeMonths : Nat → Nat
  | 0 => 6
  | n + 1 => mhoTreatmentCumulativeMonths n + mhoTreatmentPeriodMonths (n + 1)

/-- Urgent admission ceiling (`72` hours) under s. 12(iii) (measured from admission; contrast
s. 9(c), which measures 72 hours from the time of application). -/
def mhoUrgentAdmissionMaxHours : Nat := 72

/-- Lawfulness of detention solely under s. 12(iii)'s initial urgent-admission authority: strictly
capped at `72` hours from admission. Once 72 hours elapse, the urgent application ceases to have
effect unless BOTH s. 12(iii)(a) and s. 12(iii)(b) are satisfied and detention transitions into
bounded assessment/treatment authority (never an unbounded urgent detention). -/
def mhoUrgentDetentionLawful (admittedHour nowHour : Nat) : Bool :=
  withinClock admittedHour nowHour mhoUrgentAdmissionMaxHours

/-- Whether an urgent application under s. 12(iii) avoids lapsing after 72 hours: requires BOTH
(a) timely receipt of the second medical recommendation within 72 hours (`secondRecWithin72h`)
AND (b) compliance of both recommendations together with all requirements of s. 17
(`bothRecsComplyWithS17`). (Note the statutory drafting quirk: s. 12 opens as admission for
assessment while s. 12(iii)(a) refers to the second recommendation required by s. 11.) -/
def mhoUrgentAppSurvives72h (secondRecWithin72h bothRecsComplyWithS17 : Bool) : Bool :=
  secondRecWithin72h && bothRecsComplyWithS17

/-- Continued detention following urgent admission under s. 12(iii): within 72 hours urgent
authority suffices; beyond 72 hours, detention is lawful ONLY if BOTH s. 12(iii)(a)–(b) conditions
are satisfied AND elapsed detention stays within the transitioned assessment/treatment authority
ceiling `transitionedMaxHours` (e.g., `mhoAssessmentMaxDays * 24 = 672` hours for assessment). -/
def mhoUrgentTransitionDetentionLawful (admittedHour nowHour : Nat)
    (secondRecWithin72h bothRecsComplyWithS17 : Bool) (transitionedMaxHours : Nat) : Bool :=
  mhoUrgentDetentionLawful admittedHour nowHour ||
    (mhoUrgentAppSurvives72h secondRecWithin72h bothRecsComplyWithS17 &&
      withinClock admittedHour nowHour transitionedMaxHours)

def mhoEmergencyHoldingText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 13, Section 15(3), Section 16(1)(a)–(b)"
    pdfFile := mhoPdf
    pdfPage := 16
    verbatim := "the medical officer shall record that fact in writing and in that event the patient may be detained in the hospital for a period of 24 hours from the time when the fact is so recorded or until the earlier arrival of the psychiatrist incharge or his nominated medical officer. | (3) No person shall present an application unless he has attained the age of majority and has within fourteen days before the presentation of the application, personally seen the said patient. | (a) in the case of an application made other than an emergency application within the period of 14 days beginning with the date from which the patient was last examined by an approved psychiatrist or medical officer, as the case may be, before giving a medical recommendation for the purposes of the application; (b) in the case of an emergency application, under section 12, the period of 24 hours beginning at the time when the patient was examined by an" }

def mhoEmergencyConveyanceP17Text : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 16(1)(b) (cont.), Section 17(1)(d)"
    pdfFile := mhoPdf
    pdfPage := 17
    verbatim := "approved psychiatrist or his nominated medical officer giving the medical recommendation which is referred to in section 11 above, or at the time when the application is made, whichever is the earlier. | (d) none of the applications mentioned in sub-section (1) above shall be made by any person in respect of a patient unless that person has personally seen the patient with the period of 14 days ending with the date of application;" }

/-- Emergency holding ceiling (`24` hours from written record, or earlier arrival of EITHER the
psychiatrist in-charge OR his nominated medical officer, s. 13). -/
def mhoEmergencyHoldingMaxHours : Nat := 24

def mhoEmergencyHoldingLawful (recordedHour nowHour : Nat)
    (psychiatristOrNominatedOfficerArrived : Bool) : Bool :=
  !psychiatristOrNominatedOfficerArrived &&
    withinClock recordedHour nowHour mhoEmergencyHoldingMaxHours

/-- Conveyance & personal-seeing clocks (ss. 15(3), 16(1), 17(1)(d)).
Under s. 16(1), conveyance requires a duly completed application already in existence before
conveyance (`appHour ≤ conveyHour` for emergency conveyance; likewise `appDay ≤ conveyDay` for
non-emergency conveyance within 14 days beginning with the last examination day under s. 16(1)(a)).
For an emergency application under s. 16(1)(b), the 24-hour conveyance window runs from
`min examHour appHour` ("whichever is the earlier"). -/
def mhoPersonalSeenWindowDays : Nat := 14
def mhoConveyanceNonEmergencyDays : Nat := 14
def mhoConveyanceEmergencyHours : Nat := 24

def mhoNonEmergencyConveyanceTimely (lastExamDay appDay conveyDay : Nat) : Bool :=
  decide (appDay ≤ conveyDay) && decide (lastExamDay ≤ conveyDay) &&
    decide (conveyDay < lastExamDay + mhoConveyanceNonEmergencyDays)

def mhoEmergencyConveyanceTimely (examHour appHour conveyHour : Nat) : Bool :=
  decide (appHour ≤ conveyHour) &&
    withinClock (min examHour appHour) conveyHour mhoConveyanceEmergencyHours

def mhoSeparateExamsAndRectificationText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 17(2)(a), Section 18(1)"
    pdfFile := mhoPdf
    pdfPage := 18
    verbatim := "where they have examined the patient separately not more than five days must have elapsed between the days on which those separate examinations took place. | (1) If within the period of 14 days beginning with the day on which application was made in respect of the patient to be admitted to a psychiatric facility for assessment or for treatment the application or any medical recommendation given for the purposes of the application, is found to in any respect incorrect or defective, the recommendation or application may, within that period and with the consent of the management of the psychiatric facility, be amended" }

def mhoPublicPlaceSafetyText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 18(2)(a), Section 19(2)"
    pdfFile := mhoPdf
    pdfPage := 19
    verbatim := "(a) a fresh recommendation complying with the relevant provisions of this Ordinance (other than the provisions relating to the time of signature and the interval between examinations) is furnished to hospital management within that period; | (2) A person removed to a place of safety under this section may be detained there for a period not exceeding 72 hours for the purpose un enabling him to be examined by a psychiatrist or his nominated medical officer and for making any necessary arrangements for his treatment or care." }

def mhoDischargeNoticeText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 24"
    pdfFile := mhoPdf
    pdfPage := 22
    verbatim := "and that information shall, if practicable, be given at least seven days before the date of discharge." }

/-- Maximum gap between separate medical examinations (`5` days, s. 17(2)(a) — expressly excepted
under s. 18(2)(a) for a fresh corrective replacement recommendation furnished within the 14-day
rectification period), rectification window (`14` days, s. 18(1)), public-place safety detention
(`72` hours, s. 19(2)), and pre-discharge relative/applicant notice floor (`7` days **"if
practicable"**, s. 24). -/
def mhoSeparateExamMaxGapDays : Nat := 5
def mhoRectificationWindowDays : Nat := 14
def mhoPublicPlaceSafetyMaxHours : Nat := 72
def mhoDischargeNoticeMinDays : Nat := 7

/-- Separate-examination 5-day interval test under s. 17(2)(a) (subject to s. 18(2)(a)'s express
exception for a corrective replacement recommendation furnished during rectification). -/
def mhoSeparateExamsValid (day1 day2 : Nat) : Bool :=
  decide ((if day1 ≤ day2 then day2 - day1 else day1 - day2) ≤ mhoSeparateExamMaxGapDays)

def mhoSubordinateCommissionText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 31(1)"
    pdfFile := mhoPdf
    pdfPage := 24
    verbatim := "(1) If the alleged mentally disordered person resides at a distance of more than fifty miles from the place where the Court is held to which the application is made, the said Court may issue a Commission to any sub-ordinate Court to make the inquiry" }

def mhoManagerInventoryText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 37(1), (3)"
    pdfFile := mhoPdf
    pdfPage := 25
    verbatim := "(1) Every manager appointed under this Ordinance shall, within a period of three months from the date of his appointment, deliver to the Court an inventory of the immovable property belonging to the mentally disordered person | (3) Every such manager shall also furnish to the Court within a period of three months of the closure of every financial year, an account of the property and assets in his charge" }

def mhoSecuritiesDefaultText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 43(1)"
    pdfFile := mhoPdf
    pdfPage := 27
    verbatim := "or neglects or refuses to transfer the stock, securities or shares, or to receive and pay over thereof the dividends to a new manager appointed in his place, within fourteen days after being required by the Court to do so" }

def mhoHighCourtAppealText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 46"
    pdfFile := mhoPdf
    pdfPage := 28
    verbatim := "An appeal shall lie to the High Court from an order made by a Court of Protection under this Chapter, within a period of sixty days from the date of order of the said Court." }

/-- Court of Protection clocks: subordinate-court commission distance (`> 50` miles, s. 31(1)),
manager initial inventory and annual account clocks (`3` months each, s. 37(1), (3)), securities
transfer default (`14` days, s. 43(1)), and raw High Court appeal limitation (`60` days, s. 46). -/
def mhoSubordinateCommissionMiles : Nat := 50
def mhoManagerInventoryMonths : Nat := 3
def mhoManagerAnnualAccountMonths : Nat := 3
def mhoSecuritiesTransferDefaultDays : Nat := 14
def mhoHighCourtAppealDays : Nat := 60

/-- **Raw statutory 60-day clock** for High Court appeals from a Court of Protection order under
s. 46. Because the Ordinance omits any express exclusion of the Limitation Act, 1908, general
exclusions under Limitation Act s. 29(2)(a) — notably s. 4 (court closed/holiday on expiry) and
s. 12(2) (time requisite for obtaining a certified copy of the order) — still operate outside this
raw day count (whereas s. 5 condonation is not automatically imported under s. 29(2)(b)). -/
def mhoHighCourtAppealTimely (orderDay fileDay : Nat) : Bool :=
  withinClock orderDay fileDay mhoHighCourtAppealDays

def mhoOffencesText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 52(4)–(6)"
    pdfFile := mhoPdf
    pdfPage := 30
    verbatim := "whoever is guilty of an offence under sub-section (1), (2) or (3), shall be punishable with imprisonment for a term which may extend to one year or with fine which may extend to twenty thousand rupees, or with both. | punishable with rigorous imprisonment which may extend to five years or with fine extending up to Rs.50,000 or with both. | shall be punishable with imprisonment for a term which may extend to six months, or with fine which may extend to ten thousand rupees, or with both." }

inductive MhoOffenceClass where
  | falseStatementMaltreatmentOrAccounts  -- s. 52(4)
  | inhumaneTreatmentOrAbuse              -- s. 52(5) (rigorous imprisonment)
  | residuaryContravention                -- s. 52(6)
  deriving Repr, DecidableEq

/-- Offence penalty ceilings under s. 52(4)–(6). Note: s. 53 provides good-faith indemnity
and s. 54 governs inspection of mentally disordered prisoners rather than offences. -/
def mhoPenalty : MhoOffenceClass → PenaltyBand
  | .falseStatementMaltreatmentOrAccounts =>
    { minImprisonMonths := 0, maxImprisonMonths := some 12
      minFineRupees := 0, maxFineRupees := some 20000, fineAllowed := true, conjunctive := false }
  | .inhumaneTreatmentOrAbuse =>
    { minImprisonMonths := 0, maxImprisonMonths := some 60
      minFineRupees := 0, maxFineRupees := some 50000, fineAllowed := true, conjunctive := false }
  | .residuaryContravention =>
    { minImprisonMonths := 0, maxImprisonMonths := some 6
      minFineRupees := 0, maxFineRupees := some 10000, fineAllowed := true, conjunctive := false }

def mhoPrisonerInspectionText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 54(1)"
    pdfFile := mhoPdf
    pdfPage := 31
    verbatim := "such a detainee shall be visited once at least in every six months by the Inspector-General of Prisons or, as the case may be, the Board or any two members of such Board" }

def mhoPsychosurgeryAndSunsetText : StatutoryText :=
  { act := "Mental Health Ordinance, 2001 (Ord. VIII of 2001)"
    citation := "Section 56(5), Section 58 proviso"
    pdfFile := mhoPdf
    pdfPage := 32
    verbatim := "No person shall advise and carry out psychosurgery or make any decision to carry out psychosurgery, except in cases, where it is decided to be necessary and appropriate in a meeting in this regard, attended by a neurosurgeon, a neurophysician, a physician, two approved psychiatrists and a clinical psychologist. | Provided that no such power shall be exercised after the expiry of two years from the coming into force of this Ordinance." }

/-- Six-month mandatory prisoner inspection cycle (s. 54(1)), six-specialist psychosurgery panel
(`1 + 1 + 1 + 2 + 1 = 6`, s. 56(5)), and 2-year removal-of-difficulties sunset (s. 58). -/
def mhoPrisonerInspectionMaxMonths : Nat := 6
def mhoPsychosurgeryPanelSize : Nat := 1 + 1 + 1 + 2 + 1
def mhoRemovalOfDifficultiesYears : Nat := 2

theorem mho_authority_and_board_structure :
    mhoAuthorityMaxTotalSeats = 15 ∧
    mhoAuthorityEnumeratedMembers 4 = 14 ∧
    mhoAuthorityTenureYears = 4 ∧
    mhoAuthorityStatutoryQuorum = none ∧
    mhoBoardOfVisitorsSeats = 7 ∧
    mhoBoardTenureYears = 2 ∧
    mhoPsychosurgeryPanelSize = 6 := by
  decide +kernel

theorem mho_detention_boundaries :
    mhoEmergencyHoldingLawful 10 34 false = true ∧
    mhoEmergencyHoldingLawful 10 35 false = false ∧
    mhoEmergencyHoldingLawful 10 12 true = false ∧
    mhoUrgentDetentionLawful 10 82 = true ∧
    mhoUrgentDetentionLawful 10 83 = false ∧
    mhoUrgentDetentionLawful 10 100 = false ∧
    mhoUrgentTransitionDetentionLawful 10 100 true false (mhoAssessmentMaxDays * 24) = false ∧
    mhoUrgentTransitionDetentionLawful 10 100 false true (mhoAssessmentMaxDays * 24) = false ∧
    mhoUrgentTransitionDetentionLawful 10 100 true true (mhoAssessmentMaxDays * 24) = true ∧
    mhoUrgentTransitionDetentionLawful 10 683 true true (mhoAssessmentMaxDays * 24) = false ∧
    mhoAssessmentDetentionLawful 1 1 = true ∧
    mhoAssessmentDetentionLawful 1 28 = true ∧
    mhoAssessmentDetentionLawful 1 29 = false ∧
    mhoAssessmentDetentionLawful 1 0 = false ∧
    mhoAssessmentAppealTimely 1 15 0 = true ∧
    mhoAssessmentAppealTimely 1 15 1 = false ∧
    mhoAssessmentAppealTimely 1 16 0 = false := by
  decide +kernel

/-- Because s. 10(4) measures 28 days `"beginning with"` the application day, `appDay + 28`
(day 29 from day 1) is always past the assessment detention ceiling. -/
theorem mho_assessment_day_29_past_limit (appDay : Nat) :
    mhoAssessmentDetentionLawful appDay (appDay + mhoAssessmentMaxDays) = false := by
  unfold mhoAssessmentDetentionLawful
  rw [decide_eq_false (Nat.lt_irrefl (appDay + mhoAssessmentMaxDays))]
  cases decide (appDay ≤ appDay + mhoAssessmentMaxDays) <;> rfl

/-- Closed-form cumulative treatment detention ceiling: `6` months initially, `12` months after
the first renewal, and `12 * renewals` months for every `renewals ≥ 1` (s. 11(4)). -/
theorem mho_treatment_cumulative_closed_form (k : Nat) :
    mhoTreatmentCumulativeMonths (k + 1) = 12 * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change mhoTreatmentCumulativeMonths (k + 1) + 12 = 12 * (k + 2)
    rw [ih]
    exact (Nat.mul_succ 12 (k + 1)).symm

/-- Emergency holding under s. 13 ends immediately upon the arrival of either the psychiatrist
in-charge or his nominated medical officer. -/
theorem mho_emergency_holding_ends_on_arrival (recordedHour nowHour : Nat) :
    mhoEmergencyHoldingLawful recordedHour nowHour true = false := rfl

/-- Past 72 hours from admission, continued urgent detention under s. 12(iii) is unlawful whenever
either (a) the second medical recommendation was not received within 72 hours OR (b) both
recommendations do not together comply with s. 17. -/
theorem mho_urgent_past_72h_requires_both_s12iii_conditions {admittedHour nowHour cap : Nat}
    (hpast : mhoUrgentAdmissionMaxHours < nowHour - admittedHour) :
    (∀ b, mhoUrgentTransitionDetentionLawful admittedHour nowHour false b cap = false) ∧
    (∀ a, mhoUrgentTransitionDetentionLawful admittedHour nowHour a false cap = false) := by
  have hurg : mhoUrgentDetentionLawful admittedHour nowHour = false := by
    unfold mhoUrgentDetentionLawful withinClock
    rw [decide_eq_false (Nat.not_le_of_gt hpast)]
    cases decide (admittedHour ≤ nowHour) <;> rfl
  refine ⟨fun b => ?_, fun a => ?_⟩
  · unfold mhoUrgentTransitionDetentionLawful mhoUrgentAppSurvives72h
    rw [hurg]; rfl
  · unfold mhoUrgentTransitionDetentionLawful mhoUrgentAppSurvives72h
    rw [hurg]
    cases a <;> rfl

/-- Emergency conveyance under s. 16(1)(b) is unlawful before the emergency application exists. -/
theorem mho_emergency_conveyance_requires_existing_app {examHour appHour conveyHour : Nat}
    (h : conveyHour < appHour) :
    mhoEmergencyConveyanceTimely examHour appHour conveyHour = false := by
  unfold mhoEmergencyConveyanceTimely
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem mho_conveyance_and_penalties :
    mhoNonEmergencyConveyanceTimely 1 5 4 = false ∧
    mhoNonEmergencyConveyanceTimely 1 5 14 = true ∧
    mhoNonEmergencyConveyanceTimely 1 5 15 = false ∧
    mhoEmergencyConveyanceTimely 20 10 34 = true ∧
    mhoEmergencyConveyanceTimely 20 10 35 = false ∧
    mhoEmergencyConveyanceTimely 10 20 15 = false ∧
    mhoEmergencyConveyanceTimely 10 20 34 = true ∧
    mhoEmergencyConveyanceTimely 10 20 35 = false ∧
    mhoSeparateExamsValid 10 15 = true ∧
    mhoSeparateExamsValid 10 16 = false ∧
    mhoHighCourtAppealTimely 100 160 = true ∧
    mhoHighCourtAppealTimely 100 161 = false ∧
    sentenceWithinBand (mhoPenalty .inhumaneTreatmentOrAbuse) 0 0 = false ∧
    sentenceWithinBand (mhoPenalty .inhumaneTreatmentOrAbuse) 60 50000 = true ∧
    sentenceWithinBand (mhoPenalty .inhumaneTreatmentOrAbuse) 61 0 = false ∧
    sentenceWithinBand (mhoPenalty .falseStatementMaltreatmentOrAccounts) 12 20000 = true ∧
    sentenceWithinBand (mhoPenalty .residuaryContravention) 6 10000 = true ∧
    sentenceWithinBand (mhoPenalty .residuaryContravention) 7 0 = false := by
  decide +kernel

/-! ## 2. Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)

Territorial & notification scope note: Originally W.P. Ord. X of 1965, adapted by P.O. No. 4
of 1975 to extend to the whole of Pakistan (s. 1(2)) and amended federally through Finance Act I
of 2008, while retaining provincialised text (Punjab Labour Minister in s. 5(1)(a), Lahore Head
Office in s. 14). Under s. 1(3), operative application is gated on Government Gazette
notification specifying the covered areas, classes of persons, industries, establishments,
commencement dates, and benefits. All figures below are verified directly against the official
PDF as amended through 2008. -/

def pessoApplicationScopeP6Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 1(2)–(3)"
    pdfFile := pessoPdf
    pdfPage := 6
    verbatim := "(2) It extends to the whole of Pakistan (3) It shall come into force at once, but shall apply only to such areas, classes of persons, industries or establishments, from such date or dates, and with regard to the provision of such benefits as Government may, by notification, specify in this behalf." }

def pessoDefinitionsP7Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 2(4), (6), (7), (8)(f)"
    pdfFile := pessoPdf
    pdfPage := 7
    verbatim := "(4) “confinement” means labour resulting in the issue of a living child, or labour after twenty-six weeks of pregnancy resulting in the issue of a child, whether alive or dead; | (6) “dependent” means the wife or wives or a needy invalid husband, dependent parents and any unmarried children under the age of twenty-one years dependent upon the secured person: Provided that such age limit shall not apply to unmarried dependent daughters; (7) “disablement” means a condition caused by an employment injury which, as certified by a medical practitioner authorised for the purpose as provided in the regulations, has permanently reduced or is likely to reduce permanently a secured person’s earning capacity, and disablement shall be “minor” where the loss of earning capacity is less than twenty per centum, “partial” where the loss of earning capacity ranges from twenty-one per centum to sixty-six per centum, and “total” where the loss of earning capacity is in excess of sixty-six per centum; | (f) any person employed on wages exceeding ten thousand rupees per mensem:" }

def pessoEmployeeProvisoP8Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 2(8)(f) proviso"
    pdfFile := pessoPdf
    pdfPage := 8
    verbatim := "Provided that an employee shall not cease to be an employee for the reason that his monthly wages exceed ten thousand rupees." }

/-- Confinement threshold (`26` completed weeks of pregnancy if stillborn, s. 2(4)), dependent
child age limit (`21` years, waived — without waiving actual dependency or unmarried status —
for unmarried dependent daughters, s. 2(6)), and employee entry wage ceiling (`Rs. 10,000/month`,
with non-cessation proviso once covered, s. 2(8)(f)). -/
def pessoConfinementWeeks : Nat := 26
def pessoDependentChildAgeLimit : Nat := 21
def pessoEmployeeEntryWageCapMonthly : Nat := 10000

/-- Confinement test under s. 2(4): labour resulting in a living child, OR labour `"after
twenty-six weeks of pregnancy"` resulting in a child alive or dead. Here `completedPregnancyWeeks`
counts full completed weeks of gestation, so `26 ≤ completedPregnancyWeeks` represents labour
occurring after 26 completed weeks (i.e. from the start of week 27 onwards). -/
def pessoIsConfinement (livingChild : Bool) (completedPregnancyWeeks : Nat) : Bool :=
  livingChild || decide (pessoConfinementWeeks ≤ completedPregnancyWeeks)

/-- Child dependency test under s. 2(6): requires BOTH actual dependency on the secured person
(`actuallyDependent`) AND unmarried status (`unmarried`), plus age `< 21` — the proviso waives
the age limit for unmarried dependent daughters, NOT actual dependency or unmarried status. -/
def pessoChildIsDependent (actuallyDependent unmarried isDaughter : Bool) (ageYears : Nat) : Bool :=
  actuallyDependent && unmarried && (isDaughter || decide (ageYears < pessoDependentChildAgeLimit))

def pessoMeetsWageEligibility (monthlyWages : Nat) (previouslyCovered : Bool) : Bool :=
  previouslyCovered || decide (monthlyWages ≤ pessoEmployeeEntryWageCapMonthly)

inductive PessoDisablementClass where
  | minor
  | partialDisablement
  | total
  deriving Repr, DecidableEq

/-- Literal statutory disablement classification under s. 2(7):
* `minor`: `< 20%` (amended by W.P. Ord. XLVII of 1969 from `"five per centum to twenty per centum"`)
* `partialDisablement`: `21%` to `66%`
* `total`: `> 66%` (up to `100%`)
Notice that the 1969 substitution left an exact integer gap at `lossPct = 20`! -/
def pessoClassifyDisablement (lossPct : Nat) : Option PessoDisablementClass :=
  if lossPct < 20 then some .minor
  else if 21 ≤ lossPct && lossPct ≤ 66 then some .partialDisablement
  else if 66 < lossPct && lossPct ≤ 100 then some .total
  else none

/-- Exact post-1969 statutory gap in s. 2(7): a `20%` loss of earning capacity falls into none
of `"less than twenty per centum"`, `"twenty-one per centum to sixty-six per centum"`, or
`"in excess of sixty-six per centum"`. -/
theorem pesso_disablement_twenty_percent_gap :
    pessoClassifyDisablement 19 = some .minor ∧
    pessoClassifyDisablement 20 = none ∧
    pessoClassifyDisablement 21 = some .partialDisablement ∧
    pessoClassifyDisablement 66 = some .partialDisablement ∧
    pessoClassifyDisablement 67 = some .total := by
  decide +kernel

/-- Conversely, `20%` is the UNIQUE unclassified integer percentage in `0..100` under s. 2(7). -/
theorem pesso_disablement_complete_except_twenty {pct : Nat} (hle : pct ≤ 100) (hne : pct ≠ 20) :
    (pessoClassifyDisablement pct).isSome = true := by
  unfold pessoClassifyDisablement
  by_cases h20 : pct < 20
  · rw [if_pos h20]; rfl
  · rw [if_neg h20]
    have hge20 : 20 ≤ pct := Nat.le_of_not_lt h20
    have hge21 : 21 ≤ pct := by
      cases Nat.eq_or_lt_of_le hge20 with
      | inl heq => exact absurd heq.symm hne
      | inr hlt => exact hlt
    by_cases h66 : pct ≤ 66
    · have hmid : (21 ≤ pct && pct ≤ 66) = true := by
        rw [decide_eq_true hge21, decide_eq_true h66]; rfl
      rw [if_pos hmid]; rfl
    · have hgt66 : 66 < pct := Nat.lt_of_not_ge h66
      have hmidFalse : (21 ≤ pct && pct ≤ 66) = false := by
        rw [decide_eq_false h66, Bool.and_false]
      have hhi : (66 < pct && pct ≤ 100) = true := by
        rw [decide_eq_true hgt66, decide_eq_true hle]; rfl
      rw [if_neg (by rw [hmidFalse]; exact Bool.false_ne_true), if_pos hhi]; rfl

/-- Under s. 2(6) proviso, an actually dependent unmarried daughter satisfies the child-dependent
test at every age, whereas a non-dependent daughter does not (the proviso waives the age limit
only, not actual dependency or unmarried status). -/
theorem pesso_unmarried_daughter_always_dependent (age : Nat) :
    pessoChildIsDependent true true true age = true ∧
    pessoChildIsDependent false true true age = false := ⟨rfl, rfl⟩

def pessoGoverningBodyP10Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 5(1), (3)"
    pdfFile := pessoPdf
    pdfPage := 10
    verbatim := "(1) The Governing Body shall consist of the following members to be appointed by Government, by notification, namely:- (a) the Minister-in-charge of the Labour Department, Government of the Punjab, a person who is or has been a Judge of the High Court, a senior officer in the service of Pakistan not below the rank of a Commissioner of a Division or Secretary to Government, and such person shall be the Chairman of the Governing Body; (b) four persons to represent Government, one each respectively from the departments of Labour, Industries, Health and Finance; (c) three persons to represent employers; (d) three persons to represent secured persons; (e) the Commissioner and the Medical Adviser, ex-officio. | (3) Subject to the other provisions of this Ordinance a member shall hold office for three years from the date on which his appointment is notified under sub-section (1)." }

def pessoGoverningBodyQuorumP11Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 7(2)–(3)"
    pdfFile := pessoPdf
    pdfPage := 11
    verbatim := "(2) To constitute a quorum at a meeting of the Governing Body, the number of members present shall be five. (3) Each member shall have one vote, and, in the event of equality of votes, the Chairman shall have second or casting vote." }

def pessoAbsenceDisqualP12Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 12(1)(i), (2)(c)"
    pdfFile := pessoPdf
    pdfPage := 12
    verbatim := "(i) has failed to attend more than one-third of the number of meetings of the Governing Body held during any year. | (c) has absented himself from three consecutive meetings of the Governing Body without the leave of Government in the case of the Chairman, or of the Chairman in the case of a member:" }

/-- Governing Body (ss. 5, 7, 12): `1 + 4 + 3 + 3 + 2 = 13` members, 3-year term, 5-member quorum,
Chairman's casting vote, disqualification for missing `> 1/3` of annual meetings (exact rational
inequality `meetingsHeld < 3 * missed` with `0 < meetingsHeld` guard), and removal for 3
consecutive unexcused absences. -/
def pessoGoverningBodySeats : Nat := 1 + 4 + 3 + 3 + 2
def pessoGoverningBodyTenureYears : Nat := 3
def pessoGoverningBodyQuorum : Nat := 5
def pessoRemovableConsecutiveAbsences : Nat := 3

def pessoDisqualifiedByAnnualAbsence (meetingsHeld missed : Nat) : Bool :=
  decide (0 < meetingsHeld) && decide (missed ≤ meetingsHeld) && decide (meetingsHeld < 3 * missed)

def pessoContributionRateText : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 20(1) & proviso"
    pdfFile := pessoPdf
    pdfPage := 13
    verbatim := "pay to the Institution a contribution at such times, at such rate not more than six per cent and subject to such conditions as may be prescribed: Provided that no contribution shall be payable on so much of an employee’s wages as is in excess of four hundred rupees per day or five thousand rupees per month" }

def pessoSelfAssessmentText : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 20A(1)–(3)"
    pdfFile := pessoPdf
    pdfPage := 14
    verbatim := "(1) Notwithstanding anything contained in this Ordinance, an employer who opts for the self-assessment scheme shall be liable to pay to the Institution a contribution of three hundred and sixty rupees per month per secured employee. (2) The liability of an employer to pay contribution under the self-assessment scheme shall be in respect of those employees who were secured under this Ordinance on the 30th June, 2001. (3) Every employee secured under this Ordinance in respect of whom the employer pays contribution shall be liable to pay through the employer an amount of twenty rupees per month as his share to the Institution." }

def pessoInspectionAndDefaultText : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 22(4)–(5), Section 23(1) proviso"
    pdfFile := pessoPdf
    pdfPage := 15
    verbatim := "(4) No staff member of the Institution shall visit the premises of any establishment, opting for the Self-Assessment Scheme under section 20A, for the purpose of checking of employer’s books, record, etc., during the period of two years. (5) The number of annual inspections in respect of those establishments which do not opt for self-assessment scheme shall be restricted to only one which shall be notified to the establishments in advance and shall, at the maximum, be restricted to last two years. | Provided that in no case shall such increase exceed fifty per centum of the amount due:" }

def pessoRefundAndSafetyText : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 25 second proviso, Section 26"
    pdfFile := pessoPdf
    pdfPage := 16
    verbatim := "Provided further that no contribution or excess amount of any contribution shall be refunded unless an application for such refund is made within six months of the date on which the contribution was paid. | increase the employer’s rate of contribution provided that such increase shall not exceed twenty per centum of the contribution otherwise payable." }

/-- Regular contribution ceiling (`≤ 6%` on up to Rs. 400/day or Rs. 5,000/month, s. 20(1) as
amended by Finance Act I of 2008), Self-Assessment Scheme fixed contributions (Rs. 360 employer
under s. 20A(1) restricted by s. 20A(2) to employees already secured on `30 June 2001`, plus
Rs. 20 employee share under s. 20A(3)), inspection limits (s. 22), arrears increase cap (`50%`,
s. 23), refund window (`6` months, s. 25), and safety-breach surcharge cap (`20%`, s. 26). -/
def pessoEmployerMaxRatePct : Nat := 6
def pessoContribDailyWageCap : Nat := 400
def pessoContribMonthlyWageCap : Nat := 5000
def pessoSasEmployerMonthly : Nat := 360
def pessoSasEmployeeMonthly : Nat := 20
def pessoSasCutoffYyyymmdd : Nat := 20010630
def pessoSasNoVisitYears : Nat := 2
def pessoNonSasMaxAnnualInspections : Nat := 1
def pessoNonSasAuditLookbackYears : Nat := 2
def pessoDefaultIncreaseMaxPct : Nat := 50
def pessoRefundApplicationMonths : Nat := 6
def pessoSafetySurchargeMaxPct : Nat := 20

/-- Employer monthly Self-Assessment Scheme liability under s. 20A(1)–(2): `some 360` rupees only
if the employer opted into the scheme AND the employee was already secured on 30 June 2001. -/
def pessoSasEmployerContributionMonthly (employerOptedIn securedOn20010630 : Bool) : Option Nat :=
  if employerOptedIn && securedOn20010630 then some pessoSasEmployerMonthly else none

/-- Maximum monthly employer contribution (in whole rupees) under s. 20(1). -/
def pessoMaxMonthlyContribution (monthlyWages : Nat) : Nat :=
  min monthlyWages pessoContribMonthlyWageCap * pessoEmployerMaxRatePct / 100

/-- Maximum daily employer contribution (in whole rupees) under s. 20(1). -/
def pessoMaxDailyContribution (dailyWages : Nat) : Nat :=
  min dailyWages pessoContribDailyWageCap * pessoEmployerMaxRatePct / 100

def pessoFinanceClocksP17Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 31(4), Section 33(1)"
    pdfFile := pessoPdf
    pdfPage := 17
    verbatim := "(4) If Government has not approved such estimates and allocations, with or without amendments, within thirty days of their submission or before the commencement of the financial year to which such estimates relate, whichever is the later, its approval shall be deemed to have been given | (1) The Institution shall, within six months after the closing of a financial year, submit to Government an annual report" }

def pessoActuarialAndBenefitsP18Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 34, Section 35(1)–(2), Section 36, Section 37(1)"
    pdfFile := pessoPdf
    pdfPage := 18
    verbatim := "The Institution shall, at intervals of not more than five years, have an actuarial valuation made of its assets and liabilities: | if during the six calendar months immediately preceding the date on which his incapacity or work was so certified, contributions in respect of him were paid or payable for not less than ninety days. | Provided that during a continuous period of three hundred and sixty-five days such benefit shall not be allowed for a period exceeding- (a) three hundred and sixty-five days, in case he has been suffering from Tuberculosis or Cancer which render an employee incapable to earn his livelihood.; and (b) one hundred and twenty-one days, in case he has been suffering from any other disease: Provided further that he shall not be entitled to receive such benefit for the first two days of his sickness if such sickness does not, within fifteen days, follow the previous period of sickness for which he received or was entitled to receive such benefit. | if contributions in respect of her were paid or payable for not less than one hundred and eighty days during the twelve calendar months immediately preceding the expected date of her confinement | during a period of twelve weeks, of which not more than six weeks shall precede the expected date of confinement. | equal to the daily rate of sickness benefit multiplied by thirty, but in no case less than one thousand and five hundred rupees." }

/-- Finance clocks: deemed budget approval at `max (submitDay + 30) fyStartDay` (s. 31(4)),
annual report within `6` months (s. 33(1)), and actuarial valuation every `≤ 5` years (s. 34). -/
def pessoBudgetDeemedApprovalDay (submitDay fyStartDay : Nat) : Nat :=
  max (submitDay + 30) fyStartDay
def pessoAnnualReportMonths : Nat := 6
def pessoActuarialMaxYears : Nat := 5

/-- Sickness benefit rules (s. 35): `≥ 90` contribution days in preceding 6 calendar months and
medical certification of incapacity for work (s. 35(1)); cap in any continuous 365-day period is
`365` days for Tuberculosis or Cancer `"which render an employee incapable to earn his
livelihood"` (s. 35(2)(a)) and `121` days for any other disease (s. 35(2)(b)); first `2` days
unpaid unless following a prior sickness benefit period within `15` days; subject also to s. 51(1)
non-duplication and s. 51(2) exclusion of any day for which the secured person receives wages. -/
def pessoSicknessQualifyingDays : Nat := 90
def pessoSicknessQualifyingMonths : Nat := 6
def pessoSicknessWindowDays : Nat := 365
def pessoSicknessWaitingDays : Nat := 2
def pessoSicknessRelapseWaiverDays : Nat := 15

def pessoSicknessMaxDays (isTbOrCancerIncapableOfLivelihood : Bool) : Nat :=
  if isTbOrCancerIncapableOfLivelihood then 365 else 121

/-- Payable days for a single certified, non-wage-paid sickness spell of `spellDays` within a
**fixed opening 365-day window** (assuming `usedInOpeningWindow` prior benefit days remain inside
the window throughout the spell; on a rolling continuous 365-day window, older used days can drop
out day-by-day during a multi-day spell). Assumes s. 35(1) medical certification (and for TB or
Cancer, incapacity to earn a livelihood under s. 35(2)(a)) and excludes wage-paid days under
s. 51(2). Passing `some d` with `d ≤ 15` for `daysSincePrevSpell` waives the 2-day waiting period. -/
def pessoSicknessPayableDays (isTbOrCancerIncapableOfLivelihood : Bool)
    (usedInOpeningWindow spellDays : Nat) (daysSincePrevSpell : Option Nat) : Nat :=
  let waived := match daysSincePrevSpell with
    | none => false
    | some d => decide (d ≤ pessoSicknessRelapseWaiverDays)
  let afterWait := if waived then spellDays else spellDays - pessoSicknessWaitingDays
  let remaining := pessoSicknessMaxDays isTbOrCancerIncapableOfLivelihood - usedInOpeningWindow
  min afterWait remaining

/-- Maternity benefit rules (s. 36): `≥ 180` contribution days in preceding 12 calendar months;
statutory maternity window is `12` weeks (`84` days), of which at most `6` weeks (`42` days) may
precede expected confinement. -/
def pessoMaternityQualifyingDays : Nat := 180
def pessoMaternityQualifyingMonths : Nat := 12
def pessoMaternityTotalWeeks : Nat := 12
def pessoMaternityMaxPreConfinementWeeks : Nat := 6

/-- Whether `(preWeeks, postWeeks)` partitions the full statutory 12-week maternity benefit window
under s. 36 (`preWeeks ≤ 6` before expected confinement and `preWeeks + postWeeks = 12`).
Note: this models the 12-week statutory period itself; actual *payable days* within that window
are restricted to days on which the secured woman does not work for remuneration (s. 36) and does
not receive wages (s. 51(2)). -/
def pessoMaternitySplitValid (preWeeks postWeeks : Nat) : Bool :=
  decide (preWeeks ≤ pessoMaternityMaxPreConfinementWeeks) &&
    decide (preWeeks + postWeeks = pessoMaternityTotalWeeks)

/-- Death grant formula under ss. 37(1) and 43: `max (30 * dailyBenefitRate) 1500` rupees. -/
def pessoDeathGrant (dailyBenefitRate : Nat) : Nat := max (30 * dailyBenefitRate) 1500

-- Note on PDF layout extraction order for s. 40(2) proviso (p. 19): in the official PDF text
-- layer, the wrapped trailing word `"life."` of the proviso appears immediately before
-- `"Provided that if a disablement pension has been paid for five years it shall be payable for"`,
-- which is preserved verbatim below so exact primary-source order verification holds.
def pessoMedicalAndInjuryP19Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 38(2), Section 38-A, Section 39, Section 40(2) proviso"
    pdfFile := pessoPdf
    pdfPage := 19
    verbatim := "during six calendar months immediately preceding her claim, contributions in respect of her were paid or payable for not less than ninety days. | Where a secured person dies other than due to any employment injury, his dependents shall, subject to regulations, be entitled to medical care for one year from the date of death of the secured person: Provided that the deceased secured person had been in continuous employment of an establishment for not less than twelve months immediately preceding his death: Provided further that where the deceased secured person was a seasonal employee, his dependents shall be entitled to medical care for six months from the date of death of such secured person: Provided also that the deceased had been in employment of an establishment for not less than six months during two continuous seasons immediately preceding his death. | to be incapable of work, but for not more than one hundred and eighty days. | (2) Disablement pension shall terminate with the death of the recipient or when disablement ceases, or ceases to be total or partial disablement: life. Provided that if a disablement pension has been paid for five years it shall be payable for" }

/-- Injury benefit ceiling (`180` days, s. 39), 5-year life vesting of disablement pension
(s. 40(2) proviso), and post-death dependent medical care under s. 38-A. -/
def pessoInjuryBenefitMaxDays : Nat := 180
def pessoDisablementLifeVestingYears : Nat := 5

/-- Post-death dependent medical care duration in months under s. 38-A.
Applies ONLY where the secured person dies **other than due to any employment injury**
(`deathFromEmploymentInjury = false`; employment-injury deaths are separately governed by ss. 42
and 44(2)):
* regular employee: `12` months' care if in continuous employment of an establishment for `≥ 12`
  months immediately preceding death (`continuousRecentEmployment && 12 ≤ qualifyingMonths`);
* seasonal employee: `6` months' care if employed in an establishment for `≥ 6` months during two
  continuous seasons immediately preceding death (`continuousRecentEmployment && 6 ≤ qualifyingMonths`). -/
def pessoPostDeathDependentCareMonths (deathFromEmploymentInjury isSeasonal
    continuousRecentEmployment : Bool) (qualifyingMonths : Nat) : Nat :=
  if deathFromEmploymentInjury || !continuousRecentEmployment then 0
  else if isSeasonal then
    if 6 ≤ qualifyingMonths then 6 else 0
  else
    if 12 ≤ qualifyingMonths then 12 else 0

def pessoSurvivorsPensionP20Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 42(1)–(3)"
    pdfFile := pessoPdf
    pdfPage := 20
    verbatim := "(a) to the widow, widows, or needy widower, during life, at a rate equal to three-fifths of the rate of total disablement pension to which the secured person was, or would have been entitled, and where there are two or more widows, the pension shall be divided equally between them; (b) to each dependent child, at a rate equal to one-fifth of the rate of such total disablement pension: Provided that if the child is a full orphan, the rate shall be two-fifths of the rate of the total disablement pension: Provided further that if and so long as the total of the survivor’s pensions would otherwise exceed the rate of such total disablement pension, the pension of each of the survivors shall be reduced proportionately so that the total pensions payable to them does not exceed the rate of the said total disablement pension. (2) In case the deceased person does not leave a widow, or needy widower, a survivor’s pension shall be payable for life to a dependent father, if he be alive, and if he be not alive, to a dependent mother, if she be alive, at a rate equal to one-fifth of the rate of the total disablement pension | (2-A) In case the deceased person does not leave a dependent, a survivor’s pension shall be payable for life to a dependent father if he be alive, and if he be not alive, to a dependent mother, if she be alive and if she be not alive, to dependent brothers and sisters in equal shares, at a rate equal to one half of the rate of total disablement pension | (i) on attaining the age of nineteen years, in case of a female child; and (ii) Twenty-one years, in case of a male child: Provided that such as limit shall not apply to dependent un married daughters;" }

def pessoPostTermCareP21Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 43, Section 44(1)(a), (2)"
    pdfFile := pessoPdf
    pdfPage := 21
    verbatim := "entitled to a death grant equal to the daily rate of the injury benefit or of the total disablement pension, as the case may be, multiplied by thirty, but in no case less than one thousand and five hundred rupees. | (a) no conditions as regards payment of contributions shall apply; | disablement pension for loss of earning capacity not less than fifty per centum of a survivor’s pension shall be entitled to medical care for so long as the injury benefit, disablement pension or survivor’s pension, as the case may be, continues, and, in the case of a disablement pension being received by the secured person, for six months after the termination of the pension." }

/-- Uncapped **s. 42(1) spouse-and-dependent-child aggregate** survivor's pension numerator in
fifths of the total disablement pension: `3/5` for widow(s)/needy widower (split equally among
multiple widows), `1/5` per non-orphan dependent child, `2/5` per full-orphan dependent child.
Separate statutory fallback benefits outside this spouse/child sum:
* `s. 42(2)`: where no widow or needy widower survives, dependent father (or failing him, dependent
  mother) receives `1/5` (`pessoFallbackParentNoSpouseFifths`) for life;
* `s. 42(2-A)`: where no s. 42(1) dependent survives, dependent father (or failing him, dependent
  mother, or failing her, dependent brothers and sisters in equal shares) receives `1/2` (`50%`,
  `pessoFallbackNoDependentPct`). -/
def pessoSurvivorRawFifths (hasWidowOrWidower : Bool) (nonOrphanChildren fullOrphanChildren : Nat) : Nat :=
  (if hasWidowOrWidower then 3 else 0) + nonOrphanChildren + 2 * fullOrphanChildren

/-- Capped **s. 42(1) spouse-and-dependent-child aggregate** in fifths (`≤ 5/5 = 100%`): when
`pessoSurvivorRawFifths` exceeds `5`, s. 42(1) second proviso requires each survivor's individual
pension to be **reduced proportionately** so the combined total does not exceed `100%` of the
total disablement pension. -/
def pessoSurvivorCappedFifths (hasWidowOrWidower : Bool)
    (nonOrphanChildren fullOrphanChildren : Nat) : Nat :=
  min (pessoSurvivorRawFifths hasWidowOrWidower nonOrphanChildren fullOrphanChildren) 5

def pessoFallbackParentNoSpouseFifths : Nat := 1
def pessoFallbackNoDependentPct : Nat := 50

/-- Statutory age cutoffs for survivor's pension child termination under s. 42(3)(c): `19` for a
female child (waived by the 1994 proviso for dependent unmarried daughters) and `21` for a male
child. -/
def pessoSurvivorFemaleChildCutoffAge : Nat := 19
def pessoSurvivorMaleChildCutoffAge : Nat := 21

/-- Survivor child pension eligibility under ss. 2(6), 42(1)(b), and 42(3)(c): survivor pensions
are payable ONLY to a **dependent child** (`actuallyDependent && unmarried` under s. 2(6) read
with s. 42(1)). For a male dependent unmarried child, pension terminates at age 21 (`ageYears < 21`);
for a female dependent unmarried child, the Act XI of 1994 proviso to s. 42(3)(c) disapplies the
19-year age limit without waiving actual dependency or unmarried status. -/
def pessoSurvivorChildEligible (actuallyDependent unmarried isFemale : Bool) (ageYears : Nat) : Bool :=
  actuallyDependent && unmarried &&
    (if isFemale then
       unmarried || decide (ageYears < pessoSurvivorFemaleChildCutoffAge)
     else
       decide (ageYears < pessoSurvivorMaleChildCutoffAge))

def pessoDisablementMedicalCareMinLossPct : Nat := 50
def pessoDisablementPostTermCareMonths : Nat := 6

def pessoBenefitWageCapP23Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 51(2), Section 54-A"
    pdfFile := pessoPdf
    pdfPage := 23
    verbatim := "(2) No person shall be entitled to sickness benefit or maternity benefit or injury benefit for any day for which he receives wages. | so much of wages of a secured person’s as are in excess of two hundred rupees per day or five thousand rupees per month shall not be accounted for the purpose of determining the rate of benefits provided under sections 35, 36, 37, 39, 40, 41, 42 and 43." }

/-- Benefit-reckonable wage ceiling (s. 54-A): Rs. 200/day or Rs. 5,000/month.
Unlike s. 20(1) (which Finance Act I of 2008 raised to Rs. 400/day), s. 54-A remained at
Rs. 200/day in the PDF. -/
def pessoBenefitDailyWageCap : Nat := 200
def pessoBenefitMonthlyWageCap : Nat := 5000

def pessoCourtJudgeP25Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 60(3)"
    pdfFile := pessoPdf
    pdfPage := 25
    verbatim := "(3) A person shall not be appointed as a Judge of a Social Security Court unless he (a) for a period of not less than three years held a judicial office; or (b) for a period, or for periods aggregating, not less than seven years, been an advocate or pleader of the High Court." }

def pessoContemptAndAppealP26Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 62(5), Section 64(2)–(4)"
    pdfFile := pessoPdf
    pdfPage := 26
    verbatim := "forthwith try such person for such contempt and sentence him to a fine not exceeding fifty rupees. | (2) An appeal shall lie to the High Court from an order of a Social Security Court if it involves a substantial question of law. (3) The period of limitation for an appeal under this section shall be thirty days. (4) The provisions of sections 5 and 12 of the Limitation Act, 1908 (IX of 1908) shall, apply to appeals under this section." }

def pessoOffencesAndSpecialTaxP27Text : StatutoryText :=
  { act := "Provincial Employees' Social Security Ordinance, 1965 (W.P. Ord. X of 1965)"
    citation := "Section 66(1), Section 67(3), Section 70(1)–(2)"
    pdfFile := pessoPdf
    pdfPage := 27
    verbatim := "be punished with imprisonment which may extend to three months, or with fine not exceeding one thousand rupees, or with both. | (3) No Court shall take cognizance of any offence under this Ordinance except on a complaint made in writing within six months of the date on which the offence was discovered. | a special tax, to be paid to the Institution, at such rate, not exceeding five per centum of the total wages paid by the employer | not taking into account so much of an employee’s wages as are in excess of one hundred and twenty rupees per day or three thousand rupees per month." }

/-- Social Security Court judge eligibility (s. 60(3): `≥ 3` years judicial office, OR `≥ 7` years
(or aggregating 7 years) as an **advocate or pleader of the High Court**), contempt fine ceiling
(Rs. 50, s. 62(5)), High Court appeal clock (`30` days, substantial question of law, Limitation
Act ss. 5 & 12 expressly applied, s. 64(2)–(4); note s. 59 fixes no statutory days for appeals to
the Social Security Court), s. 66(1) offence penalty, s. 67(3) 6-month cognizance bar, and s. 70
special tax (`≤ 5%` on up to Rs. 120/day or Rs. 3,000/month). -/
def pessoJudgeQualified (judicialYears hcAdvocateOrPleaderYears : Nat) : Bool :=
  decide (3 ≤ judicialYears) || decide (7 ≤ hcAdvocateOrPleaderYears)

def pessoContemptFineCap : Nat := 50
def pessoHighCourtAppealDays : Nat := 30
def pessoHighCourtLimitationActOverlay : Bool := true
def pessoSocialSecurityCourtAppealDays : Option Nat := none
def pessoCognizanceDiscoveryMonths : Nat := 6
def pessoSpecialTaxMaxPct : Nat := 5
def pessoSpecialTaxDailyCap : Nat := 120
def pessoSpecialTaxMonthlyCap : Nat := 3000

def pessoOffencePenalty : PenaltyBand :=
  { minImprisonMonths := 0, maxImprisonMonths := some 3
    minFineRupees := 0, maxFineRupees := some 1000, fineAllowed := true, conjunctive := false }

theorem pesso_governing_body_and_absence :
    pessoGoverningBodySeats = 13 ∧
    pessoGoverningBodyQuorum = 5 ∧
    pessoGoverningBodyTenureYears = 3 ∧
    pessoDisqualifiedByAnnualAbsence 0 0 = false ∧
    pessoDisqualifiedByAnnualAbsence 6 2 = false ∧
    pessoDisqualifiedByAnnualAbsence 6 3 = true ∧
    pessoDisqualifiedByAnnualAbsence 10 3 = false ∧
    pessoDisqualifiedByAnnualAbsence 10 4 = true := by
  decide +kernel

/-- The regular 6% employer contribution under s. 20(1) never exceeds Rs. 300/month (6% of the
Rs. 5,000 monthly wage cap) — strictly less than the Rs. 360/month Self-Assessment Scheme rate. -/
theorem pesso_monthly_contribution_bounded (wages : Nat) :
    pessoMaxMonthlyContribution wages ≤ 300 := by
  unfold pessoMaxMonthlyContribution pessoContribMonthlyWageCap pessoEmployerMaxRatePct
  have h1 : min wages 5000 ≤ 5000 := z_min_le_right wages 5000
  have h2 : min wages 5000 * 6 ≤ 5000 * 6 := Nat.mul_le_mul_right 6 h1
  exact z_div_le_div_right 100 h2

theorem pesso_contribution_and_benefit_divergences :
    pessoMaxMonthlyContribution 5000 = 300 ∧
    pessoMaxMonthlyContribution 10000 = 300 ∧
    pessoMaxDailyContribution 400 = 24 ∧
    pessoMaxMonthlyContribution 10000 < pessoSasEmployerMonthly ∧
    pessoSasEmployerContributionMonthly true true = some 360 ∧
    pessoSasEmployerContributionMonthly true false = none ∧
    pessoSasEmployerContributionMonthly false true = none ∧
    pessoContribDailyWageCap = 2 * pessoBenefitDailyWageCap ∧
    pessoEmployeeEntryWageCapMonthly = 2 * pessoContribMonthlyWageCap ∧
    pessoMeetsWageEligibility 10000 false = true ∧
    pessoMeetsWageEligibility 10001 false = false ∧
    pessoMeetsWageEligibility 50000 true = true := by
  decide +kernel

/-- Every death grant under ss. 37(1) and 43 satisfies the statutory Rs. 1,500 floor, equals
Rs. 1,500 whenever `r ≤ 50`, and equals `30 * r` whenever `50 ≤ r` (exact crossover at
Rs. 50/day). -/
theorem pesso_death_grant_floor (r : Nat) :
    1500 ≤ pessoDeathGrant r ∧
    (r ≤ 50 → pessoDeathGrant r = 1500) ∧
    (50 ≤ r → pessoDeathGrant r = 30 * r) := by
  refine ⟨z_le_max_right (30 * r) 1500, ?_, ?_⟩
  · intro hle
    unfold pessoDeathGrant
    rw [Nat.max_def]
    have hmul : 30 * r ≤ 1500 := Nat.mul_le_mul_left 30 hle
    rw [if_pos hmul]
  · intro hge
    unfold pessoDeathGrant
    rw [Nat.max_def]
    have hmul : 1500 ≤ 30 * r := Nat.mul_le_mul_left 30 hge
    by_cases hle : 30 * r ≤ 1500
    · rw [if_pos hle]
      exact (Nat.le_antisymm hle hmul).symm
    · rw [if_neg hle]

/-- Deemed budget approval under s. 31(4) occurs no earlier than both 30 days after submission
and the commencement of the financial year. -/
theorem pesso_budget_deemed_approval_ge_both (submitDay fyStartDay : Nat) :
    submitDay + 30 ≤ pessoBudgetDeemedApprovalDay submitDay fyStartDay ∧
    fyStartDay ≤ pessoBudgetDeemedApprovalDay submitDay fyStartDay :=
  ⟨z_le_max_left (submitDay + 30) fyStartDay, z_le_max_right (submitDay + 30) fyStartDay⟩

/-- Aggregate **s. 42(1) spouse-and-dependent-child** survivor's pensions under s. 42(1) second
proviso never exceed 5/5 (`100%`) of the total disablement pension regardless of family size
(individual shares being proportionately reduced when the uncapped total exceeds 5/5; separate
parental/sibling fallback pensions under s. 42(2) and (2-A) apply when spouse/dependents are
absent). -/
theorem pesso_survivor_capped_at_five (hasWidow : Bool) (nonOrphan fullOrphan : Nat) :
    pessoSurvivorCappedFifths hasWidow nonOrphan fullOrphan ≤ 5 :=
  z_min_le_right _ 5

theorem pesso_benefits_and_survivors :
    pessoDeathGrant 49 = 1500 ∧
    pessoDeathGrant 50 = 1500 ∧
    pessoDeathGrant 51 = 1530 ∧
    pessoSicknessPayableDays false 0 10 none = 8 ∧
    pessoSicknessPayableDays false 0 10 (some 15) = 10 ∧
    pessoSicknessPayableDays false 0 10 (some 16) = 8 ∧
    pessoSicknessPayableDays false 115 20 (some 5) = 6 ∧
    pessoSicknessPayableDays true 0 365 (some 1) = 365 ∧
    pessoMaternitySplitValid 6 6 = true ∧
    pessoMaternitySplitValid 4 8 = true ∧
    pessoMaternitySplitValid 7 5 = false ∧
    pessoMaternitySplitValid 0 0 = false ∧
    pessoMaternitySplitValid 5 5 = false ∧
    pessoSurvivorCappedFifths true 2 0 = 5 ∧
    pessoSurvivorCappedFifths true 3 0 = 5 ∧
    pessoSurvivorCappedFifths false 0 3 = 5 ∧
    pessoSurvivorCappedFifths false 0 2 = 4 ∧
    pessoSurvivorChildEligible true true true 25 = true ∧
    pessoSurvivorChildEligible false true true 15 = false ∧
    pessoSurvivorChildEligible true false true 15 = false ∧
    pessoSurvivorChildEligible true true false 20 = true ∧
    pessoSurvivorChildEligible true true false 21 = false ∧
    pessoSurvivorChildEligible false true false 10 = false ∧
    pessoPostDeathDependentCareMonths false false true 12 = 12 ∧
    pessoPostDeathDependentCareMonths false false true 11 = 0 ∧
    pessoPostDeathDependentCareMonths false true true 6 = 6 ∧
    pessoPostDeathDependentCareMonths true false true 24 = 0 ∧
    pessoPostDeathDependentCareMonths false false false 24 = 0 ∧
    pessoJudgeQualified 3 0 = true ∧
    pessoJudgeQualified 2 6 = false ∧
    pessoJudgeQualified 0 7 = true ∧
    sentenceWithinBand pessoOffencePenalty 0 0 = false ∧
    sentenceWithinBand pessoOffencePenalty 3 1000 = true ∧
    sentenceWithinBand pessoOffencePenalty 4 0 = false := by
  decide +kernel

/-! ## 3. West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)

Territorial & exemption scope note: Originally W.P. Ord. VIII of 1969, adapted by P.O. No. 4 of
1975 to extend to the whole of Pakistan (s. 1(2)) and amended federally by Finance Act, 2006
(III of 2006), while s. 2(m) defines `Government` as `Provincial Government`. Application is
subject to s. 1(3)–(4) Gazette extension/exclusion, s. 4 Government exemptions, and s. 5(1)–(2)
statutory exemptions (e.g. Government/Railway offices, non-profit bodies, pharmacies, hotels/clubs,
cinemas). Section 18 excludes employees employed in commercial establishments **as defined** in
clause (b) of section 2 of the West Pakistan Industrial and Commercial Employment (Standing
Orders) Ordinance, 1968 from ss. 14–17. -/

def shopsAgeAdultChildP3Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 2(a), (c)"
    pdfFile := shopsPdf
    pdfPage := 3
    verbatim := "(a) “adult” means a person who has completed his seventeenth year of age; | (c) “child” means a person who has not completed his twelfth year of age;" }

def shopsWorkingHoursDefP5Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 2(n)"
    pdfFile := shopsPdf
    pdfPage := 5
    verbatim := "(n) “hours of work” or “working hours” with reference to an establishment means the time during which the employees in the establishment are at the disposal of the employer, exclusive of any interval allowed for rest and meals;" }

def shopsAgeYoungP6Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 2(v), (y)"
    pdfFile := shopsPdf
    pdfPage := 6
    verbatim := "(v) “temporary employee” means an employee who has been engaged for work which is of an essentially temporary nature likely to be finished within a period not exceeding nine months; | (y) “young person” means a person who is not a child and has not completed his seventeenth year of age." }

def shopsChildProhibitionP12Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 20"
    pdfFile := shopsPdf
    pdfPage := 12
    verbatim := "20. Prohibition of employment of children.__ No child shall be required or allowed to work in any establishment." }

def shopsChildAgeLimit : Nat := 12
def shopsAdultAgeThreshold : Nat := 17

inductive ShopsAgeBand where
  | child        -- age < 12 (employment prohibited by s. 20)
  | youngPerson  -- 12 ≤ age < 17
  | adult        -- 17 ≤ age
  deriving Repr, DecidableEq

/-- Exact three-way age partition under s. 2(a), (c), (y). -/
def shopsAgeBand (ageYears : Nat) : ShopsAgeBand :=
  if ageYears < shopsChildAgeLimit then .child
  else if ageYears < shopsAdultAgeThreshold then .youngPerson
  else .adult

def shopsEmploymentAllowedByAge (ageYears : Nat) : Bool :=
  shopsAgeBand ageYears != .child

theorem shops_age_partition_clean (age : Nat) :
    shopsEmploymentAllowedByAge age = decide (shopsChildAgeLimit ≤ age) := by
  unfold shopsEmploymentAllowedByAge shopsAgeBand shopsChildAgeLimit shopsAdultAgeThreshold
  by_cases h12 : age < 12
  · rw [if_pos h12, decide_eq_false (Nat.not_le_of_gt h12)]; rfl
  · rw [if_neg h12, decide_eq_true (Nat.le_of_not_lt h12)]
    by_cases h17 : age < 17
    · rw [if_pos h17]; rfl
    · rw [if_neg h17]; rfl

def shopsWeeklyHolidayP7Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 6(1)–(2)"
    pdfFile := shopsPdf
    pdfPage := 7
    verbatim := "(1) Except as otherwise provided in this Ordinance every person employed in any establishment shall, in addition to the leave and holidays as may be admissible to him under section 14, 15 and 16 be allowed as holiday, one day in each week. (2) No deduction on account of any holiday allowed under sub-section (1) shall be made from the wages of any employee of any establishment." }

def shopsOpeningAndHoursP8Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 6(5), Section 7(1), (3)–(4), Section 8(1)"
    pdfFile := shopsPdf
    pdfPage := 8
    verbatim := "(a) in the case of an establishment existing at the time this Ordinance comes into force, within two months thereof; | 7. (1) No establishment shall on any day remain open after 8:00 p. m: Provided that any customer who was being or was waiting in the establishment to be served at such hour, may be served during the period of thirty minutes immediately following such hour: | (3) No employee shall be required or permitted to work continuously in any establishment for more than six hours in the case of an adult and for more than three and half hours in the case of a young person, unless he has been allowed an interval for rest or meal of not less than one hour. (4) Except with the permission of Government, no woman or young person shall be employed in any establishment otherwise than between the hours of 9:00 a.m. to 7:00 p.m. | no adult employee shall be required or permitted to work in any establishment in excess of nine hours a day and forty-eight hours a week, and no young person in excess of seven hours a day and forty-two hours a week:" }

def shopsOvertimeSpreadWagesP9Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 8 proviso, Section 9, Section 10, Section 11(2)–(3), (5), Section 12(2)"
    pdfFile := shopsPdf
    pdfPage := 9
    verbatim := "but so that the total number of hours so worked by an adult does not exceed six hundred and twenty four hours and by a young person four hundred and sixty-eight hours in any one year. | the wages payable to such employee in respect of such over-time work shall be calculated at double the ordinary rate of wages payable to him: Provided that no overtime shall be payable to the contract worker employed on piece rate basis. | it shall not spread-over more than twelve hours in the case of adult and nine hours in the case of young person: Provided that the total period of work so worked out, in case of an adult worker, shall not exceed sixty hour and by a young person fifty-four hours in a weak. | (2) No wage period, so fixed, shall exceed one month. (3) The wages of every employee in any establishment shall be paid on a working day before the expiry of the seventh day of the last day of the wage period in respect of which the wages are payable. | before the expiry of the second working day after the day on which his employment is terminated. | may within four months from the day on which such payment was to be made, apply to the Authority | Provided that an application may be admitted after the said period of four months but not later than six months, if the applicant satisfies the Authority that he had sufficient cause" }

/-- Weekly holiday (`1` day/week, s. 6(1)), closed-day intimation (`2` months, s. 6(5)),
default closing time (`8:00 p.m. = 1200 min`, subject to Provincial Government Gazette variation
under s. 7(1) second proviso and s. 5(2) exemptions) + `30`-minute waiting-customer grace
(`1230 min`, s. 7(1)), continuous work limits (`360 min = 6h` adult, `210 min = 3.5h` young
person) before `≥ 60 min` rest interval (s. 7(3)), and women/young-person shift gate (s. 7(4)). -/
def shopsWeeklyHolidayDays : Nat := 1
def shopsClosedDayIntimationMonths : Nat := 2
def shopsClosingMinute : Nat := 20 * 60
def shopsWaitingGraceMinutes : Nat := 30
def shopsRestIntervalMinMinutes : Nat := 60

def shopsMaxContinuousWorkMinutes (isAdult : Bool) : Nat := if isAdult then 360 else 210

/-- Women and young-person shift gate under s. 7(4) for a **non-exempt establishment** (i.e. one
to which the Ordinance applies under s. 1(3)–(4) and which is not exempted under s. 4 or
s. 5(1)–(2)): requires a valid chronological interval (`startMin ≤ endMin`) AND either Government
permission or a shift within 9:00 a.m. (`540`) to 7:00 p.m. (`1140`) Pakistan Standard Time. -/
def shopsWomanOrYoungShiftAllowed (startMin endMin : Nat) (govtPermission : Bool) : Bool :=
  decide (startMin ≤ endMin) &&
    (govtPermission || (decide (9 * 60 ≤ startMin) && decide (endMin ≤ 19 * 60)))

/-- Normal daily/weekly working-hour caps (s. 8 — exclusive of rest/meal intervals per s. 2(n)),
Finance Act 2006 annual overtime caps (`624h` adult / `468h` young person under s. 8 proviso,
permitted only during stock-taking, making up of accounts, settlement, or other prescribed
business operations/periods), overtime wage rate (s. 9: `2×` ordinary rate, or `0` for piece-rate
contract workers), daily spread-over caps (`12h`/`9h` inclusive of rest/meal intervals, s. 10),
and **weekly spread-over caps** (`60h`/`54h` inclusive of rest/meal intervals under s. 10 proviso —
NOT `48 + 12` actual working hours, because s. 2(n) excludes rest intervals from working hours). -/
def shopsNormalDailyHours (isAdult : Bool) : Nat := if isAdult then 9 else 7
def shopsNormalWeeklyHours (isAdult : Bool) : Nat := if isAdult then 48 else 42
def shopsAnnualOvertimeCapHours (isAdult : Bool) : Nat := if isAdult then 624 else 468
def shopsSpreadOverDailyHours (isAdult : Bool) : Nat := if isAdult then 12 else 9
def shopsWeeklySpreadOverCapHours (isAdult : Bool) : Nat := if isAdult then 60 else 54

/-- Statutory overtime wage rate under s. 9 for overtime work under s. 8 proviso: double (`2×`) the
ordinary wage rate for eligible employees, and `0` (`"no overtime shall be payable"`) for a
contract worker employed on a piece-rate basis. -/
def shopsOvertimeWageRate (ordinaryRate : Nat) (pieceRateContractWorker : Bool) : Nat :=
  if pieceRateContractWorker then 0 else 2 * ordinaryRate

def shopsWageClaimsP10Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 12(3)–(4), (6)"
    pdfFile := shopsPdf
    pdfPage := 10
    verbatim := "direct that payment be made to the applicant of delayed wages together with the payment of such penalty, not exceeding fifty rupees, as the Authority may fix: | direct that a penalty not exceeding fifty rupees be paid to the employer or other person responsible for the payment of wages by the person presenting the application. | (6) An appeal against a direction made by the Authority under sub-section (3) or sub-section (4) may be preferred to the District Court within thirty days of the date on which the direction was made__ (a) by the employer or other person responsible for the payment of wages under section 11 if the total sum directed to be paid by way of wages and penalty exceeds one hundred rupees; or (b) by an employee, if the total amount of wages claimed to have been withheld from him or from the unpaid group to which he belonged, exceeds fifty rupees; or (c) by any person directed to pay a penalty under sub-section (4)." }

/-- Wage-payment and claim clocks (ss. 11–12): wage period `≤ 1` month, pay before expiry of
`7th` day (or `2nd` working day on employer termination), Authority claim within `4` months
(`≤ 6` months with sufficient cause), delayed/vexatious penalty cap Rs. 50, District Court
appeal within `30` days (employer threshold `> Rs. 100` wages + penalty, s. 12(6)(a); employee
threshold `> Rs. 50` withheld from employee or unpaid group, s. 12(6)(b); OR any person directed
to pay a s. 12(4) vexatious-claim penalty regardless of amount, s. 12(6)(c)). -/
def shopsMaxWagePeriodMonths : Nat := 1
def shopsWagePayDeadlineDay : Nat := 7
def shopsTerminationPayWorkingDays : Nat := 2
def shopsWageClaimBaseMonths : Nat := 4
def shopsWageClaimMaxMonths : Nat := 6
def shopsDelayedWagePenaltyCap : Nat := 50
def shopsVexatiousClaimPenaltyCap : Nat := 50
def shopsDistrictCourtAppealDays : Nat := 30

def shopsEmployerAppealEligible (totalDirectedRupees : Nat) : Bool :=
  decide (100 < totalDirectedRupees)

/-- Employee / applicant District Court appeal eligibility under s. 12(6)(b)–(c): eligible if
EITHER the total wages claimed to have been withheld from the employee (or from the unpaid group
to which the employee belonged, clause (b)) exceeds Rs. 50, OR the person was directed to pay a
vexatious/malicious-claim penalty under s. 12(4) (`directedToPayS12Sub4Penalty`, clause (c),
appealable regardless of the Rs. 50 wage threshold). -/
def shopsEmployeeAppealEligible (withheldClaimedOrGroupRupees : Nat)
    (directedToPayS12Sub4Penalty : Bool) : Bool :=
  decide (50 < withheldClaimedOrGroupRupees) || directedToPayS12Sub4Penalty

def shopsLeaveAndHolidaysP11Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 14(1)–(2)(a), Section 15(1)–(2), Section 16"
    pdfFile := shopsPdf
    pdfPage := 11
    verbatim := "(1) Every employee shall be allowed leave with full wages for a period of fourteen days after continuous employment in an establishment, whether in the same or different capacities, for a period of twelve months. | provided that when the total leave due to an employee under this section amounts to thirty days, no further accumulation of or addition to such leave will be permissible; | (1) Every employee shall be entitled to casual leave with full wages for ten days in a calendar year. Such leave shall not ordinarily be granted for more than three days at a time and shall not be accumulated. (2) Every employee shall be entitled to sick leave with full wages for a total period of eight days in every year. Such leave, if not availed of by any employee during a calendar year, may be carried forward, but the total accumulation of such leave shall not exceed sixteen days at any one time. | 16. Festival holidays.__ Every employee shall be allowed ten days festival holidays with full wages in a year." }

def shopsLeaveAdvanceAndTerminationP12Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 17(1)–(2), Section 18, Section 19(1)–(2), Section 24(1)–(2)"
    pdfFile := shopsPdf
    pdfPage := 12
    verbatim := "during the three months preceding the leave or holidays, was being earned by the employee. (2) An employee, who has been allowed leave under section 14 for any period not less than four days in the case of an adult and five days in the case of a young person, shall before the leave begins, be paid his wages for the period of the leave allowed. | The provisions of sections 14, 15, 16 and 17 shall not apply in relation to employees employed in commercial establishments as defined in clause (b) of section 2 of the West Pakistan Industrial and Commercial Employment (Standing Orders) Ordinance, 1968 | (1) For terminating employment of a permanent employee, one month’s notice in writing shall be given either by the employer or by the employee and in lieu of notice, one month’s wages calculated on the basis of average of wages earned during the preceding three months shall be paid. (2) No temporary employee, whether monthly rated, weekly rated or daily rated, and no apprentice shall be entitled to any notice or pay in lieu thereof | (1) Every establishment, other than a one man shop, as hereinafter defined, and factories employing clerical staff within the factory premises, shall be registered with the Deputy Chief Inspector for the area within which such establishment is situated. | Rs. 2.00 in the case of an establishment employing 1 to 5 workers. Rs. 3.00 in the case of an establishment employing 6 to 10 workers. Rs. 5.00 in the case of an establishment employing 11 to 20 workers." }

/-- Leave & holiday entitlements (ss. 14–17, inapplicable under s. 18 to employees in commercial
establishments *as defined* in s. 2(b) of the Standing Orders Ordinance, 1968): `14` annual
(accrual cap `30`), `10` casual (**ordinarily** `≤ 3` at a time — not a categorical bar on
exceptional 4-day grants, s. 15(1) — non-cumulative), `8` sick (accrual cap `16`), `10` festival
holidays; advance pay before annual leave of `≥ 4` days (adult) / `≥ 5` days (young person). -/
def shopsAnnualLeaveDays : Nat := 14
def shopsAnnualLeaveServiceMonths : Nat := 12
def shopsAnnualLeaveAccumCap : Nat := 30
def shopsCasualLeaveDays : Nat := 10
def shopsCasualLeaveOrdinaryMaxSpellDays : Nat := 3
def shopsSickLeaveDays : Nat := 8
def shopsSickLeaveAccumCap : Nat := 16
def shopsFestivalHolidayDays : Nat := 10
def shopsLeaveWageAverageMonths : Nat := 3

def shopsAdvanceLeavePayTrigger (isAdult : Bool) (leaveDays : Nat) : Bool :=
  decide ((if isAdult then 4 else 5) ≤ leaveDays)

def shopsAnnualLeaveBalanceAfterYear (carriedDays : Nat) : Nat :=
  min (carriedDays + shopsAnnualLeaveDays) shopsAnnualLeaveAccumCap

def shopsSickLeaveBalanceAfterYear (carriedDays : Nat) : Nat :=
  min (carriedDays + shopsSickLeaveDays) shopsSickLeaveAccumCap

def shopsTerminationNoticeMonths (isPermanent : Bool) : Nat := if isPermanent then 1 else 0

def shopsRegistrationP13Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 24(2)–(3), (5)"
    pdfFile := shopsPdf
    pdfPage := 13
    verbatim := "Rs. 10.00 in the case of an establishment employing more than 20 workers. Explanation.__ For the purposes of this section, “one man shop” means a shop run by an employer or by any member of his family without engaging an employee. (3) An application for registration of an establishment shall be made- (a) in the case of an establishment existing at the time this Ordinance comes into force, within three months thereof; and (b) in the case of an establishment set up after the coming into force of this Ordinance or to which the provisions of this Ordinance are subsequently applied, within two months of the setting up of the establishment | (5) The registration certificate shall be prominently displayed by the employer at the establishment and shall be renewed after every two years on depositing fee as prescribed in sub-section (2)." }

/-- Whether an establishment must register under s. 24(1): exempts BOTH one-man shops (`workers = 0`)
AND factories employing clerical staff within the factory premises (`isFactoryClericalWithinPremises`). -/
def shopsRegistrationRequired (workers : Nat) (isFactoryClericalWithinPremises : Bool) : Bool :=
  decide (0 < workers) && !isFactoryClericalWithinPremises

/-- Establishment registration fee schedule in whole rupees (s. 24(1)–(2)) for establishments
required to register: `0` for a one-man shop (`0` employees; note factories employing clerical
staff within factory premises are likewise exempt under s. 24(1)), Rs. 2 (1–5), Rs. 3 (6–10),
Rs. 5 (11–20), Rs. 10 (> 20); renewed every 2 years. -/
def shopsRegistrationFeeRupees (workers : Nat) : Nat :=
  if workers = 0 then 0
  else if workers ≤ 5 then 2
  else if workers ≤ 10 then 3
  else if workers ≤ 20 then 5
  else 10

def shopsRegistrationExistingMonths : Nat := 3
def shopsRegistrationNewMonths : Nat := 2
def shopsRegistrationRenewalYears : Nat := 2

def shopsPenaltiesP14Text : StatutoryText :=
  { act := "West Pakistan Shops and Establishments Ordinance, 1969 (W.P. Ord. VIII of 1969)"
    citation := "Section 27(1)–(3), Section 29, Section 32(2)"
    pdfFile := shopsPdf
    pdfPage := 14
    verbatim := "he shall, on conviction, be punished with fine which shall not be less than fifty rupees and which may extend to two hundred rupees. (2) Whoever contravenes any of the provisions of section 6, 7, 19 or 20 shall, on conviction, be punishable with fine which for the first offence may extend to rupees two hundred and fifty, and for a second or subsequent offence with fine which may extend to rupees five hundred or with simple imprisonment which may extend to three months, or with both. (3) Whoever contravenes any other provisions of this Ordinance shall, on conviction, be punishable with fine which for the first offence may extend to rupees one hundred and fifty, and for a second or any subsequent offence, to rupees two hundred and fifty or with simple imprisonment which may extend to three months, or with both. | No Court shall take cognizance of any offence punishable under this Ordinance or any rule made thereunder unless complaint thereof is made within three months from the date on which the alleged commission of the offence comes to the knowledge of an Inspector. | punishable with fine which may extend to fifty rupees, and where the breach is a continuing one, with a further fine which may extend to ten rupees for every day, after the first, during which the breach continues." }

inductive ShopsOffenceClass where
  | falseRegisterOrStatement       -- s. 27(1): fine Rs. 50–200 (no imprisonment)
  | hoursHolidayTerminationChild   -- s. 27(2): ss. 6, 7, 19, 20
  | otherProvision                 -- s. 27(3): residuary
  deriving Repr, DecidableEq

def shopsPenalty (cls : ShopsOffenceClass) (subsequent : Bool) : PenaltyBand :=
  match cls, subsequent with
  | .falseRegisterOrStatement, _ =>
    { minImprisonMonths := 0, maxImprisonMonths := none
      minFineRupees := 50, maxFineRupees := some 200, fineAllowed := true, conjunctive := false }
  | .hoursHolidayTerminationChild, false =>
    { minImprisonMonths := 0, maxImprisonMonths := none
      minFineRupees := 0, maxFineRupees := some 250, fineAllowed := true, conjunctive := false }
  | .hoursHolidayTerminationChild, true =>
    { minImprisonMonths := 0, maxImprisonMonths := some 3
      minFineRupees := 0, maxFineRupees := some 500, fineAllowed := true, conjunctive := false }
  | .otherProvision, false =>
    { minImprisonMonths := 0, maxImprisonMonths := none
      minFineRupees := 0, maxFineRupees := some 150, fineAllowed := true, conjunctive := false }
  | .otherProvision, true =>
    { minImprisonMonths := 0, maxImprisonMonths := some 3
      minFineRupees := 0, maxFineRupees := some 250, fineAllowed := true, conjunctive := false }

def shopsProsecutionCognizanceMonths : Nat := 3

/-- Maximum fine under s. 32(2) for a rule breach lasting `totalDays` days (base Rs. 50 + Rs. 10
for every day after the first). -/
def shopsRuleBreachFineCap (totalDays : Nat) : Nat :=
  if totalDays = 0 then 0 else continuingCap 50 10 (totalDays - 1)

/-- Finance Act 2006 statutory caps, overtime exclusion, and leave totals:
* Numerically, `shopsAnnualOvertimeCapHours true = 624 = 52 * 12` (matching `52 * (60 - 48)`)
  and `shopsAnnualOvertimeCapHours false = 468 = 52 * 9 < 52 * (54 - 42)`. Legally, however,
  `60h`/`54h` under s. 10 proviso are **weekly spread-over caps inclusive of s. 7(3) rest/meal
  intervals** (whereas s. 2(n) excludes rest intervals from s. 8's `48h`/`42h` normal working
  hours, and s. 8 proviso limits overtime to specified operations/periods), so `60 - 48` is NOT
  `12` hours of pure working overtime.
* Under s. 9 proviso, statutory overtime pay is `2×` ordinary rate for eligible employees and `0`
  (`"no overtime shall be payable"`) for piece-rate contract workers. -/
theorem shops_hours_overtime_and_leave_structure :
    52 * (shopsWeeklySpreadOverCapHours true - shopsNormalWeeklyHours true) =
      shopsAnnualOvertimeCapHours true ∧
    shopsAnnualOvertimeCapHours false = 52 * 9 ∧
    shopsAnnualOvertimeCapHours false <
      52 * (shopsWeeklySpreadOverCapHours false - shopsNormalWeeklyHours false) ∧
    shopsOvertimeWageRate 100 false = 200 ∧
    shopsOvertimeWageRate 100 true = 0 ∧
    shopsAnnualLeaveDays + shopsCasualLeaveDays + shopsSickLeaveDays + shopsFestivalHolidayDays = 42 ∧
    shopsAnnualLeaveBalanceAfterYear 20 = 30 ∧
    shopsSickLeaveBalanceAfterYear 10 = 16 ∧
    shopsTerminationNoticeMonths true = 1 ∧
    shopsTerminationNoticeMonths false = 0 := by
  decide +kernel

/-- Under s. 9 proviso, no statutory overtime is payable to a piece-rate contract worker. -/
theorem shops_piece_rate_no_overtime (ordinaryRate : Nat) :
    shopsOvertimeWageRate ordinaryRate true = 0 := rfl

/-- Annual and sick leave balances never exceed their statutory accumulation ceilings (30 and 16
days under ss. 14(2)(a) and 15(2)), and registration fees under s. 24(2) are monotone in worker count. -/
theorem shops_leave_caps_and_fee_mono :
    (∀ c, shopsAnnualLeaveBalanceAfterYear c ≤ 30) ∧
    (∀ c, shopsSickLeaveBalanceAfterYear c ≤ 16) ∧
    (∀ w₁ w₂, w₁ ≤ w₂ → shopsRegistrationFeeRupees w₁ ≤ shopsRegistrationFeeRupees w₂) := by
  refine ⟨fun c => z_min_le_right _ 30, fun c => z_min_le_right _ 16, ?_⟩
  intro w₁ w₂ h
  unfold shopsRegistrationFeeRupees
  by_cases h10 : w₁ = 0
  · rw [if_pos h10]; exact Nat.zero_le _
  · rw [if_neg h10]
    have hw2nz : w₂ ≠ 0 := by
      intro h0; rw [h0] at h; exact h10 (Nat.eq_zero_of_le_zero h)
    rw [if_neg hw2nz]
    by_cases h1_5 : w₁ ≤ 5
    · rw [if_pos h1_5]
      by_cases h2_5 : w₂ ≤ 5
      · rw [if_pos h2_5]; exact Nat.le_refl 2
      · rw [if_neg h2_5]
        by_cases h2_10 : w₂ ≤ 10
        · rw [if_pos h2_10]; decide
        · rw [if_neg h2_10]
          by_cases h2_20 : w₂ ≤ 20
          · rw [if_pos h2_20]; decide
          · rw [if_neg h2_20]; decide
    · rw [if_neg h1_5]
      have h2n5 : ¬ w₂ ≤ 5 := fun hle => h1_5 (Nat.le_trans h hle)
      rw [if_neg h2n5]
      by_cases h1_10 : w₁ ≤ 10
      · rw [if_pos h1_10]
        by_cases h2_10 : w₂ ≤ 10
        · rw [if_pos h2_10]; exact Nat.le_refl 3
        · rw [if_neg h2_10]
          by_cases h2_20 : w₂ ≤ 20
          · rw [if_pos h2_20]; decide
          · rw [if_neg h2_20]; decide
      · rw [if_neg h1_10]
        have h2n10 : ¬ w₂ ≤ 10 := fun hle => h1_10 (Nat.le_trans h hle)
        rw [if_neg h2n10]
        by_cases h1_20 : w₁ ≤ 20
        · rw [if_pos h1_20]
          by_cases h2_20 : w₂ ≤ 20
          · rw [if_pos h2_20]; exact Nat.le_refl 5
          · rw [if_neg h2_20]; decide
        · rw [if_neg h1_20]
          have h2n20 : ¬ w₂ ≤ 20 := fun hle => h1_20 (Nat.le_trans h hle)
          rw [if_neg h2n20]; exact Nat.le_refl 10

theorem shops_claims_registration_and_penalties :
    shopsWomanOrYoungShiftAllowed 540 1140 false = true ∧
    shopsWomanOrYoungShiftAllowed 539 1140 false = false ∧
    shopsWomanOrYoungShiftAllowed 540 1141 false = false ∧
    shopsWomanOrYoungShiftAllowed 0 1440 true = true ∧
    shopsWomanOrYoungShiftAllowed 1000 500 true = false ∧
    shopsEmployerAppealEligible 100 = false ∧
    shopsEmployerAppealEligible 101 = true ∧
    shopsEmployeeAppealEligible 50 false = false ∧
    shopsEmployeeAppealEligible 51 false = true ∧
    shopsEmployeeAppealEligible 0 true = true ∧
    shopsEmployeeAppealEligible 50 true = true ∧
    shopsRegistrationRequired 0 false = false ∧
    shopsRegistrationRequired 10 true = false ∧
    shopsRegistrationRequired 10 false = true ∧
    shopsRegistrationFeeRupees 0 = 0 ∧
    shopsRegistrationFeeRupees 5 = 2 ∧
    shopsRegistrationFeeRupees 6 = 3 ∧
    shopsRegistrationFeeRupees 11 = 5 ∧
    shopsRegistrationFeeRupees 21 = 10 ∧
    sentenceWithinBand (shopsPenalty .falseRegisterOrStatement false) 0 0 = false ∧
    sentenceWithinBand (shopsPenalty .falseRegisterOrStatement false) 0 49 = false ∧
    sentenceWithinBand (shopsPenalty .falseRegisterOrStatement false) 0 50 = true ∧
    sentenceWithinBand (shopsPenalty .falseRegisterOrStatement false) 0 200 = true ∧
    sentenceWithinBand (shopsPenalty .falseRegisterOrStatement false) 1 100 = false ∧
    sentenceWithinBand (shopsPenalty .hoursHolidayTerminationChild false) 0 0 = false ∧
    sentenceWithinBand (shopsPenalty .hoursHolidayTerminationChild false) 1 0 = false ∧
    sentenceWithinBand (shopsPenalty .hoursHolidayTerminationChild true) 3 500 = true ∧
    shopsRuleBreachFineCap 1 = 50 ∧
    shopsRuleBreachFineCap 10 = 140 := by
  decide +kernel

/-! ## 4. Pharmacy Act, 1967 (Act No. XI of 1967)

Extends to the whole of Pakistan (s. 1(2)).
Note: s. 4(2) empowers the Federal Government to increase or decrease the 8 nominated members
under s. 4(1)(c), and s. 5(2) gives Provincial Governments the same power over the 5 nominees
under s. 5(1)(c); baseline seat counts below reflect the statutory text before any executive
variation. Note also that the Medical Tribunal Act, 2020 (ss. 6, 8) later conferred tribunal
jurisdiction over offences and appeals under this Act. -/

def pharmacyEstablishmentAndCentralP4Text : StatutoryText :=
  { act := "Pharmacy Act, 1967 (Act XI of 1967)"
    citation := "Section 3(1), Section 4(1)–(2)"
    pdfFile := pharmacyPdf
    pdfPage := 4
    verbatim := "(1) Within a period of one year from the commencement of this Act,- | (a) the Director-General of Health, Government of Pakistan, ex-officio, who shall, unless the Federal Government appoints any other officer to be the President, also be the President of the Council; (b) the officer, if any, appointed under clause (a) to be the President of the Council; | eight persons, to be nominated by the Federal Government, out of whom one from each Province shall be nominated in consultation with the Provincial Government concerned, one shall be a teacher of pharmaceutics and one a teacher of pharmaceutical chemistry; (d) one person from each Province, to be nominated by the Federal Government, so far as may be, in consultation with the Provincial Council concerned; (e) one person, to be nominated by the Federal Government in consultation with the Pakistan Pharmacists Association; and (f) the Drugs Controller, Government of Pakistan.”; and (2) The Federal Government may, by notification in the official Gazette, increase or decrease the number of persons to be nominated by it under clause (c) of sub-section (1)." }

def pharmacyProvincialAndTermP5Text : StatutoryText :=
  { act := "Pharmacy Act, 1967 (Act XI of 1967)"
    citation := "Section 5(1)–(2), Section 8(1), Section 9"
    pdfFile := pharmacyPdf
    pdfPage := 5
    verbatim := "The Secretaries to the Provincial Governments in the Health Department, ex-officio, who shall, unless the Provincial Government appoints any other officer to be the President, also be the Presidents of the respective Councils ”; and (b) the officer, if any, appointed under clause (a) to be the President of the Council; | five persons to be nominated by the Provincial Government, of whom one shall be an officer of that Government; and (d) one person to be nominated by the Provincial Branch of the Pakistan Pharmacists Association “. (2) The Provincial Government may, by notification in the official Gazette, increase or decrease the number of persons to be nominated by it under clause (c) of sub-section (1): | a member other than an ex-officio member shall hold office for a period of three years commencing on the day on which he assumes office and shall be eligible for re-nomination: Provided that notwithstanding the expiry of his term a member shall continue to function until his successor assumes office. | A casual vacancy in the office of a member shall be filled for the remainder of the term of such member, not being less than six months, by nominating another person in his place" }

def pharmacyVpAndQuorumP6Text : StatutoryText :=
  { act := "Pharmacy Act, 1967 (Act XI of 1967)"
    citation := "Section 11(1), Section 13(3)"
    pdfFile := pharmacyPdf
    pdfPage := 6
    verbatim := "(1) A Council shall every year elect one of its members to be the Vice-President of the Council and the Vice-President so elected shall hold office for a period of one year and shall be eligible for re-election: Provided that a Vice-President shall, notwithstanding the expiry of his term, continue to function until his successor is elected. | (3) The quorum for a meeting of the Council shall be one-third of the total number of members, a fraction being counted as one." }

/-- Council establishment clock (`12` months, s. 3(1)), baseline compositions of the Central
Council (`15` or `16` with 4 Provinces, s. 4(1)) and a Provincial Council (`7` or `8`, s. 5(1))
prior to any Gazette variation under ss. 4(2) or 5(2), **non-ex-officio** member term (`3` years
with holdover until successor assumes office, s. 8(1)), casual-vacancy floor (`≥ 6` months
remaining, s. 9), Vice-President term (`1` year with holdover, s. 11(1)), and express one-third
ceiling quorum (s. 13(3)). -/
def pharmacyEstablishmentMonths : Nat := 12
def pharmacyNonExOfficioMemberTenureYears : Nat := 3
def pharmacyCasualVacancyMinRemainingMonths : Nat := 6
def pharmacyVicePresidentTenureYears : Nat := 1

def pharmacyCentralBaselineSeats (provinces : Nat) (separatePresident : Bool) : Nat :=
  1 + (if separatePresident then 1 else 0) + 8 + provinces + 1 + 1

def pharmacyProvincialBaselineSeats (separatePresident : Bool) : Nat :=
  1 + (if separatePresident then 1 else 0) + 5 + 1

def pharmacyCasualVacancyFillable (remainingMonths : Nat) : Bool :=
  decide (pharmacyCasualVacancyMinRemainingMonths ≤ remainingMonths)

def pharmacyQuorumCount (totalSeats : Nat) : Nat := (totalSeats + 2) / 3

def pharmacyQuorumMet (totalSeats present : Nat) : Bool :=
  quorumMetCeil totalSeats 1 3 present

def pharmacyWithdrawalNoticeP8Text : StatutoryText :=
  { act := "Pharmacy Act, 1967 (Act XI of 1967)"
    citation := "Section 22(2)"
    pdfFile := pharmacyPdf
    pdfPage := 8
    verbatim := "(2) The institution or authority to whom a notice has been given under sub-section (1) shall, within sixty days from the receipt of such notice, comply with the notice and may also make such representation to the Central Council, through the Provincial Government, as it may wish to make." }

def pharmacyPharmacistDefP3Text : StatutoryText :=
  { act := "Pharmacy Act, 1967 (Act XI of 1967)"
    citation := "Section 2(f)"
    pdfFile := pharmacyPdf
    pdfPage := 3
    verbatim := "(f) ‘Pharmacist’ means a person who, is registered under section 24 in Register A or Register B;" }

def pharmacyRegistersP9Text : StatutoryText :=
  { act := "Pharmacy Act, 1967 (Act XI of 1967)"
    citation := "Section 24(1)"
    pdfFile := pharmacyPdf
    pdfPage := 9
    verbatim := "Register A-in which shall be registered the persons specified in clause (a) of sub-section (1) of section 25; (b) Register B-in which shall be registered the persons specified in clauses (b) and (c) of the said sub-section; and ”. (c) Register C-in which shall be registered the apprentices in pharmacy:" }

def pharmacyQualificationsP10Text : StatutoryText :=
  { act := "Pharmacy Act, 1967 (Act XI of 1967)"
    citation := "Section 25(1), (3)"
    pdfFile := pharmacyPdf
    pdfPage := 10
    verbatim := "(a) persons who hold a degree in pharmacy conferred by a University or an institution affiliated thereto, where the degree is recognised by the Central Council; (b) persons who hold a diploma in pharmacy granted by any institution recognised by the Central Council; and (c) persons who pass the examination in pharmacy held by a Provincial Council | (3) No person shall be qualified for registration as a pharmacist or as an apprentice in pharmacy⸻ (a) if he is of unsound mind and stands so declared by a court; or (b) if he has been convicted by a court of any offence which in the opinion of the Provincial Council involves moral turpitude." }

inductive PharmacyRegister where
  | registerA  -- Recognised degree in pharmacy (s. 25(1)(a))
  | registerB  -- Recognised diploma or Provincial Council exam (s. 25(1)(b)-(c))
  | registerC  -- Apprentice in pharmacy (s. 25(2))
  deriving Repr, DecidableEq

/-- Under s. 2(f), only Register A and Register B registrants are `"Pharmacists"`;
Register C covers apprentices in pharmacy. -/
def pharmacyRegisterIsPharmacist : PharmacyRegister → Bool
  | .registerA => true
  | .registerB => true
  | .registerC => false

/-- Register qualification predicate under s. 25(1)–(3):
* `hasCentralCouncilRecognisedDegree`: pharmacy degree conferred by a University or affiliated
  institution where the degree is **recognised by the Central Council** (Register A, s. 25(1)(a));
* `hasCentralCouncilRecognisedDiploma`: pharmacy diploma granted by an institution **recognised
  by the Central Council** (Register B, s. 25(1)(b));
* `passedProvExam`: passed the Provincial Council pharmacy examination (Register B, s. 25(1)(c));
* `qualifiesApprentice`: qualifies under s. 25(2) (Register C);
* s. 25(3) disqualifications (barring ALL three registers): `declaredUnsoundMindByCourt` (is of
  unsound mind and stands so declared by a court, s. 25(3)(a)) or `moralTurpitudeInCouncilOpinion`
  (convicted by a court of an offence which in the opinion of the Provincial Council involves
  moral turpitude, s. 25(3)(b)). (Transitional s. 25(1A) 1972/1973 deeming window omitted.) -/
def pharmacyQualifiedForRegister (reg : PharmacyRegister)
    (hasCentralCouncilRecognisedDegree hasCentralCouncilRecognisedDiploma
      passedProvExam qualifiesApprentice
      declaredUnsoundMindByCourt moralTurpitudeInCouncilOpinion : Bool) : Bool :=
  if declaredUnsoundMindByCourt || moralTurpitudeInCouncilOpinion then false
  else match reg with
    | .registerA => hasCentralCouncilRecognisedDegree
    | .registerB => hasCentralCouncilRecognisedDiploma || passedProvExam
    | .registerC => qualifiesApprentice

def pharmacyWithdrawalResponseDays : Nat := 60

def pharmacyRegistrationClocksP11Text : StatutoryText :=
  { act := "Pharmacy Act, 1967 (Act XI of 1967)"
    citation := "Section 26(4)–(5)"
    pdfFile := pharmacyPdf
    pdfPage := 11
    verbatim := "(4) The Provincial Council shall, if it rejects the application of any person, inform the applicant in writing of such rejection within ninety days from the date of receipt of the application, and the applicant may within sixty days of the receipt of the information appeal against such rejection to the Provincial Government whose decision thereon shall be final. (5) Failure to inform the applicant of the rejection within the period specified in sub-section (4) shall be treated as acceptance of the application for registration." }

def pharmacyRevocationAndExamP12Text : StatutoryText :=
  { act := "Pharmacy Act, 1967 (Act XI of 1967)"
    citation := "Section 28(3), Section 29(1), (3), Section 30"
    pdfFile := pharmacyPdf
    pdfPage := 12
    verbatim := "upon an application made in this behalf within thirty days of the receipt of the notice under sub-section (2) by the person concerned, review its decision to revoke a certificate of registration; and the decision of the Council upon such review shall be final. | hold examinations twice in every year. | Notice of an examination shall be published for a continuous period of not less than one week in at least one newspaper in English and one newspaper in the local language, each having wide circulation in the Province. | (a) shall not be below seventeen years of age on the date fixed for the examination; (b) must have passed the matriculation examination or an equivalent Higher Secondary or Senior Cambridge examination with general science as one of the subjects, * * *; and (c) must have been registered as an apprentice in pharmacy for a period of not less than two years before the date fixed for the" }

def pharmacyExamProvisoAndPenaltyP13Text : StatutoryText :=
  { act := "Pharmacy Act, 1967 (Act XI of 1967)"
    citation := "Section 30 first proviso, Section 31(1), (3)"
    pdfFile := pharmacyPdf
    pdfPage := 13
    verbatim := "Provided that clause (c) shall not apply during any period during which registration of apprentices in pharmacy remains discontinued under the proviso to sub-section (1) of Section 24 and the period of two years thereafter: | after the expiry of five years from the commencement of this Act or such later date as the Federal Government may, by notification in the official Gazette, specify in this behalf, practice as a pharmacist unless he is a registered pharmacist and displays his certificate of registration | (3) Whoever contravenes the provisions of sub-section (1) or sub-section (2) shall be punishable, with imprisonment of either description for a term which may extend to six months, or with fine which may extend to one thousand rupees, or with both.”;" }

/-- Registration rejection & deemed acceptance (`90` days, s. 26(4)–(5)), rejection appeal
(`60` days, s. 26(4)), revocation review (`30` days, s. 28(3)), examination rules (`2` exams/yr,
`≥ 7` days notice, age `≥ 17`, Matric OR equivalent Higher Secondary / Senior Cambridge with
general science, `≥ 2` years registered apprenticeship subject to s. 24 discontinuance proviso,
ss. 29–30), and s. 31 prohibition/penalty (`≤ 6` months, `≤ Rs. 1,000`, s. 31(3); note s. 31(1)
runs after 5 years from commencement **or such later date as the Federal Government may specify
by Gazette notification**, and is subject to s. 31(4) exemptions for medical practitioners
dispensing to own patients/prescriptions, non-poisonous household remedies, Unani/Ayurvedic/
Biochemic/Homoeopathic systems, Government hospital health/veterinary technicians, approved
foreign consultant pharmacists, and transitional apprentices under s. 31(4)(f)). -/
def pharmacyRejectionNoticeDays : Nat := 90
def pharmacyRejectionAppealDays : Nat := 60
def pharmacyRevocationReviewDays : Nat := 30
def pharmacyExamsPerYear : Nat := 2
def pharmacyExamNoticeMinDays : Nat := 7
def pharmacyExamMinAge : Nat := 17
def pharmacyExamMinApprenticeYears : Nat := 2
def pharmacyPracticeGraceYears : Nat := 5

def pharmacyDeemedAccepted (receiptDay checkDay : Nat) (rejectionNotifiedWithin90d : Bool) : Bool :=
  !rejectionNotifiedWithin90d && decide (receiptDay + pharmacyRejectionNoticeDays < checkDay)

/-- Examination admission eligibility under s. 30:
* age `≥ 17` on the date fixed for the examination (s. 30(a));
* `hasMatricScienceOrEquivalent`: passed matriculation OR an equivalent Higher Secondary or
  Senior Cambridge examination with general science as one of the subjects (s. 30(b));
* `registeredApprenticeYears`: registered as an apprentice in pharmacy for `≥ 2` years before
  the examination date (s. 30(c)), waived during discontinuance of apprentice registration under
  s. 24(1) proviso and for two years thereafter (`apprenticeDiscontinuanceWaiver`). -/
def pharmacyExamEligible (ageYears : Nat) (hasMatricScienceOrEquivalent : Bool)
    (registeredApprenticeYears : Nat) (apprenticeDiscontinuanceWaiver : Bool) : Bool :=
  decide (pharmacyExamMinAge ≤ ageYears) && hasMatricScienceOrEquivalent &&
    (apprenticeDiscontinuanceWaiver || decide (pharmacyExamMinApprenticeYears ≤ registeredApprenticeYears))

def pharmacyUnregisteredPenalty : PenaltyBand :=
  { minImprisonMonths := 0, maxImprisonMonths := some 6
    minFineRupees := 0, maxFineRupees := some 1000, fineAllowed := true, conjunctive := false }

theorem pharmacy_councils_quorum_and_registers :
    pharmacyCentralBaselineSeats 4 false = 15 ∧
    pharmacyCentralBaselineSeats 4 true = 16 ∧
    pharmacyProvincialBaselineSeats false = 7 ∧
    pharmacyProvincialBaselineSeats true = 8 ∧
    pharmacyNonExOfficioMemberTenureYears = 3 ∧
    pharmacyQuorumCount 15 = 5 ∧
    pharmacyQuorumCount 16 = 6 ∧
    pharmacyQuorumCount 7 = 3 ∧
    pharmacyQuorumCount 8 = 3 ∧
    pharmacyQuorumMet 15 4 = false ∧
    pharmacyQuorumMet 15 5 = true ∧
    pharmacyQuorumMet 16 5 = false ∧
    pharmacyQuorumMet 16 6 = true ∧
    pharmacyQuorumMet 7 2 = false ∧
    pharmacyQuorumMet 7 3 = true ∧
    pharmacyCasualVacancyFillable 5 = false ∧
    pharmacyCasualVacancyFillable 6 = true ∧
    pharmacyRegisterIsPharmacist .registerA = true ∧
    pharmacyRegisterIsPharmacist .registerB = true ∧
    pharmacyRegisterIsPharmacist .registerC = false := by
  decide +kernel

/-- Express ceiling quorum under s. 13(3) universally covers at least one-third of any seat count,
and s. 25(3) disqualifications (court-declared unsound mind or conviction involving moral
turpitude in the Provincial Council's opinion) bar registration across all three Registers. -/
theorem pharmacy_quorum_covers_one_third (totalSeats : Nat) :
    totalSeats ≤ 3 * pharmacyQuorumCount totalSeats := by
  unfold pharmacyQuorumCount
  have h := z_le_mul_ceil_div (k := 3) (by decide : 0 < 3) totalSeats
  exact h

theorem pharmacy_disqualifications_bar_all_registers (reg : PharmacyRegister)
    (hasCentralCouncilRecognisedDegree hasCentralCouncilRecognisedDiploma
      passedProvExam qualifiesApprentice : Bool) :
    pharmacyQualifiedForRegister reg hasCentralCouncilRecognisedDegree
      hasCentralCouncilRecognisedDiploma passedProvExam qualifiesApprentice true false = false ∧
    pharmacyQualifiedForRegister reg hasCentralCouncilRecognisedDegree
      hasCentralCouncilRecognisedDiploma passedProvExam qualifiesApprentice false true = false :=
  ⟨rfl, rfl⟩

theorem pharmacy_registration_exam_and_penalty :
    pharmacyQualifiedForRegister .registerA true false false false false false = true ∧
    pharmacyQualifiedForRegister .registerA true false false false true false = false ∧
    pharmacyQualifiedForRegister .registerB false false true false false false = true ∧
    pharmacyQualifiedForRegister .registerC false false false true false true = false ∧
    pharmacyDeemedAccepted 10 100 false = false ∧
    pharmacyDeemedAccepted 10 101 false = true ∧
    pharmacyDeemedAccepted 10 101 true = false ∧
    pharmacyExamEligible 16 true 2 false = false ∧
    pharmacyExamEligible 17 true 2 false = true ∧
    pharmacyExamEligible 17 true 0 false = false ∧
    pharmacyExamEligible 17 true 0 true = true ∧
    sentenceWithinBand pharmacyUnregisteredPenalty 0 0 = false ∧
    sentenceWithinBand pharmacyUnregisteredPenalty 6 1000 = true ∧
    sentenceWithinBand pharmacyUnregisteredPenalty 7 0 = false ∧
    sentenceWithinBand pharmacyUnregisteredPenalty 0 1001 = false := by
  decide +kernel

/-! ## 5. Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act No. II of 1965)

Extends to the whole of Pakistan (s. 1(2)); verified against the official consolidated PDF
updated through the 2021 Amendment Act (LI of 2021).
Note: Member term of office is delegated to rules (`s. 9(1)–(2)`), and renewal fees/procedures
are delegated to rules (`s. 46(2)(i)`). Sections 25–27 were omitted by Ord. XXII of 1978
(though s. 33(3) still retains a vestigial cross-reference to s. 25). -/

def uahTibCouncilP6Text : StatutoryText :=
  { act := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act II of 1965)"
    citation := "Section 4(1)"
    pdfFile := uahPdf
    pdfPage := 6
    verbatim := "(1) The National Council for Tib shall consist of the following members, namely:- (a) four members, being qualified and registered practitioners of the Unani system of medicine, to be nominated by the Federal Government after consulting the Provincial Government concerned of whom one shall be from each Province ; (b) eleven qualified members, to be elected from amongst themselves by the registered practitioners of the Unani system of medicine, of whom five shall be from the Punjab, three from Sind, two from the North-West Frontier Province and one from Baluchistan ; (c) two members, to be elected from amongst themselves by the teachers of all the recognized institutions of the Unani or Ayurvedic system of medicine; (d) one member, to be elected from amongst themselves by the registered practitioners of the Ayurvedic system of medicine ; and (e) four members, to be nominated by the Federal Government, of whom one shall be a scientist from the related field, and one Deputy Secretary (Budget), Ministry of Health who shall also be the Chairman of the Finance Committee." }

def uahHomoeoCouncilAndTermP7Text : StatutoryText :=
  { act := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act II of 1965)"
    citation := "Section 5, Section 9(1)"
    pdfFile := uahPdf
    pdfPage := 7
    verbatim := "The National Council for Homoeopathy shall consist of the following members, namely:- (a) four members, being registered Homoeopaths, to be nominated by the Federal Government after consulting the Provincial Government concerned, of whom one shall be from each Province ; (b) eleven members, to be elected from amongst themselves by registered and listed Homoeopaths, of whom five shall be from the Punjab, three from Sindh, two from the North-West Frontier Province and one from Baluchistan ; (c) two members, to be elected from amongst themselves by the teachers of recongnised institutions of Homoeopathy ; and (d) four members, to be nominated by the Federal Government, of whom one shall be a scientist from the related field and one Deputy Secretary (Budget), Ministry of Health who shall also be the Chairman of the Finance Committee. | (1) The members of the Council shall be nominated or elected, as the case may be, in such manner and for such term as may be prescribed by rules." }

def uahElectionLeadAndAbsenceP8Text : StatutoryText :=
  { act := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act II of 1965)"
    citation := "Section 9(5), Section 12(a)"
    pdfFile := uahPdf
    pdfPage := 8
    verbatim := "(5) The election or nomination of the members of the Council shall be held at least three months prior to the expiry of the prescribed tenure of the Council and expenditure on election shall be borne by the respective Council and if, at any time, the Council ceases to exist on expiry of its prescribed tenure, all powers and functions of the Council shall, till constitution of new Council or for a period of one year, be exercised and performed by such person or authority as may be appointed by the Federal Government in this behalf | (a) absents himself, without such reason as may in the opinion of the Council be sufficient, from three consecutive ordinary meetings of the Council. | the Council shall declare his office vacant." }

def uahQuorumP9Text : StatutoryText :=
  { act := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act II of 1965)"
    citation := "Section 15(3)–(5)"
    pdfFile := uahPdf
    pdfPage := 9
    verbatim := "(3) Except as hereinafter provided, all questions at meeting of the Council shall be decided by a majority of the votes of the members present. (4) Eight members of the Council shall form a quorum. (5) At every meeting of the Council the person presiding shall, in addition to his vote as a member of the council, have a second or casting vote in case of an equality of votes." }

/-- Council compositions: National Council for Tib (`4 + (5+3+2+1) + 2 + 1 + 4 = 22`, s. 4(1))
and National Council for Homoeopathy (`4 + (5+3+2+1) + 2 + 4 = 21`, s. 5). Term is delegated
to rules (`none`, s. 9(1)); election/nomination must occur `≥ 3` months before expiry; caretaker
administration is capped at `12` months (1 year, s. 9(5)); s. 12(a) absence vacancy requires
absence from `3` consecutive ordinary meetings **without such reason as may in the opinion of the
Council be sufficient**, followed by the **Council declaring the office vacant**; quorum is `8`
members for both Councils with a presiding casting vote (s. 15(4)–(5)). -/
def uahElectedProvincialTotal : Nat := 5 + 3 + 2 + 1
def uahTibCouncilSeats : Nat := 4 + uahElectedProvincialTotal + 2 + 1 + 4
def uahHomoeoCouncilSeats : Nat := 4 + uahElectedProvincialTotal + 2 + 4
def uahStatutoryTenureYears : Option Nat := none
def uahPreExpiryElectionLeadMonths : Nat := 3
def uahCaretakerMaxMonths : Nat := 12
def uahAbsenceVacancyMeetings : Nat := 3
def uahQuorum : Nat := 8

def uahCoursesAndAdmissionP12Text : StatutoryText :=
  { act := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act II of 1965)"
    citation := "Section 20(1)–(2), Section 21(1)–(2), Section 22(1)"
    pdfFile := uahPdf
    pdfPage := 12
    verbatim := "or Ayurvedic System of Medicine shall be four years and the course shall include the subjects prescribed by regulations. (2) The duration of diploma course in recognized institutions of Homoeopathy shall be four years and the course shall include the subjects prescribed by regulations. | (1) The minimum qualifications required for admission to a recognized institutions of Unani or Ayurvedic System of medicine shall be matriculation with science or equivalent examination | (2) The minimum qualifications required for admission to a recognized institution of homoeopathy shall be intermediate with science (F.Sc. Pre-medical) or equivalent examination | (1) A qualifying examination shall be held at least once in every year for the purpose of granting a diploma conferring the right of registration under this Act." }

def uahRegisterRemovalAndListP14Text : StatutoryText :=
  { act := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act II of 1965)"
    citation := "Section 30(5), Section 31(1)"
    pdfFile := uahPdf
    pdfPage := 14
    verbatim := "if within six months no reply is received, the Registrar may remove the name of such practitioner from the register: | (1) The Registrar shall, in every fourth year, on or before a date to be fixed by the Council cause to be published a correct list of the names and qualifications of all practitioners" }

/-- Course duration (`4` years for Unani/Ayurvedic course under s. 20(1), and `4` years for the
**diploma course** in recognized institutions of Homoeopathy under s. 20(2)), 2021 admission
standards (Matric with science *or equivalent examination* for Unani/Ayurvedic under s. 21(1), vs.
Intermediate F.Sc. Pre-medical *or equivalent examination* — or bachelor/higher science — for
Homoeopathy under s. 21(2)), annual qualifying exam floor (`≥ 1/year`, s. 22(1)), Registrar
non-reply removal clock (`6` months, s. 30(5)), and register publication cycle (`4` years,
s. 31(1)). -/
def uahCourseDurationYears : Nat := 4
def uahMinQualifyingExamsPerYear : Nat := 1
def uahNonReplyRemovalMonths : Nat := 6
def uahListPublicationCycleYears : Nat := 4

/-- Education bands under s. 21 (as substituted by Act LI of 2021):
* `matricWithScience`: matriculation with science **or equivalent examination** of a recognized
  university or education board in Pakistan (s. 21(1));
* `interFscPreMedical`: intermediate with science (F.Sc. Pre-medical) **or equivalent
  examination** of a recognized university or education board in Pakistan (s. 21(2));
* `bachelorOrHigherScience`: bachelor or higher qualification with science (s. 21(2)). -/
inductive UahEducationLevel where
  | belowMatric
  | matricWithScience
  | interFscPreMedical
  | bachelorOrHigherScience
  deriving Repr, DecidableEq

def uahAdmissionEligible (isHomoeopathy : Bool) (edu : UahEducationLevel) : Bool :=
  if isHomoeopathy then
    match edu with
    | .interFscPreMedical | .bachelorOrHigherScience => true
    | .belowMatric | .matricWithScience => false
  else
    match edu with
    | .belowMatric => false
    | .matricWithScience | .interFscPreMedical | .bachelorOrHigherScience => true

def uahPenaltiesP16Text : StatutoryText :=
  { act := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act II of 1965)"
    citation := "Section 36, Section 37(2A), (3), Section 37A(2), Section 38(2)"
    pdfFile := uahPdf
    pdfPage := 16
    verbatim := "Whoever contravenes the provisions of sub-section (2) of section 33 shall be punishable with imprisonment for a term which may extend to seven years, or with fine which may extend to one lac rupees, or with both. | (2A) No Homoeopath shall practise surgery. (3) Whoever contravenes the provisions of this section, shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to one thousand rupees, or with both. | (2) Whoever contravenes the provisions of sub-section (1) shall be punishable with imprisonment for a term which may extend to seven years, or with fine which may extend to one lac rupees, or with both. | (2) Whoever contravenes the provisions of this section shall be punishable with fine which may extend to one thousand rupees" }

def uahTitlePenaltyP17Text : StatutoryText :=
  { act := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act II of 1965)"
    citation := "Section 39(2)–(3)"
    pdfFile := uahPdf
    pdfPage := 17
    verbatim := "(2) Notwithstanding anything contained in any other law for the time being in force, no Tabib or Vaid shall describe himself as a Doctor but a Homoeopath may use the expression “Homoeopathic Doctor” both the words “Homoeopathic” and “Doctor” having equal prominence. (3) Whoever contravenes the provisions of this section shall be punishable with imprisonment for a term which shall not be less than one year nor more than five years and also with fine which may extend to twenty thousand rupees." }

def uahSupersessionP18Text : StatutoryText :=
  { act := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965 (Act II of 1965)"
    citation := "Section 42(1)"
    pdfFile := uahPdf
    pdfPage := 18
    verbatim := "supersede the Council for a period of one year and may, by a like notification, extend the period of supersession for a further period of one year:" }

inductive UahOffenceClass where
  | unapprovedDrugs              -- s. 36 (contravention of s. 33(2))
  | unregisteredOrSurgeryOrCert  -- s. 37(3)
  | unrecognisedInstitution      -- s. 37A(2)
  | colourableDegreeImitation    -- s. 38(2) (fine only)
  | unlawfulTitleOrDoctorDesc    -- s. 39(3) (mandatory 1–5y AND fine ≤ 20,000)
  deriving Repr, DecidableEq

def uahPenalty : UahOffenceClass → PenaltyBand
  | .unapprovedDrugs =>
    { minImprisonMonths := 0, maxImprisonMonths := some 84
      minFineRupees := 0, maxFineRupees := some 100000, fineAllowed := true, conjunctive := false }
  | .unregisteredOrSurgeryOrCert =>
    { minImprisonMonths := 0, maxImprisonMonths := some 12
      minFineRupees := 0, maxFineRupees := some 1000, fineAllowed := true, conjunctive := false }
  | .unrecognisedInstitution =>
    { minImprisonMonths := 0, maxImprisonMonths := some 84
      minFineRupees := 0, maxFineRupees := some 100000, fineAllowed := true, conjunctive := false }
  | .colourableDegreeImitation =>
    { minImprisonMonths := 0, maxImprisonMonths := none
      minFineRupees := 0, maxFineRupees := some 1000, fineAllowed := true, conjunctive := false }
  | .unlawfulTitleOrDoctorDesc =>
    -- s. 39(3): mandatory 1–5 years imprisonment AND mandatory positive fine (0 < fine ≤ 20,000),
    -- enforced by `conjunctive := true` + `fineAllowed := true` in `sentenceWithinBand`.
    { minImprisonMonths := 12, maxImprisonMonths := some 60
      minFineRupees := 0, maxFineRupees := some 20000, fineAllowed := true, conjunctive := true }

def uahSupersessionInitialYears : Nat := 1
def uahSupersessionMaxYears : Nat := uahSupersessionInitialYears + 1

theorem uah_councils_education_and_penalties :
    uahElectedProvincialTotal = 11 ∧
    uahTibCouncilSeats = 22 ∧
    uahHomoeoCouncilSeats = 21 ∧
    uahTibCouncilSeats = uahHomoeoCouncilSeats + 1 ∧
    uahStatutoryTenureYears = none ∧
    uahQuorum = 8 ∧
    uahSupersessionMaxYears = 2 ∧
    uahAdmissionEligible false .matricWithScience = true ∧
    uahAdmissionEligible true .matricWithScience = false ∧
    uahAdmissionEligible true .interFscPreMedical = true ∧
    sentenceWithinBand (uahPenalty .unapprovedDrugs) 0 0 = false ∧
    sentenceWithinBand (uahPenalty .unapprovedDrugs) 84 100000 = true ∧
    sentenceWithinBand (uahPenalty .colourableDegreeImitation) 0 0 = false ∧
    sentenceWithinBand (uahPenalty .colourableDegreeImitation) 1 500 = false ∧
    sentenceWithinBand (uahPenalty .colourableDegreeImitation) 0 1000 = true ∧
    sentenceWithinBand (uahPenalty .unlawfulTitleOrDoctorDesc) 11 5000 = false ∧
    sentenceWithinBand (uahPenalty .unlawfulTitleOrDoctorDesc) 12 0 = false ∧
    sentenceWithinBand (uahPenalty .unlawfulTitleOrDoctorDesc) 12 1 = true ∧
    sentenceWithinBand (uahPenalty .unlawfulTitleOrDoctorDesc) 12 20000 = true ∧
    sentenceWithinBand (uahPenalty .unlawfulTitleOrDoctorDesc) 60 20000 = true ∧
    sentenceWithinBand (uahPenalty .unlawfulTitleOrDoctorDesc) 61 5000 = false ∧
    sentenceWithinBand (uahPenalty .unlawfulTitleOrDoctorDesc) 12 20001 = false := by
  decide +kernel

/-! ## 6. Pakistan General Cosmetics Act, 2023

Extends to the whole of Pakistan (s. 1(2); assented 3rd August, 2023 — Act number left blank
in the official PDF).
Note: The Act fixes NO registration or appeal clocks and fixes NO separate penalty ceiling for
substandard cosmetics (s. 12(3) applies the Pakistan Penal Code, 1860). Notice also that while
s. 4(1) opens `"consist of a president and following members"` before listing eight clauses
(a)–(h) summing to 11 seats, s. 4(3) expressly specifies `"The president shall be appointed from
amongst the members under clauses (a) to (d) of sub-section (1)"`, giving `11` total seats
(`4 + 1 + 1 + 1 + 4`). -/

def cosmeticsCompositionAndTenureP4Text : StatutoryText :=
  { act := "Pakistan General Cosmetics Act, 2023"
    citation := "Section 4(1), (3)–(4)"
    pdfFile := cosmeticsPdf
    pdfPage := 4
    verbatim := "(a) four members from the association who are professional of known integrity and eminence with a minimum of ten years of related experience in the field of general cosmetics; (b) one member who is professional of known integrity and eminence with a minimum of fifteen years of related experience in the field of law; (c) one member who is a professional chemist of known integrity and eminence with a minimum of fifteen years of related experience in the field of chemistry; (d) one member who is a professional of known integrity and eminence with a minimum of fifteen years of related experience in the field of dermatology; (e) Secretary of the Division concerned or any officer nominated by the Secretary but not below the rank of BPS-20; (f) one member from Ministry of Law and Justice not below the rank of BPS 20 Ex-Officio Member (g) one member from Ministry of Commerce not below the rank of BPS-20 Ex-Officio Member (h) one member from Ministry of Industry and Production not below the rank of BPS 20 Ex-Officio Member | The president shall be appointed from amongst the members under clauses (a) to (d) of sub-section (1). The term of the president and members shall be four years, on such terms and conditions as may be prescribed: (4) The president and members shall be eligible for reappointment for one additional term of four years." }

def cosmeticsVacancyAndMeetingsP5Text : StatutoryText :=
  { act := "Pakistan General Cosmetics Act, 2023"
    citation := "Section 5(3), Section 6(1)–(2), (5)–(7)"
    pdfFile := cosmeticsPdf
    pdfPage := 5
    verbatim := "within a period not exceeding ninety days from the date of such vacancy. | (1) The meeting of the Authority shall be held on quarterly basis. (2) The president shall also call a meeting of the Authority, within five working days, on being requested in writing to do so by at least three Members of the Authority. | (5) The president or in his absence, any other Member so nominated by the president, shall preside the meeting of the Authority. (6) The decisions of the Authority shall be taken by majority of its members present and in case of a tie, the member presiding a meeting shall have a casting vote. (7) The quorum for a meeting shall be sixty percent of the total Members with a fraction being counted as one." }

def cosmeticsPenaltyP6Text : StatutoryText :=
  { act := "Pakistan General Cosmetics Act, 2023"
    citation := "Section 11"
    pdfFile := cosmeticsPdf
    pdfPage := 6
    verbatim := "11. Offences, penalties etc.-If any product is found to be counterfeit, the person who may be found involve in this process or liable to be punished with rigorous imprisonment of three years and fine up to five million rupees. The premises where these counterfeit products are being processed shall be sealed and machinery shall also be confiscated." }

def cosmeticsAnnualReportP7Text : StatutoryText :=
  { act := "Pakistan General Cosmetics Act, 2023"
    citation := "Section 17(1)"
    pdfFile := cosmeticsPdf
    pdfPage := 7
    verbatim := "(1) The Authority shall, within three months of the end of a financial year, submit to the Prime Minister, its annual report" }

/-- Pakistan General Cosmetics Regulatory Authority: `11` total seats across eight clauses (a)–(h)
(`7` non-ex-officio incl. President + `4` BPS-20 ex-officio), `10`/`15`-year experience floors,
`4 × 2 = 8`-year tenure cap, `90`-day vacancy-fill clock, quarterly meetings (`≥ 4/year`),
`3`-member / `5`-working-day requisition, President (or member nominated by the President in his
absence) presiding (s. 6(5)), express `60%` ceiling quorum (`7` of `11`) with casting vote,
`3`-month annual report, and s. 11 counterfeit penalty (`3` years rigorous imprisonment AND
mandatory positive fine `≤ Rs. 5M`). -/
def cosmeticsAuthoritySeats : Nat := 4 + 1 + 1 + 1 + 4
def cosmeticsAssociationMinExpYears : Nat := 10
def cosmeticsSpecialistMinExpYears : Nat := 15
def cosmeticsGovtMinBpsRank : Nat := 20
def cosmeticsTermYears : Nat := 4
def cosmeticsMaxTerms : Nat := 2
def cosmeticsMaxServiceYears : Nat := cosmeticsTermYears * cosmeticsMaxTerms
def cosmeticsVacancyFillMaxDays : Nat := 90
def cosmeticsMinMeetingsPerYear : Nat := 4
def cosmeticsRequisitionMinMembers : Nat := 3
def cosmeticsRequisitionWorkingDays : Nat := 5
def cosmeticsAnnualReportMonths : Nat := 3
def cosmeticsRegistrationClockDays : Option Nat := none
def cosmeticsAppealClockDays : Option Nat := none

def cosmeticsQuorumCount (totalSeats : Nat) : Nat := (totalSeats * 60 + 99) / 100

def cosmeticsQuorumMet (totalSeats present : Nat) : Bool :=
  quorumMetCeil totalSeats 60 100 present

/-- Section 11 counterfeit cosmetic penalty: fixed 3-year (`36`-month) rigorous imprisonment AND
mandatory positive fine up to Rs. 5,000,000 (`0 < fineRupees ≤ 5,000,000`, enforced by
`conjunctive := true` + `fineAllowed := true` in `sentenceWithinBand`), plus mandatory sealing
of premises and confiscation of machinery. -/
def cosmeticsCounterfeitPenalty : PenaltyBand :=
  { minImprisonMonths := 36, maxImprisonMonths := some 36
    minFineRupees := 0, maxFineRupees := some 5000000, fineAllowed := true, conjunctive := true }

/-- Express 60% ceiling quorum under s. 6(7) universally covers at least `60%` of any seat count. -/
theorem cosmetics_quorum_covers_sixty_percent (totalSeats : Nat) :
    totalSeats * 60 ≤ 100 * cosmeticsQuorumCount totalSeats := by
  unfold cosmeticsQuorumCount
  exact z_le_mul_ceil_div (k := 100) (by decide : 0 < 100) (totalSeats * 60)

theorem cosmetics_authority_quorum_and_penalty :
    cosmeticsAuthoritySeats = 11 ∧
    cosmeticsMaxServiceYears = 8 ∧
    cosmeticsQuorumCount cosmeticsAuthoritySeats = 7 ∧
    cosmeticsQuorumMet 11 6 = false ∧
    cosmeticsQuorumMet 11 7 = true ∧
    cosmeticsQuorumMet 11 12 = false ∧
    cosmeticsRegistrationClockDays = none ∧
    cosmeticsAppealClockDays = none ∧
    sentenceWithinBand cosmeticsCounterfeitPenalty 36 0 = false ∧
    sentenceWithinBand cosmeticsCounterfeitPenalty 36 1 = true ∧
    sentenceWithinBand cosmeticsCounterfeitPenalty 36 5000000 = true ∧
    sentenceWithinBand cosmeticsCounterfeitPenalty 35 5000000 = false ∧
    sentenceWithinBand cosmeticsCounterfeitPenalty 36 5000001 = false ∧
    sentenceWithinBand cosmeticsCounterfeitPenalty 0 5000000 = false := by
  decide +kernel

/-! ## 7. Medical Tribunal Act, 2020 (Act No. XXXIV of 2020)

Special federal judicial tribunal with principal seat at Islamabad and benches at provincial
headquarters (s. 4(6)), exercising criminal (s. 6(1)), appellate (s. 6(2)), and residuary
original claim/complaint jurisdiction (s. 6(3) — expressly preserving original jurisdiction
vested in the relevant apex authorities or councils) over six named federal health statutes —
including the Pharmacy Act, 1967 and the Unani, Ayurvedic and Homoeopathic Practitioners Act,
1965. Note: the Act fixes NO statutory retirement age for the Chairman or members (terms and
conditions delegated to rules, s. 4(11)), and fixes a mandatory `120`-day disposal clock for all
appeals, complaints, or claims instituted before it (s. 6(11), NOT 90 days). -/

def medTribunalCompositionAndTenureP3Text : StatutoryText :=
  { act := "Medical Tribunal Act, 2020 (Act XXXIV of 2020)"
    citation := "Section 4(2)–(5), (7), Section 5"
    pdfFile := medTribunalPdf
    pdfPage := 3
    verbatim := "(2) The Tribunal shall consist of a Chairman who has been a judge of a High Court to be appointed by the Prime Minister of Pakistan upon nomination by the Chief Justice of Pakistan. (3) In addition to the Chairman, the Tribunal shall consist of at least four members and the Federal Government may increase the number of members as required. (4) The members of the Tribunal shall be appointed by the Prime Minister of Pakistan in consultation with the Chairman of the Tribunal, of which half shall be jurists who have been judges of High Court and half shall be technical members with suitable professional qualifications and experience, in the medical fields. (5) The powers and functions of the Tribunal may be exercised or performed by Benches as constituted by the Chairman of the Tribunal. | (7) If the members of the Bench differ in opinion as to the decision to be given on any point, the case shall be referred to the Chairman and the decision of the Tribunal shall be expressed in terms of the opinion of the Chairman. | 5. Tenure of office.-The Chairman and members of the Tribunal shall hold office for a period of three years which may be extended by the Federal Government for another term subject to consent of the Chief Justice of Pakistan to the extended term of the Chairman and the consent of the Chairman to the extended term of a member." }

/-- **Full Tribunal** composition under s. 4(2)–(4): Chairman (former High Court Judge) + at least
4 members split 50/50 between jurists (former High Court Judges) and medical technical members
(`≥ 5` total seats); individual Benches exercising Tribunal powers are separately constituted by
the Chairman under s. 4(5). Tenure is 3 years extendable once (`6` years max, s. 5); no statutory
retirement age (`none`). -/
def medTribunalMinMembers : Nat := 4
def medTribunalMinTotalSeats : Nat := 1 + medTribunalMinMembers
def medTribunalTermYears : Nat := 3
def medTribunalMaxTerms : Nat := 2
def medTribunalMaxServiceYears : Nat := medTribunalTermYears * medTribunalMaxTerms
def medTribunalStatutoryRetirementAge : Option Nat := none

/-- Whether `(juristMembers, technicalMembers)` satisfies s. 4(3)–(4) for the **Tribunal as a
whole** (`≥ 4` members, split 50/50; does not constrain individual Benches constituted by the
Chairman under s. 4(5)). -/
def medTribunalMemberSplitValid (juristMembers technicalMembers : Nat) : Bool :=
  decide (juristMembers = technicalMembers) &&
    decide (medTribunalMinMembers ≤ juristMembers + technicalMembers)

def medTribunalDefaultImprisonP4Text : StatutoryText :=
  { act := "Medical Tribunal Act, 2020 (Act XXXIV of 2020)"
    citation := "Section 6(1), (3)–(5)"
    pdfFile := medTribunalPdf
    pdfPage := 4
    verbatim := "(1) All offences provided for under the Pakistan Nursing Council Act, 1973 (XXVI of 1973), Pakistan Health Research Council Act, 2016 (XII of 2016), the Unani, Ayurvedicand Homeopathic Practitioners Act, 1965 (II of 1965), the Pharmacy Act, 1967 (XI of 1967), the Pakistan Medical and Dental Ordinance, 1962 (XXXII of 1962), the Pakistan Medical Commission Ordinance, 2019 (XV of 2019) or any other law as may be notified by the Federal Government, shall be triable by the Tribunal. | where the original jurisdiction is not vested in the relevant apex authorities or councils formed thereunder shall be heard and decided by the Tribunal. (4) All cases in which the offender is sentenced to a fine, whether with or without imprisonment, it shall be competent for the Tribunal to direct that in default of payment of the fine the offender shall be punishable with imprisonment for a certain term, which imprisonment shall be in excess of any other imprisonment to which he may have been sentenced or to which he may be liable under a commutation of sentences. (5) The term for which the Tribunal directs the offender to be imprisoned in default of payment of a fine shall not exceed one-fourth of the termof imprisonment which is the maximum penalty prescribed for the offence in the relevant statute or rules or regulations framed thereunder." }

def medTribunalDisposalAndPenaltyP5Text : StatutoryText :=
  { act := "Medical Tribunal Act, 2020 (Act XXXIV of 2020)"
    citation := "Section 6(11)–(12)"
    pdfFile := medTribunalPdf
    pdfPage := 5
    verbatim := "(11) The Tribunal shall hear and decide all appeals, complaints or claims instituted before it within one hundred twenty days without exception and shall refuse all requests for adjournments if sought by any party if such adjournment would lead to the Tribunal not being able to decide a case within the stipulated period. (12) The Tribunal shall impose penalties as may be prescribed under the relevant statute or rules or regulations made thereunder and in the absence thereof determine reasonable penalties for reasons to be recorded subject to a fine not exceeding fifty million Rupees and imprisonment not exceeding seven years." }

def medTribunalAppealsAndLimitationP6Text : StatutoryText :=
  { act := "Medical Tribunal Act, 2020 (Act XXXIV of 2020)"
    citation := "Section 8(1), Section 9, Section 10 proviso, Section 11"
    pdfFile := medTribunalPdf
    pdfPage := 6
    verbatim := "may prefer an appeal before the Tribunal within thirty days of the date of communication of the impugned order or direction. | 9. Appeals from orders of the Medical Tribunal.- Any person aggrieved by any final order in suit, in appeal or against any sentence passed by the Tribunal may, within thirty days of communication of such order or sentence, prefer an appeal to the Supreme Court of Pakistan. | Provided that any party to such proceedings may, within ninety days of the establishment of the appropriate Tribunal, approach to the Tribunal in respect of any such matter which is in issue in such suit, complaint, appeal or application etc. 11. Limitation.-The provisions of sections 5 and 12 of the LimitationAct, 1908 (IX of 1908), shall apply to appeals etc. under this Act." }

/-- Disposal clock (`120` days without exception for all **appeals, complaints, or claims**
instituted before the Tribunal, s. 6(11)), default-imprisonment ceiling (`≤ 1/4` of maximum
statutory imprisonment in default of payment of a **fine actually imposed**, s. 6(4)–(5)),
residuary penalty ceiling (Rs. 50M fine and 7 years / 84 months imprisonment **for reasons to be
recorded** ONLY in the absence of a penalty prescribed under the relevant statute, rules, or
regulations, s. 6(12)), `30`-day appeal to Tribunal (s. 8(1)), `30`-day appeal to Supreme Court
(s. 9), `90`-day abatement refiling (s. 10 proviso), and express Limitation Act ss. 5 & 12
overlay (s. 11). -/
def medTribunalEnumeratedStatutes : Nat := 6
def medTribunalDisposalMaxDays : Nat := 120
def medTribunalAppealDays : Nat := 30
def medTribunalSupremeCourtAppealDays : Nat := 30
def medTribunalAbatementRefileDays : Nat := 90
def medTribunalLimitationActOverlay : Bool := true

/-- Whether `defaultTerm` (in the same time unit as `maxOffenceTerm`) satisfies s. 6(5)'s `≤ 1/4`
ceiling on imprisonment in default of payment of a fine actually imposed under s. 6(4). -/
def medTribunalDefaultImprisonmentLawful (maxOffenceTerm defaultTerm : Nat) : Bool :=
  decide (4 * defaultTerm ≤ maxOffenceTerm)

/-- Greatest **whole-unit** default-imprisonment term (`maxOffenceTerm / 4`) satisfying s. 6(5).
When measured in whole months, note that e.g. on a `6`-month maximum term, the exact `1/4`
statutory ceiling is `1.5` months (`45` days), while `medTribunalMaxDefaultTerm 6 = 1` is the
greatest whole month. -/
def medTribunalMaxDefaultTerm (maxOffenceTerm : Nat) : Nat := maxOffenceTerm / 4

/-- Residuary penalty ceiling under s. 6(12) (applicable only where no penalty is prescribed in the
relevant statute, rules, or regulations, and requiring reasons to be recorded). -/
def medTribunalResiduaryPenalty : PenaltyBand :=
  { minImprisonMonths := 0, maxImprisonMonths := some 84
    minFineRupees := 0, maxFineRupees := some 50000000, fineAllowed := true, conjunctive := false }

/-- Any valid 50/50 **full Tribunal** member composition under s. 4(3)–(4) has at least 2 jurists
and 2 medical technical members (individual Benches are separately constituted by the Chairman
under s. 4(5)). -/
theorem medTribunal_valid_split_at_least_two_each {j t : Nat}
    (h : medTribunalMemberSplitValid j t = true) : 2 ≤ j ∧ 2 ≤ t := by
  unfold medTribunalMemberSplitValid medTribunalMinMembers at h
  have heq : j = t := of_decide_eq_true (band_left h)
  have hsum : 4 ≤ j + t := of_decide_eq_true (band_right h)
  rw [← heq] at hsum
  have hj : 2 ≤ j := by
    by_cases hlt : j ≤ 1
    · have h2 : j + j ≤ 1 + 1 := Nat.add_le_add hlt hlt
      have hbad : 4 ≤ 2 := Nat.le_trans hsum h2
      exact absurd hbad (by decide)
    · exact Nat.lt_of_not_ge hlt
  rw [heq] at hj
  exact ⟨heq.symm ▸ hj, hj⟩

/-- The whole-unit floor `maxOffenceTerm / 4` always satisfies Medical Tribunal Act s. 6(5)'s
one-fourth ceiling on imprisonment in default of payment of a fine actually imposed (s. 6(4)). -/
theorem medTribunal_default_term_never_exceeds_quarter (maxTerm : Nat) :
    medTribunalDefaultImprisonmentLawful maxTerm (medTribunalMaxDefaultTerm maxTerm) = true := by
  unfold medTribunalDefaultImprisonmentLawful medTribunalMaxDefaultTerm
  exact decide_eq_true (z_mul_div_le 4 maxTerm)

theorem medTribunal_clocks_and_penalties :
    medTribunalMinTotalSeats = 5 ∧
    medTribunalMaxServiceYears = 6 ∧
    medTribunalStatutoryRetirementAge = none ∧
    medTribunalMemberSplitValid 2 2 = true ∧
    medTribunalMemberSplitValid 2 3 = false ∧
    medTribunalMemberSplitValid 1 1 = false ∧
    medTribunalDisposalMaxDays = 120 ∧
    medTribunalAppealDays = 30 ∧
    medTribunalSupremeCourtAppealDays = 30 ∧
    medTribunalAbatementRefileDays = 90 ∧
    medTribunalLimitationActOverlay = true ∧
    medTribunalDefaultImprisonmentLawful 84 21 = true ∧
    medTribunalDefaultImprisonmentLawful 84 22 = false ∧
    sentenceWithinBand medTribunalResiduaryPenalty 0 0 = false ∧
    sentenceWithinBand medTribunalResiduaryPenalty 84 50000000 = true ∧
    sentenceWithinBand medTribunalResiduaryPenalty 85 0 = false ∧
    sentenceWithinBand medTribunalResiduaryPenalty 0 50000001 = false := by
  decide +kernel

/-! ## 8. Islamabad Transfusion of Safe Blood Ordinance, 2002 (Ordinance No. LXXIII of 2002)

Territorial scope note: Extends ONLY to the Islamabad Capital Territory (s. 1(2)).
Note: s. 5 prescribes the **composition categories** of the Islamabad Blood Transfusion Authority
(technical experts in hematology, transfusion medicine, representative of the Armed Forces,
private sector, and other stakeholders) and requires such qualifications and experience as may be
prescribed by the Federal Government, while fixing NO numeric seat count, quorum, or member
tenure in the Ordinance (`none`). -/

def safeBloodScopeAndPathogensP2Text : StatutoryText :=
  { act := "Islamabad Transfusion of Safe Blood Ordinance, 2002 (Ord. LXXIII of 2002)"
    citation := "Section 1(2), Section 2(e)"
    pdfFile := safeBloodPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of the Islamabad Capital Territory. | (e) “safe blood” means human blood which is healthy and free from human immunodeficiency (HIV), Hepatitis B and C viruses or infective agent like malarial parasites and Treponema pallidum (syphilis) or such other viruses or infective agents as the Federal Government may, by notification in the official Gazette, specify;" }

def safeBloodTransfusionP2Text : StatutoryText :=
  { act := "Islamabad Transfusion of Safe Blood Ordinance, 2002 (Ord. LXXIII of 2002)"
    citation := "Section 3 (opening)"
    pdfFile := safeBloodPdf
    pdfPage := 2
    verbatim := "3. Transfusion of safe blood:-Every physician, surgeon, medical practitioner or any other person transfusing blood or blood Products to any patient shall, before such transfusion, ensure that" }

def safeBloodCertificationP3Text : StatutoryText :=
  { act := "Islamabad Transfusion of Safe Blood Ordinance, 2002 (Ord. LXXIII of 2002)"
    citation := "Section 3 (cont.)"
    pdfFile := safeBloodPdf
    pdfPage := 3
    verbatim := "the blood or, as the case may be, blood products, is healthy and has been certified by the blood bank, as screened for any virus or infection specified in clause (e) of section 2." }

def safeBloodAuthorityAndLicenceP3Text : StatutoryText :=
  { act := "Islamabad Transfusion of Safe Blood Ordinance, 2002 (Ord. LXXIII of 2002)"
    citation := "Section 4, Section 5, Section 6(1)(c), (h)"
    pdfFile := safeBloodPdf
    pdfPage := 3
    verbatim := "4. Registration of blood banks:-No blood bane shall receive or supply blood unless it is registered with the Authority and a license is issued to it by the Authority | 5. Establishment of Islamabad Blood Transfusion Authority:- As soon as may be, after the commencement of this Ordinance, the Federal Government may, by notification in the official Gazette, establish an Authority to be known as the Islamabad Blood Transfusion Authority and consisting of such technical experts in hematology, transfusion medicine, representative of the Armed Forces and from private sector and other stakeholders, possessing such qualification and experience as may be prescribed, by the Federal Government. | (c) allow renewal of licence issued to blood banks annually on payment of such fee after satisfying that instructions issued by it for safe blood transfusion were being followed by the blood banks; | (h) ensure that the blood banks are managed and run by qualified professionals having post-graduate qualifications in blood transfusion or haematology recognized by the Pakistan Medical and Dental Council" }

def safeBloodFundAndAuditP4Text : StatutoryText :=
  { act := "Islamabad Transfusion of Safe Blood Ordinance, 2002 (Ord. LXXIII of 2002)"
    citation := "Section 8(3)(a), Section 9(2)"
    pdfFile := safeBloodPdf
    pdfPage := 4
    verbatim := "(a) grants made by the Federal Government including an initial grant of two million rupees; | (2) The accounts of the authority shall be audited annually by the Auditor-General of Pakistan." }

def safeBloodDonorsAndPenaltyP5Text : StatutoryText :=
  { act := "Islamabad Transfusion of Safe Blood Ordinance, 2002 (Ord. LXXIII of 2002)"
    citation := "Section 10(g), Section 11(1)–(2)"
    pdfFile := safeBloodPdf
    pdfPage := 5
    verbatim := "(g) not accept blood from professional blood donors; | 11. Penalty for contravention:-(1) Any person contravening any provision of this Ordinance shall be punished with imprisonment for a term which may extend to one year, or with fine which may extend to hundred thousand rupees, or with both. (2) For purpose of this section, the in charge of a blood bank shall personally be held responsible for any contravention taking place in the blood bank." }

def safeBloodBiosafetyScheduleP6Text : StatutoryText :=
  { act := "Islamabad Transfusion of Safe Blood Ordinance, 2002 (Ord. LXXIII of 2002)"
    citation := "Schedule, items (5) and (10)"
    pdfFile := safeBloodPdf
    pdfPage := 6
    verbatim := "(5) A freshly prepared solution of 01% sodium hypochlorite should always be available in the blood bank for sterilization of re-usable equipment | (10) Work surfaces shall be decontaminated with 10% sodium hypochlorite solution, bleach and soap at the end of each day." }

/-- Islamabad Blood Transfusion Authority rules: s. 5 fixes composition categories & prescribed
qualifications but fixes NO numeric seat count, quorum, or member tenure (`none`), 5 named
mandatory pathogens (HIV, Hepatitis B, Hepatitis C, malaria, syphilis) plus federally notified
agents & healthy-blood certification (ss. 2(e), 3), annual licence renewal (`12` months,
s. 6(1)(c)), Rs. 2,000,000 initial Federal grant (s. 8(3)(a)), s. 11 penalty (`≤ 12` months,
`≤ Rs. 100,000`), and Schedule `1%`/`10%` sodium hypochlorite concentrations. -/
def safeBloodAuthorityStatutorySeats : Option Nat := none
def safeBloodAuthorityStatutoryQuorum : Option Nat := none
def safeBloodAuthorityStatutoryTenure : Option Nat := none
def safeBloodMandatoryNamedPathogens : Nat := 5
def safeBloodLicenceRenewalMonths : Nat := 12
def safeBloodInitialGrantRupees : Nat := 2000000
def safeBloodEquipmentHypochloritePct : Nat := 1
def safeBloodSurfaceHypochloritePct : Nat := 10

/-- Safe-blood transfusion clearance predicate under ss. 2(e), 3, and 10(g): requires healthy blood
(`healthyBlood`), negativity for all 5 statutorily named pathogens (HIV, Hepatitis B, Hepatitis C,
malarial parasites, syphilis) AND any additional viruses/infective agents specified by Federal
Government Gazette notification (`negForFederallyNotifiedAgents`), non-acceptance from
professional blood donors (`nonProfessionalDonor`), and blood-bank screening certification
(`bankCertified`). -/
def safeBloodUnitCleared (healthyBlood hivFree hepBFree hepCFree malariaFree syphilisFree
    negForFederallyNotifiedAgents nonProfessionalDonor bankCertified : Bool) : Bool :=
  healthyBlood && hivFree && hepBFree && hepCFree && malariaFree && syphilisFree &&
    negForFederallyNotifiedAgents && nonProfessionalDonor && bankCertified

def safeBloodContraventionPenalty : PenaltyBand :=
  { minImprisonMonths := 0, maxImprisonMonths := some 12
    minFineRupees := 0, maxFineRupees := some 100000, fineAllowed := true, conjunctive := false }

theorem safe_blood_screening_biosafety_and_penalty :
    safeBloodAuthorityStatutorySeats = none ∧
    safeBloodAuthorityStatutoryQuorum = none ∧
    safeBloodAuthorityStatutoryTenure = none ∧
    safeBloodMandatoryNamedPathogens = 5 ∧
    safeBloodLicenceRenewalMonths = 12 ∧
    safeBloodInitialGrantRupees = 2000000 ∧
    safeBloodSurfaceHypochloritePct = 10 * safeBloodEquipmentHypochloritePct ∧
    safeBloodUnitCleared true true true true true true true true true = true ∧
    safeBloodUnitCleared false true true true true true true true true = false ∧
    safeBloodUnitCleared true true true false true true true true true = false ∧
    safeBloodUnitCleared true true true true true true false true true = false ∧
    safeBloodUnitCleared true true true true true true true false true = false ∧
    safeBloodUnitCleared true true true true true true true true false = false ∧
    sentenceWithinBand safeBloodContraventionPenalty 0 0 = false ∧
    sentenceWithinBand safeBloodContraventionPenalty 12 100000 = true ∧
    sentenceWithinBand safeBloodContraventionPenalty 13 0 = false ∧
    sentenceWithinBand safeBloodContraventionPenalty 0 100001 = false := by
  decide +kernel

/-! ## 9. Prohibition of Smoking and Protection of Non-Smokers Health Ordinance, 2002 (Ord. LXXIV of 2002)

Extends to the whole of Pakistan (s. 1(2)).
Notable statutory feature: for a second or subsequent offence under s. 11(b) (contravening
ss. 7, 8 or 9 — tobacco advertisement, sale to a minor below 18, or storage/sale/distribution
within 50 metres of an educational institution), the Ordinance fixes a mandatory fine FLOOR of
Rs. 100,000 with NO express numeric upper fine ceiling (`maxFineRupees := none`). However, s. 16
(Ordinance in addition to other laws) read with General Clauses Act, 1897 ss. 25 & 30 applies
Pakistan Penal Code s. 63, under which an unexpressed fine ceiling is unlimited *"but shall not
be excessive"*. -/

def smokingMinorAgeP3Text : StatutoryText :=
  { act := "Prohibition of Smoking and Protection of Non-Smokers Health Ordinance, 2002 (Ord. LXXIV of 2002)"
    citation := "Section 8"
    pdfFile := smokingPdf
    pdfPage := 3
    verbatim := "8. Prohibition of sale of cigarettes, etc., to minors:- No person shall sell cigarettes or any other smoking substance to any person who is below the age of eighteen years." }

def smokingBufferAndPenaltiesP4Text : StatutoryText :=
  { act := "Prohibition of Smoking and Protection of Non-Smokers Health Ordinance, 2002 (Ord. LXXIV of 2002)"
    citation := "Section 9, Section 11(a)–(b), Section 13(1), Section 16"
    pdfFile := smokingPdf
    pdfPage := 4
    verbatim := "distribute cigarettes or any other smoking substance or any other tobacco products within 50 (fifty) meters from any college, school or educational institution. | (a) section 5, 6 or 10 shall be punishable with fine which may extend to one thousand rupees and in case of second or subsequent offence, shall be punishable with a fine which shall not be less then one thousand rupee, and may extend to one hundred thousand rupees; and (b) section 7, 8 or 9 shall be punishable with fine which may extend to five thousand rupees and in case of second or subsequent offence, shall be punishable with imprisonment which may extend to three months or with a fine which shall not be less then one hundred thousand rupees, or with both. | except on a complaint in writing by an authorized officer with respect to an offence under sections 5, 6 and 10 and on a report in writing by a police officer, not below the rank of sub-inspector, with respect to an offence under sections 7, 8 and 9. | 16. Application of other laws passed:- The provisions of this Ordinance shall be in addition to, and not in derogation of, any law for the time being in force." }

/-- Minimum buyer age (`18` years, s. 8) and educational-institution distance buffer (`50` metres
inclusive barred, `> 50` metres permitted, s. 9). -/
def smokingMinBuyerAge : Nat := 18
def smokingSchoolBufferMeters : Nat := 50

def smokingSaleAgeAllowed (buyerAge : Nat) : Bool := decide (smokingMinBuyerAge ≤ buyerAge)

def smokingOutsideSchoolBuffer (distanceMeters : Nat) : Bool :=
  decide (smokingSchoolBufferMeters < distanceMeters)

inductive SmokingOffenceGroup where
  | publicPlaceVehicleOrSign       -- s. 11(a): ss. 5, 6, 10 (no imprisonment even on repeat)
  | advertisementMinorOrSchoolZone -- s. 11(b): ss. 7, 8, 9
  deriving Repr, DecidableEq

/-- Statutory penalty bands under s. 11(a)–(b).
Notice that `100,000` rupees is both the exact CEILING of s. 11(a) subsequent offences and the
exact FLOOR of s. 11(b) subsequent offences (which carries no express numeric upper fine ceiling
in this Ordinance, subject to PPC s. 63's non-excessiveness limit via s. 16 & General Clauses Act
ss. 25, 30). -/
def smokingPenalty (grp : SmokingOffenceGroup) (subsequent : Bool) : PenaltyBand :=
  match grp, subsequent with
  | .publicPlaceVehicleOrSign, false =>
    { minImprisonMonths := 0, maxImprisonMonths := none
      minFineRupees := 0, maxFineRupees := some 1000, fineAllowed := true, conjunctive := false }
  | .publicPlaceVehicleOrSign, true =>
    { minImprisonMonths := 0, maxImprisonMonths := none
      minFineRupees := 1000, maxFineRupees := some 100000, fineAllowed := true, conjunctive := false }
  | .advertisementMinorOrSchoolZone, false =>
    { minImprisonMonths := 0, maxImprisonMonths := none
      minFineRupees := 0, maxFineRupees := some 5000, fineAllowed := true, conjunctive := false }
  | .advertisementMinorOrSchoolZone, true =>
    { minImprisonMonths := 0, maxImprisonMonths := some 3
      minFineRupees := 100000, maxFineRupees := none, fineAllowed := true, conjunctive := false }

/-- Any fine of at least Rs. 100,000 (with zero imprisonment) satisfies this Ordinance's express
numeric fine bounds for a second or subsequent offence under s. 11(b), because the Ordinance fixes
no numeric upper fine ceiling (`maxFineRupees = none`). Note that Smoking Ordinance s. 16 read
with General Clauses Act, 1897 ss. 25 & 30 applies Pakistan Penal Code s. 63, under which an
unexpressed fine ceiling is unlimited *"but shall not be excessive"*. -/
theorem smoking_s11b_subsequent_fine_unbounded {f : Nat} (hf : 100000 ≤ f) :
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone true) 0 f = true := by
  unfold sentenceWithinBand smokingPenalty fineWithinBand
  have hpos : 0 < f := Nat.lt_of_lt_of_le (by decide : 0 < 100000) hf
  rw [decide_eq_true hpos, decide_eq_true hf]
  rfl

theorem smoking_boundaries_and_crossover :
    smokingSaleAgeAllowed 17 = false ∧
    smokingSaleAgeAllowed 18 = true ∧
    smokingOutsideSchoolBuffer 50 = false ∧
    smokingOutsideSchoolBuffer 51 = true ∧
    sentenceWithinBand (smokingPenalty .publicPlaceVehicleOrSign false) 0 0 = false ∧
    sentenceWithinBand (smokingPenalty .publicPlaceVehicleOrSign false) 0 1000 = true ∧
    sentenceWithinBand (smokingPenalty .publicPlaceVehicleOrSign false) 1 500 = false ∧
    sentenceWithinBand (smokingPenalty .publicPlaceVehicleOrSign true) 0 999 = false ∧
    sentenceWithinBand (smokingPenalty .publicPlaceVehicleOrSign true) 0 1000 = true ∧
    sentenceWithinBand (smokingPenalty .publicPlaceVehicleOrSign true) 0 100000 = true ∧
    sentenceWithinBand (smokingPenalty .publicPlaceVehicleOrSign true) 0 100001 = false ∧
    sentenceWithinBand (smokingPenalty .publicPlaceVehicleOrSign true) 1 100000 = false ∧
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone false) 0 0 = false ∧
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone false) 0 5000 = true ∧
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone false) 1 0 = false ∧
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone true) 0 0 = false ∧
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone true) 0 99999 = false ∧
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone true) 0 100000 = true ∧
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone true) 2 50000 = false ∧
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone true) 3 0 = true ∧
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone true) 3 100000 = true ∧
    sentenceWithinBand (smokingPenalty .advertisementMinorOrSchoolZone true) 4 0 = false := by
  decide +kernel

/-! ## 10. Pakistan Animal Quarantine (Import and Export of Animals and Animal Products) Ordinance, 1979 (Ord. XLIX of 1979)

Extends to the whole of Pakistan (s. 1(2)).
Note: Quarantine duration is not fixed as a constant in the Ordinance; s. 6(b) empowers the
Quarantine Officer to determine the length of the quarantine period (`none`), s. 4 applies
section 16 of the Customs Act, 1969, and s. 8(1)'s criminal penalty band is expressly **without
prejudice to any penalty under the Customs Act, 1969** as applied by s. 4. -/

def animalQuarantinePointsP3Text : StatutoryText :=
  { act := "Pakistan Animal Quarantine (Import and Export of Animals and Animal Products) Ordinance, 1979 (Ord. XLIX of 1979)"
    citation := "Section 2(j)"
    pdfFile := animalQuarantinePdf
    pdfPage := 3
    verbatim := "(j) “points of entry” and “points of exit” mean the Islamabad Airport, Karachi Airport, Karachi Harbour, Lahore Airport, Peshawar Airport, Quetta Airport, the Chaman, Kuh-i-tuftan, Turkham, Khokhrapar and Lahore land routes and include any other authorised land, sea or air route declared by the Federal Government from time to time by notification in the official Gazette;" }

def animalQuarantineDurationP4Text : StatutoryText :=
  { act := "Pakistan Animal Quarantine (Import and Export of Animals and Animal Products) Ordinance, 1979 (Ord. XLIX of 1979)"
    citation := "Section 4, Section 6(b)"
    pdfFile := animalQuarantinePdf
    pdfPage := 4
    verbatim := "A notification under section 3 shall operate as if it had been issued under section 16 of the Customs Act, 1969 (IV of 1969) | (b) detain in and release from quarantine and determine the length of the quarantine period;" }

def animalQuarantinePenaltyAndRevisionP5Text : StatutoryText :=
  { act := "Pakistan Animal Quarantine (Import and Export of Animals and Animal Products) Ordinance, 1979 (Ord. XLIX of 1979)"
    citation := "Section 8(1), Section 10(1)"
    pdfFile := animalQuarantinePdf
    pdfPage := 5
    verbatim := "without prejudice to any penalty to which he may be liable under the provisions of the Customs Act, 1969 (IV of 1969), as applied by section 4, be punishable with imprisonment for a term which may extend to three years, or with fine which may extend to five thousand rupees, or with both. | (1) Any person aggrieved by an order passed by the Quarantine Officer under this Ordinance may apply for revision to the Federal Government within thirty days from the date of issue of such order, and the decision of the Federal Government shall be final: Provided that no order on such revision shall be passed unless the applicant has been given an opportunity of being heard." }

/-- Named entry/exit points (`5` airports + `1` harbour + `5` land routes = `11`, s. 2(j)),
officer-determined quarantine period (`none`, s. 6(b)), s. 8(1) criminal penalty (`≤ 36` months,
`≤ Rs. 5,000`, without prejudice to Customs Act, 1969 penalties), and `30`-day Federal Government
revision clock (s. 10(1)). -/
def animalQuarantineNamedAirports : Nat := 5
def animalQuarantineNamedHarbours : Nat := 1
def animalQuarantineNamedLandRoutes : Nat := 5
def animalQuarantineNamedPointsTotal : Nat :=
  animalQuarantineNamedAirports + animalQuarantineNamedHarbours + animalQuarantineNamedLandRoutes
def animalQuarantineStatutoryDurationDays : Option Nat := none
def animalQuarantineRevisionDays : Nat := 30

def animalQuarantineRevisionTimely (orderIssueDay applyDay : Nat) : Bool :=
  withinClock orderIssueDay applyDay animalQuarantineRevisionDays

/-- Criminal penalty band under s. 8(1) (expressly without prejudice to any penalty under the
Customs Act, 1969 as applied by s. 4). -/
def animalQuarantinePenalty : PenaltyBand :=
  { minImprisonMonths := 0, maxImprisonMonths := some 36
    minFineRupees := 0, maxFineRupees := some 5000, fineAllowed := true, conjunctive := false }

theorem animal_quarantine_rules :
    animalQuarantineNamedPointsTotal = 11 ∧
    animalQuarantineStatutoryDurationDays = none ∧
    animalQuarantineRevisionTimely 10 40 = true ∧
    animalQuarantineRevisionTimely 10 41 = false ∧
    animalQuarantineRevisionTimely 10 9 = false ∧
    sentenceWithinBand animalQuarantinePenalty 0 0 = false ∧
    sentenceWithinBand animalQuarantinePenalty 36 5000 = true ∧
    sentenceWithinBand animalQuarantinePenalty 37 0 = false ∧
    sentenceWithinBand animalQuarantinePenalty 0 5001 = false := by
  decide +kernel

/-! ## 11. Pakistan Plant Quarantine Act, 1976 (Act No. LXXV of 1976)

Extends to the whole of Pakistan (s. 1(2)).
Note: Like the Animal Quarantine Ordinance, s. 4 operates via section 16 of the Customs Act,
1969, and s. 6's tiered criminal penalty band is expressly **without prejudice to any
confiscation or penalty under the Customs Act, 1969** as applied by s. 4; unlike the Animal
Quarantine Ordinance, the Plant Quarantine Act fixes NO separate statutory appeal, revision, or
detention clock (`none`). -/

def plantQuarantineCustomsAndPenaltyP3Text : StatutoryText :=
  { act := "Pakistan Plant Quarantine Act, 1976 (Act LXXV of 1976)"
    citation := "Section 4, Section 6"
    pdfFile := plantQuarantinePdf
    pdfPage := 3
    verbatim := "A notification under section 3 shall operate as if it has been issued under section 16 of the Customs Act, 1969 (IV of 1969); | without prejudice to any confiscation or penalty to which he may be liable under the provisions of the Customs Act, 1969 (IV of 1969) as applied by section 4, be punishable with fine which may extend to five hundred rupees and, upon any subsequent conviction, with imprisonment for a term which may extend to six months, or with fine which may extend to two thousand rupees, or with both." }

/-- Tiered criminal penalty under s. 6 (first conviction: fine only `≤ Rs. 500`; subsequent
conviction: imprisonment `≤ 6` months or fine `≤ Rs. 2,000` or both — both tiers expressly
without prejudice to any confiscation or penalty under the Customs Act, 1969 as applied by s. 4)
and absence of a standalone statutory appeal/revision clock (`none`). -/
def plantQuarantineStatutoryRevisionDays : Option Nat := none

def plantQuarantinePenalty (subsequent : Bool) : PenaltyBand :=
  if subsequent then
    { minImprisonMonths := 0, maxImprisonMonths := some 6
      minFineRupees := 0, maxFineRupees := some 2000, fineAllowed := true, conjunctive := false }
  else
    { minImprisonMonths := 0, maxImprisonMonths := none
      minFineRupees := 0, maxFineRupees := some 500, fineAllowed := true, conjunctive := false }

theorem plant_quarantine_tiered_penalties :
    plantQuarantineStatutoryRevisionDays = none ∧
    sentenceWithinBand (plantQuarantinePenalty false) 0 0 = false ∧
    sentenceWithinBand (plantQuarantinePenalty false) 0 500 = true ∧
    sentenceWithinBand (plantQuarantinePenalty false) 0 501 = false ∧
    sentenceWithinBand (plantQuarantinePenalty false) 1 0 = false ∧
    sentenceWithinBand (plantQuarantinePenalty true) 0 0 = false ∧
    sentenceWithinBand (plantQuarantinePenalty true) 6 2000 = true ∧
    sentenceWithinBand (plantQuarantinePenalty true) 7 0 = false ∧
    sentenceWithinBand (plantQuarantinePenalty true) 0 2001 = false := by
  decide +kernel

/-! ## 12. Cross-Statute Comparative & Structural Theorems -/

/-- **Thirty-day appeal/revision convergence vs. outliers:** Six administrative/judicial review
clocks across five statutes converge on exactly `30` days (PESSO High Court appeal, Shops
District Court appeal, Pharmacy revocation review, Medical Tribunal appeal, Medical Tribunal →
Supreme Court appeal, Animal Quarantine revision), contrasted with `14` days (Mental Health
assessment appeal) and `60` days (Mental Health Court of Protection → High Court raw statutory
appeal clock, equal to Pharmacy rejection appeal). -/
theorem appeal_and_review_clock_spectrum :
    pessoHighCourtAppealDays = 30 ∧
    shopsDistrictCourtAppealDays = 30 ∧
    pharmacyRevocationReviewDays = 30 ∧
    medTribunalAppealDays = 30 ∧
    medTribunalSupremeCourtAppealDays = 30 ∧
    animalQuarantineRevisionDays = 30 ∧
    mhoAssessmentAppealDays = 14 ∧
    mhoAssessmentAppealDays < 30 ∧
    30 < mhoHighCourtAppealDays ∧
    mhoHighCourtAppealDays = 60 ∧
    mhoHighCourtAppealDays = pharmacyRejectionAppealDays := by
  decide +kernel

/-- **Cross-statute age-threshold ladder:** Shops child bar (`12`, transitioning `.child` →
`.youngPerson`) < Shops adult & Pharmacy exam floor (`17`, transitioning `.youngPerson` →
`.adult`) < Mental Health minor & Smoking buyer floor (`18`) < PESSO female survivor-child
cutoff (`19`) < PESSO dependent & male survivor-child cutoff (`21`). -/
theorem statutory_age_threshold_ladder :
    shopsChildAgeLimit < shopsAdultAgeThreshold ∧
    shopsAgeBand (shopsChildAgeLimit - 1) = .child ∧
    shopsAgeBand shopsChildAgeLimit = .youngPerson ∧
    shopsAgeBand (shopsAdultAgeThreshold - 1) = .youngPerson ∧
    shopsAgeBand shopsAdultAgeThreshold = .adult ∧
    shopsAdultAgeThreshold = pharmacyExamMinAge ∧
    pharmacyExamMinAge < mhoMinorAgeLimit ∧
    mhoMinorAgeLimit = smokingMinBuyerAge ∧
    smokingMinBuyerAge < pessoSurvivorFemaleChildCutoffAge ∧
    pessoSurvivorFemaleChildCutoffAge < pessoDependentChildAgeLimit ∧
    pessoDependentChildAgeLimit = pessoSurvivorMaleChildCutoffAge := by
  decide +kernel

/-- **Listed-baseline council/authority quorum strictness hierarchy:** Across the **listed
baseline statutory compositions** in this module with fixed or fractional quorums, ONLY the
Pakistan General Cosmetics Regulatory Authority (`60%` ceiling = `7` of `11`) requires a strict
majority of full membership; PESSO Governing Body (`5/13`), UAH National Councils (`8/22` and
`8/21`), and baseline Pharmacy Councils (`5/15`, `6/16`, `3/7`, `3/8`) all operate strictly
below `50%`. (Note: executive reductions of Pharmacy Councils via Gazette notification under
Pharmacy Act ss. 4(2) and 5(2) — e.g. to `≤ 4` seats — can push the one-third ceiling quorum to
`≥ 50%`.) -/
theorem quorum_strict_majority_contrast :
    cosmeticsAuthoritySeats < 2 * cosmeticsQuorumCount cosmeticsAuthoritySeats ∧
    2 * pessoGoverningBodyQuorum < pessoGoverningBodySeats ∧
    2 * uahQuorum < uahTibCouncilSeats ∧
    2 * uahQuorum < uahHomoeoCouncilSeats ∧
    2 * pharmacyQuorumCount (pharmacyCentralBaselineSeats 4 false) <
      pharmacyCentralBaselineSeats 4 false ∧
    2 * pharmacyQuorumCount (pharmacyCentralBaselineSeats 4 true) <
      pharmacyCentralBaselineSeats 4 true ∧
    2 * pharmacyQuorumCount (pharmacyProvincialBaselineSeats false) <
      pharmacyProvincialBaselineSeats false ∧
    2 * pharmacyQuorumCount (pharmacyProvincialBaselineSeats true) <
      pharmacyProvincialBaselineSeats true := by
  decide +kernel

/-- **Quarantine asymmetry (1976 Plant vs. 1979 Animal):** Both criminal bands operate without
prejudice to Customs Act, 1969 penalties (Animal s. 8(1), Plant s. 6). Animal Quarantine's
first-offence ceiling (`36` months, `Rs. 5,000`) is `6×` the imprisonment and `2.5×` the fine
(`2 × 5,000 = 5 × 2,000`) of Plant Quarantine's *subsequent*-offence ceiling (`6` months,
`Rs. 2,000`), and `10×` Plant Quarantine's first-offence fine (`Rs. 500`, no imprisonment),
while adding a `30`-day Federal Government revision remedy absent in 1976 (`none`). -/
theorem animal_vs_plant_quarantine_asymmetry :
    animalQuarantinePenalty.maxImprisonMonths = some 36 ∧
    (plantQuarantinePenalty false).maxImprisonMonths = none ∧
    (plantQuarantinePenalty true).maxImprisonMonths = some 6 ∧
    animalQuarantinePenalty.maxImprisonMonths.getD 0 =
      6 * (plantQuarantinePenalty true).maxImprisonMonths.getD 0 ∧
    animalQuarantinePenalty.maxFineRupees = some 5000 ∧
    (plantQuarantinePenalty false).maxFineRupees = some 500 ∧
    (plantQuarantinePenalty true).maxFineRupees = some 2000 ∧
    animalQuarantinePenalty.maxFineRupees.getD 0 =
      10 * (plantQuarantinePenalty false).maxFineRupees.getD 0 ∧
    2 * animalQuarantinePenalty.maxFineRupees.getD 0 =
      5 * (plantQuarantinePenalty true).maxFineRupees.getD 0 ∧
    animalQuarantineRevisionDays = 30 ∧
    plantQuarantineStatutoryRevisionDays = none := by
  decide +kernel

/-- **Medical Tribunal Act, 2020 overlay on Pharmacy Act (1967) and UAH Act (1965):**
Greatest whole-month one-fourth default-imprisonment caps under Medical Tribunal Act s. 6(4)–(5)
(applicable in default of payment of a *fine actually imposed*) computed directly against the
maximum imprisonment ceilings of `pharmacyUnregisteredPenalty` (`6` months; exact `1/4` is
`1.5` months, so `1` month is the greatest whole month) and `uahPenalty` (s. 37(3): `12m → 3m`,
s. 39(3): `60m → 15m`, ss. 36 & 37A(2): `84m → 21m`), together with the s. 6(12) residuary fine
ceiling (`Rs. 50,000,000`, where no penalty is prescribed, for reasons to be recorded) expressed
as exact multiples of Pharmacy s. 31(3)'s `Rs. 1,000` (`50,000×`) and UAH ss. 36 / 37A(2)'s
`Rs. 100,000` (`500×`). -/
theorem medTribunal_overlay_on_pharmacy_and_uah :
    medTribunalMaxDefaultTerm (pharmacyUnregisteredPenalty.maxImprisonMonths.getD 0) = 1 ∧
    medTribunalMaxDefaultTerm ((uahPenalty .unregisteredOrSurgeryOrCert).maxImprisonMonths.getD 0) = 3 ∧
    medTribunalMaxDefaultTerm ((uahPenalty .unlawfulTitleOrDoctorDesc).maxImprisonMonths.getD 0) = 15 ∧
    medTribunalMaxDefaultTerm ((uahPenalty .unapprovedDrugs).maxImprisonMonths.getD 0) = 21 ∧
    medTribunalMaxDefaultTerm ((uahPenalty .unrecognisedInstitution).maxImprisonMonths.getD 0) = 21 ∧
    medTribunalDefaultImprisonmentLawful (pharmacyUnregisteredPenalty.maxImprisonMonths.getD 0) 1 = true ∧
    medTribunalDefaultImprisonmentLawful (pharmacyUnregisteredPenalty.maxImprisonMonths.getD 0) 2 = false ∧
    medTribunalResiduaryPenalty.maxFineRupees.getD 0 =
      50000 * pharmacyUnregisteredPenalty.maxFineRupees.getD 0 ∧
    medTribunalResiduaryPenalty.maxFineRupees.getD 0 =
      500 * (uahPenalty .unapprovedDrugs).maxFineRupees.getD 0 ∧
    medTribunalResiduaryPenalty.maxFineRupees.getD 0 =
      500 * (uahPenalty .unrecognisedInstitution).maxFineRupees.getD 0 := by
  decide +kernel

/-- **Mental Health detention escalation ladder:** Emergency holding (`24h`) < urgent admission
and public-place safety (`72h = 3 × 24h`) < assessment (`28d = 672h`) < initial treatment
(`6m`, strictly exceeding `28d` even at 28 days/month) = first renewal (`6m`) < subsequent
annual renewals (`12m`). -/
theorem mho_detention_escalation_ladder :
    mhoEmergencyHoldingMaxHours = 24 ∧
    mhoUrgentAdmissionMaxHours = 72 ∧
    mhoEmergencyHoldingMaxHours < mhoUrgentAdmissionMaxHours ∧
    mhoUrgentAdmissionMaxHours = mhoPublicPlaceSafetyMaxHours ∧
    mhoUrgentAdmissionMaxHours = 3 * mhoEmergencyHoldingMaxHours ∧
    mhoAssessmentMaxDays = 28 ∧
    mhoUrgentAdmissionMaxHours < mhoAssessmentMaxDays * 24 ∧
    mhoAssessmentMaxDays * 24 = 672 ∧
    mhoAssessmentMaxDays < mhoTreatmentPeriodMonths 0 * 28 ∧
    mhoTreatmentPeriodMonths 0 = 6 ∧
    mhoTreatmentPeriodMonths 0 = mhoTreatmentPeriodMonths 1 ∧
    mhoTreatmentPeriodMonths 1 < mhoTreatmentPeriodMonths 2 ∧
    mhoTreatmentPeriodMonths 2 = 12 := by
  decide +kernel

/-- **Smoking Ordinance s. 11(a) vs. s. 11(b) exact Rs. 100,000 crossover:** For repeat offences,
Rs. 100,000 is simultaneously the exact statutory CEILING for s. 11(a) (public smoking / signage)
and the exact statutory FLOOR for s. 11(b) (advertising / sales to minors / 50m school buffer),
which fixes no express numeric upper fine ceiling in this Ordinance (`none`, subject to PPC s. 63
via s. 16 & General Clauses Act ss. 25, 30). -/
theorem smoking_s11_hundred_thousand_crossover :
    (smokingPenalty .publicPlaceVehicleOrSign true).maxFineRupees = some 100000 ∧
    (smokingPenalty .advertisementMinorOrSchoolZone true).minFineRupees = 100000 ∧
    (smokingPenalty .advertisementMinorOrSchoolZone true).maxFineRupees = none := by
  decide +kernel

end Statutes.SocialSecurityAndHealth
